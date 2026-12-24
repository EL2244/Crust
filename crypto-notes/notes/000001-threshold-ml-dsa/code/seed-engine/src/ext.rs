//! The outside schemes, on bytes: AES-256 and ML-KEM-1024.
use aes::Aes256Enc;
use aes::cipher::BlockCipherEncBackend;
use aes::cipher::BlockCipherEncClosure;
use aes::cipher::BlockCipherEncrypt;
use aes::cipher::BlockSizeUser;
use aes::cipher::KeyInit;
use aes::cipher::ParBlocks;
use aes::cipher::consts::U16;
use aes::cipher::inout::InOutBuf;
use aes::cipher::typenum::Unsigned;
use kem::Set;

/// A block of AES.
pub type Block = [u8; 16];

/// AES-256 under one key, whose schedule is wiped on drop.
pub struct Cipher(Aes256Enc, #[cfg(feature = "whitened")] Option<zeroize::Zeroizing<[u64; 4]>>);

impl Cipher {
    /// Expands a key of 32 bytes.
    pub fn new(key: &[u8]) -> Cipher {
        Cipher(
            Aes256Enc::new_from_slice(key).expect("32 bytes"),
            #[cfg(feature = "whitened")]
            None,
        )
    }

    /// Reads 64 bytes as a key k and, if white is set, blocks a and b. The number i then gives AES_k(i + a) xor b, where
    /// + adds the low halves modulo 2^64 and takes the xor of the high ones.
    #[cfg(feature = "whitened")]
    pub fn of(white: bool, key: &[u8; 64]) -> Cipher {
        let mut out = Cipher::new(&key[..32]);
        if white {
            out.1 = Some(zeroize::Zeroizing::new(core::array::from_fn(|i| crate::lanes::word(key, 4 + i))));
        }
        out
    }

    /// Encrypts the blocks of input into out, which has the same length.
    pub fn encrypt(&self, input: &[Block], out: &mut [Block]) {
        #[cfg(feature = "whitened")]
        if let Some(w) = &self.1 {
            assert!(input.len() == out.len());
            let (from, to) =
                (input.as_flattened().as_chunks::<8>().0, out.as_flattened_mut().as_chunks_mut::<8>().0);
            for i in 0..input.len() {
                to[2 * i] = u64::from_le_bytes(from[2 * i]).wrapping_add(w[0]).to_le_bytes();
                to[2 * i + 1] = (u64::from_le_bytes(from[2 * i + 1]) ^ w[1]).to_le_bytes();
            }
            aes::Block::each(&self.0, aes::Block::cast_slice_from_core_mut(out).into());
            return mask(out.as_flattened_mut(), w[2], w[3]);
        }
        let (input, out) =
            (aes::Block::cast_slice_from_core(input), aes::Block::cast_slice_from_core_mut(out));
        aes::Block::each(&self.0, InOutBuf::new(input, out).expect("one length"));
    }
}

/// Adds a block, given by its halves, to each block.
#[cfg(feature = "whitened")]
#[inline(always)]
fn mask(bytes: &mut [u8], low: u64, high: u64) {
    let (b, blocks) = (((high as u128) << 64 | low as u128).to_le_bytes(), bytes.as_chunks_mut::<16>().0);
    for i in 0..blocks.len() {
        for k in 0..16 {
            blocks[i][k] ^= b[k];
        }
    }
}

/// What takes a stream piece by piece.
pub trait Sink {
    /// Takes whole blocks, which start at this block of the run that is poured.
    fn take(&mut self, at: usize, bytes: &[u8]);
}

/// A run of counter mode. The cipher's code calls it with as many blocks as it encrypts side by side.
struct Pour<'a, S> {
    first: u64,
    count: usize,
    sink: &'a mut S,
}

impl<S> BlockSizeUser for Pour<'_, S> {
    type BlockSize = U16;
}

impl<S: Sink> BlockCipherEncClosure for Pour<'_, S> {
    #[inline(always)]
    fn call<B: BlockCipherEncBackend<BlockSize = U16>>(self, backend: &B) {
        let (n, mut at) = (B::ParBlocksSize::USIZE, 0);
        let (mut counters, mut out) = (ParBlocks::<B>::default(), ParBlocks::<B>::default());
        for i in 0..n {
            counters[i][..8].copy_from_slice(&self.first.wrapping_add(i as u64).to_le_bytes());
        }
        while at < self.count {
            backend.encrypt_par_blocks((&counters, &mut out).into());
            let words =
                aes::Block::cast_slice_to_core_mut(&mut counters).as_flattened_mut().as_chunks_mut::<8>().0;
            for w in 0..2 * n {
                let step = if w % 2 == 0 { n as u64 } else { 0 };
                words[w] = u64::from_le_bytes(words[w]).wrapping_add(step).to_le_bytes();
            }
            let bytes = aes::Block::cast_slice_to_core(&out).as_flattened();
            if self.count - at >= n {
                self.sink.take(at, bytes);
            } else {
                self.sink.take(at, &bytes[..16 * (self.count - at)]);
            }
            at += n;
        }
    }
}

/// The same with whitening.
#[cfg(feature = "whitened")]
struct White<'a, S>(Pour<'a, S>, &'a [u64; 4]);

#[cfg(feature = "whitened")]
impl<S> BlockSizeUser for White<'_, S> {
    type BlockSize = U16;
}

#[cfg(feature = "whitened")]
impl<S: Sink> BlockCipherEncClosure for White<'_, S> {
    #[inline(always)]
    fn call<B: BlockCipherEncBackend<BlockSize = U16>>(self, backend: &B) {
        let (n, mut at, White(run, w)) = (B::ParBlocksSize::USIZE, 0, self);
        let (mut counters, mut out) = (ParBlocks::<B>::default(), ParBlocks::<B>::default());
        for i in 0..n {
            let low = run.first.wrapping_add(w[0]).wrapping_add(i as u64);
            counters[i][..8].copy_from_slice(&low.to_le_bytes());
            counters[i][8..].copy_from_slice(&w[1].to_le_bytes());
        }
        while at < run.count {
            backend.encrypt_par_blocks((&counters, &mut out).into());
            let words =
                aes::Block::cast_slice_to_core_mut(&mut counters).as_flattened_mut().as_chunks_mut::<8>().0;
            for i in 0..2 * n {
                let step = if i % 2 == 0 { n as u64 } else { 0 };
                words[i] = u64::from_le_bytes(words[i]).wrapping_add(step).to_le_bytes();
            }
            let bytes = aes::Block::cast_slice_to_core_mut(&mut out).as_flattened_mut();
            mask(bytes, w[2], w[3]);
            if run.count - at >= n {
                run.sink.take(at, bytes);
            } else {
                run.sink.take(at, &bytes[..16 * (run.count - at)]);
            }
            at += n;
        }
    }
}

impl Cipher {
    /// Hands the encryptions of the numbers from first on, count of them, to the sink. The caller wipes the stack.
    pub fn pour<S: Sink>(&self, first: u64, count: usize, sink: &mut S) {
        #[cfg(feature = "whitened")]
        if let Some(w) = &self.1 {
            return aes::Block::run(&self.0, White(Pour { first, count, sink }, w));
        }
        aes::Block::run(&self.0, Pour { first, count, sink });
    }
}

/// The words from the start of a vector to the next line of the cache.
pub fn to_line(words: &[u64]) -> usize {
    words.as_ptr().align_offset(64)
}

/// Bytes of an encapsulation key.
pub const KEY_BYTES: usize = 1568;
/// Bytes of a ciphertext.
pub const CIPHERTEXT_BYTES: usize = 1568;

/// The encapsulation key of a seed.
pub fn kem_key(seed: &[u8; 64]) -> Vec<u8> {
    kem::lasting_key(Set::MlKem1024, seed)
}

/// A ciphertext and its shared secret, or None if the bytes are no encapsulation key or a blank one.
pub fn encapsulate(key: &[u8], coins: &[u8; 32]) -> Option<(Vec<u8>, kem::Secret)> {
    kem::encapsulate(Set::MlKem1024, key, coins)
}

/// The shared secret of a ciphertext under the key of a seed, or None for another length.
pub fn decapsulate(seed: &[u8; 64], ciphertext: &[u8]) -> Option<kem::Secret> {
    kem::decapsulate(Set::MlKem1024, seed, ciphertext)
}

/// The only calls that encrypt. On 512 bits the compiler inlines the library's load of blocks only if all its
/// callers lie in the unit of code that holds the library's arrays. It puts generic methods of such an array there, as
/// long as they are not inlined (tests/kept_inline.rs). Otherwise large batches take up to half as long again.
trait Calls: Sized {
    fn each(cipher: &impl BlockCipherEncrypt<BlockSize = U16>, blocks: InOutBuf<'_, '_, Self>);
    fn run(
        cipher: &impl BlockCipherEncrypt<BlockSize = U16>,
        run: impl BlockCipherEncClosure<BlockSize = U16>,
    );
}

impl Calls for aes::Block {
    #[inline(never)]
    fn each(cipher: &impl BlockCipherEncrypt<BlockSize = U16>, blocks: InOutBuf<'_, '_, Self>) {
        cipher.encrypt_blocks_inout(blocks);
    }

    #[inline(never)]
    fn run(
        cipher: &impl BlockCipherEncrypt<BlockSize = U16>,
        run: impl BlockCipherEncClosure<BlockSize = U16>,
    ) {
        cipher.encrypt_with_backend(run);
    }
}
