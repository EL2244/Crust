//! Premises of the Lean ties, played against this crate (lean/LAWS.md).
use chain_links::identity::{Level, MlDsa44, MlDsa65, MlDsa87, Name, NamedKey, PrivateKey, PublicKey};
use chain_links::{Hybrid, handshake::Identity};
use commonware_codec::{Copying, DecodeExt};
use commonware_cryptography::{Signer, Verifier};
use harness::seed::fixed;
use harness::stock::{self, Set};
use mldsa::keccak::Xof;

fn number(label: &str, index: u64) -> usize {
    u32::from_le_bytes(fixed(label, index)) as usize
}

fn bytes(label: &str, index: u64, length: usize) -> Vec<u8> {
    let mut out = vec![0; length];
    Xof::shake256().with(&fixed::<32>(label, index)).finish().squeeze(&mut out);
    out
}

/// The bytes, with one bit changed at the start, at the end and between, cut, longer, empty and random.
fn forms(given: &[u8], index: u64) -> Vec<Vec<u8>> {
    let flip = |at: usize| {
        let mut out = given.to_vec();
        out[at] ^= 1 << (index % 8);
        out
    };
    let (last, at) = (given.len() - 1, number("place", index) % given.len());
    let longer = [given, &[0]].concat();
    let random = bytes("random", index, given.len());
    vec![given.to_vec(), flip(0), flip(last), flip(at), given[..last].to_vec(), longer, vec![], random]
}

/// The identity form of ChainLinks/Statement.lean, written from its text, with three stock verifiers for Verify.
struct Form {
    digests: bool,
    key: usize,
}

impl Form {
    fn framed(space: &[u8], message: &[u8]) -> Vec<u8> {
        let (mut out, mut n) = (Vec::new(), space.len());
        while n >= 128 {
            out.push((n % 128 + 128) as u8);
            n /= 128;
        }
        [&out, &[n as u8][..], space, message].concat()
    }

    fn name_of(key: &[u8]) -> Vec<u8> {
        let mut out = vec![0; 48];
        Xof::labelled(b"pq-links/name").with(key).finish().squeeze(&mut out);
        out
    }

    /// At most 96 of the coefficients of 10 bits after the seed are 0 or 1023.
    fn filled(&self, key: &[u8]) -> bool {
        let bit = |i: usize| usize::from(key[32 + i / 8] >> (i % 8) & 1);
        let value = |c: usize| (0..10).map(|j| bit(10 * c + j) << j).sum::<usize>();
        key.len() == self.key
            && (0..(key.len() - 32) * 8 / 10).filter(|&c| value(c) % 1023 == 0).count() <= 96
    }

    fn valid(&self, key: &[u8], space: &[u8], message: &[u8], signature: &[u8]) -> bool {
        self.filled(key) && stock::verifies(key, b"", &Self::framed(space, message), signature)
    }

    fn verify(&self, peer: &[u8], space: &[u8], message: &[u8], signature: &[u8]) -> bool {
        if !self.digests {
            return self.valid(peer, space, message, signature);
        }
        let (key, rest) = signature.split_at(self.key.min(signature.len()));
        Self::name_of(key) == peer && self.valid(key, space, message, rest)
    }

    /// The name of a key, and a signature as it travels.
    fn dress(&self, key: &[u8], signature: Vec<u8>) -> (Vec<u8>, Vec<u8>) {
        if self.digests {
            (Self::name_of(key), [key, &signature].concat())
        } else {
            (key.to_vec(), signature)
        }
    }
}

fn levels(test: impl Fn(&dyn Identity, &Form, &stock::Signer, usize)) {
    fn both<L: Level>(
        set: Set,
        sizes: [usize; 2],
        test: &impl Fn(&dyn Identity, &Form, &stock::Signer, usize),
    ) {
        for index in 0..2 {
            let seed = fixed("seed", index);
            let (key, stock) = (PrivateKey::<L>::new(&seed), stock::Signer::from_seed(set, &seed));
            test(&Hybrid::new(key.clone()), &Form { digests: false, key: sizes[0] }, &stock, sizes[1]);
            test(&Hybrid::new(NamedKey::from(key)), &Form { digests: true, key: sizes[0] }, &stock, sizes[1]);
        }
    }
    both::<MlDsa44>(Set::MlDsa44, [1312, 2420], &test);
    both::<MlDsa65>(Set::MlDsa65, [1952, 3309], &test);
    both::<MlDsa87>(Set::MlDsa87, [2592, 4627], &test);
}

/// Refine.Handshake.Answers, own: the name of Hybrid is the key of FIPS 204, or its digest.
#[test]
fn law_answers_own() {
    levels(|hybrid, form, stock, _| assert_eq!(hybrid.name(), form.dress(&stock.public_key(), vec![]).0));
}

/// Refine.Handshake.Answers, len: the length of a signature, with the key in the digest form.
#[test]
fn law_answers_len() {
    levels(|hybrid, form, _, size| {
        assert_eq!(hybrid.signature_len(), size + if form.digests { form.key } else { 0 })
    });
}

/// Refine.Handshake.Answers, verify: the check passes just if the key passes the test on listed keys, Verify accepts
/// on the framed string and, in the digest form, the carried key has the name.
#[test]
fn law_answers_verify() {
    let lengths = [0, 1, 127, 128, 300, 16_383, 16_384, 1 << 18];
    levels(|hybrid, form, stock, _| {
        let mut passed = 0;
        for (k, &length) in (0..).zip(&lengths) {
            let (space, message) =
                (bytes("space", k, length), bytes("message", k, lengths[number("length", k) % 8]));
            let framed = Form::framed(&space, &message);
            let blank = |byte| [bytes("rho", k, 32), vec![byte; form.key - 32]].concat();
            let signed = [(stock.public_key(), stock.sign(b"", &framed))].into_iter().chain(
                [blank(0), blank(255)].map(|key| (key.clone(), stock::blank_signature(&key, b"", &framed))),
            );
            for (key, signature) in signed {
                stock::assert_verifies(&key, b"", &framed, &signature);
                let (name, signature) = form.dress(&key, signature);
                let names = forms(&name, k).into_iter().map(|name| (name, signature.clone()));
                for (name, signature) in
                    names.chain(forms(&signature, k).into_iter().map(|s| (name.clone(), s)))
                {
                    let moved = (
                        [&space[..], &message[..1.min(message.len())]].concat(),
                        &message[1.min(message.len())..],
                    );
                    for (space, message) in
                        [(&space[..], &message[..]), (&moved.0, moved.1), (&message, &space)]
                    {
                        let verdict = hybrid.verify(&name, space, message, &signature);
                        assert_eq!(verdict, form.verify(&name, space, message, &signature), "{k}");
                        passed += usize::from(verdict);
                    }
                }
            }
        }
        assert!(passed >= 16);
    });
}

/// Refine.Handshake.Answers, verify, at the bound of the test on listed keys. Under a key whose coefficients are 1 but for
/// a stretch of ends, the signature that needs no secret passes Verify on some messages.
#[test]
fn law_answers_verify_bound() {
    levels(|hybrid, form, _, _| {
        let count = (form.key - 32) * 8 / 10;
        for (ends, from, end) in [0, 95, 96, 97, 98, 300, 999]
            .into_iter()
            .flat_map(|ends| [(ends, 0, 0), (ends, count - ends, 1023), (ends, (count - ends).min(200), 0)])
        {
            let value = |c: usize| if (from..from + ends).contains(&c) { end } else { 1 };
            let byte =
                |i| (0..8).map(|b| ((value((8 * i + b) / 10) >> ((8 * i + b) % 10) & 1) << b) as u8).sum();
            let key = [bytes("rho", 0, 32), Vec::from_iter((0..form.key - 32).map(byte))].concat();
            let signed = (0..200).map(|k| bytes("message", k, 8)).find_map(|message| {
                let signature = stock::blank_signature(&key, b"", &Form::framed(b"space", &message));
                let passes = stock::verifies(&key, b"", &Form::framed(b"space", &message), &signature);
                passes.then_some((message, signature))
            });
            let (message, signature) = signed.unwrap();
            let (name, signature) = form.dress(&key, signature);
            assert_eq!(form.verify(&name, b"space", &message, &signature), ends <= 96);
            assert_eq!(hybrid.verify(&name, b"space", &message, &signature), ends <= 96, "{ends} {from}");
        }
    });
}

/// Pairs of strings that are equal, differ in one bit at the start, at the end or between, or are random.
fn lawful<T: DecodeExt<()> + Ord + Clone + std::ops::Deref<Target = [u8]>>(
    true_one: &[u8],
    touch: impl Fn(&T),
) {
    let same = forms(true_one, 3).into_iter().chain(forms(true_one, 7)).filter(|x| x.len() == true_one.len());
    let all = Vec::from_iter(same.chain([vec![0; true_one.len()], vec![255; true_one.len()]]));
    for (a, b) in all.iter().flat_map(|a| all.iter().map(move |b| (a, b))) {
        for touched in 0..4 {
            let (x, y) = (T::decode(Copying(&a[..])).unwrap(), T::decode(Copying(&b[..])).unwrap());
            [&x, &y]
                .into_iter()
                .enumerate()
                .filter(|(i, _)| touched >> i & 1 == 1)
                .for_each(|(_, key)| touch(key));
            #[allow(clippy::nonminimal_bool)]
            let shown = (x.cmp(&y), x.partial_cmp(&y), x == y, x != y, x.clone() == x, &x.clone()[..]);
            assert_eq!(shown, (a.cmp(b), Some(a.cmp(b)), a == b, a != b, true, &a[..]));
        }
    }
}

/// Refine.ChainDesk.Peers and Refine.ChainStreams.Lawful: clone, cmp, eq and ne on keys and names are those of their
/// bytes, whether or not a check has filled the cell of a key.
#[test]
fn law_peers() {
    fn at<L: Level>() {
        let key = PrivateKey::<L>::new(&fixed("seed", 0));
        let signature = key.sign(b"space", b"message");
        lawful(&key.public_key(), |key: &PublicKey<L>| {
            key.verify(b"space", b"message", &signature);
        });
        lawful(&key.public_key().name(), |_: &Name<L>| ());
    }
    at::<MlDsa44>();
    at::<MlDsa65>();
    at::<MlDsa87>();
}
