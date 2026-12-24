//! Eight products side by side: entry a holds coefficient a of eight polynomials, so that all steps of Karatsuba's rule
//! work on whole entries.
use super::Poly;
use super::Word;
use super::reduce;
use zeroize::DefaultIsZeroes;
use zeroize::Zeroize;

/// One coefficient of eight polynomials.
#[derive(Clone, Copy, Default)]
#[repr(align(32))]
pub(crate) struct Lanes<W>(pub [W; 8]);

impl<W: Word> DefaultIsZeroes for Lanes<W> {}

impl<W: Word> Word for Lanes<W> {
    #[inline(always)]
    fn of(x: u64) -> Lanes<W> {
        Lanes([W::of(x); 8])
    }

    #[inline(always)]
    fn wide(self) -> u64 {
        self.0[0].wide()
    }

    #[inline(always)]
    fn add(self, b: Lanes<W>) -> Lanes<W> {
        let mut out = self.0;
        for l in 0..8 {
            out[l] = out[l].add(b.0[l]);
        }
        Lanes(out)
    }

    #[inline(always)]
    fn sub(self, b: Lanes<W>) -> Lanes<W> {
        let mut out = self.0;
        for l in 0..8 {
            out[l] = out[l].sub(b.0[l]);
        }
        Lanes(out)
    }

    #[inline(always)]
    fn mul(self, b: Lanes<W>) -> Lanes<W> {
        let mut out = self.0;
        for l in 0..8 {
            out[l] = out[l].mul(b.0[l]);
        }
        Lanes(out)
    }
}

/// Eight polynomials, one in each lane.
pub(crate) type Eight<W> = [Lanes<W>; 256];
/// Eight sums of products, before their reduction.
pub(crate) type Long<W> = [Lanes<W>; 512];

/// Writes a polynomial into a lane.
pub(crate) fn put<W: Word>(to: &mut Eight<W>, lane: usize, a: &Poly<W>) {
    for i in 0..256 {
        to[i].0[lane % 8] = a[i];
    }
}

/// The polynomial in a lane.
pub(crate) fn take<W: Word>(from: &Eight<W>, lane: usize) -> Poly<W> {
    let mut out = [W::default(); 256];
    for i in 0..256 {
        out[i] = from[i].0[lane % 8];
    }
    out
}

/// One polynomial in all lanes.
pub(crate) fn spread<W: Word>(a: &Poly<W>) -> Eight<W> {
    let mut out = [Lanes::default(); 256];
    for i in 0..256 {
        out[i] = Lanes([a[i]; 8]);
    }
    out
}

/// The sum of the lanes of an entry.
#[inline(always)]
fn across<W: Word>(x: &Lanes<W>) -> W {
    let mut out = W::default();
    for l in 0..8 {
        out = out.add(x.0[l]);
    }
    out
}

/// The element that the sum of all lanes stands for.
pub(crate) fn total<W: Word>(from: &Long<W>) -> Poly<W> {
    let mut wide = [W::default(); 512];
    for i in 0..512 {
        wide[i] = across(&from[i]);
    }
    reduce(&wide)
}

/// Coefficients K and 8 + K of a b.
#[inline(always)]
fn pair<W: Word, const K: usize>(a: &[Lanes<W>; 8], b: &[Lanes<W>], out: &mut [Lanes<W>]) {
    let (mut low, mut high) = (a[0].mul(b[K]), Lanes::default());
    for i in 1..K + 1 {
        low = low.add(a[i].mul(b[K - i]));
    }
    for i in K + 1..8 {
        high = high.add(a[i].mul(b[8 + K - i]));
    }
    (out[K], out[8 + K]) = (low, high);
}

/// out = a b, for eight coefficients each.
#[inline(never)]
fn short<W: Word>(a: &[Lanes<W>], b: &[Lanes<W>], out: &mut [Lanes<W>]) {
    let (a, b, out) = ([a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]], &b[..8], &mut out[..16]);
    pair::<W, 0>(&a, b, out);
    pair::<W, 1>(&a, b, out);
    pair::<W, 2>(&a, b, out);
    pair::<W, 3>(&a, b, out);
    pair::<W, 4>(&a, b, out);
    pair::<W, 5>(&a, b, out);
    pair::<W, 6>(&a, b, out);
    pair::<W, 7>(&a, b, out);
}

/// The sum of the halves of a, and then that of b.
#[inline(always)]
fn halves<W: Word, const H: usize>(a: &[Lanes<W>], b: &[Lanes<W>], sums: &mut [Lanes<W>]) {
    for i in 0..H {
        sums[i] = a[i].add(a[H + i]);
        sums[H + i] = b[i].add(b[H + i]);
    }
}

/// The product, from those of the low and of the high halves in out and that of the sums in middle.
#[inline(always)]
fn merge<W: Word, const H: usize>(out: &mut [Lanes<W>], middle: &[Lanes<W>]) {
    for i in 0..H {
        let both = out[H + i].sub(out[2 * H + i]);
        out[H + i] = both.add(middle[i]).sub(out[i]);
        out[2 * H + i] = middle[H + i].sub(both).sub(out[3 * H + i]);
    }
}

/// out = a b for 2 h coefficients each, from three products of h coefficients. room holds 8 h entries.
macro_rules! level {
    ($name:ident, $below:ident, $h:expr) => {
        #[inline(never)]
        fn $name<W: Word>(a: &[Lanes<W>], b: &[Lanes<W>], out: &mut [Lanes<W>], room: &mut [Lanes<W>]) {
            const H: usize = $h;
            let (a, b, out) = (&a[..2 * H], &b[..2 * H], &mut out[..4 * H]);
            let (sums, room) = room.split_at_mut(2 * H);
            let (middle, room) = room.split_at_mut(2 * H);
            halves::<W, H>(a, b, sums);
            $below(&sums[..H], &sums[H..], middle, room);
            $below(&a[..H], &b[..H], &mut out[..2 * H], room);
            $below(&a[H..], &b[H..], &mut out[2 * H..], room);
            merge::<W, H>(out, middle);
        }
    };
}

#[inline(always)]
fn base<W: Word>(a: &[Lanes<W>], b: &[Lanes<W>], out: &mut [Lanes<W>], _: &mut [Lanes<W>]) {
    short(a, b, out);
}

level!(sixteen, base, 8);
level!(thirty_two, sixteen, 16);
level!(sixty_four, thirty_two, 32);
level!(half, sixty_four, 64);
level!(whole, half, 128);

/// Scratch memory on the heap for the product and its parts, wiped on drop.
pub(crate) struct Room<W: Word> {
    out: Vec<Lanes<W>>,
    room: Vec<Lanes<W>>,
}

impl<W: Word> Drop for Room<W> {
    fn drop(&mut self) {
        self.out.zeroize();
        self.room.zeroize();
    }
}

impl<W: Word> Room<W> {
    pub fn new() -> Room<W> {
        Room { out: vec![Lanes::default(); 512], room: vec![Lanes::default(); 1024] }
    }

    /// Adds a b, lane by lane.
    pub fn add(&mut self, to: &mut Long<W>, a: &Eight<W>, b: &Eight<W>) {
        whole(a, b, &mut self.out, &mut self.room);
        let out = &self.out[..512];
        for i in 0..512 {
            to[i] = to[i].add(out[i]);
        }
    }
}
