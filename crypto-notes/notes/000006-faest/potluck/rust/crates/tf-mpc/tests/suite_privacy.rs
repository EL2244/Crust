//! The tests of privacy and of masked products must accept a correct box and find each planted flaw.

use tf_core::prg::os_random;
use tf_core::shake::Shake128;
use tf_core::{BitMatrix, Prg};
use tf_mpc::clear::Clear;
use tf_mpc::sboxes::{Direct, Sboxes, masked};
use tf_mpc::testing::Backend;
use tf_mpc::{Abb, Input, Product, Result, Shared};
use tf_net::{Net, ensure};

#[derive(Clone, Copy, PartialEq)]
enum Flaw {
    None,
    Biased,
    SameCoins,
    TwoSharesSuffice,
    LengthsLeak,
    PaddingSet,
    NoPad,
    DependentPads,
    PadsDiffer,
    ResultComputedLocally,
    MixesLanes,
    ComparesLate,
    IgnoresTheLastLane,
    IgnoresTheFirstLaneOnce,
    TrustsSomeOperands,
}

/// Three parties with common coins. Values are shared additively, next to a plane of zeros, if `split`;
/// otherwise all parties hold them. Only what the suite looks at is right: shares, lengths and masked products.
struct Toy {
    clear: Clear,
    coins: Prg,
    flaw: Flaw,
    split: bool,
    one: [bool; 2],
    masked_products: usize,
    /// The first two parties' latest pads.
    pads: Option<BitMatrix>,
    seen: Shake128,
}

impl Toy {
    /// This party's part of a random sum of three that is `value`.
    fn part(&mut self, value: &BitMatrix) -> BitMatrix {
        let [first, second] = [(); 2].map(|()| self.coins.matrix(value.rows(), value.lanes()));
        let mut parts = [value.clone() ^ &first ^ &second, first, second];
        std::mem::take(&mut parts[self.clear.net().me()])
    }

    fn share(&mut self, value: &BitMatrix) -> Shared {
        let part = if self.split { self.part(value) } else { value.clone() };
        Shared::from_planes(vec![part, BitMatrix::zero(value.rows(), value.lanes())])
    }

    fn sum(&mut self, own: &BitMatrix) -> Result<BitMatrix> {
        let parts = self.net().exchange(&own.to_bytes())?;
        let parts = parts.iter().map(|part| BitMatrix::from_bytes(own.rows(), own.lanes(), part));
        Ok(parts.reduce(|sum, part| sum ^ &part).expect("three parties"))
    }

    fn value(&mut self, share: &Shared) -> Result<BitMatrix> {
        if self.split { self.sum(&share.planes()[0]) } else { Ok(share.planes()[0].clone()) }
    }
}

impl Abb for Toy {
    fn net(&mut self) -> &mut Net {
        self.clear.net()
    }

    fn corruptions(&self) -> usize {
        2
    }

    fn one(&self) -> &[bool] {
        &self.one
    }

    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        let value = self.coins.matrix(rows, lanes);
        let mut share = self.share(&value);
        for word in share.planes_mut()[0].words_mut() {
            match self.flaw {
                Flaw::Biased => *word &= !0xff,
                Flaw::PaddingSet if !lanes.is_multiple_of(64) => *word |= 1 << 63,
                _ => {}
            }
        }
        Ok(share)
    }

    fn input(&mut self, inputs: &[Input]) -> Result<Vec<Shared>> {
        let values = self.clear.input(inputs)?;
        if self.flaw == Flaw::LengthsLeak {
            let zero = values[0].planes()[0].words().iter().all(|&word| word == 0);
            self.net().exchange(&vec![0; zero.into()])?;
        }
        Ok(values.iter().map(|value| self.share(&value.planes()[0])).collect())
    }

    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        let multiply = |product: &Product| {
            let value = product.field.product(&self.value(product.scalar)?, &self.value(product.vector)?);
            let mut share = self.share(&value);
            if self.flaw == Flaw::TwoSharesSuffice {
                // The last row of party 0's share moves to party 1.
                let (last, me) = (value.rows() - 1, self.net().me());
                let of_first = self.net().exchange(share.planes()[0].row_bytes(last))?.swap_remove(0);
                let moved =
                    |row, lane: usize| me < 2 && row == last && of_first[lane / 8] >> (lane % 8) & 1 == 1;
                share.planes_mut()[0] ^= &BitMatrix::from_fn(value.rows(), value.lanes(), moved);
            }
            Ok(share)
        };
        products.iter().map(multiply).collect()
    }

    fn mul_masked(&mut self, product: Product, mask: &Shared) -> Result<BitMatrix> {
        self.masked_products += 1;
        let [scalar, vector, mask] = [product.scalar, product.vector, mask].map(|share| &share.planes()[0]);
        let (me, value) = (self.net().me(), product.field.product(scalar, vector) ^ mask);
        let zero = BitMatrix::zero(value.rows(), value.lanes());
        let pad = self.part(&zero);
        let mut own = match (self.flaw, self.masked_products) {
            (Flaw::NoPad, 3) => zero,
            // Parties 1 and 2 send the sums of their earlier pads.
            (Flaw::DependentPads, 3) => self.pads.take().expect("two earlier products"),
            _ => pad,
        };
        self.pads = Some(
            self.pads.take().filter(|pads| pads.rows() == own.rows()).map_or(own.clone(), |pads| pads ^ &own),
        );
        if me == 0 {
            own ^= &value;
        } else if self.flaw == Flaw::MixesLanes {
            own ^= &BitMatrix::from_fn(mask.rows(), mask.lanes(), |row, lane| mask.get(row, lane / 2));
        }
        if self.flaw == Flaw::PadsDiffer {
            let next = (me + 1) % 3;
            self.net().send(next, &vec![1; own.to_bytes().len()])?;
        }
        let sum = self.sum(&own)?;
        let bytes = sum.to_bytes();
        let start = usize::from((self.flaw, self.masked_products) == (Flaw::IgnoresTheFirstLaneOnce, 1));
        self.seen.absorb(&bytes[start..bytes.len() - usize::from(self.flaw == Flaw::IgnoresTheLastLane)]);
        if (self.flaw, self.masked_products) != (Flaw::TrustsSomeOperands, 2) {
            [scalar, vector, mask].iter().for_each(|operand| _ = self.seen.absorb(&operand.to_bytes()));
        }
        Ok(if self.flaw == Flaw::ResultComputedLocally { value } else { sum })
    }

    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>> {
        if self.flaw == Flaw::ComparesLate {
            let me = self.net().me();
            self.net().send((me + 1) % 3, &[])?;
            self.net().recv((me + 2) % 3, 0)?;
        }
        let digest: [u8; 16] = self.seen.finish().bytes();
        ensure(self.net().exchange(&digest)?.iter().all(|theirs| *theirs == digest), "digests agree")?;
        self.net().exchange(&[])?;
        values.iter().map(|value| self.value(value)).collect()
    }

    fn open_to(&mut self, receiver: usize, value: &Shared) -> Result<Option<BitMatrix>> {
        Ok(self.open(&[value])?.pop().filter(|_| receiver == self.net().me()))
    }
}

fn toy(split: bool, flaw: Flaw) -> Backend {
    Backend::new(3, 2, move |mut net| {
        let seed = if flaw == Flaw::SameCoins { [1; 32] } else { os_random() };
        let coins = Prg::new(net.exchange(&seed)?[0][..].try_into().expect("32 bytes"));
        let one = [!split || net.me() == 0, false];
        let (clear, seen) = (Clear::new(net, [0; 32]), Shake128::new());
        Ok(Toy { clear, coins, flaw, split, one, masked_products: 0, pads: None, seen })
    })
}

/// The message with which `test` rejects a box.
fn complaint(test: impl FnOnce()) -> String {
    let panic =
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(test)).expect_err("the flaw was missed");
    panic
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| Some(panic.downcast_ref::<&str>()?.to_string()))
        .unwrap()
}

#[test]
fn correct_boxes_pass() {
    toy(true, Flaw::None).conformance();
    toy(true, Flaw::None).privacy();
    toy(false, Flaw::None).masked_products(1);
}

#[test]
fn leaks_are_found() {
    for (flaw, expected) in [
        (Flaw::Biased, "share of register 2 is biased"),
        (Flaw::SameCoins, "repeats an earlier one"),
        (Flaw::TwoSharesSuffice, "shares determine register 4"),
        (Flaw::LengthsLeak, "message lengths depend on the secrets"),
    ] {
        let complaint = complaint(|| toy(true, flaw).privacy());
        assert!(complaint.contains(expected), "{complaint}");
    }
}

#[test]
#[should_panic(expected = "panicked under")]
fn padding_in_a_share_is_found() {
    toy(true, Flaw::PaddingSet).conformance();
}

#[test]
fn flaws_in_masked_products_are_found() {
    for (flaw, expected) in [
        (Flaw::NoPad, "a pad is missing or reused in step 4"),
        (Flaw::DependentPads, "a pad is missing or reused in step 4"),
        (Flaw::PadsDiffer, "told its peers different things"),
        (Flaw::ResultComputedLocally, "a result is not the sum"),
        (Flaw::MixesLanes, "lanes are mixed"),
        (Flaw::ComparesLate, "went on after"),
        (Flaw::IgnoresTheLastLane, "went on after"),
        (Flaw::IgnoresTheFirstLaneOnce, "went on after"),
        (Flaw::TrustsSomeOperands, "step 3 was not checked"),
    ] {
        let complaint = complaint(|| toy(false, flaw).masked_products(1));
        assert!(complaint.contains(expected), "{complaint}");
    }
}

#[test]
fn circuits_see_every_plane() {
    let (clear, coins, seen) = (Clear::alone([0; 32]), Prg::new([0; 32]), Shake128::new());
    let (flaw, one) = (Flaw::None, [true, false]);
    let mut toy = Toy { clear, coins, flaw, split: false, one, masked_products: 0, pads: None, seen };
    assert_eq!((Direct(&mut toy).widest(), Direct(&mut toy).one()), (1 << 25, &one[..]));
    // Constants belong to the public offsets, and not to the masks.
    let ones = std::cell::RefCell::new(Vec::new());
    let record = |sboxes: &mut dyn Sboxes, _: &mut Shared| {
        ones.borrow_mut().push(sboxes.one().to_vec());
        Ok(())
    };
    masked(&mut toy, 0, &mut Shared::zero(2, 8, 1), record).unwrap();
    assert_eq!(ones.take(), [&[false, false][..], &[true]]);
}
