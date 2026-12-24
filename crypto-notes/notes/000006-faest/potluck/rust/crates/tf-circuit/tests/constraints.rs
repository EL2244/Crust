//! The witness and constraint circuits against the single-signer prover and stored digests.

use faest::params::DEGREE;
use faest::{EM_128F, FAEST_128F, Params, PublicKey, Scheme, Variant};
use tf_circuit::{owf, quicksilver};
use tf_core::shake::Shake128;
use tf_core::{BitMatrix, Prg};
use tf_mpc::clear::Clear;
use tf_mpc::gadgets::gf128::PRODUCTS;
use tf_mpc::sboxes::{Direct, Sboxes};
use tf_mpc::{Abb, Field, Input, Product, Result, Shared};
use tf_net::Net;

struct Instance {
    k: [u8; 16],
    pk: PublicKey,
    v: Vec<BitMatrix>,
}

impl Instance {
    fn new(params: &'static Params, mut k: [u8; 16], x: [u8; 16], v: Vec<BitMatrix>) -> Self {
        k[0] &= 0xfe;
        let scheme = Scheme { params: *params, variant: Variant::Prime };
        Self { k, pk: PublicKey { scheme, x, y: faest::owf::evaluate(params, &k, &x) }, v }
    }

    fn random(params: &'static Params, prg: &mut Prg, batch: usize) -> Self {
        Self::new(
            params,
            prg.bytes(),
            prg.bytes(),
            (0..batch).map(|_| prg.matrix(params.ell(), 128)).collect(),
        )
    }

    /// `y`, the witness, and the coefficients for each `v`.
    fn in_the_box(&self) -> Vec<BitMatrix> {
        let (abb, params) = (&mut Split::new(3), self.pk.scheme.params);
        let key = abb.share(&BitMatrix::from_bytes(1, 128, &self.k));
        let v: Vec<_> = self.v.iter().map(|v| abb.share(v)).collect();
        let y = owf::output(abb, &params, &key, &self.pk.x).unwrap();
        let witness = owf::Encryption::new(abb, &params, &key, &self.pk.x).witness(abb).unwrap();
        let coefficients =
            quicksilver::coefficients(abb, &params, &self.pk, &witness, &Vec::from_iter(&v)).unwrap();
        [&y, &witness].into_iter().chain(&coefficients).map(sum).collect()
    }

    fn in_the_clear(&self) -> Vec<BitMatrix> {
        let witness = faest::owf::extend_witness(&self.pk.scheme.params, &self.k, &self.pk.x);
        let coefficients = self.v.iter().map(|v| {
            let constraints = faest::quicksilver::coefficients(&self.pk, &witness, &v.to_elements());
            BitMatrix::from_elements(&Vec::from_iter(
                (0..DEGREE).flat_map(|j| constraints.iter().map(move |c| c[j])),
            ))
        });
        [BitMatrix::from_bytes(1, 128, &self.pk.y), witness.clone()].into_iter().chain(coefficients).collect()
    }
}

/// A one-party box that splits every value into random planes, so that a step that is not
/// F2-linear gives a wrong result. The number of planes is odd and all of them share the constant 1.
struct Split {
    clear: Clear,
    one: Vec<bool>,
}

impl Split {
    fn new(planes: usize) -> Self {
        Self { clear: Clear::alone([0; 32]), one: vec![true; planes] }
    }

    fn share(&mut self, value: &BitMatrix) -> Shared {
        let mut shared = self.random(value.rows(), value.lanes()).unwrap();
        let difference = sum(&shared) ^ value;
        shared.planes_mut()[0] ^= &difference;
        shared
    }
}

fn sum(shared: &Shared) -> BitMatrix {
    shared.planes().iter().fold(BitMatrix::zero(shared.rows(), shared.lanes()), |sum, plane| sum ^ plane)
}

impl Abb for Split {
    fn net(&mut self) -> &mut Net {
        self.clear.net()
    }

    fn corruptions(&self) -> usize {
        0
    }

    fn one(&self) -> &[bool] {
        &self.one
    }

    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        let planes = self.one.iter().flat_map(|_| self.clear.random(rows, lanes).unwrap().into_planes());
        Ok(Shared::from_planes(planes.collect()))
    }

    fn input(&mut self, _: &[Input]) -> Result<Vec<Shared>> {
        unreachable!("the circuits take no private inputs")
    }

    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        Ok(products.iter().map(|p| self.share(&p.field.product(&sum(p.scalar), &sum(p.vector)))).collect())
    }

    fn open(&mut self, _: &[&Shared]) -> Result<Vec<BitMatrix>> {
        unreachable!("the circuits open nothing")
    }

    fn open_to(&mut self, _: usize, _: &Shared) -> Result<Option<BitMatrix>> {
        unreachable!("the circuits open nothing")
    }
}

#[test]
fn matches_the_single_signer() {
    let mut prg = Prg::new([1; 32]);
    for params in Params::ALL {
        for batch in [1, 1, 1, 2, 3, 9] {
            let instance = Instance::random(params, &mut prg, batch);
            assert!(instance.in_the_box() == instance.in_the_clear());
        }
    }
}

#[test]
fn zero_sbox_inputs() {
    for params in [&EM_128F, &FAEST_128F] {
        let instance =
            Instance::new(params, [0; 16], [0; 16], vec![Prg::new([2; 32]).matrix(params.ell(), 128)]);
        assert!(instance.in_the_box() == instance.in_the_clear());
    }
}

/// The digests of the one-way function, the witness and the constraints come from `tools/constraint_digests.py`.
#[test]
fn matches_python() {
    for (params, expected) in
        [(&EM_128F, 0x328555e62c893149d02568a1e122b50c), (&FAEST_128F, 0xe22cc0f2d48ffce13d315bfa2b81a55b)]
    {
        let mut coins = Shake128::new().finish();
        let (k, x, mut v) = (coins.bytes(), coins.bytes(), vec![0; 16 * params.ell()]);
        coins.fill(&mut v);
        let instance = Instance::new(params, k, x, vec![BitMatrix::from_bytes(params.ell(), 128, &v)]);
        let mut digest = Shake128::new();
        for value in instance.in_the_box() {
            digest.absorb(&value.to_bytes());
        }
        assert_eq!(u128::from_be_bytes(digest.finish().bytes()), expected);
    }
}

#[test]
fn the_witness_and_other_work_do_not_disturb_each_other() {
    let mut prg = Prg::new([3; 32]);
    for params in [&EM_128F, &FAEST_128F] {
        for layers in [3, 10, 13] {
            let mut abb = Clear::alone([0; 32]);
            let (k, x, bytes) = (prg.bytes(), prg.bytes(), abb.constant(&prg.matrix(8, 77)));
            let work = |sboxes: &mut dyn Sboxes| {
                (0..layers).try_fold(bytes.clone(), |bytes, _| sboxes.invert(&bytes))
            };
            let key = abb.constant(&BitMatrix::from_bytes(1, 128, &k));
            let mut encryption = owf::Encryption::new(&abb, params, &key, &x);
            let result = work(&mut encryption.alongside(&mut Direct(&mut abb))).unwrap();
            let witness = encryption.witness(&mut abb).unwrap();
            assert_eq!(witness.planes()[0], faest::owf::extend_witness(params, &k, &x));
            assert_eq!(result.planes(), work(&mut Direct(&mut abb)).unwrap().planes());
        }
    }
}

#[test]
fn number_of_field_products() {
    for (params, expected) in [(&EM_128F, 5143), (&FAEST_128F, 5313)] {
        let Instance { k, pk, v } = Instance::random(params, &mut Prg::new([4; 32]), 1);
        let mut abb = Clear::alone([0; 32]);
        let (witness, v) =
            (abb.constant(&faest::owf::extend_witness(params, &k, &pk.x)), abb.constant(&v[0]));
        quicksilver::coefficients(&mut abb, params, &pk, &witness, &[&v]).unwrap();
        assert_eq!(Vec::from_iter(abb.products), [((Field::Gf16, 1), expected * PRODUCTS as u64)]);
    }
}
