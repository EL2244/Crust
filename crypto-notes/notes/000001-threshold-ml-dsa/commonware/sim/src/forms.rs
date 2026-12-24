//! The forms of consensus that the benchmark compares.
use crate::{
    charged::Sealed,
    lattice::Chosen,
    node::{Member, Service},
    side::{Launch, side},
};
use chain_core::hash;
use chain_core::hash::identity;
use chain_links::{
    Hybrid,
    identity::{Name, NamedKey},
};
use chain_locked::{
    Locks, Outbox,
    mocks::{Always, Dealt, lie},
};
use chain_prepared::{Announced, Fields, FromTable, Opened, WithSeed};
use chain_relay::{Layout, Lists, layout::Shape};
use chain_scheme::{Party, Shake48, VoteSecret, Voters};
use chain_seeded::Pair;
use chain_side::{Config, mocks::launch, nilas::Nilas, range::Range};
use commonware_consensus::simplex::{
    elector::{self, Random, RandomVersion, RoundRobin},
    scheme::{self, bls12381_multisig as multisig, bls12381_threshold as threshold},
};
use commonware_consensus::types::Epoch;
use commonware_cryptography::{
    Hasher, Sha256, Signer,
    bls12381::primitives::variant::MinSig,
    certificate::{Scheme as _, Verifier, mocks::Fixture},
    ed25519,
};
use commonware_math::algebra::Random as _;
use commonware_stream::{
    SakeCups, Upgrader,
    cups::{self, Cups},
    sake::{self, Sake},
};
use commonware_utils::ordered::Map;
use rand::{RngExt, SeedableRng, rngs::StdRng};
use std::{borrow::Cow, sync::Arc, time::Duration};
use varve::{Identity, Plan};

const NAMESPACE: &[u8] = b"chain-sim";

/// A member of a form's committee.
pub type MemberOf<F> = Member<<F as Form>::Scheme, <F as Form>::Hasher, <F as Form>::Handshake>;

/// How the relay cuts a certificate.
#[derive(Clone, Copy, Debug)]
pub enum Cut {
    /// The list lies at a fixed place.
    Fixed(Lists),
    /// The list follows the fields of Varve.
    Prepared(Announced),
    /// The first byte tells the form.
    Locked,
}

impl Cut {
    const fn of(lists: Option<Lists>) -> Option<Self> {
        match lists {
            Some(lists) => Some(Self::Fixed(lists)),
            None => None,
        }
    }
}

impl Cut {
    /// The longest answer of the relay, where padding makes it longer than a certificate.
    pub fn fill(&self, n: usize) -> usize {
        if let Self::Prepared(layout) = self { 33 + n.div_ceil(8) + n * layout.part_len() } else { 0 }
    }
}

impl Layout for Cut {
    fn arrange<'a>(&self, n: usize, body: &'a [u8]) -> Option<Cow<'a, [u8]>> {
        match self {
            Self::Prepared(layout) => layout.arrange(n, body),
            _ => Some(Cow::Borrowed(body)),
        }
    }

    fn restore<'a>(&self, n: usize, arranged: &'a [u8]) -> Option<Cow<'a, [u8]>> {
        match self {
            Self::Prepared(layout) => layout.restore(n, arranged),
            _ => Some(Cow::Borrowed(arranged)),
        }
    }

    fn frame(&self, n: usize, body: &[u8]) -> Option<Vec<u8>> {
        match self {
            Self::Fixed(layout) => layout.frame(n, body),
            Self::Prepared(layout) => layout.frame(n, body),
            Self::Locked => chain_locked::Cut.frame(n, body),
        }
    }

    fn shape(&self, n: usize, frame: &[u8]) -> Option<Shape> {
        match self {
            Self::Fixed(layout) => layout.shape(n, frame),
            Self::Prepared(layout) => layout.shape(n, frame),
            Self::Locked => chain_locked::Cut.shape(n, frame),
        }
    }

    fn part<'a>(&self, signature: &'a [u8]) -> Option<&'a [u8]> {
        match self {
            Self::Fixed(layout) => layout.part(signature),
            Self::Prepared(layout) => layout.part(signature),
            Self::Locked => chain_locked::Cut.part(signature),
        }
    }
}

/// A choice of certificate scheme, leaders, hash function and handshake.
pub trait Form: Sized + 'static {
    /// The name of the form in rows.
    const NAME: &'static str;
    /// Whether votes hold ML-DSA signatures.
    const LATTICE: bool;
    /// Where the signatures lie in a certificate, if it is a list.
    const LAYOUT: Option<Cut>;
    /// Whether validators may share the scheme's results where a table charges them, and if so whether
    /// certificates are unique.
    const SHARED: Option<bool>;
    /// Whether the table holds all heavy work of the form.
    const TABLED: bool = true;
    /// The views for which the form is prepared.
    const VIEWS: u64 = u64::MAX;
    /// The hash function of blocks.
    type Hasher: Hasher;
    /// The certificate scheme.
    type Scheme: scheme::Scheme<<Self::Hasher as Hasher>::Digest>;
    /// The choice of leaders.
    type Elector: elector::Config<Self::Scheme>;
    /// The handshake of links.
    type Handshake: Upgrader<PublicKey = <Self::Scheme as Verifier>::PublicKey>;

    /// The members in the order of the scheme.
    fn committee(n: u32, seed: u64) -> Vec<MemberOf<Self>>;

    /// The choice of leaders.
    fn elector() -> Self::Elector;
}

/// Commonware's handshake and record layer.
pub type Classical = SakeCups<ed25519::PrivateKey, Sealed>;

/// The members of a fixture, on Commonware's handshake.
pub fn members<S: Verifier, H: Hasher>(fixture: Fixture<S>) -> Vec<Member<S, H, Classical>> {
    let handshake = |signer: ed25519::PrivateKey| {
        assert!(fixture.participants.contains(&signer.public_key()));
        let (synchrony_bound, max_handshake_age) = (Duration::from_secs(5), Duration::from_secs(10));
        let sake = Sake { signer, synchrony_bound, max_handshake_age, version: sake::Version::V1 };
        Cups::new(sake, cups::Version::V1)
    };
    let member = |(scheme, key)| Member {
        scheme,
        handshake: handshake(key),
        service: None::<Service<_, _>>,
        inbox: None,
    };
    fixture.schemes.into_iter().zip(fixture.private_keys).map(member).collect()
}

macro_rules! form {
    ($(#[$doc:meta])* $form:ident, $name:literal, $lattice:literal, $layout:expr, $shared:expr, $hasher:ty, $scheme:ty, $fixture:expr, $elector:ty, $elect:expr) => {
        $(#[$doc])*
        pub struct $form;

        impl Form for $form {
            const NAME: &'static str = $name;
            const LATTICE: bool = $lattice;
            const LAYOUT: Option<Cut> = Cut::of($layout);
            const SHARED: Option<bool> = $shared;
            type Hasher = $hasher;
            type Scheme = $scheme;
            type Elector = $elector;
            type Handshake = Classical;

            fn committee(n: u32, seed: u64) -> Vec<MemberOf<Self>> {
                members($fixture(&mut StdRng::seed_from_u64(seed), NAMESPACE, n))
            }

            fn elector() -> Self::Elector {
                $elect
            }
        }
    };
}

form!(
    /// Threshold BLS with its seed, which draws the leaders.
    BlsSeed,
    "threshold-bls-seed",
    false,
    None,
    Some(true),
    Sha256,
    threshold::vrf::Scheme<ed25519::PublicKey, MinSig>,
    threshold::vrf::fixture::<MinSig, _>,
    Random,
    Random::new(RandomVersion::V1)
);
form!(
    /// Threshold BLS with no seed, and leaders in turn.
    BlsThreshold,
    "bls-threshold",
    false,
    None,
    Some(true),
    Sha256,
    threshold::standard::Scheme<ed25519::PublicKey, MinSig>,
    threshold::standard::fixture::<MinSig, _>,
    RoundRobin,
    RoundRobin::default()
);
form!(
    /// BLS multisignatures, and leaders in turn.
    BlsMultisig,
    "bls-aggregate",
    false,
    None,
    Some(false),
    Sha256,
    multisig::Scheme<ed25519::PublicKey, MinSig>,
    multisig::fixture::<MinSig, _>,
    RoundRobin,
    RoundRobin::default()
);
form!(
    /// Lists of Ed25519 votes, and leaders in turn.
    Ed25519Lists,
    "ed25519-list",
    false,
    Some(Lists::ED25519),
    None,
    Sha256,
    scheme::ed25519::Scheme,
    scheme::ed25519::fixture,
    RoundRobin,
    RoundRobin::default()
);
form!(
    /// Lists of ML-DSA-65 votes, and leaders in turn.
    MlDsaLists,
    "list-certificate",
    true,
    Some(Lists::ML_DSA_65),
    None,
    Shake48,
    ListScheme,
    chain_scheme::mocks::simplex::<Chosen, _>,
    RoundRobin,
    RoundRobin::default()
);

/// Lists with Varve, the post-quantum seed, which draws the leaders. The table is made before the run,
/// with all members as dealers, and fields have room for `H` helpers: 9 up to 27 validators, 13 up to 39, 22 up to 66, then 34.
/// It has rows for 640 views, and a run that passes them fails.
pub struct PreparedLists<const H: usize = 9>;

impl<const H: usize> Form for PreparedLists<H> {
    const NAME: &'static str = "prepared-lists";
    const VIEWS: u64 = 640;
    const LATTICE: bool = true;
    const LAYOUT: Option<Cut> = Some(Cut::Prepared(Announced::of::<H>()));
    const SHARED: Option<bool> = None;
    type Hasher = Shake48;
    type Scheme = WithSeed<ListScheme, H>;
    type Elector = FromTable;
    type Handshake = Classical;

    fn committee(n: u32, seed: u64) -> Vec<MemberOf<Self>> {
        let lists = MlDsaLists::committee(n, seed);
        let plan = Plan { spare: 128, ..Plan::plain(Self::VIEWS as usize) };
        let (prepared, identities, joins) = chain_prepared::mocks::table(n as u16, plan, &[], seed);
        let prepared = Arc::new(prepared);
        let pair = |(j, (member, identity)): (u16, (MemberOf<MlDsaLists>, &Identity))| {
            let voter = chain_prepared::mocks::voter(&prepared, &joins, j, identity);
            let (keys, me) = (member.scheme.participants().clone(), member.scheme.me());
            let side = Fields::new(Epoch::zero(), keys, me, prepared.clone(), voter, Opened::default());
            let scheme = Pair::new(member.scheme, side.expect("the fields fit")).expect("one committee");
            Member { scheme, handshake: member.handshake, service: None, inbox: None }
        };
        (1..).zip(lists.into_iter().zip(&identities)).map(pair).collect()
    }

    fn elector() -> FromTable {
        FromTable::default()
    }
}

/// Finalizations of one signature, with leaders in turn. An ideal dealer makes the views before the run.
/// With LIARS, the first f validators send false rows and false shares.
pub struct Freshet<const LIARS: bool>;

impl<const LIARS: bool> Freshet<LIARS> {
    /// The views that the dealer makes for n validators: at least the 4n that a chain gives a session.
    pub fn views(n: u32) -> usize {
        match n {
            0..=37 => 400,
            38..=64 => 256,
            _ => 4 * n as usize,
        }
    }
}

impl<const LIARS: bool> Form for Freshet<LIARS> {
    const NAME: &'static str = if LIARS { "freshet-liars" } else { "freshet" };
    const TABLED: bool = false;
    const LATTICE: bool = true;
    const LAYOUT: Option<Cut> = Some(Cut::Locked);
    const SHARED: Option<bool> = None;
    type Hasher = Shake48;
    type Scheme = chain_locked::Scheme<ed25519::PublicKey, Chosen>;
    type Elector = RoundRobin;
    type Handshake = Classical;

    fn committee(n: u32, seed: u64) -> Vec<MemberOf<Self>> {
        let lists = MlDsaLists::committee(n, seed);
        let (domain, liars) =
            (*lists[0].scheme.party().voters().domain(), if LIARS { (n - 1) / 3 } else { 0 });
        let (views, coins) = (Self::views(n), StdRng::seed_from_u64(seed).random());
        let dealt = Dealt::new(n as usize, &domain, 0, views, &coins, |_, view| {
            view.records.iter_mut().take(liars as usize).for_each(|record| lie(record, n as usize));
        });
        let lock = |(i, member): (usize, MemberOf<MlDsaLists>)| {
            let ((outbox, inbox), session) = (Outbox::new(false), Arc::new(dealt.session(Some(i))));
            let mut locks =
                Locks::new(session, &domain, 0, Arc::<Always>::default(), Some(outbox), [i as u8; 32].into());
            locks.iter_mut().for_each(|locks| locks.strict = true);
            let scheme = Self::Scheme::new(member.scheme.party().clone(), locks);
            Member { scheme, handshake: member.handshake, service: None, inbox: Some(inbox) }
        };
        lists.into_iter().enumerate().map(lock).collect()
    }

    fn elector() -> RoundRobin {
        RoundRobin::default()
    }
}

/// Lists with leaders in turn, and a threshold signature on each final block beside consensus. With
/// SPREAD, each signature goes to all validators. With ROOT, packed Moulin signs its first record and
/// then batches of cards, once the span has opened. The table has no line for the signer's own work.
pub struct SideSigner<const SPREAD: bool, const ROOT: bool>;

impl<const SPREAD: bool, const ROOT: bool> Form for SideSigner<SPREAD, ROOT> {
    const NAME: &'static str = match (SPREAD, ROOT) {
        (_, true) => "rooted-side-signer",
        (true, _) => "side-signer-spread",
        _ => "side-signer",
    };
    const TABLED: bool = false;
    const LATTICE: bool = true;
    const LAYOUT: Option<Cut> = MlDsaLists::LAYOUT;
    const SHARED: Option<bool> = None;
    type Hasher = Shake48;
    type Scheme = ListScheme;
    type Elector = RoundRobin;
    type Handshake = Classical;

    fn committee(n: u32, seed: u64) -> Vec<MemberOf<Self>> {
        let mut members = MlDsaLists::committee(n, seed);
        let keys = members[0].scheme.participants().clone();
        let ids: Vec<_> = keys.iter().map(|key| identity(key.as_ref())).collect();
        let parts = if ROOT { launch(&ids, ids.len(), true) } else { Vec::new() };
        let shared = Launch::default();
        let mut parts = parts.into_iter().map(|part| (part, shared.clone()));
        for (member, me) in members.iter_mut().zip(keys.iter()) {
            let (party, config) =
                (member.scheme.party().clone(), Config { spread: SPREAD, ..Config::default() });
            member.service = Some(side::<Nilas>(me.clone(), party, config, parts.next()));
        }
        members
    }

    fn elector() -> RoundRobin {
        RoundRobin::default()
    }
}

/// The same with range keys for 240 slots. A run shows the start of a term, when one key follows another.
pub struct RangeBeside;

impl Form for RangeBeside {
    const NAME: &'static str = "range-keys-beside";
    const TABLED: bool = false;
    const LATTICE: bool = true;
    const LAYOUT: Option<Cut> = MlDsaLists::LAYOUT;
    const SHARED: Option<bool> = None;
    type Hasher = Shake48;
    type Scheme = ListScheme;
    type Elector = RoundRobin;
    type Handshake = Classical;

    fn committee(n: u32, seed: u64) -> Vec<MemberOf<Self>> {
        let mut members = MlDsaLists::committee(n, seed);
        let keys = members[0].scheme.participants().clone();
        for (member, me) in members.iter_mut().zip(keys.iter()) {
            let config = Config { slots: 240, spread: false, ..Config::default() };
            member.service = Some(side::<Range>(me.clone(), member.scheme.party().clone(), config, None));
        }
        members
    }

    fn elector() -> RoundRobin {
        RoundRobin::default()
    }
}

/// Lists with leaders in turn, on ML-DSA identities and the hybrid handshake.
pub struct PqLinks;

impl Form for PqLinks {
    const NAME: &'static str = "pq-identity";
    const TABLED: bool = false;
    const LATTICE: bool = true;
    const LAYOUT: Option<Cut> = MlDsaLists::LAYOUT;
    const SHARED: Option<bool> = None;
    type Hasher = Shake48;
    type Scheme = chain_scheme::simplex::Scheme<Name, Chosen>;
    type Elector = RoundRobin;
    type Handshake = Cups<Hybrid<NamedKey>, Sealed>;

    fn committee(n: u32, seed: u64) -> Vec<MemberOf<Self>> {
        let mut rng = StdRng::seed_from_u64(seed);
        let mut identities: Vec<NamedKey> = (0..n).map(|_| NamedKey::random(&mut rng)).collect();
        identities.sort_by_key(Signer::public_key);
        let secrets: Vec<VoteSecret<Chosen>> = (0..n).map(|_| VoteSecret::from_seed(&rng.random())).collect();
        let keys = identities.iter().zip(&secrets).map(|(who, key)| (who.public_key(), key.public().clone()));
        let voters = Voters::new(hash::data(NAMESPACE), &Map::from_iter_dedup(keys)).expect("names differ");
        let member = |(who, secret): (NamedKey, _)| {
            let party = Party::signer(voters.clone(), &who.public_key(), secret).expect("a listed key");
            let handshake = Cups::new(Hybrid::new(who), cups::Version::V1);
            Member { scheme: Self::Scheme::new(party), handshake, service: None, inbox: None }
        };
        identities.into_iter().zip(secrets).map(member).collect()
    }

    fn elector() -> RoundRobin {
        RoundRobin::default()
    }
}

type Locked = Freshet<false>;
type LockedLiars = Freshet<true>;
type SideKept = SideSigner<false, false>;
type SideSpread = SideSigner<true, false>;
type SideRooted = SideSigner<false, true>;
type ListScheme = chain_scheme::simplex::Scheme<ed25519::PublicKey, Chosen>;

/// A call that is generic over the form.
pub trait Visit {
    /// The result of the call.
    type Output;

    /// The call.
    fn visit<F: Form>(self) -> Self::Output;
}

/// What the command line knows of a form.
pub struct About {
    /// Its name.
    pub name: &'static str,
    /// Whether its votes hold ML-DSA signatures.
    pub lattice: bool,
    /// Whether its certificates are lists.
    pub lists: bool,
    /// Whether it runs on the table clock.
    pub tabled: bool,
}

macro_rules! all {
    ($($form:ident),*) => {
        /// All forms.
        pub const ALL: &[About] =
            &[$(About { name: <$form>::NAME, lattice: <$form>::LATTICE, lists: <$form>::LAYOUT.is_some(), tabled: <$form>::TABLED }),*];

        /// Makes the call on the form of this name, for n validators.
        pub fn visit<V: Visit>(name: &str, n: usize, call: V) -> V::Output {
            match name {
                <PreparedLists>::NAME if n > 66 => call.visit::<PreparedLists<34>>(),
                <PreparedLists>::NAME if n > 39 => call.visit::<PreparedLists<22>>(),
                <PreparedLists>::NAME if n > 27 => call.visit::<PreparedLists<13>>(),
                $(<$form>::NAME => call.visit::<$form>(),)*
                _ => panic!("no form is named {name}"),
            }
        }
    };
}

all!(
    BlsSeed,
    BlsThreshold,
    BlsMultisig,
    Ed25519Lists,
    MlDsaLists,
    PreparedLists,
    Locked,
    LockedLiars,
    SideKept,
    SideSpread,
    SideRooted,
    RangeBeside,
    PqLinks
);
