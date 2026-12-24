//! The parameter sets of ML-DSA, the suites, their rows of parameters, and the lengths that a row fixes.
use crate::Parties;
use crate::Party;
use crate::sets;

/// Bytes of an identity key, of a signature under it, of an encapsulation key and of a ciphertext.
pub(crate) const IDENTITY: usize = 2592;
pub(crate) const SIGNATURE: usize = 4627;
pub(crate) const KEM: usize = 1568;

/// The constants of a parameter set of FIPS 204, and three of the key check and the filter.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Level {
    pub k: usize,
    pub l: usize,
    pub eta: i32,
    pub tau: usize,
    /// Bytes of the commitment hash.
    pub hash: usize,
    pub spread: i128,
    pub cap: i64,
    pub filter: i64,
}
const ML_DSA_65: Level =
    Level { k: 6, l: 5, eta: 4, tau: 49, hash: 48, spread: 112_896, cap: 4, filter: 2048 };
const ML_DSA_87: Level =
    Level { k: 8, l: 7, eta: 2, tau: 60, hash: 64, spread: 208_860, cap: 5, filter: 3042 };

/// The shape of a session.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Form {
    /// Accept bits and masked responses in one message.
    Masked,
    /// Accept bits first, then the masked responses that the coordinator asks for.
    Flags,
    /// Clear responses, which the coordinator tests, and names for a party that deviates.
    Open,
    /// One round after the message, under a stamp in the context string.
    Stamped,
    /// One round after the message, under any context.
    Plain,
    /// Clear responses on shares that halve pieces, whose fractions residues in the nonces mask.
    Clear,
}

/// A form, a parameter set of ML-DSA, a law of pieces, a way to make keys and a table of rows.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Suite {
    /// Masked, ML-DSA-65, pieces drawn as FIPS 204 draws a secret key.
    Masked65,
    /// Accept bits first, ML-DSA-65, pieces as FIPS 204 draws them.
    Flags65,
    /// Masked, ML-DSA-87, pieces as FIPS 204 draws them.
    Masked87,
    /// Accept bits first, ML-DSA-87, pieces as FIPS 204 draws them.
    Flags87,
    /// Masked, ML-DSA-65, rebalanced Gaussian pieces.
    Gaussian65,
    /// Masked, the format of ML-DSA-87 at a smaller Gaussian key.
    /// Its key is narrower than an ML-DSA-87 key, and is not a category 5 key.
    Gaussian87,
    /// Accept bits first with share estimates and keys from seeds, ML-DSA-65, Gaussian pieces.
    Estimates65,
    /// Accept bits first with share estimates and keys from seeds, the format of ML-DSA-87.
    /// Its key is narrower than an ML-DSA-87 key, and is not a category 5 key.
    Estimates87,
    /// Clear responses, ML-DSA-65, Gaussian pieces.
    Open65,
    /// One round after the message, the format of ML-DSA-87, Gaussian pieces.
    /// Its key is narrower than an ML-DSA-87 key, and is not a category 5 key.
    Stamped87,
    /// Accept bits first with keys from seeds, ML-DSA-65, pieces as FIPS 204 draws them.
    Seeded65,
    /// Accept bits first with keys from seeds, ML-DSA-87, pieces as FIPS 204 draws them.
    Seeded87,
    /// One round after the message with no stamp, the format of ML-DSA-87, Gaussian pieces.
    /// Its key is narrower than an ML-DSA-87 key, and is not a category 5 key.
    Plain87,
    /// Clear responses with residues, ML-DSA-65, pieces as FIPS 204 draws them.
    Clear65,
    /// Clear responses with residues, ML-DSA-87, pieces as FIPS 204 draws them.
    Clear87,
    /// Masked, ML-DSA-65, with shaped nonces and bound sessions.
    Shaped65,
    /// Masked, ML-DSA-87, with shaped nonces and bound sessions.
    Shaped87,
    /// Accept bits first, ML-DSA-65, with shaped nonces and bound sessions.
    ShapedFlags65,
    /// Accept bits first, ML-DSA-87, with shaped nonces and bound sessions.
    ShapedFlags87,
}
/// The suites whose bytes follow the first thirteen, in order from 14.
const LATER: [Suite; 6] = [
    Suite::Clear65,
    Suite::Shaped65,
    Suite::Clear87,
    Suite::Shaped87,
    Suite::ShapedFlags65,
    Suite::ShapedFlags87,
];
const SUITES: [Suite; 13] = [
    Suite::Masked65,
    Suite::Flags65,
    Suite::Masked87,
    Suite::Flags87,
    Suite::Gaussian65,
    Suite::Gaussian87,
    Suite::Estimates65,
    Suite::Estimates87,
    Suite::Open65,
    Suite::Stamped87,
    Suite::Seeded65,
    Suite::Seeded87,
    Suite::Plain87,
];
impl Suite {
    /// The byte that names the suite in a group description.
    pub fn byte(self) -> u8 {
        let mut byte = 0;
        for a in 0..LATER.len() {
            if LATER[a] == self {
                byte = 14 + a as u8;
            }
        }
        for a in 0..SUITES.len() {
            if SUITES[a] == self {
                byte = a as u8 + 1;
            }
        }
        byte
    }
    /// The suite that a byte names.
    pub fn of(byte: u8) -> Option<Self> {
        if byte >= 14 && usize::from(byte) < 14 + LATER.len() {
            return Some(LATER[usize::from(byte) - 14]);
        }
        if byte >= 1 && usize::from(byte) <= SUITES.len() {
            Some(SUITES[usize::from(byte) - 1])
        } else {
            None
        }
    }
    /// The shape of its sessions.
    pub fn form(self) -> Form {
        match self {
            Self::Masked65 | Self::Masked87 | Self::Gaussian65 | Self::Gaussian87 => Form::Masked,
            Self::Open65 => Form::Open,
            Self::Stamped87 => Form::Stamped,
            Self::Plain87 => Form::Plain,
            Self::Clear65 | Self::Clear87 => Form::Clear,
            Self::Shaped65 | Self::Shaped87 => Form::Masked,
            _ => Form::Flags,
        }
    }
    /// 65 or 87: the parameter set whose verifier accepts the signatures. It names a format, not a level of security.
    pub fn set(self) -> u8 {
        match self {
            Self::Masked65
            | Self::Flags65
            | Self::Gaussian65
            | Self::Estimates65
            | Self::Open65
            | Self::Seeded65
            | Self::Clear65
            | Self::Shaped65
            | Self::ShapedFlags65 => 65,
            _ => 87,
        }
    }
    /// Whether pieces are drawn as FIPS 204 draws a secret key.
    pub(crate) fn stock(self) -> bool {
        matches!(
            self,
            Self::Masked65
                | Self::Flags65
                | Self::Masked87
                | Self::Flags87
                | Self::Seeded65
                | Self::Seeded87
                | Self::Clear65
                | Self::Clear87
                | Self::Shaped65
                | Self::Shaped87
                | Self::ShapedFlags65
                | Self::ShapedFlags87
        )
    }
    /// Whether nonces are shaped along the share. These suites take bound sessions alone.
    pub(crate) fn shaped(self) -> bool {
        matches!(self, Self::Shaped65 | Self::Shaped87 | Self::ShapedFlags65 | Self::ShapedFlags87)
    }
    /// Whether keys of F come from the seeds of the pieces, so that any device of a party can stand in for it.
    pub(crate) fn seeded(self) -> bool {
        matches!(self, Self::Estimates65 | Self::Estimates87 | Self::Seeded65 | Self::Seeded87)
    }
}

/// The integers that depend on a signer's place in the signer set. Only the open form has more than one place.
#[derive(Clone, Copy)]
pub(crate) struct Place {
    /// The variance of a nonce's second part; the first has 32 v.
    pub v: u64,
    /// Z ln M.
    pub ln_m: u64,
    pub nom: u64,
    pub nb: u32,
    /// In the open and clear forms, the ceiling on the squared shift and the forcing level of coins.
    pub ceiling: u64,
    pub forcing: u64,
}

/// The parameters of one suite at one size.
#[derive(Clone)]
pub struct Row {
    pub(crate) suite: Suite,
    /// Whether sessions are bound: commitments name the signer set and all handles, and Sign needs co-signers' tags.
    pub(crate) bound: bool,
    /// Whether the Sign request names the wanted attempts, so that a signer beside the coordinator can answer first.
    pub(crate) wanted: bool,
    pub(crate) level: Level,
    pub(crate) t: u16,
    pub(crate) n: u16,
    /// 256 times the variances of a Gaussian piece.
    pub(crate) piece: [u64; 2],
    /// K, the attempts of a session.
    pub(crate) attempts: usize,
    pub(crate) hidden: u64,
    pub(crate) tilt: i64,
    pub(crate) off: i64,
    pub(crate) filter: i64,
    /// The common denominator of the shares.
    pub(crate) d: u64,
    pub(crate) places: Vec<Place>,
    /// The variances of a pair's noise, the weights of a pair's estimate whose other party is outside and inside the
    /// signer set, then the variances and the weight of the party's own estimate. Weights count in units of 2^-16.
    pub(crate) estimate: [i64; 7],
    /// The variances of a free part and of a column, in the forms with one round after the message.
    pub(crate) wide: [u64; 4],
    /// The base of the digits of each column, in the forms with one round after the message.
    pub(crate) bases: Vec<u8>,
    /// K in each mode of the clear form: two rounds after the message, and outcomes first.
    pub(crate) modes: [usize; 2],
    /// Shaped nonces: order, the variance b2, lnM, and the budgets mean and worst of the key check.
    pub(crate) shape: [i64; 5],
}

/// Stock pieces: t, n, 0, 0, K of the masked form, V, hid, lnMZ, nom, tilt, off, nb, then K with accept bits first.
/// Above five parties the rows serve accept bits first alone.
#[rustfmt::skip]
const STOCK_65: [[i64; 13]; 19] = [
    [2, 5, 0, 0, 18, 230900000, 21748, 36810000000, 138400000, 32, -32667521254, 7, 8],
    [3, 5, 0, 0, 75, 170700000, 22997, 321900000000, 1503000000, 30, -30623116821, 9, 28],
    [4, 5, 0, 0, 213, 133900000, 23621, 29160000000, 144200000, 32, -31197568697, 7, 78],
    [5, 5, 0, 0, 244, 107200000, 23747, 4839000000, 19770000, 34, -33711198307, 5, 89],
    [2, 4, 0, 0, 17, 228200000, 21623, 33810000000, 118700000, 32, -32546188428, 7, 7],
    [3, 4, 0, 0, 48, 166900000, 22748, 29300000000, 118700000, 32, -32387274638, 7, 18],
    [4, 4, 0, 0, 83, 128000000, 23116, 5206000000, 19770000, 34, -33694018438, 5, 31],
    [2, 3, 0, 0, 14, 225500000, 21498, 30320000000, 98850000, 32, -31857919919, 6, 6],
    [3, 3, 0, 0, 31, 161200000, 22369, 5749000000, 18950000, 32, -32810328916, 5, 12],
    [2, 2, 0, 0, 12, 222800000, 21372, 6652000000, 18950000, 32, -32711544669, 5, 5],
    [2, 6, 0, 0, 0, 233600000, 21872, 39350000000, 164800000, 32, -31454192993, 7, 8],
    [2, 8, 0, 0, 0, 236400000, 21999, 44540000000, 206000000, 32, -31663572648, 8, 10],
    [3, 6, 0, 0, 0, 174500000, 23243, 377200000000, 2101000000, 30, -29621315699, 9, 41],
    [3, 7, 0, 0, 0, 178400000, 23494, 439600000000, 2719000000, 30, -30119531906, 10, 63],
    [3, 8, 0, 0, 0, 182400000, 23748, 503400000000, 3419000000, 28, -27693949125, 10, 97],
    [4, 6, 0, 0, 0, 139900000, 24124, 346000000000, 2101000000, 30, -29630979376, 9, 206],
    [4, 7, 0, 0, 0, 144400000, 24494, 1773000000000, 12790000000, 30, -30091614618, 11, 628],
    [5, 6, 0, 0, 0, 114400000, 24494, 29290000000, 158200000, 30, -30614526886, 7, 447],
    [6, 6, 0, 0, 0, 93400000, 24371, 4539000000, 19770000, 34, -33851858486, 5, 276],
];
/// The columns of STOCK_65.
#[rustfmt::skip]
const STOCK_87: [[i64; 13]; 27] = [
    [2, 5, 0, 0, 12, 204500000, 20498, 23620000000, 59390000, 32, -36509369500, 6, 5],
    [3, 5, 0, 0, 35, 146700000, 21374, 201900000000, 644800000, 32, -36939939972, 8, 14],
    [4, 5, 0, 0, 76, 116700000, 22117, 18350000000, 59390000, 32, -36626407359, 6, 28],
    [5, 5, 0, 0, 86, 93400000, 22247, 3061000000, 8484000, 32, -35337917170, 4, 32],
    [2, 4, 0, 0, 11, 201900000, 20371, 21630000000, 50900000, 32, -36238786560, 6, 5],
    [3, 4, 0, 0, 25, 144900000, 21247, 18540000000, 50900000, 32, -36213016757, 6, 10],
    [4, 4, 0, 0, 38, 111300000, 21623, 3301000000, 8484000, 32, -35304631174, 4, 15],
    [2, 3, 0, 0, 10, 199400000, 20248, 19470000000, 42420000, 32, -35750234031, 5, 5],
    [3, 3, 0, 0, 18, 139600000, 20870, 3651000000, 8484000, 32, -35197256991, 4, 7],
    [2, 2, 0, 0, 9, 194400000, 19999, 4255000000, 8484000, 32, -35083440358, 4, 4],
    [2, 6, 0, 0, 0, 204500000, 20498, 25090000000, 67870000, 32, -36703716770, 6, 6],
    [2, 8, 0, 0, 0, 207100000, 20624, 28340000000, 84840000, 30, -34354369659, 7, 6],
    [2, 10, 0, 0, 0, 209600000, 20745, 31300000000, 101800000, 32, -36980742161, 7, 7],
    [3, 6, 0, 0, 0, 150200000, 21618, 235500000000, 865300000, 30, -34570191766, 8, 18],
    [3, 7, 0, 0, 0, 155700000, 21997, 275000000000, 1120000000, 30, -34857954575, 9, 24],
    [3, 8, 0, 0, 0, 157500000, 22119, 313200000000, 1409000000, 28, -32428076827, 9, 32],
    [3, 10, 0, 0, 0, 161200000, 22369, 387300000000, 2087000000, 30, -34892314313, 10, 57],
    [4, 6, 0, 0, 0, 120900000, 22493, 214600000000, 865300000, 32, -37204080460, 8, 56],
    [4, 7, 0, 0, 0, 123700000, 22741, 1088000000000, 5269000000, 30, -34801046258, 10, 120],
    [4, 8, 0, 0, 0, 129500000, 23245, 1359000000000, 7635000000, 30, -35042638169, 11, 277],
    [4, 9, 0, 0, 0, 133900000, 23621, 1652000000000, 10640000000, 30, -35084514100, 11, 672],
    [5, 6, 0, 0, 0, 99000000, 22868, 18200000000, 67870000, 32, -36892695331, 6, 98],
    [5, 7, 0, 0, 0, 103600000, 23365, 233500000000, 1120000000, 30, -34933116503, 9, 395],
    [6, 6, 0, 0, 0, 80600000, 22741, 2840000000, 8484000, 32, -35372276909, 4, 71],
    [6, 7, 0, 0, 0, 86400000, 23493, 18460000000, 76350000, 32, -37135360984, 6, 453],
    [7, 7, 0, 0, 0, 71600000, 23245, 2713000000, 8484000, 32, -35420595291, 4, 180],
    [8, 8, 0, 0, 0, 64100000, 23612, 2602000000, 8484000, 32, -35440996385, 4, 489],
];
/// Gaussian pieces: t, n, vp1, vp2, K, V, hid, lnMZ, nom, tilt, off, nb.
#[rustfmt::skip]
const MASKED_65: [[i64; 12]; 10] = [
    [2, 2, 14689, 557, 9, 210000000, 20765, 4565000000, 8840000, 36, -40888982674, 6],
    [2, 3, 13998, 552, 10, 213400000, 20928, 20830000000, 43120000, 34, -40361934214, 7],
    [2, 4, 13852, 552, 11, 216100000, 21057, 23010000000, 51530000, 34, -40579990539, 7],
    [2, 5, 13994, 571, 12, 218400000, 21166, 25370000000, 61610000, 34, -40688733096, 7],
    [3, 3, 14270, 557, 17, 151400000, 21702, 3894000000, 8737000, 36, -40901049006, 6],
    [3, 4, 14109, 588, 25, 156700000, 22065, 20290000000, 53940000, 34, -40536916440, 7],
    [3, 5, 16377, 599, 37, 161800000, 22409, 230200000000, 733300000, 34, -40936507709, 9],
    [4, 4, 14052, 557, 36, 120600000, 22467, 3502000000, 8683000, 36, -40897845931, 6],
    [4, 5, 16377, 599, 83, 127300000, 23056, 20820000000, 67540000, 34, -40642490976, 7],
    [5, 5, 14306, 581, 81, 101200000, 23108, 3289000000, 8972000, 36, -40619952429, 6],
];
/// The columns of MASKED_65.
#[rustfmt::skip]
const MASKED_87: [[i64; 12]; 28] = [
    [2, 2, 261, 112, 5, 174100000, 18957, 1805000000, 1820000, 36, -40703248438, 4],
    [2, 3, 261, 112, 5, 177000000, 19110, 8408000000, 9097000, 32, -38780684370, 6],
    [2, 4, 277, 112, 6, 179000000, 19214, 9317000000, 10960000, 30, -36177957332, 6],
    [2, 5, 295, 112, 6, 180600000, 19297, 10140000000, 12840000, 30, -36128587665, 6],
    [2, 6, 311, 112, 6, 182500000, 19395, 10920000000, 14730000, 30, -36095951469, 6],
    [2, 7, 325, 112, 7, 184000000, 19473, 11700000000, 16620000, 30, -36208172080, 6],
    [2, 8, 277, 112, 7, 185300000, 19539, 12440000000, 18270000, 30, -36469300447, 6],
    [3, 3, 261, 112, 8, 123900000, 19710, 1545000000, 1820000, 36, -40782443536, 4],
    [3, 4, 311, 112, 9, 127900000, 20012, 7996000000, 11050000, 32, -38747357024, 6],
    [3, 5, 295, 112, 11, 131500000, 20280, 87530000000, 139400000, 30, -36355353544, 8],
    [3, 6, 331, 112, 14, 134300000, 20486, 103600000000, 188600000, 30, -36526852306, 8],
    [3, 7, 365, 112, 16, 136900000, 20676, 119700000000, 246000000, 30, -36447517579, 8],
    [3, 8, 397, 112, 19, 139400000, 20856, 136500000000, 311600000, 30, -36565108714, 8],
    [4, 4, 261, 112, 12, 97800000, 20336, 1385000000, 1820000, 36, -40808813999, 4],
    [4, 5, 295, 112, 17, 102700000, 20813, 7873000000, 12840000, 30, -36272622955, 6],
    [4, 6, 360, 112, 26, 106600000, 21184, 93470000000, 189900000, 30, -36494399004, 8],
    [4, 7, 423, 112, 38, 110500000, 21549, 476100000000, 1173000000, 30, -36509402555, 9],
    [4, 8, 484, 112, 59, 114000000, 21872, 590300000000, 1722000000, 30, -36578015541, 9],
    [5, 5, 261, 112, 18, 81600000, 20880, 1274000000, 1820000, 36, -40824539514, 4],
    [5, 6, 331, 112, 34, 86800000, 21493, 7880000000, 14800000, 30, -36490530516, 6],
    [5, 7, 423, 112, 69, 91600000, 22045, 100600000000, 249200000, 32, -39096465073, 8],
    [5, 8, 517, 112, 157, 95900000, 22527, 552000000000, 1735000000, 30, -36730946847, 9],
    [6, 6, 272, 112, 28, 70500000, 21367, 1194000000, 1825000, 36, -40791763743, 4],
    [6, 7, 365, 112, 74, 76100000, 22139, 7922000000, 16770000, 32, -38969560528, 6],
    [6, 8, 484, 112, 240, 81300000, 22833, 109200000000, 317600000, 32, -39318032121, 8],
    [7, 7, 284, 112, 44, 62400000, 21816, 1133000000, 1830000, 36, -40793714062, 4],
    [7, 8, 397, 112, 180, 68300000, 22743, 8068000000, 18770000, 30, -36491189131, 6],
    [8, 8, 295, 112, 72, 56200000, 22234, 1084000000, 1834000, 36, -40780604840, 4],
];
/// The columns of MASKED_65, then the seven integers of estimates.
#[rustfmt::skip]
const ESTIMATES_65: [[i64; 19]; 7] = [
    [3, 5, 47899, 1990, 10, 150200000, 21618, 172340000000, 456400000, 34, -41025384416, 9, 213, 144, 133067, 50051, 0, 0, 0],
    [4, 5, 25508, 1075, 20, 121200000, 22520, 16848000000, 47900000, 34, -40745720020, 7, 0, 0, 0, 0, 213, 143, 53469],
    [4, 7, 44065, 1852, 25, 123700000, 22741, 679210000000, 2078000000, 32, -38770903018, 10, 440, 296, 163119, 48241, 0, 0, 0],
    [5, 7, 48629, 2033, 66, 104700000, 23482, 157310000000, 504200000, 32, -38805325196, 9, 329, 222, 91275, 22856, 593, 399, 76219],
    [5, 9, 38449, 1617, 90, 106800000, 23705, 17469000000000, 59520000000, 30, -36780326544, 12, 782, 526, 559622, 122797, 0, 0, 0],
    [6, 9, 43013, 1796, 274, 93100000, 24334, 652380000000, 2312000000, 30, -36579223665, 10, 461, 306, 158927, 55407, 0, 0, 0],
    [7, 10, 40010, 1685, 480, 83200000, 24931, 624740000000, 2350000000, 30, -36937000000, 10, 592, 398, 126882, 31682, 1372, 923, 82055],
];
/// The columns of ESTIMATES_65.
#[rustfmt::skip]
const ESTIMATES_87: [[i64; 19]; 7] = [
    [4, 7, 860, 350, 8, 99000000, 20450, 267300000000, 454000000, 26, -31970000000, 9, 9, 62, 160000, 49000, 0, 0, 0],
    [5, 7, 760, 465, 12, 84000000, 21160, 62550000000, 116000000, 26, -31740000000, 8, 5, 28, 137000, 57000, 0, 0, 0],
    [5, 8, 860, 350, 12, 84000000, 21160, 254400000000, 473000000, 26, -32180000000, 9, 9, 62, 160000, 53000, 0, 0, 0],
    [6, 8, 760, 465, 20, 73000000, 21710, 60880000000, 123000000, 26, -31970000000, 8, 5, 28, 136000, 59000, 0, 0, 0],
    [5, 9, 730, 327, 12, 85000000, 21280, 6736000000000, 13000000000, 26, -32430000000, 11, 16, 107, 559000, 123000, 0, 0, 0],
    [6, 9, 860, 350, 20, 73000000, 21710, 246000000000, 495000000, 26, -32420000000, 9, 9, 62, 158000, 55000, 0, 0, 0],
    [7, 10, 860, 350, 40, 68000000, 22700, 247000000000, 520000000, 26, -32670000000, 9, 9, 62, 157000, 58000, 0, 0, 0],
];
/// The columns of MASKED_65, then the filter, the variances of a free part and of a column, and up to six bases.
#[rustfmt::skip]
const STAMPED_87: [[i64; 23]; 9] = [
    [2, 2, 261, 112, 8, 93600000, 19070, 1570000000, 1820000, 83600, 1583000, 4, 2800, 2660000000, 49500000, 55500, 1020, 7, 7, 9, 0, 0, 0],
    [2, 3, 261, 112, 9, 93200000, 19180, 7114000000, 9097000, 87500, 1641000, 6, 2800, 2750000000, 51400000, 56000, 1040, 7, 7, 9, 0, 0, 0],
    [2, 4, 277, 112, 9, 102000000, 18960, 8019000000, 10950000, 87300, 1655000, 6, 2800, 2510000000, 43400000, 51000, 871, 7, 7, 9, 0, 0, 0],
    [2, 5, 295, 112, 10, 101000000, 19180, 8702000000, 12840000, 91100, 1656000, 6, 2800, 2620000000, 47000000, 52200, 923, 7, 7, 9, 0, 0, 0],
    [3, 3, 261, 112, 13, 73800000, 18870, 1389000000, 1820000, 46600, 1583000, 4, 2800, 1600000000, 23500000, 59700, 882, 5, 5, 5, 5, 0, 0],
    [3, 4, 311, 112, 17, 77300000, 19190, 7094000000, 11050000, 51600, 1645000, 6, 2800, 1630000000, 24300000, 57500, 863, 5, 5, 5, 5, 0, 0],
    [3, 5, 295, 112, 22, 79700000, 19530, 77440000000, 139400000, 57700, 1666000, 8, 2800, 1680000000, 26100000, 55900, 876, 5, 5, 5, 5, 0, 0],
    [4, 4, 261, 112, 25, 60100000, 20120, 1253000000, 1820000, 49100, 1583000, 4, 2800, 1350000000, 22700000, 56400, 953, 3, 3, 3, 5, 5, 0],
    [4, 5, 295, 112, 33, 73400000, 19780, 7526000000, 12840000, 28500, 1662000, 6, 2800, 924000000, 11700000, 62400, 787, 3, 3, 3, 3, 3, 3],
];
/// The columns of STAMPED_87.
#[rustfmt::skip]
const PLAIN_87: [[i64; 23]; 12] = [
    [2, 2, 261, 112, 6, 127079525, 18957, 1734544019, 1820000, 99159, 1459618, 4, 2048, 965922633, 26831194, 17589, 484, 7, 9, 9, 0, 0, 0],
    [2, 3, 261, 112, 6, 145547650, 19110, 8626108532, 9097000, 85692, 1573913, 6, 2048, 1120572410, 17508954, 23480, 380, 7, 7, 9, 0, 0, 0],
    [2, 4, 277, 112, 7, 131618574, 19214, 9059401214, 10960000, 104020, 1579156, 6, 2048, 978667521, 27185219, 17602, 484, 7, 9, 9, 0, 0, 0],
    [2, 5, 295, 112, 7, 148281719, 19297, 10407526118, 12840000, 89834, 1579156, 6, 2048, 1164528110, 18195762, 23843, 385, 7, 7, 9, 0, 0, 0],
    [2, 6, 311, 112, 8, 133605194, 19395, 10639847360, 14730000, 108076, 1584399, 6, 2048, 1022313081, 28397595, 17900, 492, 7, 9, 9, 0, 0, 0],
    [2, 7, 325, 112, 8, 141548374, 19473, 11636227548, 16620000, 93727, 1584504, 6, 2048, 894938943, 24859425, 18215, 501, 7, 7, 9, 0, 0, 0],
    [2, 8, 277, 112, 9, 134328032, 19539, 11904085719, 18270000, 112779, 1581253, 6, 2048, 1083045298, 30084601, 18298, 504, 7, 9, 9, 0, 0, 0],
    [3, 3, 261, 112, 11, 81248826, 19710, 1408399650, 1820000, 122439, 1460038, 4, 2048, 1598398870, 24974992, 25636, 413, 7, 9, 9, 0, 0, 0],
    [3, 4, 311, 112, 15, 82168445, 20012, 7319170673, 11050000, 137672, 1585447, 6, 2048, 1762729829, 27542663, 26556, 428, 7, 9, 9, 0, 0, 0],
    [3, 5, 295, 112, 20, 81845302, 20280, 78242118235, 139400000, 155805, 1586811, 8, 2048, 1968199337, 30753124, 27839, 448, 7, 9, 9, 0, 0, 0],
    [4, 4, 261, 112, 17, 71668357, 20336, 1343925031, 1820000, 56615, 1485833, 4, 2048, 567681091, 15768929, 19884, 548, 5, 5, 5, 5, 0, 0],
    [4, 5, 295, 112, 28, 79631170, 20813, 7850282818, 12840000, 69487, 1591739, 6, 2048, 910538360, 14227172, 28312, 455, 5, 5, 5, 5, 0, 0],
];
/// t, n, vp1, vp2, K, hid, tilt, off, then V, lnMZ, nom, nb, Qb and Phi / 2^48 for each of up to four ranks.
#[rustfmt::skip]
const OPEN_65: [[i64; 32]; 10] = [
    [2, 2, 14689, 557, 9, 20765, 36, -40888982674, 210000000, 4547400000, 8840000, 6, 14404000, 45753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 3, 13998, 552, 11, 21033, 34, -40380000000, 240400000, 6992200000, 17250000, 6, 28761000, 39923, 190800000, 4396800000, 8623000, 6, 14399000, 44418, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 4, 13852, 552, 12, 21194, 34, -40410000000, 258700000, 8896600000, 25770000, 7, 42965000, 36232, 179300000, 4264500000, 8587000, 6, 14352000, 43733, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 5, 13994, 571, 14, 21109, 34, -40450000000, 259000000, 10459000000, 35210000, 7, 58735000, 32370, 175400000, 4287400000, 8801000, 6, 14720000, 43036, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [3, 3, 14270, 557, 17, 21702, 36, -40901049006, 151400000, 3881300000, 8737000, 6, 14275000, 41850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [3, 4, 14109, 588, 31, 22214, 34, -40650000000, 185700000, 7848300000, 26970000, 7, 45207000, 30279, 162200000, 5985000000, 17980000, 6, 30171000, 33444, 128800000, 3766900000, 8989000, 6, 15118000, 38556, 0, 0, 0, 0, 0, 0],
    [3, 5, 16377, 599, 52, 22609, 34, -40750000000, 210900000, 12396000000, 57890000, 7, 97075000, 21781, 167400000, 7802900000, 28950000, 7, 48630000, 27375, 116100000, 3746100000, 9648000, 6, 16268000, 35922, 0, 0, 0, 0, 0, 0],
    [4, 4, 14052, 557, 36, 22467, 36, -40897845931, 120600000, 3492900000, 8683000, 6, 14220000, 38548, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 5, 16377, 599, 125, 23254, 34, -40650000000, 155600000, 8777300000, 38600000, 7, 64796000, 21917, 141300000, 7241900000, 28950000, 7, 48641000, 24227, 123500000, 5526100000, 19300000, 7, 32475000, 27504, 98000000, 3478700000, 9648000, 6, 16283000, 32963],
    [5, 5, 14306, 581, 81, 23108, 36, -40619952429, 101200000, 3283000000, 8972000, 6, 14674000, 35302, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
];

/// Shaped nonces: t, n, K of the masked form, K with accept bits first, V, hid, lnM, nom, order, b2, mean, worst, nb.
#[rustfmt::skip]
const SHAPED_65: [[i64; 13]; 10] = [
    [2, 2, 11, 5, 222700000, 21367, 459600000, 336300, 239, 38, 3543348019, 21861383536, 5],
    [2, 3, 13, 6, 225400000, 21493, 517200000, 1682000, 215, 34, 4617089843, 23429046599, 6],
    [2, 4, 15, 6, 228100000, 21619, 567400000, 2018000, 198, 31, 5357971701, 24438363914, 7],
    [2, 5, 16, 7, 230800000, 21743, 612000000, 2354000, 184, 25, 5927054868, 26124138577, 7],
    [3, 3, 26, 10, 157400000, 22112, 551800000, 336300, 201, 32, 3607772528, 22054657064, 5],
    [3, 4, 40, 15, 163100000, 22496, 677700000, 2018000, 167, 27, 5315022028, 24255827804, 7],
    [3, 5, 59, 22, 166800000, 22741, 803300000, 25560000, 142, 23, 6023691632, 24910810316, 9],
    [4, 4, 65, 24, 125100000, 22864, 625300000, 336300, 179, 24, 3908420239, 23837068492, 5],
    [4, 5, 150, 55, 133800000, 23612, 821300000, 2354000, 140, 19, 5927054868, 26328149524, 7],
    [5, 5, 171, 63, 104800000, 23493, 690100000, 336300, 164, 22, 4015794421, 24492051005, 5],
];
/// The columns of SHAPED_65.
#[rustfmt::skip]
const SHAPED_87: [[i64; 13]; 10] = [
    [2, 2, 8, 4, 194300000, 19994, 340100000, 134700, 319, 52, 2759516487, 21152713932, 4],
    [2, 3, 9, 4, 194300000, 19994, 384900000, 673300, 285, 47, 3661459619, 22022444810, 5],
    [2, 4, 10, 5, 196800000, 20119, 421400000, 808000, 262, 43, 4198330531, 22473416376, 6],
    [2, 5, 11, 5, 199300000, 20243, 454900000, 942600, 244, 40, 4735201443, 23192823398, 6],
    [3, 3, 16, 7, 136100000, 20617, 410200000, 134700, 267, 44, 2942052597, 20433306910, 4],
    [3, 4, 22, 9, 141300000, 20992, 502100000, 808000, 222, 36, 4348654387, 22494891212, 6],
    [3, 5, 30, 12, 146600000, 21367, 590700000, 10240000, 191, 31, 5164698173, 23686744637, 8],
    [4, 4, 33, 13, 108600000, 21372, 463000000, 134700, 259, 43, 3532610600, 22129818992, 4],
    [4, 5, 61, 23, 113900000, 21862, 611600000, 942600, 185, 30, 4681514352, 23085449216, 6],
    [5, 5, 68, 25, 91100000, 21987, 508900000, 134700, 237, 39, 3511135764, 22484153794, 4],
];
/// The rows of the clear form on ML-DSA-65. The columns: t, n, K in mode 0, K in mode 1, V, hid, lnMZ, nom,
/// tilt, off, nb, ceiling, forcing / 2^48.
#[rustfmt::skip]
const CLEAR_65: [[i64; 13]; 10] = [
    [2, 2, 12, 5, 222800000, 21372, 6652000000, 18950000, 32, -32711544669, 5, 29240000, 39194],
    [2, 3, 15, 6, 225500000, 21498, 30570000000, 98850000, 32, -31857919919, 6, 150500000, 36175],
    [2, 4, 17, 7, 228200000, 21623, 34090000000, 118700000, 32, -32546188428, 7, 182700000, 33838],
    [2, 5, 19, 8, 230900000, 21748, 37150000000, 138400000, 32, -32667521254, 7, 213400000, 31977],
    [3, 3, 31, 12, 161200000, 22369, 5749000000, 18950000, 32, -32810328916, 5, 29350000, 34120],
    [3, 4, 49, 19, 166900000, 22748, 29580000000, 118700000, 32, -32387274638, 7, 182600000, 28558],
    [3, 5, 84, 31, 170700000, 22997, 37280000000, 178000000, 30, -30487825351, 7, 274400000, 23014],
    [4, 4, 83, 31, 128000000, 23116, 5206000000, 19770000, 34, -33694018438, 5, 30180000, 29973],
    [4, 5, 220, 80, 133900000, 23621, 29440000000, 144200000, 32, -31197568697, 7, 218200000, 21937],
    [5, 5, 244, 89, 107200000, 23747, 4839000000, 19770000, 34, -33711198307, 5, 30250000, 26526],
];
/// The columns of CLEAR_65.
#[rustfmt::skip]
const CLEAR_87: [[i64; 13]; 10] = [
    [2, 2, 9, 4, 194400000, 19999, 4255000000, 8484000, 32, -35083440358, 4, 14500000, 45492],
    [2, 3, 10, 5, 199400000, 20248, 19570000000, 42420000, 32, -35750234031, 5, 73150000, 43299],
    [2, 4, 11, 5, 201900000, 20371, 21750000000, 50900000, 32, -36238786560, 6, 88370000, 41378],
    [2, 5, 12, 5, 204500000, 20498, 23760000000, 59390000, 32, -36509369500, 6, 103500000, 39735],
    [3, 3, 18, 7, 139600000, 20870, 3651000000, 8484000, 32, -35197256991, 4, 14550000, 41287],
    [3, 4, 26, 10, 144900000, 21247, 18670000000, 50900000, 32, -36213016757, 6, 88490000, 36549],
    [3, 5, 38, 14, 148400000, 21493, 23440000000, 76350000, 32, -36710159221, 6, 133700000, 31501],
    [4, 4, 38, 15, 111300000, 21623, 3301000000, 8484000, 32, -35304631174, 4, 14590000, 37864],
    [4, 5, 78, 29, 116700000, 22117, 18500000000, 59390000, 32, -36626407359, 6, 104000000, 30663],
    [5, 5, 86, 32, 93400000, 22247, 3061000000, 8484000, 32, -35337917170, 4, 14620000, 34876],
];
fn lcm(m: u64) -> u64 {
    match m {
        1 => 1,
        2 => 2,
        3 => 6,
        4 => 12,
        _ => 60,
    }
}
/// A row from the twelve columns that all forms but the open one share.
fn basic(suite: Suite, x: &[i64]) -> Row {
    let level = if suite.set() == 65 { ML_DSA_65 } else { ML_DSA_87 };
    let (t, n) = (x[0] as u16, x[1] as u16);
    let (v, ln_m, nom) = (x[5] as u64, x[7] as u64, x[8] as u64);
    let place = Place { v, ln_m, nom, nb: x[11] as u32, ceiling: 0, forcing: 0 };
    Row {
        suite,
        bound: false,
        wanted: false,
        level,
        t,
        n,
        piece: [x[2] as u64, x[3] as u64],
        attempts: x[4] as usize,
        hidden: x[6] as u64,
        tilt: x[9],
        off: x[10],
        filter: level.filter,
        d: lcm(t.min(n - t + 1) as u64),
        places: vec![place],
        estimate: [0; 7],
        wide: [0; 4],
        bases: Vec::new(),
        modes: [0; 2],
        shape: [0; 5],
    }
}
/// A row with accept bits first, whose K stands in the last column.
fn flags_first(suite: Suite, x: &[i64; 13]) -> Row {
    let mut row = basic(suite, x);
    row.attempts = x[12] as usize;
    row
}
fn with_estimates(suite: Suite, x: &[i64; 19]) -> Row {
    let mut row = basic(suite, x);
    row.estimate.copy_from_slice(&x[12..]);
    row
}
fn with_columns(suite: Suite, x: &[i64; 23]) -> Row {
    let (mut row, mut count) = (basic(suite, x), 0);
    row.filter = x[12];
    row.wide = [x[13] as u64, x[14] as u64, x[15] as u64, x[16] as u64];
    while count < 6 && x[17 + count] != 0 {
        count += 1;
    }
    for c in 0..8 * count {
        row.bases.push(x[17 + c % count] as u8);
    }
    row
}
/// A row of the clear form: K in mode 0 and in mode 1, then the columns of the masked form from V on, the ceiling on
/// the squared shift, and the forcing level of coins over 2^48. Two signers at most split a piece, so L is 2 for N > T.
fn clear(suite: Suite, x: &[i64; 13]) -> Row {
    let mut row = basic(suite, &[x[0], x[1], 0, 0, x[2], x[4], x[5], x[6], x[7], x[8], x[9], x[10]]);
    row.d = 1 + u64::from(row.n > row.t);
    row.modes = [x[2] as usize, x[3] as usize];
    row.places[0].ceiling = x[11] as u64;
    row.places[0].forcing = (x[12] as u64) << 48;
    row
}
/// A row of shaped nonces, whose K is the masked form's or, with accept bits first, the next column's.
fn shaped(suite: Suite, x: &[i64; 13]) -> Row {
    let k = if suite.form() == Form::Flags { x[3] } else { x[2] };
    let mut row = basic(suite, &[x[0], x[1], 0, 0, k, x[4], x[5], 0, x[7], 0, 0, x[12]]);
    row.shape = [x[8], x[9], x[6], x[10], x[11]];
    row
}
fn open(x: &[i64; 32]) -> Row {
    let mut row = basic(Suite::Open65, &[x[0], x[1], x[2], x[3], x[4], 0, x[5], 0, 0, x[6], x[7], 0]);
    row.d = 1;
    row.places = Vec::new();
    for m in 0..4 {
        let p = &x[8 + 6 * m..14 + 6 * m];
        if p[0] != 0 {
            let (v, ln_m, nom, ceiling) = (p[0] as u64, p[1] as u64, p[2] as u64, p[4] as u64);
            row.places.push(Place { v, ln_m, nom, nb: p[3] as u32, ceiling, forcing: (p[5] as u64) << 48 });
        }
    }
    row
}
/// The weight of a piece in the share of its holder of the given rank, in the clear form: L over the number
/// of its carriers, which are the two least holders (or its one holder), and none for the others. Here d is
/// L, and holders is the count of the piece's holders among the signers.
fn clear_weight(d: u64, holders: u16, rank: usize) -> i32 {
    if rank >= 2 {
        return 0;
    }
    let carriers = if holders < 2 { 1 } else { 2 };
    d as i32 / carriers
}
fn find<const W: usize>(table: &[[i64; W]], t: u16, n: u16) -> Option<usize> {
    let mut found = None;
    for a in 0..table.len() {
        if table[a][0] == t as i64 && table[a][1] == n as i64 {
            found = Some(a);
        }
    }
    found
}

impl Row {
    /// The row of a suite for t of n, if the suite has one.
    pub fn find(suite: Suite, t: u16, n: u16) -> Option<Self> {
        match suite {
            Suite::Masked65 if n <= 5 => Some(basic(suite, &STOCK_65[find(&STOCK_65, t, n)?])),
            Suite::Masked87 if n <= 5 => Some(basic(suite, &STOCK_87[find(&STOCK_87, t, n)?])),
            Suite::Flags65 => Some(flags_first(suite, &STOCK_65[find(&STOCK_65, t, n)?])),
            Suite::Flags87 => Some(flags_first(suite, &STOCK_87[find(&STOCK_87, t, n)?])),
            Suite::Seeded65 if n > t => Some(flags_first(suite, &STOCK_65[find(&STOCK_65, t, n)?])),
            Suite::Seeded87 if n > t => Some(flags_first(suite, &STOCK_87[find(&STOCK_87, t, n)?])),
            Suite::Gaussian65 => Some(basic(suite, &MASKED_65[find(&MASKED_65, t, n)?])),
            Suite::Gaussian87 => Some(basic(suite, &MASKED_87[find(&MASKED_87, t, n)?])),
            Suite::Estimates65 => Some(with_estimates(suite, &ESTIMATES_65[find(&ESTIMATES_65, t, n)?])),
            Suite::Estimates87 => Some(with_estimates(suite, &ESTIMATES_87[find(&ESTIMATES_87, t, n)?])),
            Suite::Stamped87 => Some(with_columns(suite, &STAMPED_87[find(&STAMPED_87, t, n)?])),
            Suite::Plain87 => Some(with_columns(suite, &PLAIN_87[find(&PLAIN_87, t, n)?])),
            Suite::Open65 => Some(open(&OPEN_65[find(&OPEN_65, t, n)?])),
            Suite::Clear65 => Some(clear(suite, &CLEAR_65[find(&CLEAR_65, t, n)?])),
            Suite::Clear87 => Some(clear(suite, &CLEAR_87[find(&CLEAR_87, t, n)?])),
            Suite::Shaped65 | Suite::ShapedFlags65 => {
                Some(shaped(suite, &SHAPED_65[find(&SHAPED_65, t, n)?]))
            }
            Suite::Shaped87 | Suite::ShapedFlags87 => {
                Some(shaped(suite, &SHAPED_87[find(&SHAPED_87, t, n)?]))
            }
            _ => None,
        }
    }
    /// K, the attempts of a session.
    pub fn attempts(&self) -> usize {
        self.attempts
    }
    /// The shape of its sessions.
    pub fn form(&self) -> Form {
        self.suite.form()
    }
    /// The number of the place that party i reads in a signer set s.
    pub(crate) fn at(&self, s: Parties, i: Party) -> usize {
        sets::place(s, i) % self.places.len()
    }
    /// Z of a place.
    pub(crate) fn z(&self, at: usize) -> u64 {
        64 * self.d * self.d * self.places[at].v
    }
    /// The weight of the piece of c in the integer share of i, for a signer set s that holds i. The signers that hold
    /// a piece split it evenly, but in the open form the least of them takes it whole, and in the clear form its two
    /// least holders, its carriers, split it.
    pub(crate) fn weight(&self, i: Party, s: Parties, c: Parties) -> i32 {
        let holders = s & !c;
        if !sets::has(holders, i) {
            return 0;
        }
        if self.form() == Form::Open {
            return i32::from(sets::place(holders, i) == 0);
        }
        if self.form() == Form::Clear {
            return clear_weight(self.d, sets::size(holders), sets::place(holders, i));
        }
        self.d as i32 / sets::size(holders) as i32
    }
    /// Bits of a padded value: ten for a cell of 1,024, or enough for T carries of ten bits in the open form.
    pub(crate) fn bits(&self) -> u32 {
        if self.form() == Form::Open { u32::BITS - (1023 * u32::from(self.t)).leading_zeros() } else { 10 }
    }
    /// Bytes of one attempt's part of a pad, a padded commitment or a sum.
    pub(crate) fn part_len(&self) -> usize {
        32 * self.bits() as usize * self.level.k
    }
    /// Bytes of an image, and of a masked response.
    pub(crate) fn image_len(&self) -> usize {
        736 * self.level.k
    }
    pub(crate) fn response_len(&self) -> usize {
        736 * self.level.l
    }
    /// Bytes of the digest of a coin.
    pub(crate) fn coin_len(&self) -> usize {
        if self.suite.seeded() { 96 } else { 64 }
    }
    /// Bytes of the identifiers that party j lists in round 3.
    pub(crate) fn ids_len(&self, j: Party) -> usize {
        if self.suite.seeded() {
            return 64 * sets::dealt(self.t, self.n, j).len();
        }
        if self.form() == Form::Open { 64 + IDENTITY } else { 64 * usize::from(self.n - j + 1) }
    }
    /// The keys of 32 bytes before the seeds in a party's box: none, the root, or the root and N - 1 pair keys.
    pub(crate) fn keys(&self) -> usize {
        if self.suite.seeded() {
            0
        } else if self.form() == Form::Open {
            1
        } else {
            usize::from(self.n)
        }
    }
    /// Bytes of the secret in a party's box.
    pub(crate) fn secret_len(&self) -> usize {
        32 * (self.keys() + sets::held(self.t, self.n, 1).len())
    }
    /// Bytes of the public data of a key.
    pub(crate) fn public_len(&self) -> usize {
        96 + self.image_len() * sets::pieces(self.t, self.n).len() + self.all_ids_len(self.n)
    }
    /// Bytes of the identifiers of the parties 1 to n.
    fn all_ids_len(&self, n: u16) -> usize {
        let mut len = 0;
        for j in 1..n + 1 {
            len += self.ids_len(j);
        }
        len
    }
}
