mod reference; use reference::*;
use prover::{block::*, circuit::*, field::*, hash::*, prove::*, verify::*, wide::*};
const S12: &str = "12,106,1,0,0,1,32,7,9,24,2,4,7,12,1,4,5,6,0/5,50,2@1"; const S13: &str = "13,106,1,0,0,1,48,7,10,19,2,4,7,12,1,4,5,6,0/5,62,2@1";
include!("reference/cases.rs");
