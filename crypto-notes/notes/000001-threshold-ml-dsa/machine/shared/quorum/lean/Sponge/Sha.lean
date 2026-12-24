import Kem.Code
/-! The hash function of ML-KEM on oracles, in the place of kem_sha. -/
namespace Threshold.KCode.Ora
open Threshold.Lang Threshold.Lang.Notation

/-- SHA3-256 (t = 0) and SHA3-512 (t = 1). -/
proc kem_ask (out : mut u8[]) (a b : u8[]) (t : pub u8) {
  local st : u8[169];
  st[168] := t;
  xof shake128 out (st, a, b);
}
/-- Other rates and suffixes, and long inputs of SHAKE128, fault. The first call touches out, a and b before st exists. -/
proc kem_sha (out : mut u8[]) (a b : u8[]) (rate d : pub u64) {
  let p : pub u64 := 0;
  if rate == 168 && d == 31 && len(a) < 168 && len(b) < 168 -% len(a) { xof shake128 out (a, b); } else {
    if rate == 136 && d == 31 { xof shake256 out (a, b); } else {
      if rate == 136 && d == 6 { xof shake256 out (a, b); kem_ask(out, a, b, 0); } else {
        if rate == 72 && d == 6 { xof shake256 out (a, b); kem_ask(out, a, b, 1); } else { p := p / p; }
      }
    }
  }
}
/-- All calls of kem_sha go to the oracles. -/
def asks : Stmt → Stmt
  | .seq x y => .seq (asks x) (asks y)
  | .ite c x y => .ite c (asks x) (asks y)
  | .for i lo hi x => .for i lo hi (asks x)
  | .call h x res y args arrs =>
    if h.name = "kem_sha" then .call kem_sha.head kem_sha.body res y args arrs else .call h (asks x) res y args arrs
  | c => c
def asking (p : Proc) : Proc := if p.head.name = "kem_sha" then kem_sha else { p with body := asks p.body }
end Threshold.KCode.Ora
