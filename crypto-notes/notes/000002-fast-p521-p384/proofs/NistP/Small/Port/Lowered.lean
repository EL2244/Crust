/-! # The crate as lower.py gives it without overflow checks: for x86-64 and AArch64, and for x86-64 without the feature asm -/
namespace NistP.Small.Port

def lowered : String → String
  | "x86" => include_str "x86.ll"
  | "a64" => include_str "a64.ll"
  | _ => include_str "plain.ll"

end NistP.Small.Port
