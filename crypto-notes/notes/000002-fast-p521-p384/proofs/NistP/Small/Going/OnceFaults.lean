import NistP.Small.Clang.Lowered
import NistP.Kernel.Written
/-! # Control: `Watch.opening` opens the secrets at each success of usable or usable_by, so a call on secrets has to make one call of it -/
namespace NistP.Small.Watch

def times (t x : String) : Nat := (t.splitOn x).length - 1
/-- usable is named by usable_by, and one of the two by functions of fastp.h, once each and in the entry block, which LLVM enters once; of these, only verify_prepared names another. -/
def usableOnce (t : String) : Bool := ((t.splitOn "\ndefine ").drop 1).all fun d =>
  let (top, body) := ((d.splitOn "\n").headD "", "\n".intercalate (((d.splitOn "\n}").headD "").splitOn "\n").tail)
  let entry := "\n".intercalate ((body.splitOn "\n").takeWhile fun l => !l.startsWith "  br " && !l.startsWith "  switch ")
  let api := ["public_key", "ecdh", "sign", "ecdh_prepared", "prepare_peer", "prepare_key", "verify", "verify_prepared"].map (s!"@fastp_{·}(")
  times body "@usable" == times entry "@usable" && times body "@usable" == (("@usable_by(" :: api).any (times top · == 1)).toNat &&
    (times top "@fastp_verify_prepared(" == 1 || api.all fun f => times body (f.dropEnd 1).toString == 0)

#control usable_once : (usableOnce Clang.x86 && usableOnce Clang.a64 &&
  !usableOnce (Clang.x86.replace "ptr noundef %signature)\n  br label %cleanup" "ptr noundef %signature)\n  %g9 = call ptr @usable(ptr %storage)\n  br label %cleanup")) = true

end NistP.Small.Watch
