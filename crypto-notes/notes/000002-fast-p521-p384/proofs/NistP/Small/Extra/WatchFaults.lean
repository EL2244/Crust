import NistP.Small.Extra.Watch
import NistP.Small.Text.Mulx384
import NistP.Kernel.Written
/-! # Controls: faults put into the lowered text of multiply, public_keys8 and sign8 -/
namespace NistP.Small.Extra.Watch

/-- The text does not have a behind f, or the check passes with b in its place. -/
def seeded (i : ℕ) (f a b : String) : Bool :=
  let x := (cases 384 [2]).getD i (0, 0, 0, .kept, false)
  match x86.splitOn f with
  | [u, v] => match v.splitOn a with
    | s :: t :: r => let P := program Text.C384.heads Text.Mulx384.head (u ++ f ++ s ++ b ++ a.intercalate (t :: r)) "mulx384" Text.Mulx384.dump x; Step.accepts P (jobs Text.Mulx384.dump x P)
    | _ => true
  | _ => true
def drain := "  call void @drain()\n"

#control unchanged : [0, 4, 5].all (fun i => seeded i "i32 @fastp_sign8(" drain drain) = true
/-- refused are a drain left out (at each of four places), no clearing after a point that is refused, keys in the place of digests or of the output, a branch on a key, and another status than the run's. -/
#control refused : [seeded 0 "i32 @fastp_multiply(" drain "", seeded 4 "i32 @fastp_public_keys8(" drain "", seeded 5 "i32 @fastp_sign8(" drain "", seeded 5 "ptr noundef %digests, ptr noundef null, ptr noundef null)\n" drain "",
    seeded 0 "i32 @fastp_multiply(" "  call void @clear(ptr noundef %call, ptr noundef %call1)\n" "",
    seeded 5 "i32 @fastp_sign8(" "ptr noundef %d, ptr noundef %k, ptr noundef %signatures)\n" "ptr noundef %d, ptr noundef %k, ptr noundef %k)\n",
    seeded 4 "i32 @fastp_public_keys8(" drain (drain ++ "  %byte = load i8, ptr %d, align 1\n  %odd = udiv i8 %byte, 3\n"),
    seeded 4 "i32 @fastp_public_keys8(" "ptr noundef %d, ptr noundef null, ptr noundef %points)" "ptr noundef %d, ptr noundef null, ptr noundef %d)",
    seeded 5 "i32 @fastp_sign8(" "[ %call42, " "[ 0, ", seeded 4 "i32 @fastp_public_keys8(" "[ %call7, " "[ 0, "].all (!·) = true

end NistP.Small.Extra.Watch
