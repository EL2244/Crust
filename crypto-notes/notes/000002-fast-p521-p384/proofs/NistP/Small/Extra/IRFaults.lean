import NistP.Small.Extra.IR.CrateMulx384
import NistP.Small.Extra.CrateWatch
import NistP.Small.Extra.Extend
import NistP.Kernel.Written
/-! # Controls: faults put into the lowered text of fastp_extend and of the crate's further calls -/
namespace NistP.Small.Extra.IR
open Isa NistP.Edge NistP.Edge.Sym Text CrateMulx384
set_option maxRecDepth 100000

/-- The text with b for the first a behind f -/
def seeded (text f a b : String) : Option String := match text.splitOn f with
  | u :: v@(_ :: _) => match (f.intercalate v).splitOn a with
    | s :: r@(_ :: _) => some (u ++ f ++ s ++ b ++ a.intercalate r)
    | _ => none
  | _ => none
def head (f : String) := s!"define internal noundef zeroext i1 @\"<fastp::curve::public::Extra<48>>::{f}\""
def writes (P : Program) (u : ℕ → Sum) (l : List Atom) : Bool := P.funcs.isEmpty || runWays P rules [] (u l.dropLast.length) [[[]]] (fun _ => ()) (exactly l)

-- Each check passes if the edit does not apply or the text is not read, so that no fault is refused for that.
def extending (a b : String) : Bool := (seeded Watch.x86 "i32 @fastp_extend(" a b).all fun t =>
  writes (extendIR C384.heads t "mulx384" (Text.Mulx384.dump 2) (Text.Mulx384.head 2) 35 2) extends' (extended (Text.Mulx384.dump 2) (Text.Mulx384.head 2))
def making (a b : String) : Bool := (seeded Rust.x86 "void @\"<fastp::curve::Curve<48>>::extend\"(ptr dead" a b).all fun t =>
  writes (CrateMulx384.extender programRoom extra.1.length extra.2.length t) extendingCrate (wanted extra setAt)
def answered (a n : ℕ) (f old new : String) : Bool := (seeded Rust.x86 (head f) old new).all fun t =>
  let all := C384.T ++ (Text.Mulx384.parts' ++ [Rust.Sum.code.sum]).map some
  let (D, r, ms, inl) := (at' 2 n, all.length, keyed Rust.Mulx384.lanes, Word.pickTable Rust.Mulx384.inlined all 0)
  let G := form D a n
  let P := text 2 a n (lowered := t)
  let tree (look) (S) (e) := BT.of look ((trees D.consts a n).tree e (Expect.lift (Expect.cap S)))
  P.funcs.isEmpty || passes (Text.survey [.mk (hunting a n) (context {} Text.Mulx384.le ms .nil (keyed (infos D G.runs r)) .nil) (·.ok inl 4 ms) (given D a n)
    (pathEnv P rules ((Rust.Mulx384.js.map (·.sum) ++ outsides D G.runs r).filter (CrateMulx384.taken a)) G.entry) G.entry fun look S =>
      (ways (tree look S true) (tree look S false).paths, lastAims (tree look S false).paths (aims G.bytes (bitsAny look (Expect.fine S) 0) false (secrets a) (tree look S true) (tree look S false)))])
def watching (i : ℕ) (f old new : String) : Bool := (seeded Rust.x86 (head f) old new).all fun t =>
  let x := Watch.crateCases.getD i (0, 0, 0, .kept, false)
  let P := Watch.crateProgram { Rust.mulx384 with lowered := t } t extra setAt x
  P.funcs.isEmpty || Step.accepts P (Watch.jobs Text.Mulx384.dump x P)
def drain := "  call void @\"fastp::arch::drain\"()\n"

#control unchanged : (!(text 2 8 0).funcs.isEmpty && extending "ret" "ret" && making "8200" "8200" && answered 6 0 "multiply" drain drain && answered 8 0 "public_keys8" drain drain && answered 9 32 "sign8" drain drain &&
  watching 0 "multiply" drain drain && watching 3 "public_keys8" drain drain && watching 4 "sign8" drain drain) = true
#control wrong_extra : [extending "i32 noundef 0, i32 noundef 170," "i32 noundef 0, i32 noundef 171,", extending "ptr noundef %q, i32 noundef 17, i32 noundef 0)" "ptr noundef %q, i32 noundef 18, i32 noundef 0)",
  extending "store i32 32, ptr %next" "store i32 33, ptr %next", extending "store i32 11, ptr %offset25" "store i32 12, ptr %offset25",
  making "i64 noundef 767" "i64 noundef 768", making "%words.1, 8200" "%words.1, 8201", making "store i64 %_57, ptr" "store i64 8200, ptr"].any id = false
#control wrong_answers : [answered 6 0 "multiply" "%self, i64 noundef 0," "%self, i64 noundef 1,", answered 6 0 "multiply" "%c, i64 noundef 14," "%c, i64 noundef 13,",
  answered 8 0 "public_keys8" "%self, i64 noundef 5," "%self, i64 noundef 6,", answered 9 32 "sign8" "store ptr %d," "store ptr %k,", answered 9 32 "sign8" "store ptr %digests.0," "store ptr %k,",
  answered 6 0 "multiply" "store i8 0, ptr %_0.i" "store i8 1, ptr %_0.i"].any id = false
#control watched : [watching 0 "multiply" drain "", watching 3 "public_keys8" drain "", watching 4 "sign8" drain "", watching 4 "sign8" ("store i64 %7, ptr %4, align 8\n" ++ drain) "store i64 %7, ptr %4, align 8\n",
  watching 3 "public_keys8" drain (drain ++ "  %byte = load i8, ptr %d, align 1\n  %odd = udiv i8 %byte, 3\n")].any id = false

end NistP.Small.Extra.IR
