import NistP.Small.Check.ExtraText
/-! # verify_even and check_claim as text: the calls, their inputs and shorten (part of the statements), and further units -/
namespace NistP.Small.Extra
open Isa NistP.Edge NistP.Edge.Sym Text

/-- The two top bits of nine words -/
def topBits (p : Code) : Code := .bin .shr ⟨64, false, true⟩ (.load 8 (.step 8 ⟨32, true, false⟩ p (.num 8))) (.num 62)
/-- bad if u[0] or u[1] has one of them, else a call of f -/
def unlessLarge (bad : Code) (f : String) : Func :=
  ⟨3, 3, .ite (topBits (.get 0)) bad (.ite (.call (.fn "large") (.arg (.step 72 ⟨32, true, false⟩ (.get 0) (.num 1)) .nil)) bad (.ret (.call (.fn f) (.arg (.get 0) (.arg (.get 1) (.arg (.get 2) .nil))))))⟩
/-- P with three more functions, which it does not call: a copy of shorten, `total`, which leaves large numbers as they are, and the test for them -/
def helped (P : Program) : Program :=
  ⟨("total", unlessLarge .unset "shorten") :: ("large", ⟨1, 1, .ret (topBits (.get 0))⟩) :: ((P.funcs.lookup "curve.c:shorten").toList.map ("shorten", ·) ++ P.funcs), P.data⟩
/-- The program of the checks, in which shorten is stuck on large numbers and else calls `total`.  What ends here ends without this change (`asserted`). -/
def asserting (P : Program) : Program := ⟨("curve.c:shorten", unlessLarge .stop "total") :: (helped P).funcs, P.data⟩
/-- shorten on its two arrays of 18 words, with this h -/
def shortSum (h id : Nat) : Sum := ⟨"total", [.arr 0 true true, .arr 1 true true, .num h], [⟨8, 144, true⟩, ⟨8, 144, true⟩], false, false, id, none⟩
/-- From (n, 0) and (k, 1), the second pair is what the ideal calls short of k. -/
def shortLane (n : Nat) : Lane := ⟨"short", [.data 0 (List.range' 9 9)], [.data 0 (List.range' 9 9) 0, .data 0 (List.range' 27 9) 1],
  ((List.range 9).map fun i => (i, .ofNat 64 (n / 2 ^ (64 * i)))) ++ (List.range' 18 18).map fun i => (i, if i = 27 then 1 else 0)⟩

/-- 12 verify_even with a digest of n bytes, its strings as for verify; 13 check_claim, with s and h in the places of r and s, and R behind the tables -/
def claimForm (D : Dump) (a n : Nat) : Form :=
  let s := D.form.size
  let at' := 72 + D.words 0
  let both := [97, 23, 25, 26, 27, 28, 10, 6, 11]
  if a = 12 then ⟨s!"call12_{n}", s!"fastp_verify_even(&c, &e, &w, point, digest, {n}u, signature)", [("point", 2 * s, [(0, 27, s), (s, 36, s)]), ("digest", n, [(0, 18, n)]), ("signature", 2 * s, [(0, 45, s), (s, 54, s)])],
    "own", 0, 0, D.words 0, 0, both ++ [3, 38, 8, 13, 14, 7, 100 + n] ++ (if D.windows = 0 then [] else [24]) ++ if D.has 3 || D.has 6 then [15, 16, 18] else []⟩
  else ⟨"call13", "fastp_check_claim(&c, &e, &w, claim)", [("claim", 6 * s, [(0, 27, s), (s, 36, s), (2 * s, at', s), (3 * s, at' + 9, s), (4 * s, 45, s), (5 * s, 54, s)])], "own", 0, 0, D.words 0, 18, both ++ [24, 46]⟩

def claimGiven (D : Dump) (a n : Nat) : List Given :=
  ([2, 3, 4, 5, 6].flatMap fun h => Dump.bytesGiven (9 * h) h (if h = 2 then n else D.form.size)) ++
    (if a = 12 then [] else [0, 1].flatMap fun j => Dump.bytesGiven (72 + D.words 0 + 9 * j) (62 + j) D.form.size) ++ Seam.publicGiven D (fun _ => 72) 1

/-! Units -/

def bitFn (w lo : Nat) : Fn := ⟨9, [.cat [⟨.n w, lo, 1⟩]], [.n 9]⟩
def halfFn : Fn := ⟨9, (List.range 9).map fun i => .cat (⟨.n i, 1, 63⟩ :: if i < 8 then [⟨.n (i + 1), 0, 1⟩] else []), (List.range' 9 9).map .n⟩
def upFn (k : Nat) : Fn := ⟨9, (List.range 9).map fun i => let (w, r) := (k / 64, k % 64)
  .cat ((if r = 0 then [] else if i ≤ w then [⟨.c 0, 0, r⟩] else [⟨.n (i - w - 1), 64 - r, r⟩]) ++ [⟨if i < w then .c 0 else .n (i - w), 0, 64 - r⟩]), (List.range' 9 9).map .n⟩
def sameFn' (L : Nat) : Fn := ⟨L, [], (List.range L).map .n⟩
def largeFn : Fn := ⟨9, [.cat [⟨.n 8, 62, 2⟩]], [.n 9]⟩
def ours (h L : Nat) : List Fn := [bitFn 0 0, bitFn 8 63, halfFn, upFn h, sameFn' L, sameFn' L, largeFn]
def ourJobs (h a : Nat) : List Job := ⟨parseJob (a + 6) ["large", "i9", "ret"], []⟩ :: ["curve.c:odd i9 ret", "curve.c:negative i9 ret", "curve.c:shift_right x9 #1", s!"curve.c:shift_left o9 i9 #{h}"].zipIdx.map fun x => ⟨parseJob (a + x.2) (x.1.splitOn " "), []⟩
def veiling (L c : Nat) : Lane := ⟨"table", [.elem c (List.range L)], [.elem c (List.range L) (.cast 0)], []⟩
def ourLanes (h L : Nat) (c : Nat × Nat) (a : Nat) : List (Nat × Nat × List Lane) :=
  let all := List.range 9
  let bit (name : String) (l : List Arg) : Lane := ⟨name, .data 0 all :: l, [.data 0 [0] 0, .fields 0 [(32, 0)]], []⟩
  [(a, 1, [bit "odd" []]), (a + 1, 1, [bit "shift" [.const 575]]), (a + 2, 9, [⟨"shift", [.data 0 all, .const 1], [.data 0 all 0], []⟩]), (a + 3, 9, [⟨"up", [.data 0 all, .const h], [.data 0 all 0], []⟩]), (a + 4, L, [veiling L c.1]), (a + 5, L, [veiling L c.2]),
    (a + 6, 1, [⟨"shift", [.data 0 all, .const 574], [.data 0 [0] 0], []⟩])]
/-- The classes of the coordinates that ON_CURVE leaves -/
def entered (D : Dump) : Nat × Nat := let c (j : Nat) := match (D.wantOf 97)[j]? with | some (.elem c _) => c | _ => 0; (c 4, c 5)

end NistP.Small.Extra
