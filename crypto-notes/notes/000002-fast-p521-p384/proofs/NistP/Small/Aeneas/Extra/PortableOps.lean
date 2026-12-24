import NistP.Small.Aeneas.Portable.Ops
/-! # The further runs on the portable machine: jobs and check (not trusted) -/
namespace NistP.Small.Aeneas.Port
open NistP.SmallBase NistP.SmallBase.Trace Dump

def batchJob (D : Dump) (i : Nat) : Job :=
  let (n, g, k) := (D.form.size, D.form.bits / 128, if D.form.bits = 521 then 88 else 96)
  let pairs (x y m h : Nat) : List Item := (List.range m).flatMap fun j => [.element (x + j) 1 (h + 2 * j), .element (y + j) 1 (h + 2 * j + 1)]
  let heads := pairs (32 + 5 * k) (33 + 5 * k + 12 * g) (12 * g) 1000
  let sums (m : Nat) : List Item := (List.range m).flatMap fun j => [.element (32 + j) D.form.entryClass (1000 + 2 * j), .element (32 + k + j) 1 (1000 + 2 * j + 1)]
  let (off, met) : Item × Item := (.element 12 1 30, .element 13 1 31)
  let apart (m : Nat) (before after keeps : List Item) (in1 : Nat) : Job :=
    { before, after, keeps, in0 := 72 * m, in1, strings := (List.range m).map (fun j => (0, 72 * j, 100 + j, n)) ++ [(1, 0, 1, in1)] }
  let ones := both ++ [Item.element 4 1 0, .element 5 1 0]
  match i with
  | 0 => apart 6 [] [.number 0, .number 1] [] 0
  | 1 => apart 6 ([1, 2, 3, 4].map .number) [.number 1, .number 2] [.number 3, .number 4] 16
  | 2 => { before := [], after := both ++ [off, met, Item.element 4 1 0, .element 5 1 0] }
  | 3 => apart (14 * g) (Item.number 3 :: off :: met :: both) (off :: met :: heads) ones 0
  | 7 => { before := [.number 0, .number 1], after := [.digits k], keeps := off :: met :: both ++ Dump.result ++ sums k }
  | 8 => { before := met :: sums k ++ pairs (32 + 2 * k) (32 + 3 * k) k 2000, after := met :: sums k, keeps := off :: both ++ Dump.result }
  | 9 => { before := both ++ Dump.result ++ sums k, after := Dump.result, keeps := off :: met :: both }
  | 10 => { before := [off, met], after := [.number 0, .number 1], keeps := both ++ Dump.result }
  | 11 => { before := [.number 0, .number 1], after := [], out := n, keeps := [.number 1] }
  | _ => { before := met :: both ++ heads, after := met :: (List.range (min k (64 * g - k * (i - 4)))).flatMap fun j => [.element (32 + j) D.form.entryClass 0, .element (32 + k + j) D.form.entryClass 0], keeps := off :: ones ++ heads }

def more (D : Dump) (i : Nat) : Job :=
  let n := D.form.size
  let kept := [Item.number 0, .number 1, .number 2] ++ both ++ scale
  let lift (m : Nat) : Job := let w := 8 * (n / 8 + 1)
    { before := [.number 3], after := [], in0 := w * m, out := 2 * n * m, strings := (List.range m).map fun i => (0, w * i, 60 + i, n + 1) }
  match i with
  | 20 => { before := scale, after := [], comb := some 2, in0 := n, out := 2 * n, secret := true }
  | 21 => { before := [], after := [], comb := some 1, in0 := 8 * n, out := 16 * n, secret := true }
  | 22 => { before := digested, after := [], comb := some 1, in0 := 8 * n, in1 := 8 * n, out := 16 * n, secret := true }
  | i => { (show Job from match i with
    | 23 => { before := both ++ (List.range 7).flatMap D.stash ++ [.number 2], after := D.dealt, keeps := both }
    | 24 => { before := [.number 2], after := [.digits (D.points + 1)], keeps := kept }
    | 25 => { before := both ++ .number 1 :: scale ++ picked D.points, after := .number 3 :: Dump.result, comb := some 2, keeps := kept }
    | 26 => { before := .number 0 :: .number 1 :: Dump.result, after := [.number 3, .number 2] }
    | 38 => lift 1 | 39 => lift 4 | 44 => lift 8 | 45 => lift 16
    | 46 => { before := both ++ Dump.result ++ begun 6 ++ picked D.points, after := .number 2 :: .number 3 :: Dump.result, keeps := [Item.number 0, .number 1] ++ both ++ scale }
    | 97 => { before := [.number 0, .number 1, .number 3], after := .number 3 :: both ++ D.plane, keeps := [Item.number 0, .number 1, .number 2] ++ (List.range 8).flatMap D.stash }
    | 98 => { before := [], after := digested, in0 := 8 * D.stride }
    | i => if 50 ≤ i then batchJob D (i - 50) else
      { before := both ++ D.plane, after := (filled (pieceOf i)).flatMap D.stash, keeps := .number 2 :: both ++ ((List.range 8).filter (!(filled (pieceOf i)).contains ·)).flatMap D.stash }) with strong := true }

/-- The numbers for which a run refuses -/
def watching (D : Dump) (i : Nat) : List (DT × DT) :=
  ((if i = 20 then [loadedFrom 0 0 D.form.size] else []) ++ (inRows i).flatMap fun h => (List.range 8).map fun j => loadedFrom h (D.form.size * j) D.form.size).map (·, .num (D.constant 4))

/-- Run r is what j describes. -/
def shaped (D : Dump) (r : Run) (j : Job) : Bool :=
  let t := D.make 99 j.before j.after j.comb j.in0 j.in1 j.out j.secret
  r.memIn == t.memIn && r.memOut == t.memOut && r.tables == t.tables && r.in0 == j.in0 && r.in1 == j.in1 && r.out == j.out && r.want == t.want &&
    r.given == (D.make 99 j.before [] j.comb 0 0 0 false).given ++ j.strings.flatMap (fun x => bytesGiven ((if x.1 = 0 then t.in0At else t.in1At) + x.2.1 / 8) x.2.2.1 x.2.2.2) &&
    j.strings.all (fun x => x.2.1 % 8 == 0 && x.2.1 + x.2.2.2 ≤ if x.1 = 0 then j.in0 else j.in1) &&
    (r.keeps == j.keeps.flatMap D.cells || !j.secret && r.keeps.all (· < 170)) && (!j.secret || r.secret && j.after.isEmpty && j.keeps.isEmpty)

def moreTree {m : Type → Type} [Monad m] [Alternative m] (look : Atom → m Nat) (back : Nat → m Atom) (D : Dump) (i : Nat) : m (RTree DT) :=
  treeFor look back D (D.run i).prog (more D i) (watching D i)
def moreOk (D : Dump) (i : Nat) (A : Atoms) : Bool := shaped D (D.run i) (more D i) && A.ordered && (moreTree A.look A.back D i).any (fits noNeed [] (Expect.program A.sig D.consts i))

end NistP.Small.Aeneas.Port
