import Refine.Frazil.Statement.Tables
import Refine.SeedEngine.Statement.Bytes
import Rust.Frazil.Funs.TablesLevers
/-! # Shared coins, adders and the deeper tables

The circuits of the levers (D) and (A) in section 12 of specs/frazil.md. Wires are vectors of lanes, and a run has g lanes. No model
of the design outside the ties has these circuits or tables. -/
noncomputable section
namespace Refine.Frazil.Tables
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil
open frazil.tables (Gates Value Terms Table)
open frazil.tables.levers (Deeper Lanes)
open Common (unif)
open _root_.MoulinCores.Circuits (Bit Pick bitAt)

/-! ## Scripts -/
/-- Beside gates: runs of lanes (vector, first lane, count) one after another, an open place, and the product with a public vector. -/
structure Wide (m : Type → Type) (B S : Type) extends Ops m B where
  join : List (B × ℕ × ℕ) → m B
  «open» : B → m S
  times : B → S → m B
/-- Cell j of own row G, and whether the halves of its cell 0 differ in bit i. Past the last row both are 0. -/
def ownAt (T : Deeper) (w G j : ℕ) : ℕ := (nats T.own.val)[2 ^ (w - 2) * G + j]!
def gapAt (T : Deeper) (w i G : ℕ) : Bool := (ownAt T w G 0 ^^^ (nats T.halves.val)[G]!).testBit i
def Split (T : Deeper) (w : ℕ) : Prop := ∃ G < 17, ownAt T w G 0 ≠ (nats T.halves.val)[G]!

section
variable {m : Type → Type} [Monad m] {B S : Type} [Inhabited B] (o : Wide m B S) (g : ℕ)
/-- n_(i + 1) = (n_i + d_i, 0) + (0, d_i), cut to five runs. -/
def counted (zero n d : B) (i : ℕ) : m B := do
  let stay ← o.sum [n, d] false
  let low ← if i < 4 then o.join [(stay, 0, g * (i + 1)), (zero, 0, g)] else pure stay
  o.sum [low, ← o.join [(zero, 0, g), (d, 0, g * min (i + 1) 4)]] false
/-- The counter: d_0 to d_63 from π₁₇, and a run of zeros. -/
def counter (deep : B) : m (List B × B) := do
  let first ← o.join [(deep, 0, g)]
  let zero ← o.sum [first, first] false
  let one ← o.sum [first, first] true
  let r ← (List.range' 1 63).foldlM (init := ([first], ← counted o g zero one first 0)) fun s i => do
    let d ← o.keep [(← o.join (List.replicate (min (i + 1) 5) (deep, g * i, g)), s.2)] none
    (s.1 ++ [d], ·) <$> counted o g zero s.2 d i
  pure (r.1, zero)
/-- T_j, and a bit of coin j in all runs. -/
def takes (d : List B) (zero : B) (j : ℕ) : m B := o.join ((List.range 64).map fun i => if i < j then (zero, 0, g) else (d[i]!, g * j, g))
def lent (j : ℕ) : Value B → m (Value B)
  | .Bits x => .Bits <$> o.join (List.replicate 64 (x, g * j, g))
  | x => pure x
/-- β', or the constant 0 if no bit picks a half. -/
def picked (all pick : List B) : m (Value B) := do
  settle o.toOps (← pick.foldlM (init := .zero) fun (t : Form B) x => (fun y => t.add (.Bits x, y)) <$> function o.toOps all (· = 0))
/-- The form of bit i on the own rows and a last row of zeros, with the term for the other half. -/
def ownBit (T : Deeper) (w : ℕ) (all zeros : List B) (other : Value B) (i : ℕ) : m (Form B) := do
  let t ← bitForm o.toOps all zeros fun G => coeff fun j => (ownAt T w G j).testBit i
  (fun y => t.add (other, y)) <$>
    total o.toOps (((List.range 17).filter fun G => gapAt T w i G != gapAt T w i (G + 1)).map (zeros[·]!)) (gapAt T w i 0)
/-- Shared coins: the forms of the w bits of a magnitude. -/
def shared (T : Deeper) (w : ℕ) (own coins : List B) : m (List (Form B)) := do
  let deep ← (← rows o.toOps (nats T.deep.val) (coins.take (w - 1)) (coins.drop (w - 1))).mapM (settle o.toOps)
  let all ← products o.toOps (own.take (w - 2))
  let zeros ← prefixes o.toOps ((own.drop (w - 2)).take 17)
  let other ← picked o all (own.drop (w + 15))
  let c ← counter o g zeros[16]!
  let taken ← (List.range 5).mapM (takes o g c.1 c.2)
  (List.range w).mapM fun i => do
    (List.range 5).foldlM (init := ← ownBit o T w all zeros other i) fun t j =>
      (fun y => t.add (.Bits taken[j]!, y)) <$> lent o g j (deep.getD i (.Fixed false))

/-- A column: its sum and the forms of its carries. A last adder on two bits has their product as its carry. -/
def column (bits : List B) : m (B × List (Form B)) := do
  let r ← (List.range ((bits.length - 1) / 2)).foldlM (init := (bits[0]!, [])) fun s k => do
    let (b, d) := (bits[2 * k + 1]!, bits[2 * k + 2]!)
    let carry : Form B := ⟨[(← o.sum [s.1, d] false, ← o.sum [b, d] false)], [d], false⟩
    (·, s.2 ++ [carry]) <$> o.sum [s.1, b, d] false
  if bits.length % 2 = 0 then (·, r.2 ++ [⟨[(r.1, bits.getLast!)], [], false⟩]) <$> o.sum [r.1, bits.getLast!] false else pure r
/-- A column with the bit x, which is listed if the list is even: the carries, and the opened sum. -/
def addColumn (bits : List B) (x : B) : m (List B × S) := do
  let r ← column o (if bits.length % 2 = 1 then bits else bits ++ [x])
  let carries ← r.2.mapM (kept o.toOps)
  if bits.length % 2 = 1 then
    let e ← o.open (← o.sum [r.1, x] false)
    (fun y => (carries ++ [y], e)) <$> o.sum [x, ← o.times x e] false
  else (carries, ·) <$> o.open r.1
/-- The columns for the bits x, the pieces by column and the bits up of column 0: the opened bits, and the forms of the top step. -/
def adders (x pieces up : List B) : m (List S × List (Form B)) := do
  let n := pieces.length / x.length
  let r ← x.zipIdx.foldlM (init := (up, [])) fun s y =>
    (fun a => (a.1, s.2 ++ [a.2])) <$> addColumn o ((pieces.drop (n * y.2)).take n ++ s.1) y.1
  let top ← column o r.1
  pure (r.2, ⟨[], [top.1], false⟩ :: top.2)
end

/-! ## Values -/
/-- The bits of a place: its index, its 17 fair bits, and the bit β if there is one. It is deep if all fair bits are 0. -/
def fairOf (w : ℕ) (x : List Bit) : List Bit := (x.drop (w - 2)).take 17
def Deep (w : ℕ) (x : List Bit) : Prop := first (fairOf w x) = 17
/-- The magnitude of a place that reads v if it is deep. -/
def placed (T : Deeper) (w : ℕ) (x : List Bit) (v : ℕ) : ℕ :=
  let (G, j) := (first (fairOf w x), number (x.take (w - 2)))
  if G = 17 then v else if j = 0 ∧ x.drop (w + 15) = [1] then (nats T.halves.val)[G]! else ownAt T w G j
open Classical in
/-- The magnitude of place i of a group. The first five deep places read the coins in turn, and later ones read 0. -/
def inGroup (T : Deeper) (w : ℕ) (x coin : ℕ → List Bit) (i : ℕ) : ℕ :=
  let j := (List.range i).countP fun l => Deep w (x l)
  placed T w (x i) (if j < 5 then atRow (nats T.deep.val) ((coin j).take (w - 1)) ((coin j).drop (w - 1)) else 0)
/-- The sum of some bits as numbers. -/
def ones (l : List Bit) : ℕ := (l.map ZMod.val).sum

/-! ## Readings of the code -/
section
variable {C B S : Type}
def wide (L : Lanes C S B) : Wide (StateT C Result) B S := { calls L.GatesInst with
  join := fun l c => L.join c (slice (l.map fun x => (x.1, ⟨.ofNat _ x.2.1⟩, ⟨.ofNat _ x.2.2⟩)))
  «open» := fun x c => L.open c x
  times := fun x e c => L.times c x e }
/-- A wire is copied as it is. -/
def Copies (L : Lanes C S B) : Prop := ∀ x, L.GatesInst.coremarkerCopyInst.cloneInst.clone x = .ok x
/-- The lengths of the table of a part with w bits and t + 1 rows. -/
structure FitDeeper (T : Deeper) (w t : ℕ) : Prop where
  sizes : 3 ≤ w ∧ 18 ≤ t ∧ T.cells.bits.val + 1 = t
  rows : T.own.val.length = 2 ^ (w - 2) * 17 ∧ T.halves.val.length = 17 ∧ FitRows T.deep.val (w - 1) (t - 17)
  cells : Fit T.cells w
/-- holds c b l v says that lane l of wire b holds the bit v in the state c, and shows the same of a public vector. Each call that returns
keeps all earlier values, and gives its value in each lane in which its inputs hold values. There is no invariant, and no call is left out but those of last,
which these circuits do not make.
The crate's builder also returns on calls that break its rules, such as a kept place with no product and no linear part, or a sum of wires
with unequal counts, and marks the program as refused. So it can meet this only if holds gives values in a refused program too. If holds
reads such a program as holding all values, the claims say nothing of it. -/
structure InLanes (L : Lanes C S B) (holds : C → B → ℕ → Bit → Prop) (shows : C → S → ℕ → Bit → Prop) (Keeps : C → C → Prop) : Prop where
  keeps : ∀ c c', Keeps c c' ↔ (∀ b l v, holds c b l v → holds c' b l v) ∧ ∀ e l v, shows c e l v → shows c' e l v
  sum : ∀ c (x : Slice B) one r, L.GatesInst.sum c x one = .ok r → Keeps c r.2 ∧
    ∀ l v, List.Forall₂ (holds c · l) x.val v → holds r.2 r.1 l (v.sum + bit one)
  keep : ∀ c (p : alloc.vec.Vec (B × B)) x r, L.GatesInst.keep c p x = .ok r → Keeps c r.2 ∧ ∀ l (v : List (Bit × Bit)) y,
    List.Forall₂ (fun a b => holds c a.1 l b.1 ∧ holds c a.2 l b.2) p.val v → Option.Rel (holds c · l) x y →
    holds r.2 r.1 l ((v.map fun a => a.1 * a.2).sum + y.getD 0)
  join : ∀ c (x : Slice (B × Usize × Usize)) r, L.join c x = .ok r → Keeps c r.2 ∧ ∀ k, ∀ y ∈ x.val[k]?, ∀ i < y.2.2.val, ∀ v,
    holds c y.1 (y.2.1.val + i) v → holds r.2 r.1 (((x.val.take k).map (·.2.2.val)).sum + i) v
  «open» : ∀ c x r, L.open c x = .ok r → Keeps c r.2 ∧ ∀ l v, holds c x l v → shows r.2 r.1 l v
  times : ∀ c x e r, L.times c x e = .ok r → Keeps c r.2 ∧ ∀ l v u, holds c x l v → shows c e l u → holds r.2 r.1 l (v * u)
end

/-! ## Claims -/
open Classical in
/-- **The code makes the calls of the scripts,** for under 2^32 lanes in a run and under 2^16 wires in a list. The forms of shared coins have no
constant, and adders give one opened bit for each column. -/
def LeverScripts : Prop := SeedEngine.Words64 → ∀ (C B S : Type) [Inhabited B] (L : Lanes C S B) (c : C),
  (∀ T w t, FitDeeper T w t → Deeper.width T ⦃ r => r.val = w ⦄ ∧ Deeper.split T ⦃ r => (r = true ↔ Split T w) ⦄ ∧
    Deeper.own_bits T ⦃ r => r.val = w + 15 + if Split T w then 1 else 0 ⦄ ∧ Deeper.coin_bits T ⦃ r => r.val = w + t - 18 ⦄ ∧
    ∀ (own coins : Slice B) (g : Usize), w + 15 ≤ own.val.length → own.val.length < 2 ^ 16 → coins.val.length = w + t - 18 → g.val < 2 ^ 32 →
      let code := tables.levers.shared L c T (own, coins) g
      Runs code (·.val.map form) (shared (wide L) g.val T w own.val coins.val c) ∧
        ∀ r, code = .ok r → r.1.val.length = w ∧ ∀ x ∈ r.1.val, x.one = false) ∧
  (∀ l : alloc.vec.Vec (Terms B), l.val.length < 2 ^ 16 →
    (∀ x ∈ l.val, x.linear.val.length < 2 ^ 30 ∧ (x.one = true → x.products.val ≠ [] ∨ x.linear.val ≠ [])) →
    Runs (tables.levers.kept L.GatesInst c l) (·.val) ((l.val.map form).mapM (kept (calls L.GatesInst)) c)) ∧
  ∀ (x pieces : Slice B) (up : alloc.vec.Vec B) n, Copies L → x.val ≠ [] → 0 < n → pieces.val.length = n * x.val.length →
    pieces.val.length + up.val.length < 2 ^ 16 → let code := tables.levers.adders L c x pieces up
    Runs code (fun r => (r.1.val, r.2.val.map form)) (adders (wide L) x.val pieces.val up.val c) ∧
      ∀ r, code = .ok r → r.1.1.val.length = x.val.length

/-- **The outputs have the values of section 12,** where the calls return, on lanes that compute. In group k of g, place i lies in lane
g i + k and coin j in lane g j + k. The opened bits with the sum and the carries of the top step add up to x, all pieces and the bits up. -/
def LeverValues : Prop := SeedEngine.Words64 → ∀ (C B S : Type) (L : Lanes C S B) holds shows Keeps, InLanes L holds shows Keeps → ∀ c : C,
  (∀ T w t (own coins : Slice B) (g : Usize) r, FitDeeper T w t → (own.val.length = w + 15 ∧ ¬ Split T w ∨ own.val.length = w + 16) →
    coins.val.length = w + t - 18 → g.val < 2 ^ 32 → tables.levers.shared L c T (own, coins) g = .ok r → Keeps c r.2 ∧
    ∀ k < g.val, ∀ x coin : ℕ → List Bit, (∀ i < 64, List.Forall₂ (holds c · (g.val * i + k)) own.val (x i)) →
      (∀ j < 5, List.Forall₂ (holds c · (g.val * j + k)) coins.val (coin j)) → ∀ i < 64,
      List.Forall₂ (Worth (holds r.2 · (g.val * i + k))) r.1.val ((List.range w).map (bitAt (inGroup T w x coin i)))) ∧
  ∀ (x pieces : Slice B) (up : alloc.vec.Vec B) n r, Copies L → x.val ≠ [] → 0 < n → pieces.val.length = n * x.val.length →
    pieces.val.length + up.val.length < 2 ^ 16 → tables.levers.adders L c x pieces up = .ok r → Keeps c r.2 ∧
    ∀ l u v y, List.Forall₂ (holds c · l) x.val u → List.Forall₂ (holds c · l) pieces.val v → List.Forall₂ (holds c · l) up.val y →
      ∃ e sum carries, List.Forall₂ (shows r.2 · l) r.1.1.val e ∧ List.Forall₂ (Worth (holds r.2 · l)) r.1.2.val (sum :: carries) ∧
        number e + 2 ^ u.length * (sum.val + 2 * ones carries) = number u + (v.mapIdx fun i b => 2 ^ (i / n) * b.val).sum + ones y

/-- The magnitude of a place on fair bits, with a coin of its own. -/
def deepLaw (T : Deeper) (w t : ℕ) : PMF ℕ := do
  let ω ← unif (Pick (w - 2) 17); let β ← unif Bit; let v ← rowLaw T.deep.val (w - 1) (t - 17)
  pure (placed T w (.ofFn ω.1 ++ .ofFn ω.2 ++ [β]) v)
/-- **The deeper tables** have their shapes for t = 52 and 64, magnitudes under 2^w, and the masses of their alias tables. Rows 3 and 2 share
them. No claim says which law these masses have, and a test compares the tables with those of vectors/levers.py. -/
def DeeperLaws : Prop := ∀ row half, tables.levers.tables row half ⦃ D => ∀ a < 2, ∀ T ∈ D.val[a]?, let (w, t) := (4 + a, 52 + 12 * a)
  FitDeeper T w t ∧ other T.cells 0 = 0 ∧ (∀ j < 2 ^ w, threshold T.cells j < 2 ^ (t - 1)) ∧
    (∀ x ∈ T.own.val ++ T.halves.val ++ T.deep.val, x.val < 2 ^ w) ∧ deepLaw T w t = cellLaw T.cells w ⦄

/-- **A place is a magnitude with its sign.** Let m lie under 2^w, and let x hold the bits of m, each plus s. Squares give 2m + 1 or its
negative under (H). Adders start from x with 1 + s above it, and give m or -m with the carry s, and 2m + 1 or its negative without it. Bits in the
clear are lanes that compute, and all five calls return on them. -/
def Signs : Prop := (∀ (w m : ℕ) (s : Bit), m < 2 ^ w → let x : ℤ := number ((List.range w).map fun i => bitAt m i + s)
    let σ : ℤ := 1 - 2 * s.val; let top : ℤ := 2 ^ w * (1 + s).val
    2 * x - 2 ^ (w + 1) * s.val + 1 = σ * (2 * m + 1) ∧ x + top + s.val - 2 ^ w = σ * m ∧ 2 * (x + top - 2 ^ w) + 1 = σ * (2 * m + 1)) ∧
  ∃ L : Lanes Unit (ℕ → Bit) (ℕ → Bit), Copies L ∧ InLanes L (fun _ b l v => b l = v) (fun _ b l v => b l = v) (fun _ _ => True) ∧
    ∀ x e l one p y j, (∃ r, L.GatesInst.sum () l one = .ok r) ∧ (∃ r, L.GatesInst.keep () p y = .ok r) ∧ (∃ r, L.join () j = .ok r) ∧
      (∃ r, L.open () x = .ok r) ∧ ∃ r, L.times () x e = .ok r

end Refine.Frazil.Tables
