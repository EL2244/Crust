import Gyre.Async.Quantum.Proof.Attackers.LazyRealTest
open Gyre.Async.Hashed Common Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Lazy.RealD
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Ctx Classical
open Gyre.Async.Hashed hiding Call Adv Inputs
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type}
variable {D : ((i : ι) → X i) → Digs ℕ (V L)} {ok : Sd L → Prop} {c : C L} {o : ((i : ι) → X i) → C L} {u w μ₀ μ n : ℕ}
  {s : Sd L}
def dealt (c d : C L) (s : Sd L) (i : ℕ) (prev : List Shape) (N : List ℕ) (keys : List (List (V L))) (sh : Share (V L)) :
    (ℕ → List (V L)) × (Val → V L) × (ℕ → Val → V L) :=
  (fun l => if l ∈ s.members then (tab c d).mkItem s i prev N keys sh l else [],
    cut c s prev ((tab c d).dealTot s i prev N keys sh), fun y => cut c s prev fun v => (tab c d).dealPt s i prev N keys sh v y)
def headerOn (D : Digs ℕ (V L)) (c d : C L) (s : Sd L) (i : ℕ) (prev : List Shape) (N : List ℕ) (keys : List (List (V L)))
    (z : (ℕ → List (V L)) × (Val → V L) × (ℕ → Val → V L)) : Header ℕ (V L) :=
  let ro := s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then rootOn D s (prev.length + 1) i l
    (c.mkRoot s i prev N l (keyOf keys l) (z.1 l)) else []
  let roots := ro ++ [Hashed.root s (prev.length + 1) i (sumName c s i prev N) (tree D (Plan.lg s.m) (totalDigs D (s.members.map fun l =>
    if l = i ∨ c.itemVals s i prev N l = [] then totLeaf s (prev.length + 1) i 0 [] else
      totLeaf s (prev.length + 1) i l (c.total (d.colW s i prev N ro) s prev (c.itemAt s i prev N l (z.1 l))))))]
  let ms := d.masked s i prev N roots z.2.1
  ⟨prev, N, roots, ms, ((List.range 3).map fun k => (List.range (s.f + 1)).map fun y =>
    (d.forms s i prev N roots ms k).ev (z.2.2 y)) ++
      [(List.range (s.f + 1)).map fun y => weighted (d.coefW s i prev N roots) (c.total (d.colW s i prev N ro) s prev (z.2.2 y))]⟩
theorem total_congr {prev W} {x y : Val → V L} (h : ∀ v ∈ c.layout s prev, x v = y v) :
    c.total W s prev x = c.total W s prev y := by unfold Ctx.total; rw [colVals_congr h]
theorem totals_eq (d : C L) (W i prev N keys sh) : totals (tab c d) W s i prev N keys sh = s.members.map fun l =>
    if l = i ∨ c.itemVals s i prev N l = [] then totLeaf s (prev.length + 1) i 0 [] else totLeaf s (prev.length + 1) i l
      (c.total W s prev (c.itemAt s i prev N l ((dealt c d s i prev N keys sh).1 l))) :=
  List.map_congr_left fun l hl => by simp only [dealt, if_pos hl]; rfl
variable (hD : RdD D) (hR : Rds ok c μ₀ μ o) (hz : Sized c u w s)
include hR
theorem header_eq (D : Digs ℕ (V L)) (t i prev N keys sh) : header D (tab c (o t)) s i prev N keys sh =
    headerOn D c (o t) s i prev N keys (dealt c (o t) s i prev N keys sh) := by
  have e1 : (s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then rootOn D s (prev.length + 1) i l
      ((tab c (o t)).mkRoot s i prev N l (keyOf keys l) ((tab c (o t)).mkItem s i prev N keys sh l)) else []) =
      s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then rootOn D s (prev.length + 1) i l
        (c.mkRoot s i prev N l (keyOf keys l) ((dealt c (o t) s i prev N keys sh).1 l)) else [] :=
    List.map_congr_left fun l _ => by
      split
      · rename_i h; simp only [dealt, if_pos h.1]; rfl
      · rfl
  have e2 (ro) : (tab c (o t)).masked s i prev N ro ((tab c (o t)).dealTot s i prev N keys sh) =
      (o t).masked s i prev N ro (dealt c (o t) s i prev N keys sh).2.1 := hR.maskedDealt t _ _ _ _ _ _ _ (cut_eq _)
  have e3 (ro ms k y) : ((tab c (o t)).forms s i prev N ro ms k).ev (fun v => (tab c (o t)).dealPt s i prev N keys sh v y) =
      ((o t).forms s i prev N ro ms k).ev ((dealt c (o t) s i prev N keys sh).2.2 y) :=
    congrArg (· + _) (hR.formsDealt t _ _ _ _ _ _ _ _ _ (cut_eq _))
  have e4 (W y) : (tab c (o t)).total W s prev (fun v => (tab c (o t)).dealPt s i prev N keys sh v y) =
      c.total W s prev ((dealt c (o t) s i prev N keys sh).2.2 y) :=
    total_congr (c := c) fun v hv => cut_eq (fun v => (tab c (o t)).dealPt s i prev N keys sh v y) v (List.mem_cons_of_mem _ hv)
  unfold header headerOn
  simp only [e1, e2, e3, e4, totals_eq]
  rfl
include hz
theorem rd_dealt (i prev) {N : List ℕ} (hN : N.length ≤ 63) (keys sh) :
    Rd (192 * u) fun t => dealt c (o t) s i prev N keys sh := by
  have := Rd.list (L := nextOut s i N :: N ++ s.members) (k := 192) (g := fun t => dealt c (o t) s i prev N keys sh)
    (f := fun t l => cut c s prev fun v => (tab c (o t)).strPt s i prev keys v l)
    (fun l _ => rd_stream hR hz (prev.length + 1) i l ((keyOf keys l).headD 0) prev fun _ _ e => cut_congr e)
    (by have := members_le hz.n; simp; omega) fun t t' e => ?_
  · exact this
  have a (v) (hv : v ∈ vals c s prev) (l) (hl : l ∈ nextOut s i N :: N ++ s.members) :
      (tab c (o t)).strPt s i prev keys v l = (tab c (o t')).strPt s i prev keys v l := by
    simpa only [cut, if_pos hv] using congrFun (e l hl) v
  have fr (v) (hv : v ∈ vals c s prev) (y) :
      (tab c (o t)).freePt s i prev N keys v y = (tab c (o t')).freePt s i prev N keys v y :=
    congrFun (interp_congr c.I fun l hl => a v hv l (by
      unfold strPositions at hl; split at hl <;> simp at hl ⊢ <;> tauto)) y
  have tt (v) (hv : v ∈ vals c s prev) :
      (tab c (o t)).dealTot s i prev N keys sh v = (tab c (o t')).dealTot s i prev N keys sh v := by
    cases v <;> first | rfl | exact fr _ hv 0
  have pt (v) (hv : v ∈ vals c s prev) (y) :
      (tab c (o t)).dealPt s i prev N keys sh v y = (tab c (o t')).dealPt s i prev N keys sh v y := by
    unfold Ctx.dealPt
    split
    · exact fr v hv y
    · refine congrFun (interp_congr c.I fun l hl => ?_) y
      split
      · exact tt v hv
      · exact a v hv l (by simp at hl ⊢; tauto)
  refine Prod.ext (funext fun l => ?_) (Prod.ext (cut_congr tt) (funext fun y => cut_congr fun v hv => pt v hv y))
  simp only [dealt]
  split
  · rename_i hl
    refine List.map_congr_left fun v hv => ?_
    have m : v ∈ vals c s prev := List.mem_cons_of_mem _ (List.mem_filter.1 hv).1
    rw [pt v m l, a v m l (by simp [hl])]
  · rfl
include hD
theorem rd_headerOn (hok : ok s) (hμ : μ₀ ≤ μ) (i prev) {N : List ℕ} (hN : N.length ≤ 63) (keys z) :
    Rd (128 * 385 + μ₀ + 255 + μ₀ + (3 * μ + μ₀)) fun t => headerOn (D t) c (o t) s i prev N keys z := by
  have hm := members_le hz.n
  have r0 : Rd (128 * 385) fun t => s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then rootOn (D t) s (prev.length + 1) i l
      (c.mkRoot s i prev N l (keyOf keys l) (z.1 l)) else [] :=
    Rd.map (fun l _ => Rd.ite (fun _ => rd_rootOn hD hz.n _ _ _ (by simp [Ctx.mkRoot]; omega)) fun _ => Rd.const _)
      (by simpa [Sid.positions] using hz.n)
  have r1 := appAll (fun t ro => (ro, (o t).colW s i prev N ro)) r0 fun ro => (hR.colW s i prev N ro).comp (ro, ·)
  have r2 := appAll (m := 255) (fun t (y : List (List (Leaf ℕ (V L))) × (ℕ → V L →ₗ[Fq] V L)) => (y.2, y.1 ++
      [Hashed.root s (prev.length + 1) i (sumName c s i prev N) (tree (D t) (Plan.lg s.m) (totalDigs (D t) (s.members.map fun l =>
        if l = i ∨ c.itemVals s i prev N l = [] then totLeaf s (prev.length + 1) i 0 [] else
          totLeaf s (prev.length + 1) i l (c.total y.2 s prev (c.itemAt s i prev N l (z.1 l))))))])) r1
    fun y => (rd_tree7 hD (lg_le hm) (rd_totalDigs hD (zs := s.members.map fun l =>
        if l = i ∨ c.itemVals s i prev N l = [] then totLeaf s (prev.length + 1) i 0 [] else
          totLeaf s (prev.length + 1) i l (c.total y.2 s prev (c.itemAt s i prev N l (z.1 l))))
      ((List.length_map _).trans_le hm))).comp fun d => (y.2, y.1 ++ [Hashed.root s (prev.length + 1) i (sumName c s i prev N) d])
  have r3 := appAll (fun t (y : (ℕ → V L →ₗ[Fq] V L) × List (List (Leaf ℕ (V L)))) =>
    (y, (o t).masked s i prev N y.2 z.2.1)) r2 fun y => (hR.masked s i prev N y.2 z.2.1 hok).comp (y, ·)
  exact appAll (fun t (y : ((ℕ → V L →ₗ[Fq] V L) × List (List (Leaf ℕ (V L)))) × List (V L)) =>
    (⟨prev, N, y.1.2, y.2, ((List.range 3).map fun k => (List.range (s.f + 1)).map fun j =>
      ((o t).forms s i prev N y.1.2 y.2 k).ev (z.2.2 j)) ++ [(List.range (s.f + 1)).map fun j =>
        weighted ((o t).coefW s i prev N y.1.2) (c.total y.1.1 s prev (z.2.2 j))]⟩ : Header ℕ (V L))) r3 fun y =>
    Rd.comp₂ (fun a W => (⟨prev, N, y.1.2, y.2, a ++ [(List.range (s.f + 1)).map fun j => weighted W (c.total y.1.1 s prev (z.2.2 j))]⟩ :
      Header ℕ (V L))) (Rd.map (k := 3) (fun k _ => ((hR.forms s i prev N y.1.2 y.2 k hok (by omega)).mono (m := μ) (by split <;> omega)).comp
        fun φ => (List.range (s.f + 1)).map fun j => φ.ev (z.2.2 j)) (by simp)) (hR.coefW s i prev N y.1.2)
end Gyre.Async.Quantum.Lazy.RealD
