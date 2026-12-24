import Gyre.Async.Quantum.Proof.Attackers.LazyChain
import Gyre.Async.Quantum.Proof.Attackers.LazyPlan
open Common Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type} {ok : Sd L → Prop} {c : C L} {μ₀ μ : ℕ}
  {o : ((i : ι) → X i) → C L} (h : Rds ok c μ₀ μ o) {s : Sd L} {w : ℕ}
include h
theorem boundPt_rd (i H l v) : Rd 1 fun t => (tab c (o t)).boundPt s i H l v :=
  (h.strm s H.b i l ((c.boundKey s H l).headD 0) (.point v)).comp
    (· + c.itemAt s i H.prev H.N l (c.itemFrom s i H l (Ctx.headLeaves s H l)) v)
theorem atZero_rd {i} (hi : c.honest s i = true) (hf : s.f ≤ 63) (H v) : Rd 64 fun t => atZero (tab c (o t)) s i H v := by
  have e (t) : atZero (tab c (o t)) s i H v =
      c.I.interp ((s.members.erase i).take (s.f + 1)) (fun l => (tab c (o t)).boundPt s i H l v) 0 := if_pos hi
  simp only [e]
  exact interp_rd (k := 64) c.I (fun l _ => boundPt_rd h i H l v) ((List.length_take_le _ _).trans (by omega)) 0
theorem strPt_rd (i prev keys v l) : Rd 1 fun t => (tab c (o t)).strPt s i prev keys v l := h.strm _ _ _ _ _ _
theorem dealPt_rd (i prev) {N : List ℕ} (hN : N.length ≤ 128) (keys sh v x) :
    Rd 129 fun t => (tab c (o t)).dealPt s i prev N keys sh v x := by
  have hl : (0 :: N).length ≤ 129 := by rw [List.length_cons]; omega
  have fr (v : Val) : Rd 129 fun t => (tab c (o t)).freePt s i prev N keys v x := by
    have hs : (Ctx.strPositions s i N v).length ≤ 129 := by
      unfold Ctx.strPositions
      split
      · rw [List.length_append, List.length_singleton]; omega
      · omega
    exact interp_rd (k := 129) c.I (fun l _ => strPt_rd h i prev keys v l) hs x
  cases v with
  | a r => exact fr _
  | mask r => exact fr _
  | share r => exact interp_rd (k := 129) c.I (js := 0 :: N) (fun y _ => Rd.ite (p := y = 0) (fun _ => .const (sh.getD r 0).1)
      fun _ => strPt_rd h i prev keys _ y) hl x
  | opn r => exact interp_rd (k := 129) c.I (js := 0 :: N) (fun y _ => Rd.ite (p := y = 0) (fun _ => .const (sh.getD r 0).2)
      fun _ => strPt_rd h i prev keys _ y) hl x
theorem mkItem_rd (i prev) {N : List ℕ} (hN : N.length ≤ 128) (hw : (c.layout s prev).length ≤ w) (keys sh l) :
    Rd (w * 130) fun t => (tab c (o t)).mkItem s i prev N keys sh l :=
  Rd.map (L := c.itemVals s i prev N l) (fun v _ => Rd.comp₂ (· - ·) (dealPt_rd h i prev hN keys sh v l) (strPt_rd h i prev keys v l))
    ((List.length_filter_le _ _).trans hw)
omit h in
def rootsOf (c : C L) (s : Sd L) (i : ℕ) (prev : List Shape) (N : List ℕ) (keys : List (List (V L))) (item : ℕ → List (V L))
    (col : List (List (Leaf ℕ (V L))) → ℕ → V L →ₗ[Fq] V L) : List (List (Leaf ℕ (V L))) :=
  let ro := s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then c.mkRoot s i prev N l (Ctx.keyOf keys l) (item l) else []
  ro ++ [s.members.map fun l => if l = i ∨ c.itemVals s i prev N l = [] then Ctx.totLeaf s (prev.length + 1) i 0 [] else
    Ctx.totLeaf s (prev.length + 1) i l (c.total (col ro) s prev (c.itemAt s i prev N l (item l)))]
omit h in
theorem rootsOf_congr {i prev N keys col} {a b : ℕ → List (V L)} (e : ∀ l ∈ s.members, a l = b l) :
    rootsOf c s i prev N keys a col = rootsOf c s i prev N keys b col := by
  have e1 : (s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then c.mkRoot s i prev N l (Ctx.keyOf keys l) (a l) else []) =
      s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then c.mkRoot s i prev N l (Ctx.keyOf keys l) (b l) else [] :=
    List.map_congr_left fun l _ => by
      split
      · rw [e l ‹_ ∧ _›.1]
      · rfl
  simp only [rootsOf, e1]
  exact congrArg (fun x => _ ++ [x]) (List.map_congr_left fun l hl => by rw [e l hl])
theorem roots_rd (i prev) {N : List ℕ} (hN : N.length ≤ 128) (hw : (c.layout s prev).length ≤ w) (hm : s.m ≤ 128) (keys sh) :
    Rd (128 * (w * 130) + μ₀) fun t => ((tab c (o t)).mkHeader s i prev N keys sh).roots := by
  have e (t) : ((tab c (o t)).mkHeader s i prev N keys sh).roots =
      rootsOf c s i prev N keys ((tab c (o t)).mkItem s i prev N keys sh) ((o t).colW s i prev N) := rfl
  simp only [e]
  refine Rd.given (fun t₀ t => rootsOf c s i prev N keys ((tab c (o t₀)).mkItem s i prev N keys sh) ((o t).colW s i prev N))
    (Rd.map (L := s.members) (fun l _ => mkItem_rd h i prev hN hw keys sh l) hm) (fun t₀ => ?_)
    fun t t₀ e => rootsOf_congr (List.map_inj_left.1 e)
  refine (h.colW s i prev N (s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then
    c.mkRoot s i prev N l (Ctx.keyOf keys l) ((tab c (o t₀)).mkItem s i prev N keys sh l) else [])).factor fun t t' e => ?_
  simp only [rootsOf, e]
omit h in
def mend (φ : ℕ → Form Fq (V L) Val) (y : Val → V L) : Form Fq (V L) Val :=
  ⟨(φ 2).lin + ((φ 0).ev y * (φ 1).ev y - (φ 2).ev y) • .proj (.mask 60), (φ 2).cst⟩
theorem mend_rd {i} (hi : c.honest s i = true) (hs : ok s) (hf : s.f ≤ 63) (prev) {N : List ℕ} (hN : N.length ≤ 128) (ro ms)
    (hw : (c.layout s prev).length ≤ w) {ρ : ℕ} {ro' : ((i : ι) → X i) → List (List (Leaf ℕ (V L)))} (hr : Rd ρ ro')
    (dealt : ∀ t e (x y : Val → V L), (∀ v ∈ c.layout s prev, x v = y v) →
      ((o t).forms s i prev N ro ms e).lin x = ((o t).forms s i prev N ro ms e).lin y) :
    Rd (3 * μ + (ρ + w * 64)) fun t =>
      mend ((o t).forms s i prev N ro ms) (atZero (tab c (o t)) s i ⟨prev, N, ro' t, ms, []⟩) := by
  have hφ (e) : Rd μ fun t => (o t).forms s i prev N ro ms e := by simpa only [hi, if_true] using h.forms s i prev N ro ms e hs hN
  have h3 : Rd (3 * μ) fun t => [0, 1, 2].map ((o t).forms s i prev N ro ms) := Rd.map (fun e _ => hφ e) le_rfl
  have hy := Rd.app (fun t r => (c.layout s prev).map (atZero (tab c (o t)) s i ⟨prev, N, r, ms, []⟩)) hr fun t₀ =>
    Rd.map (fun v _ => atZero_rd h hi hf ⟨prev, N, ro' t₀, ms, []⟩ v) hw
  refine (h3.pair hy).factor fun t t' e => ?_
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have e1 := List.map_inj_left.1 e1
  have e2 := List.map_inj_left.1 e2
  simp only [mend, Form.ev, e1 0 (by simp), e1 1 (by simp), e1 2 (by simp), dealt t' _ _ _ e2]
end Gyre.Async.Quantum.Lazy
