import Common.Hops.Statement.Solver
import Common.Hops.Proof.SolveSteps
import Common.Hops.Proof.Table
import Common.Hops.Proof.PassTop
import Common.Hops.Proof.LastAll
import Ml87.Common.Hops.Proof.Basic
import Common.Hops.Proof.PassOwn
import Quantum.Proof.Side
import Common.Hops.Proof.PassWeigh
-- A copy of `Common.Hops.Proof.SolverShape` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The shape of a layer that `Solver` needs -/
noncomputable section
namespace Common.Hop
open Classical Function
variable {I Q α I' Q' α' I'' Q'' α'' T T' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
/-- What `Solver` needs of its layer. -/
def Shaped (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (data : L.σ → T) (fits : T → Prop) (c : ℕ → ℕ) (w j : ℕ)
    (adds : Prop) : Prop :=
  ∃ ans Inv, L.Reads o o' data ans c ∧ L.Steps o (Sum.elim o' fun _ => true) Inv w ∧ (∀ s, Inv s → fits (data s)) ∧
    (adds → Added o o' ans j)
/-- What a layer above another needs. -/
def ShapedAbove (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (data : L.σ → T) (fits : T → Prop) (c : ℕ → ℕ) (w m j : ℕ)
    (adds : Prop) : Prop :=
  ∃ ans Inv, L.Reads o o' data ans c ∧ L.Steps o (Sum.elim o' fun _ => true) Inv w ∧ L.Steps o (onBelow (!o' ·)) Inv m ∧
    (∀ s, Inv s → fits (data s)) ∧ (adds → Coded o o' ans j ∧ ∀ y, o' y → ∃ x, o x ∧ R x = R' y)

theorem added_of {Z : Type} {V : Z → Type} {o : Q → Bool} {o' : Q' → Bool}
    {ans : T → (x : Q) → Prog (Q' ⊕ Z) (Two R' V) (R x)} {j : ℕ} (hj : 1 ≤ j) (h : Coded o o' ans j) : Added o o' ans j :=
  fun G _ code => let ⟨side, a, b⟩ := h G code; ⟨side, a, (lasts.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj b).1⟩

theorem Shaped.comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o o' o''}
    {data : L.σ → T} {data' : L'.σ → T'} {fits fits' c c' w m w' j adds} (hj : 1 ≤ j)
    (h : ShapedAbove L o o' data fits c w m j adds) (h' : Shaped L' o' o'' data' fits' c' w' j adds) :
    Shaped (L.comp L') o o'' (fun s => (data s.1, data' s.2)) (fun d => fits d.1 ∧ fits' d.2) (fun k => c (c' k))
      (w * max 1 (c' 1) + (m + 1) * w') j adds := by
  obtain ⟨ans, Inv, r, s, t, f, a⟩ := h
  obtain ⟨ans', Inv', r', s', f', a'⟩ := h'
  refine ⟨_, _, (Made.solves _ _ _ _ _ _ _ _ _ L o o' data ans c r).2.1 _ _ _ _ _ L' o'' data' ans' c' r',
    Made.steps _ _ _ _ _ _ _ _ _ _ _ _ L L' o o' o'' c' Inv Inv' w m w' (Made.solves _ _ _ _ _ _ _ _ _ L' o' o'' data' ans' c' r').1 s t s',
    fun x hx => ⟨f _ hx.1, f' _ hx.2⟩, fun ha G _ code => ?_⟩
  obtain ⟨side, i, b⟩ := (a ha).1 G code
  obtain ⟨side', i', b'⟩ := a' ha G code
  refine ⟨codes side side', fun u z v => ?_, ((lasts.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj b).2 _ _ _ _ _ o'' _ side' ans').1 b'⟩
  rcases z with z | z
  · exact i u z v
  · refine i' (fun y hy => ?_) z v
    obtain ⟨x, hx, e⟩ := (a ha).2 y hy
    exact e ▸ u x hx

theorem spends_mono {c : Q → Bool} {p : Prog Q R α} {n n' : ℕ} {P : α → Prop} (h : Law.Spends c p n fun a _ => P a) (l : n ≤ n') :
    Law.Spends c p n' fun a _ => P a := by
  induction p generalizing n n' with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem Shaped.mono {L : Layer I R α I' R' α'} {o o'} {data : L.σ → T} {fits fits' c w w' j adds}
    (h : Shaped L o o' data fits c w j adds) (l : w ≤ w') (f : ∀ d, fits d → fits' d) : Shaped L o o' data fits' c w' j adds := by
  obtain ⟨ans, Inv, r, s, g, a⟩ := h
  exact ⟨ans, Inv, r, ⟨fun i => spends_mono (s.first i) l, fun x t hx ht => spends_mono (s.host x t hx ht) l,
    fun b t ht => Law.calls_mono (s.last b t ht) l⟩, fun t ht => f _ (g t ht), a⟩

section
open Quantum
end
end Common.Hop
