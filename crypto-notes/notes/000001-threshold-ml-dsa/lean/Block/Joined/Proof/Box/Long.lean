import MoulinUnaided.Proof.Box.FrameRedraw
import Block.Joined.Statement.Programs
/-! # The new draw on long tapes -/
open Moulin
noncomputable section
namespace Block.Joined.Box
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open scoped ENNReal
variable {G : Setup} {α α' β δ : Type}

def Long.Near (x : Long G) (h : Party G) (x' : Long G) : Prop := x'.view = x.view ∧ ∀ o ≠ some h, x'.tape o = x.tape o
theorem Long.Near.supply {x x' : Long G} {h : Party G} (hn : Long.Near x h x') : blind h ∘ x'.supply = blind h ∘ x.supply := by
  funext u
  refine Prod.ext (funext fun o => (holding_blind h o _).trans (Eq.trans ?_ (holding_blind h o _).symm)) rfl
  split_ifs with ho
  · rfl
  · exact congrArg (nth · u) (hn.2 o ho)
theorem Long.Near.out {x x' : Long G} {h : Party G} (hn : Long.Near x h x') {c : Program (Sh G) α} {b : α → α}
    (hb : Program.Image (blind h) b c c) {o : α} (ho : x.out c = some o) : ∃ o', x'.out c = some o' ∧ b o' = b o := by
  have e : (x'.out c).map b = (x.out c).map b := by
    rw [Long.out, Long.out, ← hb.out, ← hb.out, hn.supply, hn.1]
  rw [ho] at e
  simpa using e
theorem Long.value_supply {P : Finset (Party G)} {h : Party G} (hP : h ∈ P) (x : Long G) : ∃ s : Fin (2 ^ 25) → Fp, ∀ x', Long.Near x h x' →
    value P ∘ x'.supply = nth (x'.tape (some h) + s) := by
  refine ⟨fun u => value P (blind h (x.supply u)), fun x' hn => funext fun u => ?_⟩
  rw [Function.comp_apply, value_blind hP, nth_add, show blind h (x'.supply u) = _ from congrFun hn.supply u]
  refine congrArg₂ _ rfl ?_
  unfold nth
  split_ifs with hu
  · rfl
  · rw [Function.comp_apply, show x.supply u = 0 from Prod.ext (funext fun o => dif_neg hu) rfl, map_zero, map_zero]

theorem Long.redraw_law {P : Finset (Party G)} {h : Party G} (hP : h ∈ P) {x : Long G} {c : Program (Sh G) α} {c' : Program Fp α'}
    {c₀ : Program Unit β} {ψ : α → α'} {b : α → α} {R : α' → β → Prop} (hv : Program.Image (value P) ψ c c')
    (hb : Program.Image (blind h) b c c) (h0 : Program.Maps (fun _ => ()) R c' c₀) (ht : c'.Takes (2 ^ 25)) {o : α}
    (ho : x.out c = some o) {test : Long G → Prop} (hx : test x) (E : α' → Prop)
    (hE : ∀ x' o', x'.out c = some o' → b o' = b o → (test x' ↔ x'.True P c ∧ E (ψ o')))
    (Ψ : α → δ) (out : α' → δ) (hΨ : ∀ o', b o' = b o → E (ψ o') → Ψ o' = out (ψ o')) {μ : PMF δ} {N : ℝ≥0∞}
    (hT : ∀ F, c'.total x.view 0 (fun a _ => if E a then F (out a) else 0) = N * avg μ F) :
    ((x.redraw h test).map fun x' => (x'.out c).getD o).map Ψ = μ := by
  obtain ⟨s, hs⟩ := Long.value_supply hP x
  have near (τ : Fin (2 ^ 25) → Fp) : Long.Near x h ⟨update x.tape (some h) τ, x.view⟩ := ⟨rfl, fun o ho => update_of_ne ho _ _⟩
  rw [Long.redraw, PMF.map_comp, PMF.map_comp]
  refine pick_law (by simpa using hx) _ (c := (Fintype.card Fp : ℝ≥0∞)⁻¹ ^ c₀.places x.view 0 * N) fun F => ?_
  rw [mul_assoc, ← hT, ← tape_total h0 x.view _ 0 0 (Nat.zero_le _) ht]
  refine Eq.trans (mean_congr _ fun τ _ => ?_) (mean_unif_add s _)
  obtain ⟨o', h1, h2⟩ := (near τ).out hb ho
  have h3 := hs _ (near τ)
  simp only [update_self] at h3
  have h4 : c'.out (nth (τ + s)) x.view 0 0 = some (ψ o') := by
    rw [← h3, hv.out]
    exact congrArg (Option.map ψ) h1
  have h5 := hE _ _ h1 h2
  rw [Long.True, hv.exact, h3] at h5
  simp only [comp_apply, h1, h4, h5, ite_and, Option.getD_some, Option.elim_some]
  split_ifs with _ e
  · rw [hΨ o' h2 e]
  · rfl
  · rfl
end Block.Joined.Box
