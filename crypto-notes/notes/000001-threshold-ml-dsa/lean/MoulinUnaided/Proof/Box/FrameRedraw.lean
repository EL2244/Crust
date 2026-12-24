import MoulinUnaided.Proof.Box.FrameTape
import MoulinUnaided.Statement.ProgramsGive
open Moulin
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {G : Setup} {α α' β δ : Type}

def Near (x : Script G) (h : Party G) (x' : Script G) : Prop := x'.view = x.view ∧ ∀ o ≠ some h, x'.tape o = x.tape o
def blind (h : Party G) : Sh G →ₗ[Fp] Sh G :=
  LinearMap.prod (LinearMap.pi fun o => if o = some h then 0 else holding o) constant
theorem holding_blind (h : Party G) (o) (v : Sh G) : holding o (blind h v) = if o = some h then 0 else holding o v := by
  show (if o = some h then 0 else holding o : Sh G →ₗ[Fp] Fp) v = _
  split_ifs <;> rfl
theorem constant_blind (h : Party G) (v : Sh G) : constant (blind h v) = constant v := rfl
theorem blind_one (h : Party G) : blind h 1 = 1 :=
  Prod.ext (funext fun o => (holding_blind h o 1).trans (ite_self _)) rfl
theorem value_one (P : Finset (Party G)) : value P 1 = 1 := by
  have (o : Option (Party G)) : holding o 1 = 0 := rfl
  simp only [value, LinearMap.add_apply, LinearMap.sum_apply, this, sum_const_zero, zero_add]
  rfl
theorem share_blind (P : Finset (Party G)) {h j : Party G} (hj : j ≠ h) (v : Sh G) : share P j (blind h v) = share P j v := by
  unfold share
  split_ifs <;> simp [holding_blind, constant_blind, hj]
theorem value_blind {P : Finset (Party G)} {h : Party G} (hP : h ∈ P) (v : Sh G) :
    value P v = holding (some h) v + value P (blind h v) := by
  simp only [value, LinearMap.add_apply, LinearMap.sum_apply, holding_blind, constant_blind, ← add_sum_erase P _ hP,
    Option.some.injEq, if_true, reduceCtorEq, if_false]
  rw [sum_congr rfl fun j hj => if_neg (ne_of_mem_erase hj)]
  ring
theorem stand_blind {P : Finset (Party G)} {h : Party G} (hP : h ∈ P) (v : Sh G) :
    stand P h (blind h v) = stand P h v := by
  rw [stand, LinearMap.sub_apply, LinearMap.sub_apply, value_blind hP v]
  unfold share
  split_ifs <;> simp [holding_blind, constant_blind]
theorem share_eq (P : Finset (Party G)) (h : Party G) (v : Sh G) : share P h v = stand P h v + value P v := by
  rw [stand, LinearMap.sub_apply, sub_add_cancel]
theorem share_self {P : Finset (Party G)} {h : Party G} (hP : h ∈ P) {v v' : Sh G} (e : blind h v' = blind h v) :
    share P h v' = stand P h v + value P v' := by rw [share_eq, ← stand_blind hP, e, stand_blind hP]
theorem Near.supply {x x' : Script G} {h : Party G} (hn : Near x h x') : blind h ∘ x'.supply = blind h ∘ x.supply := by
  funext u
  refine Prod.ext (funext fun o => (holding_blind h o _).trans (Eq.trans ?_ (holding_blind h o _).symm)) rfl
  split_ifs with ho
  · rfl
  · exact congrArg (nth · u) (hn.2 o ho)
theorem Near.out {x x' : Script G} {h : Party G} (hn : Near x h x') {c : Program (Sh G) α} {b : α → α}
    (hb : Program.Image (blind h) b c c) {o : α} (ho : x.out c = some o) : ∃ o', x'.out c = some o' ∧ b o' = b o := by
  have e : (x'.out c).map b = (x.out c).map b := by
    rw [Script.out, Script.out, ← hb.out, ← hb.out, hn.supply, hn.1]
  rw [ho] at e
  simpa using e
theorem nth_add {n : ℕ} (a b : Fin n → Fp) (u : ℕ) : nth (a + b) u = nth a u + nth b u := by
  unfold nth
  split_ifs <;> simp
theorem value_supply {P : Finset (Party G)} {h : Party G} (hP : h ∈ P) (x : Script G) : ∃ s : Tape, ∀ x', Near x h x' →
    value P ∘ x'.supply = nth (x'.tape (some h) + s) := by
  refine ⟨fun u => value P (blind h (x.supply u)), fun x' hn => funext fun u => ?_⟩
  rw [Function.comp_apply, value_blind hP, nth_add, show blind h (x'.supply u) = _ from congrFun hn.supply u]
  refine congrArg₂ _ rfl ?_
  unfold nth
  split_ifs with hu
  · rfl
  · rw [Function.comp_apply, show x.supply u = 0 from Prod.ext (funext fun o => dif_neg hu) rfl, map_zero, map_zero]

theorem redraw_law {P : Finset (Party G)} {h : Party G} (hP : h ∈ P) {x : Script G} {c : Program (Sh G) α} {c' : Program Fp α'}
    {c₀ : Program Unit β} {ψ : α → α'} {b : α → α} {R : α' → β → Prop} (hv : Program.Image (value P) ψ c c')
    (hb : Program.Image (blind h) b c c) (h0 : Program.Maps (fun _ => ()) R c' c₀) (ht : c'.Takes (2 ^ 24)) {o : α}
    (ho : x.out c = some o) {test : Script G → Prop} (hx : test x) (E : α' → Prop)
    (hE : ∀ x' o', x'.out c = some o' → b o' = b o → (test x' ↔ x'.True P c ∧ E (ψ o')))
    (Ψ : α → δ) (out : α' → δ) (hΨ : ∀ o', b o' = b o → E (ψ o') → Ψ o' = out (ψ o')) {μ : PMF δ} {N : ℝ≥0∞}
    (hT : ∀ F, c'.total x.view 0 (fun a _ => if E a then F (out a) else 0) = N * avg μ F) :
    ((x.redraw h test).map fun x' => (x'.out c).getD o).map Ψ = μ := by
  obtain ⟨s, hs⟩ := value_supply hP x
  have near (τ : Tape) : Near x h ⟨update x.tape (some h) τ, x.view⟩ := ⟨rfl, fun o ho => update_of_ne ho _ _⟩
  rw [Script.redraw, PMF.map_comp, PMF.map_comp]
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
  rw [Script.True, hv.exact, h3] at h5
  simp only [comp_apply, h1, h4, h5, ite_and, Option.getD_some, Option.elim_some]
  split_ifs with _ e
  · rw [hΨ o' h2 e]
  · rfl
  · rfl
end MoulinUnaided.Box
