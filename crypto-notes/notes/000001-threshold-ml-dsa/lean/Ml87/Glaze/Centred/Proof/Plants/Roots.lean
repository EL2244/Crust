import Ml87.Glaze.Centred.Proof.Plants.RootsSteps
import Ml87.Glaze.Centred.Proof.Plants.Early
import Ml87.Glaze.Centred.Proof.Plants.Plan
-- A copy of `Glaze.Centred.Proof.Plants.Roots` at the constants of ML-DSA-87.
/-! # Roots that hash a hidden seed are seldom guessed -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Rooting
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named Locking
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α : Type} {C : Finset (Party Γ.ρ)} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32}

/-! ## Chances -/
section
variable {ι β Ω : Type} [Fintype β] [Nonempty β] [Fintype (ι → β)]
/-- One value of a uniform function may be drawn anew. -/
theorem redraw [DecidableEq ι] (a : ι) (F : (ι → β) → ℝ≥0∞) : mean (Common.unif _) F = mean (Common.unif _) fun ω => mean (Common.unif β) fun v => F (update ω a v) := by
  have inv : Involutive fun p : (ι → β) × β => (update p.1 a p.2, p.1 a) := fun p => by simp
  have := mean_unif_equiv inv.toPerm fun p => F p.1
  rw [mean_unif_prod, mean_unif_prod] at this
  exact (congrArg _ (funext fun a => (mean_const _ (F a)).symm)).trans this.symm
theorem some_le (l : PMF Ω) {s : Set ι} {Q : ℕ} (h : s.encard ≤ Q) (E : ι → Ω → Prop) {ε : ℝ≥0∞} (hE : ∀ i ∈ s, mean l (fun a => ind (E i a)) ≤ ε) :
    mean l (fun a => ind (∃ i ∈ s, E i a)) ≤ Q * ε := by
  lift s to Finset ι using Set.finite_of_encard_le_coe h
  refine (mean_ind_exists_le s l E).trans ((sum_le_card_nsmul _ _ ε hE).trans ?_)
  rw [nsmul_eq_mul]; gcongr; exact_mod_cast h
end
theorem guess (a : Name Γ.ρ) (x : Values Γ → Dig) (hx : ∀ ω ω', (∀ a' ≠ a, ω a' = ω' a') → x ω = x ω') : mean (Common.unif (Values Γ)) (fun ω => ind (ω a = x ω)) ≤ (2 ^ 512)⁻¹ := by
  rw [redraw a]
  refine mean_le _ fun ω _ => ?_
  refine (mean_congr (g' := fun v => ind (v = x ω)) _ fun v _ => ?_).trans_le (by rw [mean_ind_eq, unif_apply, card_Dig])
  rw [update_self, hx _ ω fun _ n => update_of_ne n ..]
theorem bad_le {b : Notes π Γ.ρ} (f : b.Fine C 5) {T : Table π Γ R₀} {Q : ℕ} (size : T.size ≤ Q) (few : greeted b.sec ≤ Q) :
    mean (Common.unif (Values Γ)) (fun ω => ind (Bad ω b.sec T)) ≤ 2 * Q ^ 2 / 2 ^ 512 := by
  have never {P : Values Γ → Prop} (h : ∀ ω, ¬ P ω) : mean (Common.unif (Values Γ)) (fun ω => ind (P ω)) ≤ (2 ^ 512)⁻¹ := mean_le _ fun ω _ => (ind_neg (h ω)).le.trans zero_le
  refine (mean_ind_or_le ..).trans ((add_le_add (b := (Q * (Q * (2 ^ 512)⁻¹) : ℝ≥0∞)) (d := (Q * (Q * (2 ^ 512)⁻¹) : ℝ≥0∞)) ?_ ?_).trans (le_of_eq (by rw [div_eq_mul_inv]; ring)))
  · refine le_trans (mean_ind_mono _ ?_) (some_le _ size (fun y ω => ∃ p ∈ {p | (b.sec p).sid ≠ none}, ∃ y' sid G, y = .pub y' ∧ (b.sec p).sid = some sid ∧
      key y' = some (G, ω ((b.sec p).name sid G))) fun y _ => some_le _ few _ fun p _ => ?_)
    · rintro ω - ⟨y, a, p, sid, G, c, -, d⟩
      exact ⟨_, a, p, by simp [c], y, sid, G, rfl, c, d⟩
    · by_cases h : ∃ y' sid G x, y = .pub y' ∧ (b.sec p).sid = some sid ∧ key y' = some (G, x)
      · obtain ⟨y', sid, G, x, rfl, c, d⟩ := h
        refine le_trans (mean_ind_mono _ ?_) (guess ((b.sec p).name sid G) (fun _ => x) fun _ _ _ => rfl)
        rintro ω - ⟨_, _, _, ⟨⟩, c', d'⟩
        cases c.symm.trans c'; cases d.symm.trans d'; rfl
      · exact never fun ω ⟨y', sid, G, c, d⟩ => h ⟨y', sid, G, _, c, d⟩
  · refine le_trans (mean_ind_mono _ ?_) (some_le _ size (fun c ω => ∃ c' ∈ T.dom, ∃ sid sid' y a a', c = .cell sid y ∧ c' = .cell sid' y ∧ sid ≠ sid' ∧
      Holds b.sec sid y.group a ∧ Holds b.sec sid' y.group a' ∧ ω a = ω a') fun c _ => some_le _ size _ fun c' _ => ?_)
    · rintro ω - ⟨sid, sid', y, a, a', n, c, c', h⟩
      exact ⟨_, c, _, c', sid, sid', y, a, a', rfl, rfl, n, h⟩
    · by_cases h : ∃ sid sid' y a a', c = .cell sid y ∧ c' = .cell sid' y ∧ sid ≠ sid' ∧ Holds b.sec sid y.group a ∧ Holds b.sec sid' y.group a'
      · obtain ⟨sid, sid', y, a, a', rfl, rfl, n, h, h'⟩ := h
        have ne : a' ≠ a := by
          obtain ⟨_, _, -, -, -, rfl⟩ := h; obtain ⟨_, _, -, -, -, rfl⟩ := h'
          exact fun e => n (congrArg Prod.fst e).symm
        refine le_trans (mean_ind_mono _ ?_) (guess a (· a') fun _ _ e => e _ ne)
        rintro ω - ⟨_, _, _, _, _, ⟨⟩, ⟨⟩, -, g, g', e⟩
        rwa [h.unique f g, h'.unique f g']
      · exact never fun ω ⟨sid, sid', y, a, a', c, c', n, g, g', _⟩ => h ⟨sid, sid', y, a, a', c, c', n, g, g'⟩

/-! ## All roots are drawn at the start -/
def filled (A : Finset (Name Γ.ρ)) (ω : Values Γ) : Table π Γ R₀ | .root a => if a ∈ A then some (ω a) else none | _ => none
variable {E σ : Type} {RE : E → Type} (H : (x : E) → σ → PMF (RE x × σ)) (p : Prog (Sub π Γ E) (Sub.Ans RE) α) (V : Bool → ℝ≥0∞) (F : α → ℝ≥0∞) (s : σ)
theorem early_roots (A : Finset (Name Γ.ρ)) : val (world C 4 z u H) V p (F ·.1) (({}, fun _ => none), s) =
    mean (Common.unif (Values Γ)) fun ω => val (world C 4 z u H) V p (F ·.1) (({}, filled A ω), s) := by
  induction A using Finset.induction_on with
  | empty => exact (mean_const ..).symm.trans (congrArg _ (funext fun ω => by congr; funext y; cases y <;> simp [filled]))
  | insert a A n ih =>
    refine ih.trans (.trans (congrArg _ (funext fun ω => ?_)) (redraw a _).symm)
    rw [read_early H (.root a) (by simp), ro_none _ (by simp [filled, n]), mean_map]
    refine congrArg _ (funext fun v => ?_)
    congr; funext y
    by_cases c : y = .root a
    · subst c; simp [filled]
    · refine (update_of_ne c ..).trans ?_
      cases y with
      | root a' => have : a' ≠ a := by simpa using c
                   simp [filled, this]
      | _ => rfl

/-! ## The run -/
/-- The state of level 4 that stands beside one of level 5. -/
def Beside (ω : Values Γ) (s t : Safe π Γ R₀ × σ) : Prop := s.1.1 = t.1.1 ∧ s.2 = t.2 ∧ Tie ω t.1.1.sec (Out t.1.1.sec) s.1.2 t.1.2
def least (ω : Values Γ) (t : Safe π Γ R₀ × σ) (f : Safe π Γ R₀ × σ → ℝ≥0∞) : ℝ≥0∞ := if Bad ω t.1.1.sec t.1.2 then 0 else ⨅ s, ⨅ _ : Beside ω s t, f s
variable {H p V F s}
theorem le_least {ω} {t : Safe π Γ R₀ × σ} {f e} (good : Bad ω t.1.1.sec t.1.2 → e = 0) (h : ∀ s, Beside ω s t → e ≤ f s) : e ≤ least ω t f := by
  unfold least; split
  · next c => exact (good c).le
  · exact le_iInf₂ h
theorem least_le {ω} {s t : Safe π Γ R₀ × σ} {f} (h : Beside ω s t) : least ω t f ≤ f s := by
  unfold least; split
  exacts [zero_le, iInf₂_le s h]
theorem least_bad {ω} {t : Safe π Γ R₀ × σ} {f} (h : Bad ω t.1.1.sec t.1.2) : least ω t f = 0 := if_pos h
theorem step_keeps {b : Safe π Γ R₀} (f : b.1.Fine C 5) (pos : 0 < Γ.ρ.N) {y} (o : b.1.Open C R₀ y) : ∀ r ∈ (step C 5 z u y b).support,
    (Ext b.1.sec r.2.1.sec ∧ greeted r.2.1.sec ≤ greeted b.1.sec + y.cost) ∧ ∀ x, b.2 x ≠ none → r.2.2 x ≠ none := fun r hr => by
  cases y with
  | peek => cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨⟨.refl, le_self_add⟩, fun _ => id⟩
  | put m w =>
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨⟨.refl, le_self_add⟩, fun x h => by cases x <;> simp_all [written]⟩
  | _ =>
    obtain ⟨r, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨lawWith_leaves (code_ext f pos o) _ r hx,
      lawWith_inv (h := ro Low.law) (Inv := fun T => ∀ x, b.2 x ≠ none → T x ≠ none) (fun y _ i r hr x h => ro_grows y r hr x (i x h)) _ (fun _ => id) r hx⟩
theorem run_le (sz : Keys.Sizes Γ.ρ) (few : #C < Γ.ρ.T) {Q : ℕ} (hp : Paid Sub.cost p Q) (hV : ∀ b, V b ≤ 1) (hF : ∀ a, F a ≤ 1) :
    val (world C 5 z u H) V p (F ·.1) (({}, fun _ => none), s) ≤ val (world C 4 z u H) V p (F ·.1) (({}, fun _ => none), s) + 2 * Q ^ 2 / 2 ^ 512 := by
  let Good (n : ℕ) (t : Safe π Γ R₀ × σ) := t.1.1.Fine C 5 ∧ t.1.2.size + n ≤ Q ∧ greeted t.1.1.sec + n ≤ Q
  have last n t e (g : Good n t) (le : e ≤ 1) : e ≤ mean (Common.unif (Values Γ)) (fun ω => least ω t fun _ => e) + 2 * Q ^ 2 / 2 ^ 512 := by
    refine (mean_const (Common.unif (Values Γ)) e).ge.trans ((mean_le_add_bad _ (g' := fun ω => least ω t fun _ => e) (B := fun ω => Bad ω t.1.1.sec t.1.2) (fun _ => le) fun ω _ c => le_least (fun d => (c d).elim) fun _ _ => le_rfl).trans ?_)
    exact add_le_add_right (bad_le g.1 (le_self_add.trans g.2.1) (le_self_add.trans g.2.2)) _
  refine (below (h := world C 4 z u H) (Φ := fun _ t f => mean (Common.unif (Values Γ)) (fun ω => least ω t f) + 2 * Q ^ 2 / 2 ^ 512) (Good := Good) hV hF last ?_ ?_ hp
    ⟨fine_start, by simp [Tab.size, Tab.dom], by simp [greeted]⟩).trans (add_le_add_left ?_ _)
  · intro n t β l f _
    rw [mean_add_const, mean_comm]
    exact add_le_add_left (mean_mono _ fun ω _ => le_least (fun c => by simp only [least_bad c, mean_const]) fun s n => mean_mono _ fun _ _ => least_le n) _
  · rintro x n ⟨⟨b, T'⟩, t⟩ f g le good - - ih
    have stop v (e : ∀ s : Safe π Γ R₀ × σ, s.1.1 = b → world C 4 z u H x s = .pure (.inl v)) : V v ≤ mean (Common.unif (Values Γ)) (fun ω => least ω ((b, T'), t) fun s =>
        mean (world C 4 z u H x s) (Sum.elim V f)) + 2 * Q ^ 2 / 2 ^ 512 := (last n _ (V v) good (hV v)).trans (add_le_add_left (mean_mono _ fun ω _ =>
      le_least least_bad fun s c => (least_le c).trans (by rw [e s c.1, mean_pure]; rfl)) _)
    rcases x with y | x | v
    · by_cases o : b.Open C R₀ y
      swap
      · rw [world, if_neg o, mean_pure]
        exact stop false fun s e => by rw [world, e, if_neg o]
      have keeps := step_keeps (z := z) (u := u) (b := (b, T')) good.1 (sz.pos.trans_le sz.le) o
      rw [world, if_pos o, mean_map]
      refine (mean_mono _ fun r hr => ih r.1 (r.2, t) ⟨Notes.Fine.step (b := (b, T')) good.1 o r hr, room good.2.1 le (size_step (b := (b, T')) o r hr),
        room good.2.2 le (keeps r hr).1.2⟩).trans ?_
      rw [mean_add_const, mean_comm]
      refine add_le_add_left (mean_mono _ fun ω _ => le_least (fun c => le_zero_iff.1 (mean_le _ fun r hr => (least_bad (c.mono (keeps r hr).1.1 (keeps r hr).2)).le)) ?_) _
      rintro ⟨⟨b', T⟩, t'⟩ ⟨e, e', tie⟩
      dsimp only at e e' tie; subst b' t'
      simp only [world, if_pos o, mean_map]
      exact step_le good.1 sz few o tie _ _ (fun r c => least_bad (t := (r.2, t)) c) fun a b T T' tie => least_le (s := ((b, T), _)) ⟨rfl, rfl, tie⟩
    · rw [world, mean_map]
      refine (mean_mono _ fun r _ => ih r.1 ((b, T'), r.2) good).trans ?_
      rw [mean_add_const, mean_comm]
      refine add_le_add_left (mean_mono _ fun ω _ => le_least (fun c => le_zero_iff.1 (mean_le _ fun r _ => (least_bad (t := ((b, T'), r.2)) c).le)) ?_) _
      rintro ⟨⟨b', T⟩, t'⟩ ⟨e, e', tie⟩
      dsimp only at e e' tie; subst b' t'
      simp only [world, mean_map]
      exact mean_mono _ fun r _ => least_le (s := ((b, T), r.2)) ⟨rfl, rfl, tie⟩
    · rw [world, mean_pure]
      exact stop v fun _ _ => rfl
  · rw [early_roots H p V F s univ]
    exact mean_mono _ fun ω _ => least_le ⟨rfl, rfl, fun a => by simp only [filled, mem_univ, if_true], fun _ => rfl, fun _ _ => rfl, fun _ _ _ c => (nomatch c), fun _ c => (c rfl).elim⟩

end Glaze.Game.Generated.Plants.Rooting
namespace Glaze.Game.Generated.Plants
open Common
theorem roots : Roots := fun Γ π R₀ C z E σ α RE H s p Q sz _ few hp F hF => by
  rw [Locking.mean_outcome, Locking.mean_outcome, ← mean_add_const]
  refine mean_mono _ fun u _ => (Rooting.run_le (V := F ∘ .inl) (F := fun a => F (.inr a)) sz few hp (fun _ => hF _) fun _ => hF _).trans ?_
  simp
end Glaze.Game.Generated.Plants
