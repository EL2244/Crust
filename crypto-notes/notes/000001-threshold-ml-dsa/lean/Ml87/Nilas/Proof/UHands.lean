import Ml87.Nilas.Proof.UHandsOn
import Ml87.Nilas.Proof.UFrame
-- A copy of `Nilas.Proof.UHands` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D from its parts -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {γ : (z : All P I) → All.Ans P I z} {α : Type}

variable (P I U) in
/-- The first steps meet the relation. -/
def FirstSame : Prop := ∀ (W : Widths) (n u : ℕ) (γ : (z : All P I) → All.Ans P I z), u < U →
  ∀ (F F' : ((Rho × Mat) × List I.PK) × Desk P I U × Signers P → ℝ≥0∞),
  (∀ i s t, Same n u γ s.1 t.1 s.2 t.2 ∨ Good n t → F (i, s) ≤ F' (i, t)) →
  avg (fixed γ (startAt P I U W n none (u + 1))) F ≤ avg (fixed γ (startAtL P I U W n none (u + 1))) F'
variable (P I U) in
/-- The verdicts agree. -/
def LastSame : Prop := ∀ (W : Widths) (n u : ℕ) (γ : (z : All P I) → All.Ans P I z) (o : Output I)
  (eL eR : Desk P I U × Signers P), Same n u γ eL.1 eR.1 eL.2 eR.2 →
  fixed γ (endAt P I U W n (u + 1) o eL) true ≤ fixed γ (endAtL P I U W n (u + 1) o eR) true

theorem runAt_leaves (mh : (x : Many.Move (Pad P.b) (Mat × Pad P.b)) → Signers P → Prg (x.Reply × Signers P))
    {X : α → Prop} {p : Low P I α} (h : Leaves X p) (t) : ∀ y ∈ (runAt mh γ p t).support, X y.1 :=
  leaves_fixed γ (leaves_out h _ _)
theorem host_flag (J pick start) (x : Move P I) (d : Desk P I U) :
    Leaves (fun y => d.flag ≠ .fair → y.2.flag = d.flag) (host P I J pick start x d) := by
  by_cases hx : Move.isOffer' x
  · cases x with
    | offer p L i => exact (made_host J pick start p L i d).mono fun _ h => h.1
    | _ => exact hx.elim
  · exact (calm_host J pick start x hx d).mono fun _ h => h.2.2
theorem host_grp (J pick start) (x : Move P I) (d : Desk P I U) {g} (e : d.grp = some g) :
    Leaves (fun y => y.2.grp = some g) (host P I J pick start x d) := by
  by_cases hx : Move.isOffer' x
  · cases x with
    | offer p L i =>
      refine (made_host J pick start p L i d).mono fun y h => ?_
      by_cases k : y.1.isOk
      · rw [if_pos k] at h
        rw [h.2.2, if_neg (fun c => by rw [e] at c; exact Option.some_ne_none _ c.1), e]
      · rw [if_neg k] at h
        rw [h.2.2.2, e]
    | _ => exact hx.elim
  · exact (calm_host J pick start x hx d).mono fun _ h => h.2.1.trans e
theorem last_leaves (n : ℕ) (o : Output I) (d : Desk P I U) :
    Leaves (fun r => (d.flag = .lost → ¬ r.1) ∧ (d.flag = .clash ∧ (∃ g ∈ groups n, d.grp = some g) → r.1)) (last P I n o d) := by
  unfold last
  refine leaves_seq _ fun h => leaves_seq _ fun w => ⟨fun l k => ?_, fun k => ⟨?_, .inl k.1⟩⟩
  · rcases k.2 with c | c
    · rw [l] at c; cases c
    · rw [l] at c; cases c.1
  · obtain ⟨-, g, hg, e⟩ := k; exact ⟨g, hg, e⟩

theorem map_true_zero {β : Type} {p : PMF β} {f : β → Bool} (h : ∀ y ∈ p.support, f y = false) : (p.map f) true = 0 :=
  (PMF.apply_eq_zero_iff _ _).2 fun m => by
    rw [PMF.support_map] at m
    obtain ⟨y, hy, e⟩ := m
    rw [h y hy] at e; cases e
theorem map_true_one {β : Type} {p : PMF β} {f : β → Bool} (h : ∀ y ∈ p.support, f y = true) : (p.map f) true = 1 :=
  (PMF.apply_eq_one_iff _ _).2 (by
    rw [PMF.support_map]
    ext b
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact h y hy
    · rintro rfl; obtain ⟨y, hy⟩ := p.support_nonempty; exact ⟨y, hy, h y hy⟩)
theorem hands_of (hOff : ∀ P I U, OffStep P I U) (hOn : ∀ P I U, OnStep P I U) (hF : ∀ P I U, FirstSame P I U)
    (hL : ∀ P I U, LastSame P I U) : Hands := by
  intro P I U W n 𝒜 u hu
  rw [worth_on, worthL_on]
  refine on_le_win _ (fun e : Desk P I U × Signers P => e.1.flag = .lost) (Good n) (fun γ eL eR => Same n u γ eL.1 eR.1 eL.2 eR.2)
    (fun γ F F' H => hF P I U W n u γ hu F F' H) (fun γ x s b r hr => ?_) (fun γ o s b => ?_) (fun γ x t g r hr => ?_)
    (fun γ o t g => ?_) (fun γ x s t F F' R nb z wn one H => ?_) (fun γ o s t R _ => hL P I U W n u γ o s t R) 𝒜
  · rw [stepAt_eq] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact (runAt_leaves _ (host_flag _ _ _ x s.1) s.2 y hy (by rw [b]; exact fun c => nomatch c)).trans b
  · rw [endAt, fixed_map]
    exact map_true_zero fun y hy => decide_eq_false ((runAt_leaves _ (last_leaves n o s.1) s.2 y hy).1 b)
  · rw [stepAtL_eq] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨c, g, hg, e⟩ := g
    exact ⟨(runAt_leaves _ (host_flag _ _ _ x t.1) t.2 y hy (by rw [c]; exact fun k => nomatch k)).trans c, g, hg,
      runAt_leaves _ (host_grp _ _ _ x t.1 e) t.2 y hy⟩
  · rw [endAtL, fixed_map]
    exact map_true_one fun y hy => decide_eq_true ((runAt_leaves _ (last_leaves n o t.1) t.2 y hy).2 g)
  · by_cases off : Off u x s.1
    · exact hOff P I U W n u γ x s t R off F F' z wn one H
    · exact hOn P I U W n u γ x s t R off F F' z wn one H
end Nilas.U.Hands
