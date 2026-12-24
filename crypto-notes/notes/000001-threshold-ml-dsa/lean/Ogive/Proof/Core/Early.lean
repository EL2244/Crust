import Ogive.Proof.Core.EarlySteps
/-! # What a placing draws may be drawn at the completion -/
noncomputable section
namespace Ogive.Core.Early
open Classical Function Common Common.Hop
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {M : Model ρ} {Λ : Laws M} {w : Start} {G : Bytes → Out}

theorem set_at {key : Option M.Rest} {l : List (M.Kind × M.Known × Stage)} {t} (ht : t ∈ (draws (lift Λ w key) l).support) {j : ℕ} {a}
    (h : l[j]? = some a) (b) : (t.set j b)[j]? = some b :=
  List.getElem?_set_self (by rw [(draws_at _ ht).1]; exact (List.getElem?_eq_some_iff.1 h).1)
theorem step_complete (j : ℕ) (off : ρ.Wrap) (s : State M × Cover) (hs : Inv s) : Step Λ w G (.complete j off) s := by
  obtain ⟨⟨key, l, pl⟩, T⟩ := s
  rcases h : l[j]? with _ | ⟨k, x, st⟩
  · exact step_still none (by simp only [freshAnswer, answer, h]; rfl) fun t ht => by
      cases key <;> simp only [plans, Sim.answerBy, mk, at_none ht h, Option.map]
  have lt : j < l.length := (List.getElem?_eq_some_iff.1 h).1
  obtain ⟨r, rfl⟩ : ∃ r, key = some r := by
    cases key with
    | none => obtain rfl : l = [] := hs rfl; cases h
    | some r => exact ⟨r, rfl⟩
  have still (hst : ∀ b ∈ (lift Λ w (some r) (k, x, st)).support, b.2.2 ≠ .tossed) (t) (ht : t ∈ (draws (lift Λ w (some r)) l).support) :
      plans Λ w (.complete j off) (mk w (⟨some r, l, pl⟩, T) t) = pure (none, mk w (⟨some r, l, pl⟩, T) t) := by
    obtain ⟨⟨k', x', b⟩, hb, e⟩ := (draws_at _ ht).2 j _ h
    have := hst _ hb
    cases b <;> simp only [plans, Sim.answerBy, mk, e, Option.map]
    exact absurd rfl this
  rcases st with _ | ⟨y, v⟩ | z | _
  · intro F
    rw [draws_pull _ h]
    have e (t) (ht : t ∈ (draws (lift Λ w (some r)) l).support) :
        plans Λ w (.complete j off) (mk w (⟨some r, l, pl⟩, T) (t.set j (k, x, .tossed))) =
        (fun p => (some p.v, mk w (⟨some r, l, pl⟩, T) (t.set j (k, x, .planned p)))) <$> sample (realPlan Λ w.a.2 w.g r w.s k x off) := by
      simp only [plans, Sim.answerBy, mk, set_at ht h, Option.map, Functor.map_map, Option.elim, List.set_set]
    simp only [lift, mean_pure]
    refine Eq.trans ?_ (mean_congr _ fun t ht => by rw [e t ht]).symm
    simp only [fixed_map, fixed_sample', mean_map]
    rw [mean_comm (draws _ l)]
    simp only [freshAnswer, answer, h, Common.via_bind, Common.via_pure, Common.via_sample, fixed_map, fixed_bind, fixed_pure, fixed_sample',
      mean_map, mean_bind, mean_pure, kernel, draws_set _ lt, lift, Option.elim, realPlan, late, mean_bind', mean_pure']
    rfl
  · exact step_still none (by simp only [freshAnswer, answer, h]; rfl) (still fun b hb => by
      obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb; simp)
  · exact step_still none (by simp only [freshAnswer, answer, h]; rfl) (still fun b hb => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; simp)
  · exact step_still none (by simp only [freshAnswer, answer, h]; rfl) (still fun b hb => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; simp)
theorem step_place (j : ℕ) (mu : Bytes) (s : State M × Cover) (hs : Inv s) : Step Λ w G (.place j mu) s := by
  obtain ⟨⟨key, l, pl⟩, T⟩ := s
  rcases h : l[j]? with _ | ⟨k, x, st⟩
  · exact step_still none (by cases key <;> simp only [freshAnswer, h]) fun t ht => by
      simp only [plans, Sim.answerBy, Sim.answer, mk, at_none ht h]
  have lt : j < l.length := (List.getElem?_eq_some_iff.1 h).1
  obtain ⟨r, rfl⟩ : ∃ r, key = some r := by
    cases key with
    | none => obtain rfl : l = [] := hs rfl; cases h
    | some r => exact ⟨r, rfl⟩
  have still (hst : mu.length ≠ 64 ∨ ∀ b ∈ (lift Λ w (some r) (k, x, st)).support, ∀ p, b.2.2 ≠ .planned p) (t)
      (ht : t ∈ (draws (lift Λ w (some r)) l).support) :
      plans Λ w (.place j mu) (mk w (⟨some r, l, pl⟩, T) t) = pure (none, mk w (⟨some r, l, pl⟩, T) t) := by
    obtain ⟨⟨k', x', b⟩, hb, e⟩ := (draws_at _ ht).2 j _ h
    cases b <;> simp only [plans, Sim.answerBy, Sim.answer, mk, e]
    rcases hst with hm | hst
    · rw [if_neg hm]
    · exact absurd rfl (hst _ hb _)
  rcases st with _ | ⟨y, v⟩ | z | _
  · exact step_still none (by simp only [freshAnswer, h]) (still (.inr fun b hb => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; simp))
  · by_cases hm : mu.length = 64
    swap
    · exact step_still none (by simp only [freshAnswer, h, if_neg hm]) (still (.inl hm))
    intro F
    rw [draws_pull _ h]
    have e (p : Plan M) (t) (ht : t ∈ (draws (lift Λ w (some r)) l).support) :
        plans Λ w (.place j mu) (mk w (⟨some r, l, pl⟩, T) (t.set j (k, x, .planned p))) =
        pure (some (p.u, p.pick, p.z.isSome), mk w (⟨some r, l, mu :: pl⟩,
          p.u.elim T fun u => Sim.write T (inputs mu (Sim.cellsAt (ρ := ρ) w.a.2 p.w u)) p.o) (t.set j (k, x, .placed p.z))) := by
      simp only [plans, Sim.answerBy, Sim.answer, mk, set_at ht h, if_pos hm, List.set_set]
    simp only [lift, Option.elim_some, mean_map]
    refine Eq.trans ?_ (congrArg _ (funext fun p => mean_congr _ fun t ht => by rw [e p t ht])).symm
    simp only [freshAnswer, h, if_pos hm, fixed_bind, fixed_pure, fixed_sample', mean_map, mean_bind, mean_pure, kernel, draws_set _ lt,
      late, mean_bind', mean_pure']
    refine congrArg _ (funext fun u => congrArg _ (funext fun o => ?_))
    generalize (u.bind fun u => pickAt (ρ := ρ) M.f w.g (vector w.a.2 w.s r) (Sim.cellsAt (ρ := ρ) w.a.2 v u) o) = p
    cases p with
    | none => simp only [Option.elim, mean_pure', lift, mean_pure]; rfl
    | some p => refine congrArg _ (funext fun b => ?_); cases b <;> simp only [lift, mean_pure] <;> rfl
  · exact step_still none (by simp only [freshAnswer, h]) (still (.inr fun b hb => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; simp))
  · exact step_still none (by simp only [freshAnswer, h]) (still (.inr fun b hb => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; simp))
theorem steps (c : Call M) (s : State M × Cover) (hs : Inv s) : Step Λ w G c s := by
  cases c with
  | hash y => exact step_hash y s
  | deal r => exact step_deal r s hs
  | toss k => exact step_toss k s
  | complete j off => exact step_complete j off s hs
  | place j mu => exact step_place j mu s hs
  | release j => exact step_release j s
theorem leaves_fixed {β : Type} {E : β → Prop} {p : P β} (h : Leaves E p) : ∀ a ∈ (fixed G p).support, E a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw q k ih => intro b hb; obtain ⟨a, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih a (h a) b ha
  | ask z k ih => exact ih _ (h _)
theorem keeps (c : Call M) (s : State M × Cover) (hs : Inv s) : Leaves (fun y => Inv y.2) (freshAnswer Λ w c s) := by
  obtain ⟨⟨key, l, pl⟩, T⟩ := s
  have set (j a pl' T') : Inv ((⟨key, l.set j a, pl'⟩, T') : State M × Cover) := fun h => by
    obtain rfl : l = [] := hs h
    rfl
  cases c with
  | hash y => exact leaves_map _ fun _ => hs
  | deal r => cases key with
    | none => exact fun h => by cases h
    | some r' => exact hs
  | toss k =>
    simp only [freshAnswer, answer]
    split_ifs with h
    · intro x e; rw [show key = none from e] at h; exact absurd h.1 (by simp)
    · exact hs
  | complete j off =>
    simp only [freshAnswer, answer]
    rcases l[j]? with _ | ⟨k, x, _ | _ | _ | _⟩
    exacts [hs, fun _ => set j _ _ _, hs, hs, hs]
  | place j mu =>
    simp only [freshAnswer]
    split
    · split_ifs
      exacts [fun _ _ _ => set j _ _ _, hs]
    · exact hs
  | release j => exact hs
end Early
open Common Common.Hop
theorem early : Early := fun ρ M Λ Even χ B => by
  refine le_of_le_of_eq (b := 1 * (tupled Even χ Λ).chance B + 0) (onTable_le_fixed _ _ _ _ _ _ _ B zero_le_one le_rfl fun G => ?_)
    (by rw [one_mul, add_zero])
  rw [ENNReal.ofReal_one, one_mul, ENNReal.ofReal_zero, add_zero]
  refine mean_mono _ fun w _ => (run_kernel (dealt' := (·.key.isSome)) (host' := Early.plans Λ)
    (last' := fun w => Sim.last (base w.g) w.a) w G (Early.kernel Λ w) Early.Inv ?_ ?_ (fun c s hs => Early.leaves_fixed (Early.keeps c s hs))
    (fun c s F hs => (Early.steps c s hs F).trans_le (le_of_eq ?_)) (B w.a) _ fun _ => rfl).trans (le_of_eq ?_)
  rotate_left 3
  · simp only [Early.kernel, draws, mean_map, mean_pure]; rfl
  · intro s t ht
    obtain ⟨l, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ht
    exact Option.isSome_map
  · rintro o ⟨⟨key, l, pl⟩, T⟩ t ht
    obtain ⟨l, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ht
    cases key with
    | none => exact le_rfl
    | some r =>
      refine le_of_eq (congrArg (fixed G · true) ?_)
      simp only [Sim.last, Early.mk, Option.map, Option.elim, Bool.not_false, Bool.and_true, id_map']
      rfl
  · rw [Early.kernel, mean_map]
end Ogive.Core
