import Block.Engine.Proof.BaseEach
import Block.Engine.Proof.BaseFlow
import Block.Engine.Proof.Witness.Plan
open Common.Coin MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (lawOf_family lawOf_family_bind lawOf_family_map lawOf_family_update lawOf_pure q)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β : Type} {exact : Bool}

@[simp] theorem upTo_ret (a : α) : upTo (G := G) (.ret a) = pure (.inl a) := rfl
@[simp] theorem upTo_pure (a : α) : upTo (G := G) (pure a) = pure (.inl a) := rfl
theorem upTo_quiet_bind {q : PartyProg G β} (hq : Quiet q) (f : β → PartyProg G α) : upTo (q >>= f) = q >>= fun b => upTo (f b) := by
  induction q with
  | ret b => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun i => ih i (hq i))
  | ask x k ih =>
    cases x with
    | draw l => exact congrArg (Prog.ask (Port.draw l)) (funext fun z => ih z (hq.2 z))
    | send m => exact absurd hq.1 (by simp)

section
variable {ι : Type} [Fintype ι]
theorem lawD_family_pure (v : ι → β) : lawD exact (family fun i => (pure (v i) : PartyProg G β)) = .pure v := by
  refine PMF.ext fun w => ?_
  rw [lawD_eq, lawOf_family]
  simp only [lawOf_pure, PMF.pure_apply]
  by_cases h : w = v
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), if_neg h]
theorem lawD_family_update_pure [DecidableEq ι] (O : ι → PartyProg G β) (j : ι) (v : β) :
    lawD exact (family (Function.update O j (pure v))) = (lawD exact (family O)).map (Function.update · j v) := by
  rw [lawD_eq, lawD_eq]
  have h1 : lawOf (portLaw exact) (family (Function.update O j (pure v))) = lawOf (portLaw exact)
      (family fun i => (if i = j then (fun _ => v) else id) <$> O i) := by
    refine lawOf_family_congr (portLaw exact) (portLaw exact) fun i => ?_
    by_cases hi : i = j
    · subst hi; simp only [Function.update_self, if_true, lawOf_map, lawOf_pure]
      exact (PMF.map_const _ _).symm
    · simp only [Function.update_of_ne hi, if_neg hi, id_map]
  rw [h1, lawOf_family_map]
  congr 1; funext w i
  by_cases hi : i = j
  · subst hi; simp
  · simp [hi]
theorem lawD_family_first [DecidableEq ι] (E : ι → PartyProg G β) (j : ι) :
    lawD exact (family E) = (lawD exact (E j)).bind fun x => lawD exact (family (Function.update E j (pure x))) := by
  have h := lawOf_family_update (portLaw exact) E j
  rw [← lawD_eq] at h
  rw [h, ← lawD_eq, lawD_bind]
  simp only [lawD_bind, lawD_pure]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun x => ?_)
  rw [lawD_family_update_pure]
  simp only [PMF.map, Function.comp_def]
  congr 1; funext w; congr 1; congr; exact Subsingleton.elim _ _
end

theorem together_zero (P : Finset (Party G)) (hub : (Party G → Sent G) → Party G → Got G) (p : Party G → PartyProg G (Option α)) :
    together P hub 0 p = pure fun _ => none := rfl
theorem together_succ (P : Finset (Party G)) (hub : (Party G → Sent G) → Party G → Got G) (n : ℕ) (p : Party G → PartyProg G (Option α)) :
    together P hub (n + 1) p = (do
      let r ← family fun j => if j ∈ P then upTo (p j) else pure (.inl none)
      if ∀ j ∈ P, (r j).isRight then
        together P hub n fun j => (r j).elim pure fun x => x.2 (hub (fun i => (r i).elim (fun _ => {}) (·.1)) j)
      else pure fun j => (r j).getLeft?.join) := rfl
theorem lawD_together_fly (P : Finset (Party G)) (hub : (Party G → Sent G) → Party G → Got G) (n : ℕ)
    (p : Party G → PartyProg G (Option α)) (m : Party G → Sent G) (k : Party G → Got G → PartyProg G (Option α))
    (h : ∀ j ∈ P, upTo (p j) = pure (.inr (m j, k j))) :
    lawD exact (together P hub (n + 1) p) = lawD exact (together P hub n fun j =>
      if j ∈ P then k j (hub (fun i => if i ∈ P then m i else {}) j) else pure none) := by
  rw [together_succ, lawD_bind]
  have hf : (fun j => if j ∈ P then upTo (p j) else (pure (.inl none) : PartyProg G _)) =
      fun j => pure (if j ∈ P then .inr (m j, k j) else .inl none) := by
    funext j; split_ifs with hj
    · exact h j hj
    · rfl
  rw [hf, lawD_family_pure, PMF.pure_bind, if_pos (fun j hj => by simp [hj])]
  have hm : (fun i => (if i ∈ P then (Sum.inr (m i, k i) : Option α ⊕ _) else .inl none).elim (fun _ => ({} : Sent G))
      (·.1)) = fun i => if i ∈ P then m i else {} := by
    funext i; by_cases hi : i ∈ P <;> simp [hi]
  rw [hm]
  congr 2; funext j; by_cases hj : j ∈ P <;> simp [hj]
theorem lawD_together_stop (P : Finset (Party G)) (hub : (Party G → Sent G) → Party G → Got G) (n : ℕ)
    (p : Party G → PartyProg G (Option α)) (r : Party G → Option α ⊕ Sent G × (Got G → PartyProg G (Option α)))
    (h : ∀ j ∈ P, upTo (p j) = pure (r j)) (hs : ∃ j ∈ P, (r j).isLeft) :
    lawD exact (together P hub (n + 1) p) = .pure fun j => if j ∈ P then (r j).getLeft?.join else none := by
  rw [together_succ, lawD_bind]
  have hf : (fun j => if j ∈ P then upTo (p j) else (pure (.inl none) : PartyProg G _)) =
      fun j => pure (if j ∈ P then r j else .inl none) := by
    funext j; split_ifs with hj
    · exact h j hj
    · rfl
  obtain ⟨j0, hj0, hl⟩ := hs
  rw [hf, lawD_family_pure, PMF.pure_bind, if_neg (fun hall => by
    have := hall j0 hj0; simp only [hj0, if_true] at this
    cases hr : r j0 <;> simp_all), lawD_pure]
  congr 1; funext j; by_cases hj : j ∈ P <;> simp [hj]
theorem lawD_together_ret (P : Finset (Party G)) (hP : P.Nonempty) (hub : (Party G → Sent G) → Party G → Got G) (n : ℕ)
    (p : Party G → PartyProg G (Option α)) (a : Party G → Option α) (h : ∀ j ∈ P, upTo (p j) = pure (.inl (a j))) :
    lawD exact (together P hub (n + 1) p) = .pure fun j => if j ∈ P then a j else none := by
  obtain ⟨j0, hj0⟩ := hP
  rw [lawD_together_stop P hub n p (fun j => .inl (a j)) h ⟨j0, hj0, rfl⟩]
  rfl
theorem lawD_together_quiet (P : Finset (Party G)) (hub : (Party G → Sent G) → Party G → Got G) (n : ℕ)
    (q : Party G → PartyProg G β) (hq : ∀ j, Quiet (q j)) (f : Party G → β → PartyProg G (Option α)) :
    lawD exact (together P hub (n + 1) fun j => q j >>= f j) =
      (lawD exact (family q)).bind fun x => lawD exact (together P hub (n + 1) fun j => f j (x j)) := by
  simp only [together_succ, lawD_bind]
  have : lawD exact (family fun j => if j ∈ P then upTo (q j >>= f j) else (pure (.inl none) : PartyProg G _)) =
      (lawD exact (family q)).bind fun x =>
        lawD exact (family fun j => if j ∈ P then upTo (f j (x j)) else (pure (.inl none) : PartyProg G _)) := by
    rw [lawD_eq, lawD_eq]
    rw [lawOf_family_congr (portLaw exact) (portLaw exact)
      (p' := fun j => q j >>= fun b => if j ∈ P then upTo (f j b) else (pure (.inl none) : PartyProg G _)) fun j => ?_]
    · rw [lawOf_family_bind, lawOf_bind]
      simp only [lawD_eq]
    · by_cases hj : j ∈ P
      · simp only [hj, if_true, upTo_quiet_bind (hq j)]
      · simp only [hj, if_false, lawOf_bind, lawOf_pure]; exact (PMF.bind_const _ _).symm
  rw [this, PMF.bind_bind]
theorem together_outside (P : Finset (Party G)) (hub : (Party G → Sent G) → Party G → Got G) (n : ℕ)
    {p p' : Party G → PartyProg G (Option α)} (h : ∀ j ∈ P, p j = p' j) : together P hub n p = together P hub n p' := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [together_succ, together_succ]
    congr 2; funext j; split_ifs with hj
    · rw [h j hj]
    · rfl
end MoulinBlock.Engine.Witness
