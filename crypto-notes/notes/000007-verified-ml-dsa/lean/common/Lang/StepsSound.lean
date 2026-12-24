import Lang.StepsKeep
/-! The static bound holds for every oracle and all byte strings of bounded length. -/
namespace MlDsa.Lang

theorem turns_le {w : Nat → St → Nat} {f : Nat → St → Option St} {I : St → Prop} {u c : Nat}
    (h : ∀ k s, k ≤ u → I s → w k s ≤ c ∧ ∀ t, f k s = some t → I t) (n k : Nat) (s : St) (hk : ∀ j, j < k + n → k ≤ j → j ≤ u) (hs : I s) :
    turns w f n k s ≤ n * (1 + c) := by
  induction n generalizing k s with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h1 := h k s (hk k (by omega) (Nat.le_refl _)) hs
    rw [turns, Nat.succ_mul]
    cases e : f k s with
    | none => simp only [Option.elim]; omega
    | some t =>
      have := ih (k + 1) t (fun j _ _ => hk j (by omega) (by omega)) (h1.2 t e)
      simp only [Option.elim]; omega

theorem work_le (O : Oracle) (c : Stmt) : ∀ {A : Caps} {Γ : List Nat} {s : St} {z : Nat × List Nat}, steps c A Γ = some z → Capped A Γ s →
    work O c s ≤ z.1 := by
  induction c with
  | skip | stop => intro _ _ _ _ hn _; cases hn; exact Nat.le_refl _
  | seq a b iha ihb =>
    intro _ _ s _ hn hs
    simp only [steps, atOnce_eq, Option.bind_eq_some_iff] at hn
    obtain ⟨x, hx, y, hy, hn⟩ := hn
    cases hn
    refine Nat.add_le_add (iha hx hs) ?_
    cases e : (full O a s []).1 with
    | none => exact Nat.zero_le _
    | some t => exact ihb hy (exec_capped O a hx hs [] t e)
  | set x e | reveal x e => intro _ _ _ _ hn hs; exact Nat.le_of_eq (hs.bindVar hn (Nat.le_refl _)).1.symm
  | put a i e =>
    intro _ _ _ _ hn _
    simp only [steps] at hn
    split at hn <;> cases hn
    exact Nat.le_refl _
  | ite c a b iha ihb =>
    intro _ _ _ _ hn hs
    simp only [steps, allAtOnce_eq, Option.bind_eq_some_iff] at hn
    obtain ⟨x, hx, y, hy, hn⟩ := hn
    cases hn
    simp only [work]
    split
    · have := ihb hy hs; omega
    · next d => have := iha hx (hs.granted c d); omega
  | «for» i lo hi b ih =>
    intro A Γ s _ hn hs
    simp only [steps, atOnce_eq, allAtOnce_eq, Option.bind_eq_some_iff] at hn
    obtain ⟨y, hy, x, hx, hn⟩ := hn
    split at hn <;> cases hn
    next c =>
    rw [Bool.and_eq_true] at c
    refine Nat.add_le_add_left (Nat.le_trans (turns_le (u := hi.top A Γ) (fun k t hk ht => ⟨ih hx (ht.bindVar hy hk).2, fun r e =>
      (exec_capped O b hx (ht.bindVar hy hk).2 [] r e).mono (underTop_le c.2)⟩) _ _ _ (fun j _ _ => ?_) (hs.mono (underTop_le c.1)))
      (Nat.mul_le_mul_right _ (le_gap hs lo hi))) _
    have := hi.val_le hs
    omega
  | call h body res x args arrs ih =>
    intro A Γ s z hn hs
    simp only [steps, allAtOnce_eq, Option.bind_eq_some_iff] at hn
    obtain ⟨y, hy, hn⟩ := hn
    have h1 := hs.callee h args arrs
    have h2 := ih hy h1.1
    have h3 : (arrs.map (·.work s)).sum ≤ (arrs.map (·.steps A Γ)).sum := sum_map_mono (Slice.work_le hs) arrs
    have h4 := h1.2
    cases x with
    | none => cases hn; simp only [work]; omega
    | some x => rw [(hs.bindVar hn (Nat.le_refl _)).1]; simp only [work]; omega
  | xof d y ys =>
    intro _ _ _ _ hn hs
    simp only [steps] at hn
    split at hn <;> cases hn
    exact Nat.mul_le_mul (Nat.add_le_add_left (Nat.div_le_div_right (y.work_le hs)) _)
      (Nat.add_le_add_left (sum_map_mono (Slice.work_le hs) ys) _)
  | reveals y z =>
    intro _ _ _ _ hn hs
    simp only [steps] at hn
    split at hn <;> cases hn
    have := y.work_le hs; have := z.work_le hs
    simp only [work]; omega
  | reply y z =>
    intro _ _ _ _ hn hs
    cases hn
    have := y.work_le hs; have := z.work_le hs
    simp only [work]; omega

theorem Proc.capped (p : Proc) {L : Nat} {ins : List Bytes} (hl : ins.length = 4) (hi : ∀ b ∈ ins, b.length ≤ L ∧ ∀ x ∈ b, x < 256) :
    Capped (p.head.lim (List.replicate 4 L) (List.replicate 4 255)) (p.head.start []) (p.head.frame [] (ins.map (·.toArray))) ∧
    (p.head.frame [] (ins.map (·.toArray))).words ≤ frameWords (p.head.lim (List.replicate 4 L) (List.replicate 4 255)) (p.head.start []) := by
  have k : ∀ (m : Array Nat → Nat) (c : Nat), m #[] = 0 → (∀ b ∈ ins, m b.toArray ≤ c) → ∀ a,
      m ((ins.map (·.toArray)).getD a #[]) ≤ (List.replicate 4 c).getD a 0 := fun m c h0 h a => by
    rw [← hl, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_replicate]
    cases e : ins[a]? with
    | none => exact Nat.le_trans (Nat.le_of_eq h0) (Nat.zero_le _)
    | some b => rw [if_pos (List.getElem?_eq_some_iff.1 e).1]; exact h b (List.mem_of_getElem? e)
  exact Capped.frame p.head rfl (fun _ => Nat.le_refl _) (by simp [hl]) (by simp [hl]) (k Array.size L rfl fun b hb => (hi b hb).1)
    fun a i => k (rd · i) 255 rfl (fun b hb => Nat.le_of_lt_succ (Bnd.toArray (by decide) (hi b hb).2 i)) a

/-- **Steps.** On four byte strings of at most L bytes, a call does at most the work that the static bound says. -/
theorem Proc.work_le {p : Proc} {L n : Nat} (hn : (p.stepsAt L).any (· ≤ n) = true) (O : Oracle) (ins : List Bytes) (hl : ins.length = 4)
    (hi : ∀ b ∈ ins, b.length ≤ L ∧ ∀ x ∈ b, x < 256) : p.work O ins ≤ n := by
  have hf := p.capped hl hi
  simp only [Proc.stepsAt, Option.any_eq_true, Option.map_eq_some_iff, decide_eq_true_eq] at hn
  obtain ⟨_, ⟨z, hz, rfl⟩, hn⟩ := hn
  exact Nat.le_trans (Nat.add_le_add hf.2 (Lang.work_le O _ hz hf.1)) hn

end MlDsa.Lang
