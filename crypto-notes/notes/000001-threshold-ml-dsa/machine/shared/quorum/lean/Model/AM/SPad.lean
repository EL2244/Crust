import Model.PE.Hist
/-! Paths in the order of time, and padded paths. -/
namespace E2E.AD
open MM Skel Skel.Dist Classical
open E2E.PE (PMach unifT_prod unifT_mass)
variable {Ω Ω' σ σ' Q A : Type}

noncomputable def runs (st : σ → Q → Option (A × σ)) : σ → List (Q × A) → Option σ
  | s, [] => some s
  | s, e :: m => (st s e.1).bind fun r => if r.1 = e.2 then runs st r.2 m else none
theorem at_runs (M : PMach Ω σ Q A) (ω : Ω) (m l : Hist Q A) : M.at' ω (m.reverse ++ l) = (M.at' ω l).bind (runs (M.step ω) · m) := by
  induction m generalizing l with
  | nil => simp [runs]
  | cons e m ih =>
    rw [List.reverse_cons, List.append_assoc, ih]
    simp only [List.singleton_append, PMach.at', runs]
    cases M.at' ω l with
    | none => rfl
    | some s => simp only [Option.bind_some]; cases M.step ω s e.1 with
      | none => rfl
      | some r => simp only [Option.bind_some]; split <;> rfl
theorem runs_cons {st : σ → Q → Option (A × σ)} {s z : σ} {e : Q × A} {m} (h : runs st s (e :: m) = some z) :
    ∃ u, st s e.1 = some (e.2, u) ∧ runs st u m = some z := by
  simp only [runs, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a, u⟩, h1, h2⟩ := h
  split at h2
  · rename_i c; cases c; exact ⟨u, h1, h2⟩
  · cases h2
theorem runs_step {st : σ → Q → Option (A × σ)} {s u : σ} {e : Q × A} (h : st s e.1 = some (e.2, u)) (m) :
    runs st s (e :: m) = runs st u m := by simp only [runs, h, Option.bind_some, if_true]
theorem runs_append (st : σ → Q → Option (A × σ)) (s : σ) (m m' : List (Q × A)) : runs st s (m ++ m') = (runs st s m).bind (runs st · m') := by
  induction m generalizing s with
  | nil => rfl
  | cons e m ih =>
    simp only [List.cons_append, runs]
    cases st s e.1 with
    | none => rfl
    | some r => simp only [Option.bind_some]; split; exact ih _; rfl
theorem agrees_iff (M : PMach Ω σ Q A) (ω : Ω) (h : Hist Q A) : M.Agrees ω h ↔ ∃ z, runs (M.step ω) M.s0 h.reverse = some z := by
  have := at_runs M ω h.reverse []
  rw [List.reverse_reverse, List.append_nil] at this
  unfold PMach.Agrees; rw [this]; exact Option.isSome_iff_exists
theorem pr_fst {α β : Type} [FinT α] [FinT β] [Nonempty β] (p : α → Bool) : (unifT (α × β)).Pr (fun x => p x.1) = (unifT α).Pr p := by
  unfold Pr; rw [unifT_prod]
  exact E_congr _ fun a => by dsimp only; rw [E_const, unifT_mass, Rat.one_mul]

variable [FinT Ω] [FinT Ω'] (M : PMach Ω σ Q A) (M' : PMach Ω' σ' Q A)
theorem pr_pad (μ : Hist Q A → Nat)
    (H : ∀ h, (unifT Ω).Pr (fun ω => decide (M.Agrees ω h)) ≤ (unifT Ω').Pr (fun ω => decide (M'.Agrees ω h)) ∨
      ∃ q, (∀ ω s, M.at' ω h = some s → (M.step ω s q).isSome) ∧ ∀ a, μ ((q, a) :: h) < μ h) (h : Hist Q A) :
    (unifT Ω).Pr (fun ω => decide (M.Agrees ω h)) ≤ (unifT Ω').Pr fun ω => decide (M'.Agrees ω h) := by
  induction e : μ h using Nat.strongRecOn generalizing h with
  | _ n ih =>
  rcases H h with z | ⟨q, h1, h2⟩
  · exact z
  obtain ⟨U, u1⟩ := M.exists_ans h q
  obtain ⟨U', u2⟩ := M'.exists_ans h q
  obtain ⟨V, hn, hV⟩ := exists_cover (U ++ U')
  have a1 := fun ω => M.val_ask (fun _ : Unit => 1) q (fun _ => .ret ()) h ω hn fun a e => hV a (List.mem_append_left _ (u1 ω a e))
  have a2 := fun ω => M'.val_ask (fun _ : Unit => 1) q (fun _ => .ret ()) h ω hn fun a e => hV a (List.mem_append_right _ (u2 ω a e))
  simp only [PMach.val_ret, Rat.one_mul] at a1 a2
  have b1 : ∀ ω, ind (decide (M.Agrees ω h)) ≤ M.val (fun _ : Unit => 1) (.ask q fun _ => .ret ()) h ω := fun ω => by
    unfold PMach.val PMach.Agrees
    cases e : M.at' ω h with
    | none => simp
    | some s =>
      obtain ⟨r, z⟩ := Option.isSome_iff_exists.1 (h1 ω s e)
      simp [Prog.run, PMach.stepD, z]
  have b2 : ∀ ω, M'.val (fun _ : Unit => 1) (.ask q fun _ => .ret ()) h ω ≤ ind (decide (M'.Agrees ω h)) := fun ω => by
    unfold PMach.val PMach.Agrees
    cases e : M'.at' ω h with
    | none => simp
    | some s => simp only [Option.isSome_some, decide_true, ind_true]; exact E_test_le_one _ fun _ => ⟨zero_le_one', Rat.le_refl⟩
  unfold Pr at ih ⊢
  refine Rat.le_trans (E_mono _ b1) (Rat.le_trans ?_ (E_mono _ b2))
  rw [E_congr _ a1, E_congr _ a2, E_lsum, E_lsum]
  exact Skel.lsum_le fun a _ => ih _ (e ▸ h2 a) _ rfl

end E2E.AD
