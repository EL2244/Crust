import Seed.Proof.SessionInv
/-! # A write to H(weigh; ·) at a header that nothing has read -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y]
namespace Frame
variable {w : Frame p Pr A K G Col k} {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

/-- The draws with the weights g at the header hd of dealer i in the run r. -/
def setW (r : w.τ.Run) (i : F) (hd : F → w.τ.PartD) (z : w.Draws Y) (g : G) : w.Draws Y :=
  { z with weigh := fun r' i' hd' => if (r', i', hd') = (r, i, hd) then g else z.weigh r' i' hd' }
/-- The member of process π holds a post with this header. -/
def HoldsAt (π : Pr) (m : Member p w.τ) (r : w.τ.Run) (i : F) (hd : F → w.τ.PartD) : Prop :=
  (w.attempt π, m.joins) = r ∧ ∃ d o, m.held i = some (d, o) ∧ d.1 = hd
def Touched (rule : w.Rule) (z : w.Draws Y) (xs : List w.Call) (r : w.τ.Run) (i : F) (hd : F → w.τ.PartD) : Prop :=
  .hashWeigh r i hd ∈ xs ∨ ∃ π, HoldsAt π ((after rule z xs).mem π) r i hd
/-- The header of an honest dealer. -/
def Own (z : w.Draws Y) (r : w.τ.Run) (i : F) (hd : F → w.τ.PartD) : Prop := w.Live r i ∧ hd = hparts z r i

variable {i : F} {hd : F → w.τ.PartD} {g : G} {π : Pr} {m : Member p w.τ}
theorem setW_get : (setW r i hd z g).weigh r i hd = g := by simp [setW]
theorem setW_self : setW r i hd z (z.weigh r i hd) = z := by
  cases z
  simp only [setW, Draws.mk.injEq, true_and, and_true]
  funext r' i' hd'
  split_ifs with h
  · cases h; rfl
  · rfl
theorem setW_setW {g' : G} : setW r i hd (setW r i hd z g) g' = setW r i hd z g' := by
  simp only [setW, Draws.mk.injEq, true_and, and_true]
  funext r' i' hd'
  split_ifs <;> rfl
theorem setW_other {r' i' hd'} (h : (r', i', hd') ≠ (r, i, hd)) :
    (setW r i hd z g).weigh r' i' hd' = z.weigh r' i' hd' :=
  if_neg h
theorem hparts_setW (r' : w.τ.Run) (i' : F) : hparts (setW r i hd z g) r' i' = hparts z r' i' := rfl
end Frame
section Machine
variable {τ : Types} (q : Plan p τ) (e : Env p τ) (m : Member p τ) (W : τ.Run → F → (F → τ.PartD) → τ.G) (x : Inbox p τ)
/-- The process with another table for H(weigh; ·). -/
def Env.reweigh : Env p τ := { e with weigh := W }
variable {q e m W x}
theorem checked_reweigh {i j d κ rest} (h : W (runOf q e m) i d.1 = e.weigh (runOf q e m) i d.1) :
    checked q (e.reweigh W) m i j d κ rest = checked q e m i j d κ rest := by
  unfold checked
  rw [← h]
  rfl
theorem receive_reweigh {i : F} (h : ∀ a, receive q e m x i = some a →
    W (runOf q e m) i a.1.1.1 = e.weigh (runOf q e m) i a.1.1.1) :
    receive q (e.reweigh W) m x i = receive q e m x i := by
  revert h
  unfold receive
  split
  · rename_i d part _ _
    by_cases h1 : i ∉ members e m
    · intro _
      rw [if_pos h1, if_pos (show i ∉ members (e.reweigh W) m from h1)]
    rw [if_neg h1, if_neg (show ¬ i ∉ members (e.reweigh W) m from h1)]
    by_cases h2 : i = e.me
    · intro _
      rw [if_pos h2, if_pos (show i = (e.reweigh W).me from h2)]
      rfl
    rw [if_neg h2, if_neg (show ¬ i = (e.reweigh W).me from h2), show (e.reweigh W).me = e.me from rfl]
    cases part.filter fun y => q.part (some y) = d.1 e.me with
    | none => intro _; rfl
    | some y =>
      intro h
      have := h _ rfl
      dsimp only at this ⊢
      rw [checked_reweigh this]
      rfl
  · intro _; rfl
theorem deal_aux (c : Prop) [Decidable c]
    (h : c → W (runOf q e m) e.me (dealing q e m).1 = e.weigh (runOf q e m) e.me (dealing q e m).1) :
    (if c then some (m, .run (runOf q e m), .deal (dealing q (e.reweigh W) m), parts q e m, fun _ => none) else none :
      Out p τ) =
      if c then some (m, .run (runOf q e m), .deal (dealing q e m), parts q e m, fun _ => none) else none := by
  split_ifs with hc
  · have := h hc
    congr 4
    unfold dealing at this ⊢
    dsimp only at this ⊢
    rw [← this]
    rfl
  · rfl
theorem round_reweigh (h1 : ∀ m' y, m.last = some .join → round q e m x = some (m', y) →
      W (runOf q e m') e.me (dealing q e m').1 = e.weigh (runOf q e m') e.me (dealing q e m').1)
    (h3 : ∀ i, ∀ d ∈ m.held i, W (runOf q e m) i d.1.1 = e.weigh (runOf q e m) i d.1.1)
    (h2 : ∀ m' y, round q e m x = some (m', y) → ∀ i, ∀ d ∈ m'.held i,
      W (runOf q e m') i d.1.1 = e.weigh (runOf q e m') i d.1.1) :
    round q (e.reweigh W) m x = round q e m x := by
  revert h1 h2
  unfold round
  split
  · intro _ _; rfl
  · rename_i hl
    intro h1 _
    exact deal_aux _ fun hc => h1 _ _ hl (if_pos hc)
  · intro _ h2
    have e' : ∀ i, receive q (e.reweigh W) m x i = receive q e m x i :=
      fun i => receive_reweigh fun a ha => h2 _ _ rfl i a.1 (by simp [ha])
    unfold state
    simp only [e']
    rfl
  · intro _ _; rfl
  · intro _ _
    have e' : (fun i => ((m.tally i).1, {j ∈ (m.tally i).2 | ¬ ∃ d ∈ m.held i, reopens q (e.reweigh W) m x i j d.1})) =
        fun i => ((m.tally i).1, {j ∈ (m.tally i).2 | ¬ ∃ d ∈ m.held i, reopens q e m x i j d.1}) := by
      funext i
      congr 1
      ext j
      simp only [mem_filter]
      refine and_congr_right fun _ => not_congr (exists_congr fun d => and_congr_right fun hd => ?_)
      unfold reopens
      simp only [checked_reweigh (h3 i d hd)]
    unfold file
    rw [e']
    rfl
  all_goals intro _ _; rfl
/-- A process that deals is on its join list of T members or more. -/
theorem deal_live {m' y} (h : deal q e m x = some (m', y)) : e.me ∈ members e m' ∧ p.T e.s ≤ #(members e m') := by
  unfold deal at h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  have hm := hc.2
  refine ⟨mem_filter.2 ⟨?_, by rw [hm]; rfl⟩, hc.1⟩
  by_contra hn
  revert hm
  dsimp only
  split
  · rw [if_neg hn]; simp
  · simp
end Machine
namespace Frame
variable {w : Frame p Pr A K G Col k} {N B : ℕ} {ε η : ℝ} {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State}
  {r : w.τ.Run} {xs ys : List w.Call} {i : F} {hd : F → w.τ.PartD} {g : G} {π : Pr} {m : Member p w.τ}

theorem round_setW (x : Inbox p w.τ) (h1 : ¬ Own z r i hd) (h3 : ¬ HoldsAt π m r i hd)
    (h2 : ∀ m' y, round w.plan (w.env z π) m x = some (m', y) → ¬ HoldsAt π m' r i hd) :
    round w.plan (w.env (setW r i hd z g) π) m x = round w.plan (w.env z π) m x := by
  refine round_reweigh (e := w.env z π) (W := (setW r i hd z g).weigh) (fun m' y hl h => setW_other fun e => ?_)
    (fun i' d h => setW_other fun e => ?_) fun m' y h i' d h' => setW_other fun e => ?_
  · rw [dealing_eq] at e
    cases e
    simp only [round, hl] at h
    exact h1 ⟨deal_live h, rfl⟩
  · cases e
    exact h3 ⟨rfl, d.1, d.2, h, rfl⟩
  · cases e
    exact h2 _ _ h ⟨rfl, d.1, d.2, h', rfl⟩

theorem out_setW (x : Inbox p w.τ) (h1 : ¬ Own z r i hd) (h3 : ¬ HoldsAt π (σ.mem π) r i hd)
    (h2 : ∀ m' y, out z σ π x = some (m', y) → ¬ HoldsAt π m' r i hd) :
    out (setW r i hd z g) σ π x = out z σ π x := by
  revert h2
  unfold out
  split_ifs
  · exact fun h2 => round_setW _ h1 h3 h2
  · exact fun _ => rfl

theorem HoldsAt.mono (hi : Inv z σ) (h : σ.Le σ') (hh : HoldsAt π (σ.mem π) r i hd) : HoldsAt π (σ'.mem π) r i hd := by
  obtain ⟨e, d, o, h1, h2⟩ := hh
  have h3 : 3 ≤ (σ.mem π).rank := by
    by_contra hn
    rw [(hi.good π).held0 (by omega)] at h1
    cases h1
  exact ⟨by rw [(h.mem π).joins (by omega)]; exact e, d, o, by rw [(h.mem π).held h3]; exact h1, h2⟩
theorem Touched.mono (hw : w.Ok N B ε η) (h : ys <:+ xs) (ht : Touched rule z ys r i hd) : Touched rule z xs r i hd :=
  ht.imp (fun a => h.subset a) fun ⟨π, a⟩ => ⟨π, a.mono (inv_after hw) (le_after h)⟩

theorem out_untouched {x : Inbox p w.τ} (hw : w.Ok N B ε η) (h1 : ¬ Own z r i hd)
    (ht : ¬ Touched rule z (.round π x :: xs) r i hd) :
    out (setW r i hd z g) (after rule z xs) π x = out z (after rule z xs) π x :=
  out_setW x h1 (fun a => ht (Touched.mono hw (List.suffix_cons _ _) (.inr ⟨π, a⟩))) fun m' y e a =>
    ht (.inr ⟨π, by rw [after_cons]; simp only [step, e, Function.update_self]; exact a⟩)
theorem after_setW (hw : w.Ok N B ε η) (h1 : ¬ Own z r i hd) (ht : ¬ Touched rule z xs r i hd) :
    after rule (setW r i hd z g) xs = after rule z xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [after_cons, after_cons, ih fun a => ht (a.mono hw (List.suffix_cons _ _))]
    cases x with
    | round π x => simp only [step, out_untouched hw h1 ht]
    | _ => rfl
theorem rep_setW (hw : w.Ok N B ε η) (h1 : ¬ Own z r i hd) (ht : ¬ Touched rule z xs r i hd) (real : Bool)
    {x : w.Call} (hx : x :: ys <:+ xs) : rep rule real (setW r i hd z g) ys x = rep rule real z ys x := by
  have t1 : ¬ Touched rule z (x :: ys) r i hd := fun a => ht (a.mono hw hx)
  have t2 : ¬ Touched rule z ys r i hd := fun a => t1 (a.mono hw (List.suffix_cons _ _))
  unfold rep
  rw [after_setW hw h1 t1, after_setW hw h1 t2]
  cases x with
  | round π x => simp only [reply, out_untouched hw h1 t1]
  | hashWeigh r' i' hd' => exact setW_other fun e => by cases e; exact t1 (.inl (List.mem_cons_self ..))
  | _ => rfl
end Frame
end Seed.Session
