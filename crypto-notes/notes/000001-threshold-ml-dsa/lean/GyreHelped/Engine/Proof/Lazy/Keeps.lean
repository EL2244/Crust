import GyreHelped.Engine.Proof.Lazy.Batch
import GyreHelped.Engine.Proof.Leaves
import GyreHelped.Engine.Proof.Carry.Step.Frame
/-! # The simulator keeps its state tidy

A process appends to its counts those of a dealing of its plan, which are small, and a take is recorded only if its request meets
the rules, so that its level is one of the key's. -/
noncomputable section
namespace GyreHelped.Engine.Lazy
open Classical Finset Function Common Polynomial
variable {p : Setup} {L : Layer.LockField} {Q : Type} {R : Q → Type}

theorem leaves_serve_fst {Q' α σ : Type} {R' : Q' → Type} {P : α → Prop} {c : Prog Q R α} (hc : Leaves P c)
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun r => P r.1) (c.serve h s) := by
  induction c generalizing s with
  | ret a => exact hc
  | draw d f ih => exact fun b => ih b (hc b) s
  | ask x f ih => exact leaves_bind_all (h x s) fun r => ih r.1 (hc r.1) r.2

theorem stepPlan_few {κ : ℕ} {α : Type} (mk : Marks p κ) (j : Fin p.M) (cv : ℕ → ℕ → Fq)
    (sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) {P : Plan κ Fq α} {x : Proc p κ} {n : ℕ} (hP : Fit P n)
    (few : Few x) (mv : Move p L) (said : Log p) :
    Leaves (fun y => Few y.2.1) (stepPlan (Q := Q) (R := R) mk j cv sent (P.run x.view) mv x said) := by
  generalize hc : P.run x.view = c
  unfold stepPlan
  dsimp only
  split
  · exact few
  split
  case h_1 =>
    intro c hc'
    rcases List.mem_append.1 hc' with h | h
    · exact few c h
    · rw [List.mem_singleton.1 h]; exact hP.deals hc
  case h_9 => exact leaves_map _ (leaves_all _ fun r => few)
  all_goals
    refine leaves_pure _ ?_
    repeat' (first | exact few | split)

theorem few_set {κ : ℕ} {l : List (Proc p κ)} (h : ∀ x ∈ l, Few x) (n : ℕ) {y : Proc p κ} (hy : Few y) : ∀ x ∈ l.set n y, Few x :=
  fun x hx => (List.mem_or_eq_of_mem_set hx).elim (h x) fun e => e ▸ hy
theorem few_start {κ : ℕ} {l : List (Proc p κ)} (h : ∀ x ∈ l, Few x) (a : Role p) (r : Run p) (t : TaskNo p) (pk : Rho × Vec 6 Fq) :
    ∀ x ∈ l ++ [Proc.start a r t pk], Few x := fun x hx => by
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · rw [List.mem_singleton.1 hx]; exact nofun

variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
theorem procStep_tidy (plant : Plant p L) (ω : Table p L) (mv : Move p L) (n : PId) {s : State p L} (h : Tidy s) :
    Leaves (fun y => Tidy y.2) (procStep (Q := Q) (R := R) expandA sl plant ω mv n s) := by
  cases n with
  | inl n =>
    unfold procStep
    dsimp only
    split
    · rename_i x hx
      split
      · exact leaves_map _ (leaves_mono (stepPlan_few _ _ _ _ (fit_signPlan expandA ω x x.view)
          (h.batches x (List.mem_of_getElem? hx)) mv s.said) fun y hy => ⟨few_set h.batches n hy, h.keys, h.takes⟩)
      · exact h
    · exact h
  | inr n =>
    cases hx : s.keys[n]? with
    | none => unfold procStep; simp only [hx]; exact h
    | some x =>
      have few := h.keys x (List.mem_of_getElem? hx)
      cases hp : x.party with
      | inl j =>
        rw [procStep_key expandA sl plant ω mv hx hp]
        obtain ⟨b, l, e, -⟩ := keyPre_spec (sl := sl) mv (x.keyAt expandA sl ω x.view) x j s
        rw [e]
        exact leaves_map _ (leaves_mono (stepPlan_few _ _ _ _ (fit_keyPlan expandA sl ω x x.view) few mv _) fun y hy =>
          ⟨h.batches, few_set h.keys n hy, h.takes⟩)
      | inr i =>
        unfold procStep
        simp only [hx]
        split
        · rename_i j hj; cases hp.symm.trans hj
        · split
          · refine leaves_pure _ ?_
            split_ifs
            · exact ⟨h.batches, few_set h.keys n few, h.takes⟩
            · exact h
          · exact h

theorem answerWith_tidy (hp : p.Ok) (plant : Plant p L) (ω : Table p L) (mv : Move p L) {s : State p L} (h : Tidy s) :
    Leaves (fun y => Tidy y.2) (answerWith (Q := Q) (R := R) H expandA sl plant ω mv s) := by
  cases mv with
  | deal n _ | take n _ _ | send n | shown n _ | echo n | pass n | lists n _ | sealed n _ | toss n =>
    exact procStep_tidy expandA sl plant ω _ n h
  | start j r t =>
    refine leaves_pure _ ?_
    split
    · split_ifs
      · exact ⟨few_start h.batches _ _ _ _, h.keys, h.takes⟩
      · exact h
    · exact h
  | keygen x r =>
    refine leaves_pure _ ?_
    split_ifs
    · exact ⟨h.batches, few_start h.keys _ _ _ _, h.takes⟩
    · exact h
  | join n ns =>
    refine leaves_pure _ ?_
    dsimp only
    split
    · rename_i x hx
      split_ifs
      · exact ⟨few_set h.batches n (h.batches x (List.mem_of_getElem? hx)), h.keys, h.takes⟩
      · exact h
    · exact h
  | accept i lab named =>
    simp only [answerWith]
    split
    · refine leaves_pure _ ?_
      split_ifs with h1 h2
      · refine ⟨h.batches, h.keys, fun y hy => ?_⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact h.takes y hy
        · rw [List.mem_singleton.1 hy]
          have := (hp.2.2.2.2.2.2.1 _ h1.2.2.1.2.2.2.1).2
          show lab.req.level ≤ p.M
          omega
      · exact ⟨h.batches, h.keys, h.takes⟩
      · exact h
    · exact h
  | _ =>
    simp only [answerWith]
    repeat' (first
      | exact h
      | exact Tidy.mk h.batches h.keys h.takes
      | refine leaves_pure _ ?_
      | refine leaves_map _ (leaves_all _ fun _ => ?_)
      | refine leaves_bind_all _ fun _ => ?_
      | split)

theorem simHost_tidy (hp : p.Ok) (g : ℕ) (pk : (Rho × Mat) × Vec 6 Fq) (ω : Table p L) (mv : Move p L) {z : SimState p L}
    (h : Tidy z.s) : Leaves (fun y => Tidy y.2.s) (simHost H expandA sl g pk ω mv z) :=
  leaves_map _ (leaves_serve_fst (P := fun y : mv.Reply × State p L => Tidy y.2) (answerWith_tidy H expandA sl hp _ ω mv h) _ _)

attribute [local irreducible] simHost in
/-- **The simulator's answer keeps the state tidy.** -/
theorem keeps : Keeps := by
  intro p L sl H expandA g n pk ω mv z hp _ h
  have hs := fun mv => simHost_tidy H expandA sl hp g pk ω mv h
  cases mv with
  | accept i lab named =>
    simp only [simAnswer]
    refine leaves_bind (leaves_mono (hs _) fun y hy => ?_)
    obtain ⟨ok, z'⟩ := y
    dsimp only at hy ⊢
    repeat' (first
      | exact hy
      | refine leaves_pure _ ?_
      | refine leaves_bind_all _ fun _ => ?_
      | split)
  | _ =>
    simp only [simAnswer]
    repeat' (first
      | exact hs _
      | exact h
      | exact Tidy.mk h.batches h.keys h.takes
      | refine leaves_pure _ ?_
      | refine leaves_map _ (leaves_all _ fun _ => ?_)
      | refine leaves_bind_all _ fun _ => ?_
      | split)
end GyreHelped.Engine.Lazy
