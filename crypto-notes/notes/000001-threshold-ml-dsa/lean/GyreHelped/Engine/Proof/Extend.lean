import GyreHelped.Engine.Proof.Leaves
/-! # Later states extend earlier ones -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {Q : Type} {R : Q → Type}

theorem Proc.Grows.refl (x : Proc p κ) : Proc.Grows x x :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ h => h, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
    fun h => ⟨h, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem Proc.Grows.trans {x y z : Proc p κ} (h : Proc.Grows x y) (h' : Proc.Grows y z) : Proc.Grows x z := by
  refine ⟨⟨h'.same.1.trans h.same.1, h'.same.2.1.trans h.same.2.1, h'.same.2.2.1.trans h.same.2.2.1,
      h'.same.2.2.2.trans h.same.2.2.2⟩, fun ns hn => h'.nonces ns (h.nonces ns hn), h.dealNamed.trans h'.dealNamed,
    h.counts.trans h'.counts, h.takeNamed.trans h'.takeNamed, h.got.trans h'.got, h.view.trans h'.view, fun hh => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.halted hh
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h'.halted a1
  exact ⟨b1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩
theorem grows_set {l : List (Proc p κ)} {n : ℕ} {x x' : Proc p κ} (hx : l[n]? = some x) (hg : Proc.Grows x x')
    (m : ℕ) (y : Proc p κ) (hy : l[m]? = some y) : ∃ y', (l.set n x')[m]? = some y' ∧ Proc.Grows y y' := by
  by_cases h : n = m
  · subst h
    obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
    exact ⟨x', by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1], hg⟩
  · exact ⟨y, by rw [List.getElem?_set_ne h, hy], Proc.Grows.refl y⟩
theorem grows_append (l : List (Proc p κ)) (z : Proc p κ) (m : ℕ) (y : Proc p κ) (hy : l[m]? = some y) :
    ∃ y', (l ++ [z])[m]? = some y' ∧ Proc.Grows y y' :=
  ⟨y, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1, hy], Proc.Grows.refl y⟩
theorem grows_same (l : List (Proc p κ)) (m : ℕ) (y : Proc p κ) (hy : l[m]? = some y) :
    ∃ y', l[m]? = some y' ∧ Proc.Grows y y' := ⟨y, hy, Proc.Grows.refl y⟩

theorem Extends.refl (s : State p L) : Extends s s :=
  ⟨grows_same _, grows_same _, List.suffix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
    ⟨le_rfl, fun _ _ h => h⟩, List.prefix_rfl, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem Extends.trans {s s' s'' : State p L} (h : Extends s s') (h' : Extends s' s'') : Extends s s'' := by
  refine ⟨fun n x hx => ?_, fun n x hx => ?_, h.said.trans h'.said, h.born.trans h'.born, h.accepted.trans h'.accepted,
    h.spent.trans h'.spent, ⟨h.nonces.1.trans h'.nonces.1, fun k i hk => h'.nonces.2 k i (h.nonces.2 k i hk)⟩,
    h.takes.trans h'.takes, fun a j m hm => h'.msg1 a j m (h.msg1 a j m hm), fun a j e he => h'.e2 a j e (h.e2 a j e he),
    fun a j v hv => h'.v3 a j v (h.v3 a j v hv)⟩
  · obtain ⟨y, hy, g⟩ := h.batches n x hx
    obtain ⟨z, hz, g'⟩ := h'.batches n y hy
    exact ⟨z, hz, g.trans g'⟩
  · obtain ⟨y, hy, g⟩ := h.keys n x hx
    obtain ⟨z, hz, g'⟩ := h'.keys n y hy
    exact ⟨z, hz, g.trans g'⟩
/-- Prepending to the log extends. -/
theorem extends_said (s : State p L) (l : List (Fin p.M × Said p)) : Extends s { s with said := l ++ s.said } :=
  { Extends.refl s with said := List.suffix_append _ _ }

/-! ## A step of a plan -/

/-- An entry of the log is a label. -/
def Said.isLabel : Said p → Bool | .label _ => true | _ => false
/-- What a step of a plan does: the process grows, with the same party and nonces, and the log gains entries at its head, none of
them a label. -/
def StepOk (x : Proc p κ) (said : Log p) (y : List (List Fq) × Proc p κ × Log p) : Prop :=
  Proc.Grows x y.2.1 ∧ y.2.1.party = x.party ∧ y.2.1.nonces = x.nonces ∧
    ∃ l, y.2.2 = l ++ said ∧ ∀ e ∈ l, e.2.isLabel = false
theorem stepOk_proc (x x' : Proc p κ) (said : Log p) (m : List (List Fq)) (h : Proc.Grows x x')
    (h1 : x'.party = x.party) (h2 : x'.nonces = x.nonces) : StepOk x said (m, x', said) :=
  ⟨h, h1, h2, [], rfl, by simp⟩
theorem stepOk_say (x : Proc p κ) (said : Log p) (m : List (List Fq)) (e : Fin p.M × Said p) (he : e.2.isLabel = false) :
    StepOk x said (m, x, e :: said) := ⟨Proc.Grows.refl x, rfl, rfl, [e], rfl, by simpa using he⟩
theorem grows_next {x : Proc p κ} (h : x.halted = false) (i : Input κ) : Proc.Grows x { x with view := x.view ++ [i] } :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ h => h, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
    List.prefix_append _ _, fun hh => by simp [h] at hh⟩
theorem grows_halt (x : Proc p κ) : Proc.Grows x { x with halted := true } :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ h => h, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem grows_dealt {x : Proc p κ} (h : x.halted = false) (e : Role p → ℕ → Fq) (c : Deal.Count) :
    Proc.Grows x { x with view := x.view ++ [.dealt], dealNamed := x.dealNamed ++ [e], counts := x.counts ++ [c] } :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ h => h, List.prefix_append _ _, List.prefix_append _ _, List.prefix_rfl, List.prefix_rfl,
    List.prefix_append _ _, fun hh => by simp [h] at hh⟩
theorem grows_taken {x : Proc p κ} (h : x.halted = false) (e : Role p → ℕ → Fq) (g : Role p → List Fq) :
    Proc.Grows x { x with view := x.view ++ [.taken], takeNamed := x.takeNamed ++ [e], got := x.got ++ [g] } :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ h => h, List.prefix_rfl, List.prefix_rfl, List.prefix_append _ _, List.prefix_append _ _,
    List.prefix_append _ _, fun hh => by simp [h] at hh⟩

/-- Marks that make no label. -/
def Marks.NoLabel (mk : Marks p κ) : Prop :=
  (∀ V, (mk.echo V).isLabel = false) ∧ ∀ f, mk.sealOf = some f → ∀ V v, (f V v).isLabel = false
theorem stepPlan_ok {α : Type} (mk : Marks p κ) (hm : mk.NoLabel) (j : Fin p.M) (cv : ℕ → ℕ → Fq)
    (sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) (c : Plan κ Fq α) (mv : Move p L) (x : Proc p κ)
    (said : Log p) : Leaves (StepOk x said) (stepPlan (Q := Q) (R := R) mk j cv sent c mv x said) := by
  unfold stepPlan
  split
  · exact stepOk_proc x x said [] (Proc.Grows.refl x) rfl rfl
  rename_i hh
  have hf : x.halted = false := by simpa using hh
  split
  all_goals first
    | exact leaves_map _ (leaves_all _ fun r => stepOk_proc _ _ _ _ (grows_next hf _) rfl rfl)
    | skip
  all_goals (try split)
  all_goals (try dsimp only)
  all_goals (try split_ifs)
  all_goals first
    | exact stepOk_proc _ _ _ _ (Proc.Grows.refl _) rfl rfl
    | exact stepOk_proc _ _ _ _ (grows_next hf _) rfl rfl
    | exact stepOk_proc _ _ _ _ (grows_halt _) rfl rfl
    | exact stepOk_proc _ _ _ _ (grows_dealt hf _ _) rfl rfl
    | exact stepOk_proc _ _ _ _ (grows_taken hf _ _) rfl rfl
    | exact stepOk_say _ _ _ _ (hm.1 _)
    | (rename_i f hf'; exact stepOk_say _ _ _ _ (hm.2 f hf' _ _))

/-! ## A move -/

theorem extends_batchStep {s : State p L} {n : ℕ} {x : Proc p p.κ} (hx : s.batches[n]? = some x)
    {y : List (List Fq) × Proc p p.κ × Log p} (hy : StepOk x s.said y) :
    Extends s { s with batches := s.batches.set n y.2.1, said := y.2.2 } := by
  obtain ⟨hg, -, -, l, hl, -⟩ := hy
  rw [hl]
  exact { extends_said s l with batches := grows_set hx hg }
theorem extends_keyStep {s s₀ : State p L} {n : ℕ} {x : Proc p 1} (hx : s.keys[n]? = some x) (h0 : Extends s s₀)
    (hk : s₀.keys = s.keys) {y : List (List Fq) × Proc p 1 × Log p} (hy : StepOk x s₀.said y) :
    Extends s { s₀ with keys := s₀.keys.set n y.2.1, said := y.2.2 } := by
  obtain ⟨hg, -, -, l, hl, -⟩ := hy
  rw [hl]
  exact h0.trans { extends_said s₀ l with keys := grows_set (hk ▸ hx) hg }

theorem procStep_extends (expandA : Rho → Mat) (sl : Key.Slots L) (plant : Plant p L) (ω : Table p L) (mv : Move p L)
    (n : PId) (s : State p L) :
    Leaves (fun y => Extends s y.2) (procStep (Q := Q) (R := R) expandA sl plant ω mv n s) := by
  unfold procStep
  split
  · split
    · rename_i n x hx
      split
      · exact leaves_map _ (leaves_mono (stepPlan_ok _ ⟨fun _ => rfl, by simp⟩ _ _ _ _ _ _ _) fun y hy => extends_batchStep hx hy)
      · exact Extends.refl s
    · exact Extends.refl s
  · split
    · rename_i n x hx
      split
      · refine leaves_map _ (leaves_mono (stepPlan_ok _ ⟨fun _ => rfl, fun f hf _ _ => by simp at hf; subst hf; rfl⟩ _ _ _ _ _ _ _)
          fun y hy => extends_keyStep hx ?_ ?_ hy)
        · split
          · split_ifs
            · exact Extends.refl s
            · exact { Extends.refl s with born := List.prefix_append _ _ }
          · split_ifs
            · exact Extends.refl s
            · exact extends_said s _
          · exact Extends.refl s
        · split
          · split_ifs <;> rfl
          · split_ifs <;> rfl
          · rfl
      · split
        · split_ifs with h
          · exact { Extends.refl s with keys := grows_set hx ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ h => h,
              by rw [h.1]; exact List.nil_prefix, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
              fun hh => by simp [h.2] at hh⟩ }
          · exact Extends.refl s
        · exact Extends.refl s
    · exact Extends.refl s

theorem extends_set_nonce {s : State p L} {k : ℕ} {i : Fin p.N} (hk : s.nonces[k]? = some (i, true)) :
    Extends s { s with nonces := s.nonces.set k (i, false) } := by
  refine { Extends.refl s with nonces := ⟨by simp, fun k' i' h => ?_⟩ }
  by_cases e : k = k'
  · subst e; rw [hk] at h; cases h
  · rw [List.getElem?_set_ne e]; exact h
theorem update_keeps {α β γ : Type} [DecidableEq α] [DecidableEq β] (f : α → β → Option γ) {a : α} {j : β} (v : γ)
    (h : f a j = none) : ∀ a' j' m, f a' j' = some m → update f a (update (f a) j (some v)) a' j' = some m := by
  intro a' j' m hm
  by_cases e : a' = a
  · subst e
    by_cases e' : j' = j
    · subst e'; rw [h] at hm; cases hm
    · simp [e', hm]
  · simp [e, hm]

theorem answer_extends (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (plant : Plant p L) (ω : Table p L)
    (mv : Move p L) (s : State p L) :
    Leaves (fun y => Extends s y.2) (answerWith (Q := Q) (R := R) H expandA sl plant ω mv s) := by
  cases mv with
  | coin x => exact leaves_map _ (leaves_all _ fun _ => Extends.refl s)
  | oracle x => exact leaves_map _ (leaves_all _ fun _ => Extends.refl s)
  | start j r t =>
    simp only [answerWith]; split
    · split_ifs
      · exact { Extends.refl s with batches := grows_append _ _ }
      · exact Extends.refl s
    · exact Extends.refl s
  | keygen x r =>
    simp only [answerWith]; split_ifs
    · exact { Extends.refl s with keys := grows_append _ _ }
    · exact Extends.refl s
  | join n ns =>
    simp only [answerWith]; split
    · rename_i x hx
      split_ifs with h
      · exact { Extends.refl s with batches := grows_set hx ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ e => by simp [h.1] at e,
          List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
          fun hh => ⟨hh, rfl, rfl, rfl, rfl, rfl⟩⟩ }
      · exact Extends.refl s
    · exact Extends.refl s
  | deal n nm => exact procStep_extends _ _ _ _ _ _ _
  | take n nm got => exact procStep_extends _ _ _ _ _ _ _
  | send n => exact procStep_extends _ _ _ _ _ _ _
  | shown n o => exact procStep_extends _ _ _ _ _ _ _
  | echo n => exact procStep_extends _ _ _ _ _ _ _
  | pass n => exact procStep_extends _ _ _ _ _ _ _
  | lists n Ls => exact procStep_extends _ _ _ _ _ _ _
  | sealed n Ls => exact procStep_extends _ _ _ _ _ _ _
  | toss n => exact procStep_extends _ _ _ _ _ _ _
  | handoff n rq named =>
    simp only [answerWith]
    split
    · split
      · split
        · split_ifs
          · exact leaves_bind_all _ fun _ => { extends_said s [_] with spent := List.prefix_append _ _ }
          · exact Extends.refl s
        · exact Extends.refl s
      · exact Extends.refl s
    · exact Extends.refl s
  | nonce i =>
    simp only [answerWith]; split_ifs
    · exact { Extends.refl s with nonces := ⟨by simp, fun k i' h => by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]⟩ }
    · exact Extends.refl s
  | accept i lab named =>
    simp only [answerWith]
    split
    · rename_i i' hk
      split_ifs with h1 h2
      · exact { extends_set_nonce (h1.2.1 ▸ hk) with takes := List.prefix_append _ _ }
      · exact extends_set_nonce (h1.2.1 ▸ hk)
      · exact Extends.refl s
    · exact Extends.refl s
  | receive i r rc =>
    simp only [answerWith]; split_ifs
    · exact { Extends.refl s with accepted := List.prefix_append _ _ }
    · exact Extends.refl s
  | round1 a j msg =>
    simp only [answerWith]
    split
    · split_ifs with h
      · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
          { Extends.refl s with msg1 := update_keeps _ _ h.2 }
      · exact Extends.refl s
    · exact Extends.refl s
  | round2 a j e =>
    simp only [answerWith]
    split
    · split_ifs with h
      · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
          { Extends.refl s with e2 := update_keeps _ _ h }
      · exact Extends.refl s
    · exact Extends.refl s
  | round3 a j psi psi' =>
    simp only [answerWith]
    split
    · split_ifs with h
      · have E : Extends s { s with v3 := update s.v3 a (update (s.v3 a) j (some (psi, psi'))) } :=
          { Extends.refl s with v3 := update_keeps _ _ h }
        refine leaves_bind_all _ fun _ => ?_
        split_ifs
        · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
            leaves_bind_all _ fun _ => E
        · exact E
      · exact Extends.refl s
    · exact Extends.refl s

section Later
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)
theorem Next.extends {s s' : State p L} (h : Next H expandA sl ω s s') : Extends s s' := by
  obtain ⟨mv, r, hn⟩ := h
  exact Leaves.of_possible (P := fun y : mv.Reply × State p L => Extends s y.2)
    (answer_extends (Q := Empty) (R := fun _ => Unit) H expandA sl (fun _ _ _ _ v => v) ω mv s) hn
theorem Later.extends {s s' : State p L} (h : Later H expandA sl ω s s') : Extends s s' := by
  induction h with
  | refl => exact Extends.refl _
  | tail _ h ih => exact ih.trans (Next.extends H expandA sl ω h)
end Later
end GyreHelped.Engine
