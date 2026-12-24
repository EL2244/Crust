import GyreHelped.Engine.Proof.Basic
/-! # What a move leaves alone, and two facts on the runs that count

A step of a helper's key generation is written here in parts (`procStep_key`): what it does to the state before the step of its
plan, and the step itself. In every state that the game reaches, each label that an honest holder took is of a run that counts, and
so is each sealed list in the log (`BornInv`). The moves of processes and the moves that read no secret leave the takes and the
records of the three rounds alone (`Frame`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {Q : Type} {R : Q → Type}

/-! ## A step of a helper's key generation, in parts -/

section Parts
variable (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The state before the step of helper `j`'s plan at the node `c`: its run counts once it sends a sealed list, and its last echo
in setting B makes its entries to the holders. -/
def keyPre (mv : Move p L) (c : Plan 1 Fq (KeyOut p L sl)) (x : Proc p 1) (j : Fin p.M) (s : State p L) : State p L :=
  match mv, c with
  | .send _, .sealed .. => if x.halted ∨ x.run ∈ s.born then s else { s with born := s.born ++ [x.run] }
  | .echo _, .echo (.pass _) => if x.halted ∨ p.settingA then s else
      { s with said := (List.finRange p.N).map (fun i => (j, .toHolder x.run x.view i)) ++ s.said }
  | _, _ => s
/-- What the helper sends the holders at its last echo in setting B. -/
def keyLast (ω : Table p L) (mv : Move p L) (c : Plan 1 Fq (KeyOut p L sl)) (x : Proc p 1) : Option (List (List Fq)) :=
  match mv, c with
  | .echo _, .echo (.pass o) => if x.halted ∨ p.settingA then none else some (x.toHolders sl ω o)
  | _, _ => none
/-- What the helper sends at its dealing `k`. -/
def keySent (ω : Table p L) (x : Proc p 1) (j : Fin p.M) (k : ℕ) (nm : Role p → ℕ → Fq) (cnt : Deal.Count) : List (List Fq) :=
  let x' := { x with dealNamed := x.dealNamed ++ [nm] }
  if k = 0 then (List.finRange p.M).map (formsSent sl ω x')
  else (List.finRange p.M).map (Deal.sent (Key.geo p.M p.h) cnt (Proc.streams ω x' (.inr ()) k) j)
/-- The marks of a helper's key generation in run `r`, with what it sends of a sealed list. -/
def keyMarks (r : Run p) (own : List (Input 1) → List Fq → List Fq) : Marks p 1 :=
  { echo := .keyEcho r, sealOf := some (.sealed r), coin := (fun V t => (.inr (r, V), t)), ownSend := own }
theorem procStep_key (plant : Plant p L) (ω : Table p L) (mv : Move p L) {n : ℕ} {s : State p L} {x : Proc p 1} {j : Fin p.M}
    (hx : s.keys[n]? = some x) (hp : x.party = .inl j) :
    procStep (Q := Q) (R := R) expandA sl plant ω mv (.inr n) s =
      (fun y => ((keyLast sl ω mv (x.keyAt expandA sl ω x.view) x).getD y.1,
        { keyPre sl mv (x.keyAt expandA sl ω x.view) x j s with
          keys := (keyPre sl mv (x.keyAt expandA sl ω x.view) x j s).keys.set n y.2.1, said := y.2.2 })) <$>
      stepPlan (keyMarks x.run fun V v => plant (keyPre sl mv (x.keyAt expandA sl ω x.view) x j s) x.run V j v) j
        (fun k => (x.held ω (.inr ()) x.view k).2) (keySent sl ω x j) (x.keyAt expandA sl ω x.view) mv x
        (keyPre sl mv (x.keyAt expandA sl ω x.view) x j s).said := by
  unfold procStep
  simp only [hx]
  split
  · rename_i j' h
    obtain rfl := Sum.inl.inj (hp.symm.trans h)
    rfl
  · rename_i i h
    cases hp.symm.trans h
variable {sl}
/-- What the state before the step keeps: all but the runs that count and the log; the runs that count grow by the helper's run at
most, which counts if it sends a sealed list; and the log grows by entries to holders. -/
theorem keyPre_spec (mv : Move p L) (c : Plan 1 Fq (KeyOut p L sl)) (x : Proc p 1) (j : Fin p.M) (s : State p L) :
    ∃ b l, keyPre sl mv c x j s = { s with born := b, said := l ++ s.said } ∧ s.born <+: b ∧
      (∀ e ∈ l, ∃ i, e = (j, .toHolder x.run x.view i)) ∧
      (x.halted = false → (∃ m v k, mv = .send m ∧ c = .sealed v k) → x.run ∈ b) := by
  unfold keyPre
  split
  · split_ifs with h
    · exact ⟨s.born, [], rfl, List.prefix_rfl, by simp, fun hh _ => h.resolve_left (by simp [hh])⟩
    · exact ⟨_, [], rfl, List.prefix_append _ _, by simp, fun _ _ => by simp⟩
  · split_ifs
    · exact ⟨s.born, [], rfl, List.prefix_rfl, by simp, fun _ ⟨_, _, _, h, _⟩ => by cases h⟩
    · refine ⟨s.born, _, rfl, List.prefix_rfl, fun e he => ?_, fun _ ⟨_, _, _, h, _⟩ => by cases h⟩
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
      exact ⟨i, rfl⟩
  · rename_i h1 _
    exact ⟨s.born, [], rfl, List.prefix_rfl, by simp, fun _ ⟨m, v, k, e1, e2⟩ => (h1 m v k e1 e2).elim⟩
end Parts

/-- A step of a plan adds to the log an echo, or a sealed list that the process sends. -/
theorem stepPlan_said {α : Type} (mk : Marks p κ) (j : Fin p.M) (cv : ℕ → ℕ → Fq)
    (sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) (c : Plan κ Fq α) (mv : Move p L) (x : Proc p κ)
    (said : Log p) :
    Leaves (fun y => ∀ e ∈ y.2.2, e ∈ said ∨ e = (j, mk.echo x.view) ∨ (x.halted = false ∧ (∃ m v k, mv = .send m ∧ c = .sealed v k) ∧
      ∃ f w, mk.sealOf = some f ∧ e = (j, f x.view w))) (stepPlan (Q := Q) (R := R) mk j cv sent c mv x said) := by
  unfold stepPlan
  split
  · exact fun e he => Or.inl he
  rename_i hh
  have hf : x.halted = false := by simpa using hh
  split
  case h_5 => exact fun e he => (List.mem_cons.1 he).elim (fun h => Or.inr (Or.inl h)) Or.inl
  case h_9 => exact leaves_map _ (leaves_all _ fun r e he => Or.inl he)
  case h_10 =>
    dsimp only; split
    · rename_i f hs
      exact fun e he => (List.mem_cons.1 he).elim (fun h => Or.inr (Or.inr ⟨hf, ⟨_, _, _, rfl, rfl⟩, f, _, hs, h⟩)) Or.inl
    · exact fun e he => Or.inl he
  all_goals exact fun e he => Or.inl he

/-! ## The runs that count -/

/-- Each taken label is of a run that counts, and so is each sealed list in the log. -/
structure BornInv (s : State p L) : Prop where
  takes : ∀ y ∈ s.takes, y.2.1.rid.run ∈ s.born
  sealed : ∀ a r V v, (a, Said.sealed r V v) ∈ s.said → r ∈ s.born
/-- The takes and the records of the three rounds stay. -/
structure Frame (s s' : State p L) : Prop where
  takes : s'.takes = s.takes
  msg1 : s'.msg1 = s.msg1
  e2 : s'.e2 = s.e2
  v3 : s'.v3 = s.v3
theorem Frame.refl (s : State p L) : Frame s s := ⟨rfl, rfl, rfl, rfl⟩

section Moves
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (plant : Plant p L) (ω : Table p L)
theorem procStep_frame (mv : Move p L) (n : PId) (s : State p L) (h : BornInv s) :
    Leaves (fun y => Frame s y.2 ∧ BornInv y.2) (procStep (Q := Q) (R := R) expandA sl plant ω mv n s) := by
  cases n with
  | inl n =>
    unfold procStep
    dsimp only
    split
    · split
      · refine leaves_map _ (leaves_mono (stepPlan_said _ _ _ _ _ _ _ _) fun y hy => ⟨⟨rfl, rfl, rfl, rfl⟩, h.takes, fun a r V v he => ?_⟩)
        rcases hy _ he with he | he | ⟨-, -, f, w, hf, -⟩
        · exact h.sealed a r V v he
        · cases he
        · cases hf
      · exact ⟨Frame.refl s, h⟩
    · exact ⟨Frame.refl s, h⟩
  | inr n =>
    cases hx : s.keys[n]? with
    | none => unfold procStep; simp only [hx]; exact ⟨Frame.refl s, h⟩
    | some x =>
      cases hp : x.party with
      | inl j =>
        rw [procStep_key expandA sl plant ω mv hx hp]
        obtain ⟨b, l, e, hb, hl, hs⟩ := keyPre_spec mv (x.keyAt expandA sl ω x.view) x j s
        rw [e]
        refine leaves_map _ (leaves_mono (stepPlan_said _ _ _ _ _ _ _ _) fun y hy =>
          ⟨⟨rfl, rfl, rfl, rfl⟩, fun z hz => hb.subset (h.takes z hz), fun a r V v he => ?_⟩)
        rcases hy _ he with he | he | ⟨hh, hm, f, w, hf, he⟩
        · rcases List.mem_append.1 he with he | he
          · obtain ⟨i, he⟩ := hl _ he; cases he
          · exact hb.subset (h.sealed a r V v he)
        · cases he
        · obtain rfl := Option.some.inj hf
          cases he
          exact hs hh hm
      | inr i =>
        unfold procStep
        simp only [hx, hp]
        split
        · split_ifs
          · exact ⟨⟨rfl, rfl, rfl, rfl⟩, h.takes, h.sealed⟩
          · exact ⟨Frame.refl s, h⟩
        · exact ⟨Frame.refl s, h⟩

theorem answer_bornInv (mv : Move p L) (s : State p L) (h : BornInv s) :
    Leaves (fun y => BornInv y.2) (answerWith (Q := Q) (R := R) H expandA sl plant ω mv s) := by
  cases mv with
  | deal n nm => exact leaves_mono (procStep_frame expandA sl plant ω _ n s h) fun y hy => hy.2
  | take n nm got => exact leaves_mono (procStep_frame expandA sl plant ω _ n s h) fun y hy => hy.2
  | send n => exact leaves_mono (procStep_frame expandA sl plant ω _ n s h) fun y hy => hy.2
  | shown n o => exact leaves_mono (procStep_frame expandA sl plant ω _ n s h) fun y hy => hy.2
  | echo n => exact leaves_mono (procStep_frame expandA sl plant ω _ n s h) fun y hy => hy.2
  | pass n => exact leaves_mono (procStep_frame expandA sl plant ω _ n s h) fun y hy => hy.2
  | lists n Ls => exact leaves_mono (procStep_frame expandA sl plant ω _ n s h) fun y hy => hy.2
  | sealed n Ls => exact leaves_mono (procStep_frame expandA sl plant ω _ n s h) fun y hy => hy.2
  | toss n => exact leaves_mono (procStep_frame expandA sl plant ω _ n s h) fun y hy => hy.2
  | accept i lab named =>
    simp only [answerWith]
    split
    · split_ifs with h1 h2
      · refine ⟨fun y hy => ?_, h.sealed⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact h.takes y hy
        · obtain rfl := List.mem_singleton.1 hy
          first | exact h2.2.2 | exact h2.2.1 | exact h2.1
      · exact ⟨h.takes, h.sealed⟩
      · exact h
    · exact h
  | handoff n rq named =>
    simp only [answerWith]
    repeat' (first
      | exact h
      | exact leaves_bind_all _ fun _ => ⟨h.takes, fun a r V v he => h.sealed a r V v ((List.mem_cons.1 he).resolve_left (by simp))⟩
      | split)
  | _ =>
    simp only [answerWith]
    repeat' (first
      | exact h
      | exact leaves_pure _ ⟨h.takes, h.sealed⟩
      | exact leaves_map _ (leaves_all _ fun _ => h)
      | refine leaves_bind_all _ fun _ => ?_
      | split)
end Moves

/-- **Every reached state meets `BornInv`.** -/
theorem Reached.bornInv {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L}
    (h : Reached H expandA sl ω s) : BornInv s := by
  induction h with
  | refl => exact ⟨fun _ h => by simp [State.empty] at h, fun _ _ _ _ h => by simp [State.empty] at h⟩
  | tail _ hn ih =>
    obtain ⟨mv, r, hp⟩ := hn
    exact Leaves.of_possible (P := fun y : mv.Reply × State p L => BornInv y.2)
      (answer_bornInv (Q := Empty) (R := fun _ => Unit) H expandA sl _ ω mv _ ih) hp
end GyreHelped.Engine
