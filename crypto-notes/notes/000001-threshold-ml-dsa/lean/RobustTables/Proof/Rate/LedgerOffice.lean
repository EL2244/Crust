import RobustTables.Proof.Rate.LedgerOrders

/-! # The parts of the coordinator that commit no attempt and open no list -/
noncomputable section
namespace RobustTables.Rate.Ledgers
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.Luck.Frame (Walks)
variable {p : Profile} {X : Firm p} {α β : Type}

/-- The order is neither the round of Commit nor List. -/
def Calm : Bytes ⊕ X.Order → Prop | .inr (.round _ (.opens ..)) | .inr (.round _ (.list _)) => False | _ => True
abbrev Calmly (A : X.Office α) : Prop := Walks Calm (fun _ => True) A
theorem calm_order (x : X.Order) (h : Calm (.inr x)) : Calmly (order x) := .call (R := Two (fun _ => Out) (Order.Reply (X := X))) (x := .inr x) h
theorem calm_hashed (z : Bytes) : Calmly (hashed (X := X) z) := .call (R := Two (fun _ => Out) (Order.Reply (X := X))) (x := .inl z) trivial
/-- A step of code that may end with an event. -/
theorem work_bind {post : Except (Event p) β → Prop} (err : ∀ e, post (.error e)) {x : X.Work α} {f : α → X.Work β} (h : Calmly x.run)
    (k : ∀ a, Walks Calm post (f a).run) : Walks Calm post (x >>= f).run :=
  h.seq fun a => by
    cases a
    · exact .pure (err _)
    · exact k _
theorem work_seq {x : X.Work α} {f : α → X.Work β} (h : Calmly x.run) (k : ∀ a, Calmly (f a).run) : Calmly (x >>= f).run := work_bind (fun _ => trivial) h k
theorem work_does {x : X.Office α} (h : Calmly x) : Calmly (does x).run := h.map fun _ => trivial
theorem work_orders (x : X.Order) (h : Calm (.inr x)) : Calmly (orders x).run := work_does (calm_order x h)
theorem work_pure (a : α) : Calmly (pure a : X.Work α).run := .pure trivial
theorem work_ite {c : Prop} [Decidable c] {x y : X.Work α} (h : c → Calmly x.run) (h' : ¬ c → Calmly y.run) : Calmly (if c then x else y).run := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem calm_raise (e : Event p) : Calmly (raise (X := X) e).run := work_ite (fun _ => .pure trivial) fun _ => work_pure _
theorem calm_round (S : Finset p.Party) (r : X.Round) (h : Calm (.inr (.round S r))) : Calmly (round S r).run :=
  work_seq (work_orders _ h) fun _ => work_seq (calm_raise _) fun _ => work_pure _
theorem calm_verdicts (S c) : Calmly (verdicts (X := X) S c) := (calm_order _ (by trivial)).map fun _ => trivial
theorem calm_accounts (S c) : Calmly (accounts (X := X) S c).run := work_seq (work_does (calm_verdicts S c)) fun _ => calm_raise _
theorem calm_examine (S K s a slot c y) : Calmly (examine (X := X) S K s a slot c y).run := by
  unfold examine
  refine work_seq (work_orders _ trivial) fun w => ?_
  have tail : Calmly (do
      raise { named := {j ∈ members a | ¬ (c j).Meets a slot w j (y j)} }
      let said : X.Keys := Sum.elim (fun j => (c j).η) fun e => (c e.out.1).keys e.out.2
      if (∃ j ∈ members a, ∃ l ∈ (members a).erase j, (c j).keys l ≠ (c l).keys j) ∨
          valueAt X.R.ptsK 0 S (fun j => (y j).2.2.2) ≠ ∑ o ∈ owners a, w.2.2.2 o * said o then
        let z : p.Party → X.Keys ← round S (.single a)
        if ¬ ∀ o ∈ owners a, Fits X.R.ptsK S (z · o) then accounts S fun j => .inl (.keys a (z j))
        let k o := valueAt X.R.ptsK 0 S (z · o)
        raise { named := {j ∈ members a | (c j).η ≠ k (.inl j) ∨ ∃ l ∈ (members a).erase j, (c j).keys l ≠ k (.inr s(j, l))} } : X.Work Unit).run :=
    work_seq (calm_raise _) fun _ => work_ite (fun _ => work_seq (calm_round _ _ trivial) fun _ =>
      work_ite (fun _ => work_seq (calm_accounts ..) fun _ => calm_raise _) fun _ => calm_raise _) fun _ => work_pure _
  exact work_ite (fun _ => work_seq (calm_accounts ..) fun _ => tail) fun _ => tail
theorem calm_settle (b K) : Calmly (settle (X := X) b K).run :=
  work_seq (work_orders _ trivial) fun r => by cases r <;> exact .pure trivial
theorem calm_remake (A a j c) : Calmly (remake (X := X) (fun z => order (.early z)) A a j c) :=
  (calm_order _ (by trivial)).seq fun _ => Walks.seq (Walks.each fun _ => .ite (fun _ => calm_order _ (by trivial)) fun _ => .pure trivial) fun _ => .pure trivial
theorem calm_rootOf (A b K j o) : Calmly (rootOf (X := X) A b K j o) :=
  Walks.seq (Walks.mapM fun _ _ => .ite (fun _ => (calm_remake ..).seq fun _ => calm_order _ (by trivial)) fun _ => calm_order _ (by trivial)) fun _ => calm_order _ (by trivial)
theorem work_forM {f : β → X.Work Unit} (h : ∀ b, Calmly (f b).run) (l : List β) : Calmly (l.forM f).run := by
  induction l with
  | nil => exact work_pure _
  | cons b l ih => exact work_seq (h b) fun _ => ih
theorem calm_dispute (W : X.Walk) : Calmly (dispute W).run := by
  unfold dispute
  refine work_seq (calm_round _ _ trivial) fun ψ => ?_
  split
  · refine work_seq (calm_round _ _ trivial) fun _ => work_seq (work_orders _ trivial) fun _ => work_seq (work_does (Walks.map (Walks.mapM fun _ _ => ?_) fun _ => trivial))
      fun _ => work_seq (work_orders _ trivial) fun _ => work_seq (calm_raise _) fun _ => calm_accounts ..
    exact (calm_order _ (by trivial)).map fun _ => trivial
  · exact calm_accounts _ _
theorem calm_laneTest (v i c k S ok) : Calmly (laneTest (X := X) v i c k S ok) :=
  (Walks.sample _).seq fun _ => (calm_order _ (by trivial)).seq fun _ => (calm_order _ (by trivial)).seq fun _ =>
    .ite (fun _ => .pure trivial) fun _ => (calm_verdicts ..).seq fun _ => .pure trivial
theorem calm_fork {c : Prop} {_ : Decidable c} {a : α} {x : X.Office α} {f : α → X.Office β} (h : ∀ a, Calmly (f a)) (hx : Calmly x) :
    Calmly (if c then pure a >>= f else x >>= f) := .ite (fun _ => h a) fun _ => hx.seq h
attribute [local irreducible] Walks in
theorem calm_rescue (v i c k Z) : Calmly (rescue (X := X) v i c k Z) := by
  rw [rescue]
  refine Walks.seq (calm_laneTest _ _ _ _ _ _) fun _ => .ite (fun _ => .pure trivial) fun _ => (calm_order _ (by trivial)).seq fun _ => ?_
  extract_lets e y f
  exact calm_fork (fun _ => Walks.pure trivial) (calm_laneTest _ _ _ _ _ _)
theorem calm_digest (k m) : Calmly (digest (hashed (X := X)) k m) := (calm_hashed _).seq fun _ => (calm_hashed _).seq fun _ => .pure trivial
theorem calm_candidates (k l toss i) : Calmly (candidates (X := X) k l toss i) :=
  (calm_order _ (by trivial)).seq fun _ => (calm_digest ..).seq fun _ => Walks.seq (Walks.each fun _ =>
    (calm_hashed _).seq fun _ => (calm_hashed _).seq fun _ => .pure trivial) fun _ => .pure trivial
theorem calm_assembled (k e v i z) : Calmly (assembled (X := X) k e v i z) := (calm_candidates ..).seq fun _ => .pure trivial
theorem calm_met (v i k t) : Calmly (met (X := X) v i k t) := Walks.seq (Walks.each fun _ => calm_order _ (by trivial)) fun _ => .pure trivial
theorem calm_accepts (k m σ) : Calmly (accepts (hashed (X := X)) 55 k m σ) :=
  Walks.seq (Walks.seq ((calm_digest ..).seq fun _ => (calm_hashed _).seq fun _ => .pure trivial) fun _ => (calm_hashed _).seq fun _ => .pure trivial)
    fun _ => .pure trivial
variable (k : Public) (e : Name → Vec 5 Fq)
theorem calm_release (m) (l : List ℕ) (W : X.Walk) : Calmly (release k e m l W).run := by
  induction l generalizing W with
  | nil => exact work_pure _
  | cons n l ih =>
    rw [release]
    refine work_seq (work_does (Walks.each fun _ => calm_order _ (by trivial))) fun _ => work_seq (work_does (calm_met ..)) fun _ =>
      work_seq (work_does (calm_met ..)) fun _ => work_ite (fun _ => ih _) fun _ => work_ite (fun _ => ?_) fun _ =>
        work_seq (calm_dispute _) fun _ => work_seq (calm_raise _) fun _ => work_pure _
    refine work_seq (work_does (Walks.each fun _ => calm_order _ (by trivial))) fun _ => work_seq (work_does (calm_assembled ..)) fun _ =>
      work_seq (work_does (calm_accepts ..)) fun _ => work_ite (fun _ => work_seq (work_orders _ trivial) fun _ => work_pure _) fun _ =>
        work_seq (work_does (calm_rescue _ _ _ _ _)) fun r => ?_
    rcases r with _ | ⟨x, z⟩
    · exact work_pure _
    · exact work_seq (work_does (calm_assembled ..)) fun _ => work_pure _
theorem calm_rounds (toss : Toss) (plan : List ℕ) (D : List Fp) (W : X.Walk) : Calmly (rounds k e toss plan D W).run := by
  induction plan generalizing D W with
  | nil => exact work_pure _
  | cons n l ih =>
    rw [Firm.rounds]
    dsimp only
    refine work_seq (work_does (Walks.mapM fun _ _ => (calm_candidates ..).map fun _ => trivial)) fun picks => ?_
    cases picks.find? (·.2.isNone) with
    | some y => exact work_seq (calm_dispute _) fun _ => work_pure _
    | none =>
      refine work_seq (calm_round _ _ trivial) fun m => ?_
      have tail (W₁ : X.Walk) (D₁ : List Fp) (L : List ℕ) (fit : Finset p.Party) : Calmly (if fit = W.view.list.signers then (do
            match ← release k e m L W₁ with
            | .inl W => rounds k e toss l D₁ W
            | .inr x => pure x)
          else do dispute W₁; raise { named := W.view.list.signers \ fit }; pure .stalled : X.Work (Ending p)).run := by
        refine work_ite (fun _ => work_seq (calm_release ..) fun r => ?_) fun _ => work_seq (calm_dispute _) fun _ => work_seq (calm_raise _) fun _ => work_pure _
        cases r
        exacts [ih _ _, work_pure _]
      exact work_ite (fun _ => work_seq (work_does (calm_met ..)) fun _ => tail _ _ _ _) fun _ => work_seq (work_pure _) fun _ => tail _ _ _ _

end RobustTables.Rate.Ledgers
