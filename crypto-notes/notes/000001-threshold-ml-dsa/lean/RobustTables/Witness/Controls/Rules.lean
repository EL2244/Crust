import RobustTables.Statement.Parties

/-! # Controls: the moves with single rules dropped

`moveBy r` is a copy of the moves of the game, in which each field of `r` keeps or drops one rule. With all rules kept it is the game. -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p}

/-- The rules that a control may drop. The value `True` keeps a rule. -/
structure Rules (X : Firm p) where
  /-- An attempt in `K` is neither held nor committed. -/
  audits : Prop := True
  /-- All parties that pass hold one set `K`. -/
  oneSet : Prop := True
  /-- A party passes once, so `K` stands before Commit. -/
  onePass : Prop := True
  /-- Points of single keys are sent for audited attempts alone. -/
  singles : Prop := True
  /-- A leaf holds a fresh salt. -/
  salt : Prop := True
  /-- (Z1) and (Z2) test the showing of the accept seed. -/
  showing : Prop := True
  /-- (Z1) and (Z2) run only on a position whose body was sent. -/
  sentBody : Prop := True
  /-- A dispute tests the showing of the chain. -/
  chain : Prop := True
  /-- A held list frees no item. -/
  shut : Prop := True
  /-- A party gives an account only of values that it has sent. -/
  told : Prop := True
  /-- The part of a dispute that weights, masks of sketches and signatures read. -/
  label : X.Dispute → X.Dispute := id

variable (r : Rules X) (C C' : Finset p.Party) (Q : ℕ)
/-- `onShowing`, under the rules. -/
def onShowingBy {β : Type} (key : Key) (j : p.Party) (n : Name) (i : Fin 16) (k : X.R.K) (W : X.Held) (V : Vault p)
    (f : Open p → X.Held → X.Rear (β × X.Held)) : X.Rear (Option β × X.Held × Vault p) := (W.seen j n).elim (pure (none, W, V)) fun o =>
  if (j, n) ∈ W.holds ∧ (r.sentBody → i.val < o.sent) then do
    let κ := (position o.view i).kit
    if r.showing → k = (W.desk.at' (some (.kit κ))).accept C' (← lift (look (.kitKeys κ))) j then do
      let (_, D, _) ← lift (Wire.move C C' Q key (.show j n i k) (W.desk, V))
      (fun y => (some y.1, y.2, V)) <$> f o { W with desk := D }
    else pure (none, W, V)
  else pure (none, W, V)
/-- Reclaim on a list that has ended and is held: a true showing frees the attempts behind its position. -/
def freeAgain (j : p.Party) (n i : ℕ) (k : X.R.K) (W : X.Held) (V : Vault p) : X.Rear (Prop × X.Held × Vault p) :=
  (W.seen j n).elim (pure (False, W, V)) fun o => if (j, n) ∈ W.holds ∧ i < o.sent then do
    let κ := (position o.view i).kit; let B := W.desk.book
    let B' := B.setMarks j fun y => if ∃ x ∈ o.view.list.positions.drop (i + 1), y = .attempt x.attempt then some .free else B.mark j y
    if k = (W.desk.at' (some (.kit κ))).accept C' (← lift (look (.kitKeys κ))) j then pure (True, { W with desk := { W.desk with book := B' } }, V)
    else pure (False, W, V)
  else pure (False, W, V)
/-- `step`, under the rules. -/
def stepBy (key : Key) : (x : X.Step) → X.Held × Vault p → X.Rear (x.Reply × X.Held × Vault p)
  | .show j n i k, (W, V) => if r.shut ∨ W.desk.book.lists j n ≠ none then step C C' Q key (.show j n i k) (W, V) else freeAgain C' j n i k W V
  | .dispute j n h dl ch, (W, V) => (W.seen j n).elim (pure (none, W, V)) fun o =>
    if (j, n) ∈ W.holds ∧ W.answered j n = none ∧ h ≤ o.sent then do
      let s ← secrets o.view
      if r.chain → h = 0 ∨ ch = (W.desk.setting o.chals).chain C' (bodyView o.view (h - 1)) s (.ofNat 16 (h - 1)) j then do
        let d : X.Dispute := ⟨o.view, o.chals, h, dl⟩; let S := o.view.list.signers.erase j
        let ω : X.Weights ← asked (.weights (r.label d)); let m ← masksOf (r.label d); let π ← pairPads C j o.view
        let ψ l := if l ∈ S then sketch d ω (π l) (m s(j, l)) else 0
        let mine := below h (terms C' W.desk (values key V) s o.view o.chals j + ∑ l ∈ S, signed j l (π l))
        pure (some (mine, ψ), { W with
          desk := { W.desk with book := W.desk.book.leave j n fun _ => False }
          answered := update W.answered j (update (W.answered j) n (some (r.label d, ψ)))
          told := update W.told j (insert (.row d mine ψ) (W.told j)) }, V)
      else pure (none, W, V)
    else pure (none, W, V)
  | .lanes j n i k s, (W, V) => onShowingBy r C C' Q key j n i k W V fun o W => do
      let v := bodyView o.view i; let c := o.chals.getD i 0
      let y := laneSums (← asked (.lanes v i s)) (placesAt C' key W.desk V v i c j)
      pure (y, { W with told := update W.told j (insert (.lanes v i c s y) (W.told j)) })
  | .places j n i k, (W, V) => onShowingBy r C C' Q key j n i k W V fun o W => pure (placesAt C' key W.desk V o.view i (o.chals.getD i 0) j, W)
  | .judge j c, (W, V) => (fun t => (t ∧ (r.told → j ∈ C ∨ c ∈ W.told j), W, V)) <$> c.holds C' key W.desk V j
  | x, s => step C C' Q key x s
/-- `Front.MayHold`, under the rules. -/
def MayHoldBy (F : X.Front) (j : p.Party) (y : Item) : Prop := let b := X.batch y
  match y with | .attempt a => F.stage j b = .passed ∧ (r.audits → ¬ F.Audits j a) | _ => F.stage j b = .ready ∨ F.stage j b = .passed
/-- `move`, under the rules. -/
def moveBy (key : Key) : (x : X.Move) → X.State → X.Whole (x.Reply × X.State)
  | .lock j b, (F, W, V) => if F.MayLock C j b then do
      let rows ← (X.leaves b j).mapM fun a => do
        let m ← remake early key.1.2 a j (← truth C' F V a j); let s ← sample (if r.salt then unif Salt else pure 0)
        pure ((a, s, m), (← early (.leaf a j s m) : Dig))
      let t : Dig ← early (.root b j (rows.map (·.2)))
      pure (some t, { F.move j b .locked with formed := update F.formed j (rows.foldl (fun g x => update g x.1.1 x.1.2) (F.formed j)) }, W, V)
    else pure (none, F, W, V)
  | .pass j b K, (F, s) => pure ((), if (F.stage j b = .ready ∧ K ⊆ (X.attempts b).toFinset ∧ (r.oneSet → ∀ K' ∈ F.chosen b, K' = K)) ∨
      (¬ r.onePass ∧ F.stage j b = .passed) then { F.move j b .passed with chosen := update F.chosen b (some K) } else F, s)
  | .hold j y, (F, W, V) => if MayHoldBy r F j y then (fun z => ((), F, z.2)) <$> lift (step C C' Q key (.call (.hold j y) F.at') (W, V))
      else pure ((), F, W, V)
  | .commit j a, (F, W, V) => if MayHoldBy r F j (.attempt a) ∧ W.desk.Waits j a then do
      let ((_, B), _) ← lift (lift (booked C Q key C' (.commit a ((W.desk.at' (some (.attempt a))).split C' a)) (W.desk, V)))
      pure (if a ∈ B.committed then (some (if j ∈ members a then some (F.formed j a) else none), F,
        { W with desk := { W.desk with book := B, committed := insert (j, a) W.desk.committed } }, V) else (none, F, W, V))
    else pure (none, F, W, V)
  | .single j a, (F, W, V) => if r.singles → F.Audits j a then
      (fun k => let y := keyPoints C' (F.points a) a k j; (some y, F.tell j (.keys a y), W, V)) <$> keysOf a else pure (none, F, W, V)
  | .late (.call (.hold ..) _), s => pure (((), none), s)
  | .late x, (F, W, V) => (fun y => (y.1, F.note ∅ (.late x), y.2)) <$> lift (stepBy r C C' Q key x (W, V))
  | x, s => Firm.move C C' Q key x s
/-- A run under the rules, from the state `s`. -/
def runBy {α : Type} (key : Key) (A : X.Player α) (s : X.State) : X.Whole (α × X.State) :=
  A.serve (fun | .inl z, s => (·, s) <$> lift (lift (call (R := Two (fun _ => Out) Table.Val) (.inl z))) | .inr x, s => moveBy r C C' Q key x s) s

theorem stepBy_all (key : Key) : stepBy (X := X) {} C C' Q key = step C C' Q key := by
  funext x s
  obtain ⟨W, V⟩ := s
  cases x <;> simp only [stepBy, step, onShowingBy, onShowing, true_or, if_true, true_imp_iff, id]
/-- **With all rules kept, these are the moves of the game.** -/
theorem moveBy_all (key : Key) : moveBy (X := X) {} C C' Q key = Firm.move C C' Q key := by
  have h : MayHoldBy (X := X) {} = Front.MayHold := by
    funext F j y; cases y <;> simp only [MayHoldBy, Front.MayHold, true_imp_iff]
  funext x s
  obtain ⟨F, W, V⟩ := s
  cases x with
  | late x => cases x with
    | call x _ => cases x <;> simp only [moveBy, Firm.move, stepBy_all]
    | _ => simp only [moveBy, Firm.move, stepBy_all]
  | _ => simp only [moveBy, Firm.move, h, Front.note, if_true, true_imp_iff, not_true, false_and, or_false] <;> congr!
/-- **With all rules kept, a run from the first state is a run of the game.** -/
theorem runBy_all {α : Type} (key : Key) (A : X.Player α) : runBy {} C C' Q key A ({}, {}, {}) = played C C' Q key A := by
  simp only [runBy, played, moveBy_all]
  congr!

end RobustTables.Witness.Controls
