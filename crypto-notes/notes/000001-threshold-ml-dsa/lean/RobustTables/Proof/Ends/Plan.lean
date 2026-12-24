import RobustTables.Statement.Claims
import RobustTables.Proof.Boards.Plan
import MoulinTables.Proof.Wire.Ends

/-! # The low game as a caller of the boards with tests on keys

The caller keeps the desk, the vault, the record of lists and the record of revealed items. It leaves messages, showings and tests to the board. All parts
are stated under a fixed function `g` in place of the hash. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical
namespace Ends
open MoulinTables.Wire.Ends (State post early commitJob outerMove Kept Inv Picked beside)
open MoulinCores.Wire.Relay (both)
open Firm Boards
variable {p : Profile} {X : Firm p}

/-! ## Any law of noise -/
/-- A law for the noise of a member, from the named values, the attempt and the nonce. -/
abbrev Drawing (R : Rings p) := Named R → Name → Pair → p.Party → PMF Pair
section
variable {R : Rings p} (N : Drawing R) (C C' : Finset p.Party) (Q : ℕ) (key : Key)
/-- The exact noise on the panels of the member. -/
def exact : Drawing R := fun m a x j => (m.split C' a).noise a x j
/-- The noise of a sampler at all places. -/
def sampled (ν : Shares → PMF Pair) : Drawing R := fun m a x j => ν (fun i => some (m.share₁ C' a x.1 j i).val, fun i => some (m.share₂ C' a x.2 j i).val)
/-- `Wire.move`, where a member draws its noise by `N`. -/
def moveBy : (x : Wire.Move R) → Desk R × Vault p → With R Bytes (fun _ => Out) (x.Reply × Desk R × Vault p)
  | .commit j a, (W, V) => if W.Waits j a then do
      let m := W.at' (some (.attempt a))
      let ((_, B), _) ← booked C Q key C' (.commit a (m.split C' a)) (W, V)
      if a ∈ B.committed then do
        let y ← sample (N m a (V.nonces a).x j); let u ← send C C' (W.setting []) (values key V) y j (.commit a)
        pure (some ⟨.commit a, u⟩, { W with book := B, committed := insert (j, a) W.committed }, V)
      else pure (none, W, V)
    else pure (none, W, V)
  | x, s => Wire.move C C' Q key x s
/-- `outerMove`, where the noises of an attempt are drawn by `N`. -/
def outerBy : (x : Wire.Move R) → State R → Caller R (x.Reply × State R)
  | .commit j a, s => if s.desk.Waits j a then do
      let m := s.desk.at' (some (.attempt a))
      let ((_, B), _) ← (Book.step C C' Q (.commit a (m.split C' a)) s.desk.book).serve (early (fun z => post (.inl z)) key) s.vault
      if a ∈ B.committed then do
        let y ← if a ∈ s.desk.book.committed then pure s.noise else
          update s.noise a <$> sample (each p.N fun l => if l ∈ C then pure 0 else N m a (s.vault.nonces a).x l)
        let u ← post (.inr (.send j (.commit a) (commitJob s.desk s.vault (y a) a)))
        pure (some ⟨.commit a, u⟩, { s with desk := { s.desk with book := B, committed := insert (j, a) s.desk.committed }, noise := y })
      else pure (none, s)
    else pure (none, s)
  | x, s => outerMove C C' Q key x s
theorem moveBy_sampled (ν) : moveBy (R := R) (sampled C' ν) C C' Q key = moveWith ν C C' Q key := by
  funext x ⟨W, V⟩; cases x <;> rfl
theorem outerBy_exact : outerBy (R := R) (exact C') C C' Q key = outerMove C C' Q key := by
  funext x s; cases x <;> rfl
end

/-! ## The caller -/
/-- The last state in which a party has sent on each list. -/
abbrev Seen (p : Profile) := p.Party → Name → Option (Open p)
/-- The test on revealed items before a move, and the record after it. -/
def Lets (U : Spare) (W : Desk X.R) : Wire.Move X.R → Prop | .call x _ => U.Lets x ∧ W.Admits x | _ => True
def past (U : Spare) : Wire.Move X.R → Spare | .call x _ => U.after x | _ => U
def refusal : (x : Wire.Move X.R) → x.Reply | .call x _ => (x.refuse, none) | .commit .. => none | .show .. => False | .hash (.body ..) | .hash (.lock ..) => 0
/-- The record of lists after a move that leaves the desk `D`. -/
def noted (S : Seen p) (D : Desk X.R) (x : Wire.Move X.R) (r : x.Reply) : Seen p := (Core.after ⟨{}, S⟩ D x r).seen
def post' (x : Bytes ⊕ Post' X) : Caller' X (Two (fun _ => Out) Post'.Reply x) := call (R := Two (fun _ => Out) Post'.Reply) x
/-- Code for the board with no tests. -/
def raise {α : Type} (c : Caller X.R α) : Caller' X α := c.via fun | .inl z => post' (.inl z) | .inr x => post' (.inr (.inl x))
/-- The response at a position. -/
def answerAt (key : Key) (V : Vault p) (o : Open p) (i : ℕ) : Vec 5 Fq := (V.nonces (position o.view i).attempt).mask + modq (scale (o.chals.getD i 0) key.2.1)
variable (N : Drawing X.R) (C C' : Finset p.Party) (Q : ℕ) (key : Key)
def outerLow : (x : X.Low) → Spare × Seen p × State X.R → Caller' X (x.Reply × Spare × Seen p × State X.R)
  | .wire x, (U, S, s) => if Lets U s.desk x then (fun r => (r.1, past U x, noted S r.2.desk x r.1, r.2)) <$> raise (outerBy N C C' Q key x s)
      else pure (refusal x, U, S, s)
  | .probe v i j k, s => (·, s) <$> post' (.inr (.inr ⟨v, i, j, k⟩))
  | .core, (U, S, s) => pure (Core.still ⟨s.desk, S⟩, U, S, s)
  | .peek j n i k, (U, S, s) => (·, U, S, s) <$> (S j n).elim (pure none) fun o => if j ∉ C' ∧ i.val < o.sent then
      (s.body j n i).elim (pure none) fun v => (fun t : Prop => if t then some (answerAt key s.vault o i) else none) <$> post' (.inr (.inl (.show j v i k)))
    else pure none
  | .reveal y, (U, S, s) => let r := U.reveal s.desk.book.made y (hidden s.vault y); pure (r.1, r.2, S, s)
def outerHost : (x : Bytes ⊕ X.Low) → Spare × Seen p × State X.R → Caller' X (Two (fun _ => Out) Low.Reply x × Spare × Seen p × State X.R)
  | .inl z, s => (·, s) <$> post' (.inl z)
  | .inr x, s => outerLow N C C' Q key x s
/-- The low game with a last test, as a caller of the board. -/
def outer {α : Type} (A : X.LowPlayer α) (test : X.Test α) : Caller' X Prop := do
  let r ← A.serve (outerHost N C C' Q key) ({}, fun _ _ => none, {})
  (test r.1 ⟨r.2.2.2.desk, r.2.2.1⟩ r.2.2.2.vault).via fun z => post' (.inl z)
/-- The low game with a last test. -/
def lowGame {α : Type} (mv : X.Host) (A : X.LowPlayer α) (test : X.Test α) : P Prop := do let r ← lowRun C' mv key A; test r.1 r.2.2.1 r.2.2.2
/-- The chance under the function `g`. -/
abbrev under' (g : Bytes → Out) (c : P Prop) : ENNReal := fixed (V := fun _ => Out) g c True

/-! ## What the records keep -/
variable (g : Bytes → Out)
/-- The record of lists holds the last view of each party on each coin, and a revealed item is never held. -/
structure Side (U : Spare) (S : Seen p) (s : State X.R) : Prop where
  seen : ∀ j n o, S j n = some o → o.view.list.coin = n ∧ o.view ∈ s.desk.book.called j ∧
    (∀ v ∈ s.desk.book.called j, v.list.coin = n → v.steps.length ≤ o.view.steps.length) ∧ Picked g key s.vault o.view o.chals ∧ o.sent = done o.view ∧
    ∀ i < o.sent, ∃ v ∈ s.body j n i, v ∈ s.desk.book.called j ∧ v.list = o.view.list ∧ v.steps ≠ [] ∧ Released v i
  all : ∀ j, ∀ v ∈ s.desk.book.called j, S j v.list.coin ≠ none
  used : ∀ j y, s.desk.book.mark j y ≠ none → y ∈ U.used
  apart : ∀ y ∈ U.used, y ∉ U.shown
/-- **A move keeps the records,** under any host that answers the hash by `g`. -/
def PartSide : Prop := ∀ (p : Profile) (X : Firm p) (N : Drawing X.R) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (g : Bytes → Out) (τ : Type)
  (H : (x : Bytes ⊕ Post X.R) → τ → PMF (Two (fun _ => Out) Post.Reply x × τ)), (∀ z t, lawWith H (post (.inl z)) t = .pure (g z, t)) →
  ∀ x U S s t, Kept C g key s → Side key g U S s → Lets U s.desk x → ∀ o ∈ (lawWith H (outerBy N C C' Q key x s) t).support,
    Kept C g key o.1.2 → Side key g (past U x) (noted S o.1.2.desk x o.1.1) o.1.2
/-- **A look at a response is a showing that the board allows.** -/
def PartPeek : Prop := ∀ (p : Profile) (X : Firm p) (C : Finset p.Party) (key : Key) (g : Bytes → Out) U S (s : State X.R) (B : Board X.R) j n o (i : Fin 16),
  Inv C g key s B → Side key g U S s → S j n = some o → i.val < o.sent → ∃ v, s.body j n i = some v ∧ v.list = o.view.list ∧ j ∈ v.list.signers \ C ∧
    (∀ k, B.Allows C (.show j v i k)) ∧ ∃ J, B.jobs (.step v) = some J ∧ J.setting.kit v i = s.desk.at' (some (.kit (position o.view i).kit))

/-! ## The base game as a host -/
/-- The responses that lists have released. -/
abbrev Told := Name → Option (Vec 5 Fq)
def baseHost : (x : Bytes ⊕ Base p) → (Spare × Told) × Book p × Vault p → PMF (Two (fun _ => Out) Base.Reply x × (Spare × Told) × Book p × Vault p)
  | .inl z, u => .pure (g z, u)
  | .inr x, u => fixed (V := fun _ => Out) g (baseMove C C' Q key x u)
/-- The record of responses holds the response of each list that has passed. -/
def Said (said : Told) (B : Book p) (V : Vault p) : Prop := ∀ n r i, B.records n = some r → r.passed = some i → ∃ x y,
  r.list.positions[i]? = some x ∧ r.masks[i]? = some y ∧ .attempt x.attempt ∈ B.made ∧
  said n = some ((V.nonces x.attempt).mask + modq (scale y.1 key.2.1))
/-- **The code of the translator for one move runs alike** beside the ideal steps and beside the base game. -/
def PartBase : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (g : Bytes → Out) (x : Wire.Move X.R) (W : Desk X.R)
  (M : Notes X.R) (U : Spare) (said : Told) T (B : Book p) (V : Vault p), p.Ok → C ⊆ C' → #C' ≤ p.f → Lets U W x → (∀ j y, W.book.mark j y ≠ none → y ∈ U.used) →
  (∀ y ∈ U.used, y ∉ U.shown) → (∀ k ∈ B.key, k = key.pub) → B.Sound C C' → Said key said B V →
  Coupled (fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = b.2.2.2 ∧ b.2.2.1.1 = past U x ∧ Said key b.2.2.1.2 a.2.2.1 a.2.2.2) 1 0
    (lawWith (Wire.Ends.Relay.above g C C' Q key) (relay C C' Q x (W, M)) (T, B, V))
    (lawWith (both Table.law (baseHost C C' Q key g)) (relayed (relay C C' Q x (W, M))) (T, (U, said), B, V))

/-! ## The ends -/
/-- The low game is the caller beside the real board. -/
def PartReal : Prop := ∀ (p : Profile) (X : Firm p) (N : Drawing X.R) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (g : Bytes → Out) (α : Type)
  (A : X.LowPlayer α) (test : X.Test α),
  under' g (lowGame C' key (moveBy N C C' Q key) A test) ≤ under' g (run' (truthful C' (realBoard C C')) (outer N C C' Q key A test))
/-- The noise off the panels of a member is not read. -/
def PartExact : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (key : Key) (g : Bytes → Out) (α : Type)
  (A : X.LowPlayer α) (test : X.Test α), X.R.Ok ε →
  under' g (lowGame C' key (Wire.move C C' Q key) A test) = under' g (lowGame C' key (moveBy (exact C') C C' Q key) A test)
/-- Beside the last board the caller reads only what the base game shows. -/
def PartRelay : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (g : Bytes → Out) (A : X.LowPlayer (Bytes × Sig)),
  p.Ok → C ⊆ C' → #C' = p.f →
  under' g (run' (truthful C' (lockBoard C C')) (outer (exact C') C C' Q key A fun y W _ => forged key W.desk.book y)) ≤
    under' g (do let r ← baseRun C C' Q key (lower C C' Q A); forged key r.2.2.1 r.1)
def PartCounts : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (α : Type) (A : X.LowPlayer α) (h h' m : ℕ), A.Calls h h' m →
  (∀ N key test, (outer N C C' Q key A test).Calls h') ∧
  Law.Calls Sum.isLeft (lower C C' Q A) (h + 544 * m) ∧ Law.Calls Sum.isRight (lower C C' Q A) (33 * m)

/-! ## Keys that must be shut -/
/-- What the adversary names: a view, a position, a party and a value. -/
abbrev Named' (X : Firm p) := View p × Fin 16 × p.Party × X.Keyed
/-- A test on each value in a list. -/
def probes (l : List (Named' X)) : X.LowPlayer (List (Named' X × Prop)) := l.mapM fun y => (fun t : Prop => (y, t)) <$>
  call (R := Two (fun _ => Out) (Low.Reply (X := X))) (.inr (.probe y.1 y.2.1 y.2.2.1 y.2.2.2))
/-- The player, and last tests on what it names. -/
def probing (A : X.LowPlayer (List (Named' X))) : X.LowPlayer (List (Named' X × Prop)) := A >>= probes
/-- The event of `guessed`. -/
def Hit (y : Named' X × Prop) (W : X.Core) (V : Vault p) : Prop := y.2 ∧ y.1.1 ∈ W.desk.book.called y.1.2.2.1 ∧ y.1.1.steps ≠ [] ∧ Released y.1.1 y.1.2.1 ∧
  ¬ Shows C key V y.1.1 (((W.seen y.1.2.2.1 y.1.1.list.coin).map (·.chals)).getD []) W.desk.book y.1.2.1 y.1.2.2.1 y.1.2.2.2
/-- **Open keys prove their verdict.** -/
def PartShows : Prop := ∀ (p : Profile) (X : Firm p) (C : Finset p.Party) (key : Key) (g : Bytes → Out) U S (s : State X.R) (B : Board X.R) (y : Named' X),
  Inv C g key s B → Side key g U S s → (∀ c ∈ Probe.keys ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩, Opened C B c) → ¬ Hit C key (y, True) ⟨s.desk, S⟩ s.vault
/-- Beside the strict board the event does not occur. -/
def PartShut : Prop := ∀ (p : Profile) (X : Firm p) (N : Drawing X.R) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (g : Bytes → Out)
  (A : X.LowPlayer (List (Named' X))),
  under' g (run' (strict C C' (realBoard C C')) (outer N C C' Q key (probing A) fun l W V => pure (∃ y ∈ l, Hit C key y W V))) = 0
end Ends
open Firm Ends

/-- **Keys are shut in the low game,** under each function in place of the hash. -/
def LowShut : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (key : Key)
  (A : X.LowPlayer (List (Named' X))) (g : Bytes → Out) (h h' m : ℕ), X.Fine C C' ε → (probing A).Calls h h' m →
  (Env.fixed g).Pr (lowGame C' key (moveWith ν C C' Q key) (probing A) fun l W V => pure (∃ y ∈ l, Hit C key y W V)) ≤ 2 * h' * ε

end RobustTables
