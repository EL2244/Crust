import Common.Threshold.Abort
/-! # An honest coordinator beside any scheme

In many designs the coordinator holds no secret, so a scheme may leave it to the adversary. Such a scheme notes no signature, and
`Model.Reaches` cannot hold of it. This file adds the coordinator's last step to each machine. A run that starts on the command
`coordinate r` keeps the request. On an input `x`, which is meant to hold the public values that the signers opened, it forms a signature by the
program `form`, verifies it, and notes the signature or gives up. The network still gathers the messages and forms their public sums.
The step reads public values alone, so an adversary can take it in the machine's place, and forgery is no more likely.

Limits. The coordinator takes any input, and nothing ties it to what the signers sent. A network that forges a signature by its own
work meets `Model.Reaches` too, even beside signers that say nothing (`Coordinated/Witness`). So a claim of `Model.Reaches` on this
scheme has content only for a network whose code it prints, and whose values come from the signers' messages. A false input makes a
live run note an abort, after which it still takes another input, so we draw no claim on robustness or blame from this coordinator. -/
noncomputable section
namespace Common.Threshold
open Classical Function
variable {τ : Types} {O X α : Type} {RO : O → Type} (S : Scheme τ O RO)

/-- What the coordinator adds: the output of a step that says nothing, and the program that forms a signature. -/
structure Scheme.Forming (X : Type) where (quiet : S.Out) (form : τ.Pub → Request τ → X → Prog O RO (Option τ.Sig))
variable {S} (F : S.Forming X)
/-- The last step: form the signature, verify it, and note it or give up. -/
def Scheme.Forming.finish (pub : τ.Pub) (r : Request τ) (x : X) : Prog O RO (Note τ) := do
  let some σ ← F.form pub r x | pure .abort
  pure (if ← S.verify pub r.share.key r.msg σ then .signature σ else .abort)
/-- The public output of the set-up, and the requests that the machine coordinates, by the labels of their runs. -/
abbrev Requests (τ : Types) := τ.Pub × List (ℕ × Request τ)
/-- The requests after a command or a message of the scheme. -/
def Requests.after {In : Type} (l : Requests τ) (n : ℕ) : Command τ ⊕ In → Requests τ
  | .inl (.coordinate r) => (l.1, (n, r) :: l.2)
  | _ => l
/-- The notes of the last step of run n. -/
def Scheme.Forming.notes (l : Requests τ) (n : ℕ) (x : X) : Prog O RO (List (Note τ)) :=
  (l.2.lookup n).elim (pure []) fun r => ([·]) <$> F.finish l.1 r x
/-- An input is one of the scheme or one for the coordinator's last step. -/
def sortInput {In : Type} : Command τ ⊕ In ⊕ X → (Command τ ⊕ In) ⊕ X
  | .inl t => .inl (.inl t) | .inr (.inl y) => .inl (.inr y) | .inr (.inr x) => .inr x
/-- The scheme with the coordinator. -/
@[reducible] def Scheme.Forming.scheme : Scheme τ O RO := { S with
  In := S.In ⊕ X
  State := S.State × Requests τ
  setup := (fun y => (y.1, fun i => (y.2.1 i, y.1, []), y.2.2)) <$> S.setup
  step i n x c s := match sortInput x with
    | .inl y => (fun r => (r.1, r.2, s.2.after n y)) <$> S.step i n y c s.1
    | .inr y => (fun l => ((F.quiet, l), s)) <$> onOracles (F.notes s.2 n y) }
variable {F}
/-- The log without the coordinators' last steps. -/
def Log.strip (w : Log F.scheme) : Log S := ⟨w.pub, w.events.filterMap fun
  | .step i n x o l => (sortInput x).getLeft?.map (.step i n · o l)
  | .corrupt i => some (.corrupt i)⟩
variable (F)
/-- The same model, whose rules read the log without these steps. -/
def Model.coordinated (M : Model S) : Model F.scheme where
  tolerates := M.tolerates
  corruptible w := M.corruptible w.strip
  mobile := M.mobile
  allows w i n x := ∀ y ∈ (sortInput x).getLeft?, M.allows w.strip i n y

/-- The translation answers a move on the scheme with the coordinator by moves on the scheme. It keeps the log and the requests, and
takes the coordinator's last step itself. -/
def Scheme.Forming.answer : (x : Move F.scheme) → Log F.scheme × (τ.Id → Requests τ) →
    Prog (Move S) Move.Reply (x.Reply × Log F.scheme × (τ.Id → Requests τ))
  | .oracle z, s => (·, s) <$> call (Move.oracle z)
  | .ideal c z, s => (·, s) <$> call (Move.ideal (S := S) c z)
  | .corrupt i, s => (fun y => (y.map (·, s.2 i), if y.isSome then s.1.add (.corrupt i) else s.1, s.2)) <$> call (Move.corrupt i)
  | .step i n x, s => match sortInput x with
    | .inl y => (fun r => (r, r.elim s fun r => (s.1.add (.step i n x r.1 r.2), update s.2 i ((s.2 i).after n y)))) <$> call (Move.step i n y)
    | .inr y => if s.1.Corrupt i then pure (none, s) else do
      let _ ← sample S.coins
      let l ← (F.notes (s.2 i) n y).via fun z => call (Move.oracle z)
      pure (some (F.quiet, l), s.1.add (.step i n x F.quiet l), s.2)
/-- The translation of an adversary, with the machines of C corrupt from the start. -/
def Scheme.Forming.strip (C : Finset τ.Id) (A : Adversary F.scheme α) : Adversary S α := fun (pub, st) =>
  Prod.fst <$> (A (pub, fun i => (st i).map (·, pub, []))).serve F.answer (⟨pub, C.toList.map .corrupt⟩, fun _ => (pub, []))

/-- A forgery on the scheme with the coordinator, counted at approval, is a forgery on the scheme, at each level and for all oracles. -/
def CoordinatorAddsNothing : Prop := ∀ (τ : Types) (O X : Type) (RO : O → Type) (S : Scheme τ O RO) (F : S.Forming X) (M : Model S)
  (E : Env O RO) C level A, (M.coordinated F).adv E C ((M.coordinated F).unapproved level) A ≤ M.adv E C (M.unapproved level) (F.strip C A)

/-! ## Reaching a signature -/
/-- What a network hands to the coordinator: the session, the request and the public values. -/
structure Delivery (τ : Types) (X : Type) where (session : Session τ) (request : Request τ) (input : X)
/-- A move on the scheme, as a move on the scheme with the coordinator. -/
def Scheme.Forming.lift : (x : Move S) → Prog (Move F.scheme) Move.Reply x.Reply
  | .oracle z => call (Move.oracle z)
  | .ideal c z => call (Move.ideal (S := F.scheme) c z)
  | .corrupt i => Option.map Prod.fst <$> call (Move.corrupt (S := F.scheme) i)
  | .step i n y => call (Move.step (S := F.scheme) i n (y.map id .inl))
/-- The network N, which then starts the coordinator on its request and hands it the public values. -/
def Scheme.Forming.deliver (N : Adversary S (Delivery τ X)) : Adversary F.scheme (Session τ × Request τ) := fun (pub, st) => do
  let d ← (N (pub, fun i => (st i).map Prod.fst)).via F.lift
  let _ ← call (Move.step (S := F.scheme) d.session.i d.session.run (.inl (.coordinate d.request)))
  let _ ← call (Move.step (S := F.scheme) d.session.i d.session.run (.inr (.inr d.input)))
  pure (d.session, d.request)
/-- The public values give a valid signature, the run is new and may start, and the session is live once it has started. -/
def Model.servable (M : Model S) : Goal S (Delivery τ X) := fun ⟨p, r, x⟩ g => do
  let .signature σ ← F.finish g.log.pub r x | pure False
  pure ((← S.verify g.log.pub r.share.key r.msg σ) ∧ (∀ y o l, .step p.i p.run y o l ∉ g.log.events) ∧
    M.allows g.log p.i p.run (.inl (.coordinate r)) ∧ M.Live (g.log.add (.step p.i p.run (.inl (.coordinate r)) F.quiet [])) true p r)
/-- For a scheme whose machines do nothing on the command to coordinate, such a network reaches a signature. -/
def CoordinatorDelivers : Prop := ∀ (τ : Types) (O X : Type) (RO : O → Type) (S : Scheme τ O RO) (F : S.Forming X) (M : Model S)
  (E : Env O RO) C N, (∀ i n r c s, S.step i n (.inl (.coordinate r)) c s = pure ((F.quiet, []), s)) →
  M.adv E C (M.servable F) N ≤ (M.coordinated F).adv E C (M.coordinated F).delivered (F.deliver N)
/-- If the last step makes at most w calls, the translation adds at most w calls of an oracle for each other move, and no other move. -/
def StripCounts : Prop := ∀ (τ : Types) (O X α : Type) (RO : O → Type) (S : Scheme τ O RO) (F : S.Forming X) C (A : Adversary F.scheme α)
  (w n m : ℕ), (∀ l k x, Law.Calls (fun _ => true) (F.notes l k x) w) → (∀ i, Law.Calls Move.isOracle (A i) n) →
  (∀ i, Law.Calls (!Move.isOracle ·) (A i) m) →
  ∀ i, Law.Calls Move.isOracle (F.strip C A i) (n + w * m) ∧ Law.Calls (!Move.isOracle ·) (F.strip C A i) m
end Common.Threshold
