import Graupel.Adaptive.Game
import Graupel.Statement.Strong.Release.Game
/-! # Graupel under adaptive corruption: the strong games at a true release

The game is that of Adaptive.Game, with the goals of Strong.Release.Game and Strong.Release.Points. An attempt is released
once all signers of its request that are never corrupted have sent their last message for it on the same inputs and pad
inputs, with a true value and an accepting bit. Its picked point is the ranked point μ ‖ w₁ at which the least of these
signers read the commitment hash in step W2, computed again from the log. The first goal is a list with a valid signature
at a point that no released attempt picked, or with two different valid signatures at one point. The second goal marks a
signature by its commitment hash. No step reads the record, and the adversary does not see it. -/
noncomputable section
namespace Graupel.Adaptive.Strong
export Graupel.Release.Marks (Mark hashAt pointOf)
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}

section
variable (w : Log (scheme F T N))
/-- The request on which party c started the run, with its batch. -/
def requestOf (c : Party) (run : ℕ) : Option (Request types × Digest) := w.events.findSome? fun
  | .step c' run' (.inl (.sign r)) .. => if c' = c ∧ run' = run then r.aux.getRight?.map fun b => (r, b.1) else none
  | _ => none
/-- The bodies that party c accepted for the batch rid. -/
def bodiesOf (c : Party) (rid : Digest) : Option Bodies :=
  (w.events.findSome? fun
    | .step c' run _ (.commitments rid' _) _ => if c' = c ∧ rid' = rid then some run else none
    | _ => none).bind fun run => w.events.findSome? fun
      | .step c' run' (.inr (.bodies x)) .done _ => if c' = c ∧ run' = run then some x else none
      | _ => none
variable (l : List Mark)
/-- Attempt a of the request r is released on the openers o and the pad inputs z. -/
def ReleasedOn (r : Request types) (o : Attempt → ByParty Opener) (a : Attempt) (z : Context × Context) : Prop :=
  ∃ view v', z.1.attempt = a ∧ (model F T N).Enough w r.share (Released F T N (l.map (·.1)) w (view, o, v') z · r) ∧
    ∀ c ∈ r.signers, (model F T N).Honest w r.share c → Released F T N (l.map (·.1)) w (view, o, v') z c r
variable (h : Threshold.Holding types) (msg : Bytes)
/-- A released attempt on the message picked the hash ct at its least signer that is never corrupted. -/
def Excused (ct : Bytes) : Prop := ∃ r o a z, r.share = h ∧ r.msg = msg ∧ ReleasedOn F T N w l r o a z ∧
  ∃ c run x, IsLeast {j | j ∈ r.signers ∧ (model F T N).Honest w h j} c ∧ w.Started c run (.sign r) ∧ ((c, run, z), some x) ∈ l ∧
    List.ofFn x = ct
/-- The picked points of the released attempts on the message, each read at the least signer that is never corrupted. -/
def picked : Prog Query Query.Ans (List Bytes) := Prog.via (h := answers F fun _ => 0) do
  let μ ← digest shake w.pub.pk msg
  List.flatten <$> w.events.mapM fun
    | .step c run (.inr (.openers o)) (.valueShares _) _ => (requestOf F T N w c run).elim (pure []) fun (r, rid) =>
        (bodiesOf F T N w c rid).elim (pure []) fun x => (fun p => (List.finRange 56).filterMap p) <$> each 56 fun a =>
          if r.share = h ∧ r.msg = msg ∧ (∃ z, ReleasedOn F T N w l r o a z) ∧
            IsLeast {j | j ∈ r.signers ∧ (model F T N).Honest w h j} c then pointOf w.pub.A μ r.signers rid x o a else pure none
    | _ => pure []
end
/-- The hash of FIPS 204. -/
abbrev ask (y : Bytes) : Prog Query Query.Ans Out := call (R := Query.Ans) (.inl (Oracle.H y))
/-- Under a protected key, the list holds a valid signature at a point that no released attempt picked, or two different
valid signatures at one point. -/
def pointGoal (l : List Mark) : Goal (scheme F T N) Many := fun (h, msg, L) g => do
  let m ← L.mapM fun s => do
    let ok ← (scheme F T N).verify g.log.pub h.key msg s
    let r ← recompute ask h.key msg s
    pure (s, ok, r.1 ++ w1Encode r.2.1)
  let p ← picked F T N g.log l h msg
  pure ((model F T N).Protects g.log true h ∧
    ((∃ e ∈ m, e.2.1 ∧ e.2.2 ∉ p) ∨ ∃ e ∈ m, ∃ e' ∈ m, e.2.1 ∧ e'.2.1 ∧ e.1 ≠ e'.1 ∧ e.2.2 = e'.2.2))
/-- A valid signature whose commitment hash is not excused, or two different valid signatures with one hash. -/
def hashGoal (l : List Mark) : Goal (scheme F T N) (Forgery types × Sig) := fun (f, s) g => do
  let ok ← (model F T N).valid g.log 4 f
  let ok' ← (scheme F T N).verify g.log.pub f.origin.key f.msg s
  pure (ok ∧ (¬ Excused F T N g.log l f.origin f.msg f.sig.ct ∨ ok' ∧ s.ct = f.sig.ct ∧ s ≠ f.sig))
/-- The game's answer to a move. Each new entry of the record also holds the hash that its party picked. -/
def answer (x : Move (scheme F T N)) (g : Config (scheme F T N) × List Mark) :
    Prog Query Query.Ans (x.Reply × Config (scheme F T N) × List Mark) :=
  (fun r => (r.1, r.2, ((entries F T N g.1 x r.1).map fun e => (e, hashAt (g.1.state e.1).1 e.2.1 e.2.2.1.attempt)) ++ g.2)) <$>
    (model F T N).answer x g.1
/-- The chance that A reaches a goal which reads the record. -/
def success (win : List Mark → Goal (scheme F T N) α) (A : Threshold.Adversary (scheme F T N) α) : ℝ := (Env.random Query.law).Pr do
  let (pub, state, shared) ← (scheme F T N).setup
  let r ← (A (pub, fun _ => none)).serve (answer F T N) (⟨⟨pub, []⟩, state, shared⟩, [])
  win r.2.2 r.1 r.2.1
/-- The chances of the two goals. -/
def forgePoints := success F T N (pointGoal F T N)
def forgeHashes := success F T N (hashGoal F T N)
end Graupel.Adaptive.Strong
