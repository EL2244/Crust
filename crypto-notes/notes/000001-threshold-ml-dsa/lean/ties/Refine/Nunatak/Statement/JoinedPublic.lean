import Refine.Nunatak.Statement.JoinedKmac
import Refine.Nunatak.Statement.KeygenLinked
/-!
# From key generation on the public calls to a signature

The game of Statement.Joined, in which key generation plays the crate's public calls, as in Statement.KeygenLinked. The links of
rounds 0 and 1 stay ideal and bound to their run, which is more than the crate asks of its caller, and all limits of
Statement.Joined and Statement.KeygenLinked hold. stripped runs the adversary once in the game of Statement.Joined, where it wins
as often and keeps its counts, so the bounds of that game hold here (Secure, SecureKmac). On the links that the crate asks for, a
game must name a pair of instances, and the model's bound pays n² terms for n, a collision of the digest and n² / 2^255
(Nunatak.Whole.Bound), which Statement.JoinedBound carries to the code. No term here pays for a forged authentication.
-/
noncomputable section
namespace Refine.Nunatak.Joined.Public
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function MeasureTheory
open _root_.Nunatak.Engine (B32)
open _root_.Nunatak.Engine.Keygen (Call)
open _root_.Nunatak.Whole (corrupt)
open Refine.Nunatak.Keygen.Linked (Identity Keyed Memo)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Batch (the)
open Refine.Nunatak.Code (Output wins)

variable {B : Keygen.Hashes} (C : Keygen.Linked.Outside B) (D : Whole.Outside) (T : Keygen.Game.Tables B × Whole.Tables) (c : Party)
  (keys : Identity)
/-- The runs on the public calls. -/
def runs (shut : ℕ → Prop) : (m : Run B) → Keygen.Linked.World B → world.Prog (m.Reply × Keygen.Linked.World B)
  | .start ρ, w => Keygen.Linked.host c C T.1 (Classical.arbitrary (Prf B)) keys (.start ρ) w
  | .deliver k i bad honest, w => Keygen.Linked.host c C T.1 (Classical.arbitrary (Prf B)) keys (.deliver k i bad honest) w
  | .oracle z, w => pure (T.1 z, w)
  | .opens k, w => (·.1, w) <$> Joined.runs C.toOutside T c shut (.opens k) w.plain
/-- The game of Statement.Joined, word for word, on these runs. -/
def game (strong : Bool) (A : Adversary B) : world.Prog Prop := do
  let ((k, x), w, opened) ← A.first.serve (fun m s => (fun r => (r.1, r.2, m.opened ++ s.2)) <$>
    runs C T c keys (fun _ => False) m s.1) (⟨[], false⟩, [])
  if k ∈ opened then pure (w.broke = true) else
  match kept w.plain k (c + 1), kept w.plain k (c + 2) with
  | some u, some v => match the (OneKey c u v) with
    | none => pure True
    | some K => do
      let (o, w, s) ← (A.rest x (K.a, image K.a.2 K.s) true).serve (fun
        | .inl m, s => (fun r => (r.1, r.2, s.2)) <$> runs C T c keys (· = k) m s.1
        | .inr m, s => (fun r => (r.1, s.1, r.2)) <$> Whole.host D T.2 (corrupt c) K m s.2) (w, handOver c u v)
      pure (w.broke = true ∨ wins (corrupt c) K strong o s)
  | some y, none | none, some y => match the (Names y) with
    | none => pure True
    | some key => do
      let (o, w) ← (A.rest x key false).serve (fun | .inl m, w => runs C T c keys (· = k) m w | .inr m, w => pure (lonely T m, w)) w
      pure (w.broke = true ∨ mldsa.verify.verify_internal .MlDsa65 y.pk.deref o.msg o.sig ≠ ok false)
  | none, none => pure (w.broke = true)
/-- The chance of a win on the public calls: its mean from above over uniform tables. -/
def chance (strong : Bool) (A : Adversary B) : ℝ :=
  (⨅ (u : Keygen.Game.Tables B × Whole.Tables → ENNReal) (_ : Measurable u)
    (_ : ∀ T, .ofReal (world.Pr (game C D T c keys strong A)) ≤ u T),
    ∫⁻ T, u T ∂(Measure.infinitePi fun z => (Call.law z).toMeasure).prod Whole.uniform).toReal

/-! ## The reduction to the game of Statement.Joined -/

/-- One call on the runs, as in Statement.KeygenLinked. -/
def strip : (m : Run B) → List Memo → Prog (Run B) Run.Reply (m.Reply × List Memo)
  | .start ρ, N => do call (R := Run.Reply) (.start ρ); pure ((), N ++ [⟨ρ, fun _ => 0, fun _ => [], fun _ => none⟩])
  | .deliver k i bad honest, N => match N[k]? with
    | none => pure (none, N)
    | some n => if 2 ^ 30 ≤ bad.length then pure (none, N) else
      (fun o : Option Bytes => o.elim (none, N) fun y => (some (n.output B c keys i bad y).1, N.set k (n.output B c keys i bad y).2)) <$>
        call (R := Run.Reply) (.deliver k i (n.input c i bad honest).1 (n.input c i bad honest).2)
  | .oracle z, N => (·, N) <$> call (R := Run.Reply) (.oracle z)
  | .opens k, N => (·, N) <$> call (R := Run.Reply) (.opens k)
/-- The adversary of Statement.Joined. It runs the adversary on the public calls once. -/
def stripped (A : Adversary B) : Adversary B where
  σ := A.σ × List Memo
  first := (fun r => (r.1.1, r.1.2, r.2)) <$> A.first.serve (strip c keys) []
  rest x key both := let R := Two (Run.Reply (B := B)) Whole.Move.Reply
    Prod.fst <$> (A.rest x.1 key both).serve (fun
      | .inl m, N => (strip c keys m N).via fun y => call (R := R) (.inl y)
      | .inr m, N => (·, N) <$> call (R := R) (.inr m)) x.2

/-! ## The claims -/

/-- **The public calls play the game of Statement.Joined**, with the same chance of a win. -/
def Carried : Prop := Words64 → ∀ (B : Keygen.Hashes) (C : Keygen.Linked.Outside B) (D : Whole.Outside) (c : Party) (keys : Identity)
  (strong : Bool) (A : Adversary B), Keyed keys → chance C D c keys strong A = Joined.chance C.toOutside D c strong (stripped c keys A)
/-- The reduction keeps to the same counts. -/
def Counted : Prop := ∀ (B : Keygen.Hashes) (c : Party) (keys : Identity) (A : Adversary B), (A.Short → (stripped c keys A).Short) ∧
  (∀ n d r m b o, A.Makes n d r m b o → (stripped c keys A).Makes n d r m b o) ∧
  ∀ T, (∀ x key, Carries (A.rest x key true) T) → ∀ x key, Carries ((stripped c keys A).rest x key true) T
open _root_.Nunatak.Whole.Bytes.Kmac (oneKeyLoss) in
open _root_.Nunatak.Engine.Labels (kmac) in
/-- **The bounds on the public calls.** Under the premises of SecureOneKey on the adversary, each chance on the public calls is
the chance of stripped in the game of Statement.Joined, which meets the bounds of SecureOneKey. -/
def Secure : Prop := Words64 → ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes)
  (C : Keygen.Linked.Outside B) (D : Whole.Outside) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Party) (keys : Identity)
  (A : Adversary B) (n d r m b o P T : ℕ), Keyed keys → AtKmac B D e e' → A.Short → A.Makes n d r m b o →
  (∀ x key, Carries (A.rest x key true) T) → 6 ≤ P →
  let A' := stripped c keys A
  let loss (X : Nunatak.Engine.Keygen.Wire.Adversary Keygen.field (Keygen.kem B) (Nunatak.Whole.Raw Engine.Exchange.padLen)) :=
    oneKeyLoss coefficients kmac c (Keygen.Game.code g) (Keygen.Game.padName B) (Keygen.Game.linkMac B) Keygen.expandA X d r
  (∀ strong, chance C D c keys strong A = Joined.chance C.toOutside D c strong A') ∧
    Bounds C.toOutside D c (kmacJoint B) e e' h g A' n m b o P loss (linkCost D (kmacJoint B) c e e' h g A' loss n m b o T)
open _root_.Nunatak.Whole.Bytes.Kmac (kmacLoss) in
open _root_.Nunatak.Engine.Labels (kmac) in
/-- **The same with the bounds of SecureKmac**, whose PRF terms are under many keys. -/
def SecureKmac : Prop := Words64 → ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes)
  (C : Keygen.Linked.Outside B) (D : Whole.Outside) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Party) (keys : Identity)
  (A : Adversary B) (n d r m b o P T : ℕ), Keyed keys → AtKmac B D e e' → A.Short → A.Makes n d r m b o →
  (∀ x key, Carries (A.rest x key true) T) → 6 ≤ P →
  let A' := stripped c keys A
  let loss (X : Nunatak.Engine.Keygen.Wire.Adversary Keygen.field (Keygen.kem B) (Nunatak.Whole.Raw Engine.Exchange.padLen)) :=
    kmacLoss coefficients kmac c (Keygen.Game.code g) (Keygen.Game.padName B) (Keygen.Game.linkMac B) Keygen.expandA X d r
  (∀ strong, chance C D c keys strong A = Joined.chance C.toOutside D c strong A') ∧
    Bounds C.toOutside D c (kmacJoint B) e e' h g A' n m b o P loss (linkCost D (kmacJoint B) c e e' h g A' loss n m b o T)

end Refine.Nunatak.Joined.Public
