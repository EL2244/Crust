import Refine.Pingo.Statement.Plays
/-! # The calls of the code beside the model's party

What Refines and Plays give together, under the premises of both and with the table, the covers and the departures of Statement.Plays. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open List (ofFn)
variable {Γ : Family} {α : Type}

/-- The outcome o of the step of kind k on the bytes x, from the joined states s, z and v, beside the model's party. On each approved
request of this kind that x encodes the party can give o, with the engine's result on x. A reply on an approved message comes only on
such an encoding, and a refusal changes the state as some request of any kind does that the party refuses. -/
def World.Matched (W : World Γ) (ok : ℕ → Option (Approval Γ)) (fresh : Bytes) (s : Stage) (z : _root_.Pingo.Stage Γ) (v : Vault Γ)
    (k : In Γ) (x : Bytes) (o : Except Abort Bytes × Stage) : Prop :=
  let kind (y : In Γ) := W.step ok fresh y = W.step ok fresh k ∧ W.Approved ok y ∧ W.Encodes z y x
  (∀ y, kind y → W.Gives ok (W.result x s) o z v y) ∧ if o.1.isOk then W.Approved ok k → ∃ y, kind y else ∃ y, W.Gives ok none o z v y

/-- Name replies only on the encoding of a layout, and joins the pool to a named party. From joined states each of nine calls, on any bytes, ends
just where its step does, with the outcome of this step, which is matched (for reveal_for, on an approval for this pool whose context and
message stand in an entry of ok). If the entry has its set too, a reply comes only on an approved request. No claim joins did, kid and party to the
model's record. Each refusal of reveal_for or coins, and close, acts as a request that the party refuses. A reply of coins comes only from a
started party and leaves it as it is. Work ahead leaves it too. No joined state is claimed after a reply on an approval whose set,
context and message stand in no entry, and stored is not covered.
St says which layout and state of the text a pool holds. -/
def CodePlays : Prop := ∀ [Ext], Words64 → ∀ (Γ : Family) (key : alloc.sync.Arc key.Key) (K : Signer Γ) (S : Place Γ ↪o Party Γ) O live,
  K.S = S.toEmbedding → IsKey key.val K → Meets key.val K O live → ∃ St : ℕ × ℕ → session.Pool → Stage → Prop,
    (∀ request (most : engine.Layout) fresh, Runs (session.Pool.name key request most fresh)
      (opens K (most.blocks.val, most.attempts.val) (bytes fresh.val) (bytes request.val)).run (Res fun r o =>
        ∃ (L : Layout Γ) (y : Salt), L.S = S ∧ bytes request.val = Pingo.request (ofFn fun p => (S p).val) L.blocks L.size ∧
          0 < L.blocks.val * L.size ∧ L.blocks.val * L.size ≤ 2 ^ 16 ∧ bytes r.2.val = o.1.1 ∧ o.1.1 = ofFn y ∧
          St (L.blocks, L.size) r.1 o.1.2.2 ∧ ∀ (W : World Γ) v, W.K.S = K.S → W.L = L → W.Same v o.1.2.2 (.named y))) ∧
    ∀ (W : World Γ) p s z v ok, let ℓ := (W.L.blocks.val, W.L.size.val)
      W.K = { K with blocks := ℓ.1, size := ℓ.2 } → W.O = O → W.Agree → St ℓ p s → W.Same v s z →
      (∀ x : Slice U8, let m := bytes x.val
        let sent (fresh : Bytes) (k : In Γ) (c) := Runs c (W.step ok fresh k m s) fun r o => Gave (St ℓ) r o ∧ W.Matched ok fresh s z v k m o
        sent [] (.coins 0) (session.Pool.start p x) ∧ sent [] (.toss fun _ => ⟨fun _ => none, fun _ => none⟩) (session.Pool.toss p x) ∧
        Runs (session.Pool.ready p x) (W.step ok [] (.ready 0) m s) (fun r o =>
          Res (fun _ b => b = []) r.1 o.1 ∧ St ℓ r.2 o.2 ∧ W.Matched ok [] s z v (.ready 0) m o) ∧
        (∀ u, sent (bytes u.val) .roots (session.Pool.roots p x u) ∧ sent (bytes u.val) (.commit 0) (session.Pool.commit p x u) ∧
          sent (bytes u.val) (.score 0 0) (session.Pool.score p x u)) ∧
        (∀ a : session.Approval, let ctx := bytes a.ctx.val; let msg := bytes a.message.val
          Runs (session.Pool.reveal_for p x a) (described (bytes key.val.group.val.did.val) (bytes a.did.val)
            (W.K.revealFor (bytes a.kid.val) (nats a.set.val) a.party.val ctx msg m) s) fun r o =>
            Gave (St ℓ) r o ∧ (¬ o.1.isOk → ∃ y, W.Gives ok none o z v y) ∧ ∀ n set, ok n = some (set, ctx, msg) →
              (a.did = key.val.group.val.did → W.K.For (bytes a.kid.val) (nats a.set.val) a.party.val → W.Matched ok [] s z v (.reveal n 0 0 (.inr 0)) m o) ∧
              (o.1.isOk → (∀ i, i ∈ set ↔ i.val ∈ nats a.set.val) → W.Approved ok (.reveal n 0 0 (.inr 0)))) ∧
        sent [] (.prove 0 0 0) (session.Pool.prove p x) ∧ sent [] (.answer 0 0 0 0 fun _ => ⟨0, [], 0, 0, 0, 0⟩) (session.Pool.answer p x) ∧
        Runs (session.Pool.coins p x) (Signer.pooling (Signer.coins O) m s) fun r o => Gave (St ℓ) r o ∧
          if o.1.isOk then (∃ pid, z = .started pid) ∧ W.Same v o.2 z else ∃ y, W.Gives ok none o z v y) ∧
      (∀ b, session.Pool.ahead p b ⦃ r p' => Res (fun _ _ => True) r (ahead b.val s).1 ∧ St ℓ p' (ahead b.val s).2 ∧ W.Same v (ahead b.val s).2 z ⦄ ∧
        session.Pool.close p b ⦃ p' => St ℓ p' (close b.val s) ∧ ∃ y, W.Gives ok none (.error .Refused, close b.val s) z v y ⦄) ∧
      session.Pool.roots_due p ⦃ r => r = match s with | .coins _ e => O.verdict e | _ => false ⦄

end Refine.Pingo
