import Refine.Pingo.Statement.Keys
/-! # The string of round 5 loads -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Coin (Row)

/-- In the text, the string that round 5 gives, filed under the kid of its record and the party, is loaded under a certificate whose signatures verify, with the record, the party, the names and
the seeds of the run, if the description passes (G0) and names and seeds have their lengths. No claim shows these premises for runs. -/
def Reloads : Prop := ∀ (C : Crypto) (ρ : Row) (s : Run ρ) msg rest record stored sig (cert : Bytes),
  (setup C s.desc []).run = some (.ok (ρ, [])) → s.k.sid.length = 64 → s.k.salt.length = 64 → s.rho.length = 32 →
  (∀ H ∈ s.k.held, (s.k.seed H).length = 32) → (s.certify C msg).run = some (.ok ((record, stored, sig), rest)) → cert.length = 4627 * ρ.N →
  (∀ j < ρ.N, C.verify (identityOf s.desc j) context (hashed "pingo/key-id" record 64 ++ two j) (slice cert 4627 j)) →
  ∃ x k, (loaded C s.desc (hashed "pingo/key-id" record 64) s.k.i cert stored).run = some (.ok (⟨ρ, x, k⟩, [])) ∧ x.bytes = record ∧ k.i = s.k.i ∧ k.sid = s.k.sid ∧
    k.salt = s.k.salt ∧ ∀ H ∈ k.held, k.seed H = s.k.seed H

/-- A store with the party, sid, salt and held seeds of a run that passed (G5) gives a key on each signer set with the party. -/
def ThenKeys : Prop := Words64 → ∀ (Γ : Family) s x (k k' : Keyed Γ.row) (set : Slice Usize), Counts Γ.places → IsStore s Γ.row x k' →
  k'.i = k.i → k'.sid = k.sid → k'.salt = k.salt → (∀ H ∈ k'.held, k'.seed H = k.seed H) →
  (k.Good ∧ ∀ A, A.card = Γ.row.active → k.i ∈ A → k.Passes A) → ∀ (S : Place Γ ↪o Party Γ) j, nats set.val = List.ofFn (S · |>.val) →
  S j = k'.i → ∃ y, key.Store.key s set = .ok (.Ok y)

end Refine.Pingo
