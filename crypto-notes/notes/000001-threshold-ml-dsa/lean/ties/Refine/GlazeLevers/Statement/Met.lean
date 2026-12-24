import Refine.GlazeLevers.Statement.Calls
/-! # The premises on a signer can be met -/
noncomputable section
namespace Refine.GlazeLevers.Sign
open Aeneas Aeneas.Std Rust glaze_lasting_levers
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Sign (Premises)
open Glaze (Words64)
open GlazeJoined (IsRow setting keyOf)

/-- At each row in the plain form some group and key meet the premises of Signs, the inner load gives a store of
this party, and the text starts a pool on the request for one block and one group in class C, with no tree and no block ahead. Where Signs holds, the code then holds a pool. Rows 201 (ML-DSA-87) and 211
(ML-DSA-65) have this form. -/
def Met : Prop := Words64 → (∀ r, IsRow r → r.form = glaze_joined.form.Form.PLAIN → ∃ (_ : Ext) (g : _) (A : _) (Φ : _) (K : _)
    (m b marks L : _) (l : Loaded) (q : _) (a : Pool.Ask) (task : Slice U8) (count : U64) (fresh : Std.Array U8 64#usize), g.row = r ∧ Premises g A Φ K ∧
    glaze_lasting_samples.member.of g K = .ok (.Ok m) ∧ glaze_lasting_samples.store.Loaded.impl.load m b marks = .ok (.Ok L) ∧ IsLoaded L l ∧ l.store.party = K.id.val ∧
    Pool.Ask.of g (rowOf (setting g A Φ)) l.store.name glaze_lasting_samples.params.Form.SAMPLES (nats K.set.val) 1 1 ⟨.C, false, false⟩ = .ok a ∧
    (Ask.start q a task count fresh).Ok (setting g A Φ) ∧
    (∃ x, Pool.start (setting g A Φ) (keyOf g A K) l a (bytes task.val) count.val (bytes fresh.val) = .ok x) ∧
    ∀ S C O, Signs S C O → ∃ s σ, SignerIs g A Φ K s σ ∧ σ.pool ≠ none ∧ σ.On (keyOf g A K) l) ∧
  ∀ n ∈ [201, 211], ∃ r, IsRow r ∧ r.form = glaze_joined.form.Form.PLAIN ∧ r.core.number.val = n

end Refine.GlazeLevers.Sign
