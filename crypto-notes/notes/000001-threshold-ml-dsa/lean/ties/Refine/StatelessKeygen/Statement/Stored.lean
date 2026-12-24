import Rust.NunatakStatelessKeygen.Funs.Keygen
import Refine.StatelessKeygen.Statement.Values
/-! # The keys that the signer takes from key generation -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless

/-- The stored keys of Table 7 of specs/nunatak-stateless.md that the disk d, its final state l and f give. -/
structure IsStored (E : Setting) [nunatak_stateless.Ext] (d : Disk) (f : Final) (l : Last) (k : keys.Keys) : Prop where
  names : k.me.val = d.me ∧ bytes k.kd.val = f.kd ∧ k.rules.val = E.rules ∧ bytes k.cookie.val = E.cookie d.σ f.kd
  key : bytes k.pk.val = publicKey f.ρ f.t ∧ mldsa.verify.PublicKey.expand .MlDsa65 k.pk.deref = ok (some k.public) ∧
    IntsAre k.t0.val (low fun i => f.t[i.val]!)
  seeds : strings k.seeds.val = four fun i => if i = d.me then zeros 32 else f.seed i
  pairs : strings k.pair.val = four (fun i => (E.signingPair d f i).getD (zeros 32)) ∧
    k.lacks.val = four (fun i => decide (i ≠ d.me ∧ E.signingPair d f i = none)) ∧ strings k.names.val = four (E.pairName d f)
  pieces : ∀ i < 4, Has (if i = d.me then 0 else 2816) (k.pieces.val[i]!).val (f.piece i)
  tags : ∀ W < 4, ∀ g < 4, let u := ((k.key_tags.val[W]!).val[g]!).val
    (∀ x ∈ u, Low x.val) ∧ tagged u = if W ≠ d.me ∧ g ∈ others d.me W then (l.sets W g).elim [] (·.1) else []
/-- **The signer loads these keys**, unless a pair key or its name came out as zeros. -/
def Loads : Prop := ∀ [Outside] (E : Setting), Laws E.toCalls → ∀ x p c, Holds E x p → keygen.Party.stored x = ok (some c) →
  (∀ f ∈ p.final, ∀ i, ∀ key ∈ E.signingPair p.disk f i, key ≠ zeros 32 ∧ E.pairName p.disk f i ≠ zeros 64) →
  ∃ y, party.Party.decode c.val.deref = ok (.Ok y) ∧ ∃ f ∈ p.final, ∃ l ∈ p.disk.last, IsStored E p.disk f l y.keys

end Refine.StatelessKeygen
