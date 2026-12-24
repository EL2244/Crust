import Refine.GlazeLasting.Statement.Calls
import Refine.GlazeLasting.Statement.Bodies
import Refine.GlazeJoined.Statement.Keys
/-! # The premises on a signer can be met -/
noncomputable section
namespace Refine.GlazeLasting.Sign
open Aeneas Aeneas.Std Rust glaze_lasting
open Glaze (Words64)
open GlazeJoined (CentreFits InstalledAs IsRow KeyFits setting keyOf)
open glaze_joined (keys.group keys.load keys.checked keys.List)

/-- At each row in the plain or the tossed form but row 213, whose block is too large for a pool, the five calls on tossed strings are their bodies,
some group and key meet the premises of Signs, the inner load gives a store of this party, and the text starts a pool on the request for one block and one
group. Where Signs holds, the code then holds a pool. Row 201 has both forms. -/
def Met : Prop := Words64 → (∀ r, IsRow r → Bare r.form → r.core.number.val ≠ 213 → ∃ (_ : Ext) (g : _) (A : _) (Φ : _) (K : _) (m b marks L : _) (l : Loaded)
    (q : _) (a : Pool.Ask) (task : Slice U8) (count : U64) (fresh : Std.Array U8 64#usize), Tossed.Bodies ∧ g.row = r ∧ Premises g A Φ K ∧
    member.Member.of g K = .ok (.Ok m) ∧ store.Loaded.impl.load m b marks = .ok (.Ok L) ∧ IsLoaded L l ∧ l.store.party = K.id.val ∧
    Pool.Ask.of g l.store.name params.Form.LATE (nats K.set.val) 1 1 false = .ok a ∧ (Ask.start q a task count fresh).Ok (setting g A Φ) ∧
    (∃ x, Pool.start (setting g A Φ) (keyOf g A K) l a (bytes task.val) count.val (bytes fresh.val) = .ok x) ∧
    ∀ S C O, Signs S C O → ∃ s σ, SignerIs O g A Φ K s σ ∧ σ.pool ≠ none ∧ σ.On (keyOf g A K) l) ∧
  ∀ kind ∈ [1, 4], ∃ r, IsRow r ∧ Bare r.form ∧ r.form.kind.val = kind ∧ r.core.number.val = 201
/-- A group at 192 bits that meets Made of Refine.GlazeJoined.Statement.Calls is one of the groups of these claims. Made holds of none in the tossed form. -/
def Delivered : Prop := ∀ [Ext] g A Φ, GlazeJoined.Made g A Φ → g.row.form.level.val = 192 → Built g A Φ
/-- **The calls on keys give the premises, in both forms.** On tables that Install gave at a row in the plain or the tossed form, with a key and a u_0 that fit, group
gives a group of these claims. On such a group, each key that load or checked gives from a list in such a form meets Premises. -/
def Delivers : Prop := ∀ [Ext], Words64 →
  (∀ p A (u : Option (Glaze.Vec Glaze.Ints)) x r file bd pd, Glaze.Dealer.KeyIs p.format p A → IsRow r → Bare r.form → KeyFits r p → InstalledAs x r p A file bd pd →
    CentreFits r (u.map (·.val)) → ∃ g, keys.group p u x = .ok (.Ok g) ∧ g.row = r ∧ ∀ h : g.public = p, Built g (h ▸ A) (Glaze.Centred.decode file)) ∧
  ∀ g A Φ named (l : keys.List) e K, Built g A Φ → Bare l.form →
    keys.load named l e = .ok (.Ok K) ∨ keys.checked named l e = .ok (.Ok K) → Premises g A Φ K

end Refine.GlazeLasting.Sign
