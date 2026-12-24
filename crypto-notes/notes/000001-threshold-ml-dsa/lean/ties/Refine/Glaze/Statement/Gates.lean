import Refine.Glaze.Statement.Honest
import Refine.Glaze.Statement.Listed
import Refine.Glaze.Statement.Parts.Listed
/-! # What name and list shut out, and controls on the numbered rows -/
noncomputable section
namespace Refine.Glaze.Gates
open Aeneas Aeneas.Std Rust glaze Classical
open Common (Bytes q)

/-- **The tests of list and name in the code.** A signer replies to Pool1 only if its list names the row and its set (an empty list
of sets names each), or it has no list and the row no number, the group has a name just if the row is centred, the key passes the test of scale
and pair keys, and the coins that it holds carry this name. The scale is that of the T and N that the group names. The tests tie N to the key by the count of pair keys and T by this scale alone,
which is equal for N - T = 4 and 5.
The test refuses pair keys that are zero or repeat among the party's own keys inside the set. It does not show that they are secret, and it
tests no share. That the name was installed for this key and row is not shown. -/
def Opens : Prop := ∀ [Ext] g K O ρ, Premises g K O ρ → ∀ s (m : Slice U8) seed out s', Reached g K s → m.length < 2 ^ 32 →
  Ask.run s (.start m seed) = .ok (.ok out, s') → let Γ := setting g
  (keyOf K).Serves Γ ∧ Γ.tag.isSome = Γ.centred ∧ (keyOf K).Sound Γ ∧ ∃ c ∈ (signerOf s).coins, c.tag = Γ.tag
/-- **Each test alone shuts a pool out.** Take a request that the text of Pool1 serves. It is refused with the reason key, and nothing
changes, if the coins carry another name, if the list lacks the row or the set, if the pair keys fail their test, or at another scale. -/
def Shuts : Prop := ∀ O Γ κ (s : Signer) c m seed out s', s.coins = some c → s.start O Γ κ m seed = some (.ok out, s') →
  (∀ x ≠ Γ.tag, let t := { s with coins := some { c with tag := x } }; t.start O Γ κ m seed = some (.error .key, t)) ∧
  (∀ rows sets, Γ.number ∉ rows ∨ (sets ≠ [] ∧ setMask κ.set ∉ sets) →
    s.start O Γ { κ with list := some (rows, sets) } m seed = some (.error .key, s)) ∧
  s.start O Γ { κ with apart := false } m seed = some (.error .key, s) ∧
  ∀ D ≠ Γ.scale, s.start O Γ { κ with scale := D, restScale := D } m seed = some (.error .key, s)
def Claim : Prop := Opens ∧ Shuts

/-- Witness: some dealt session under a name, whose keys list their set, plays all twelve rounds with replies. -/
def NamedRun : Prop := ∃ O Γ ρ, ∃ S : Session, S.Dealt O Γ ρ ∧ Γ.centred ∧ Γ.tag ≠ none ∧ S.set.length = 2 ∧
  (∀ i ∈ S.set, ∃ l ∈ (S.key i).list, l.2 ≠ []) ∧ (∀ m ≤ 11, S.Played O Γ m ∧ S.Replied m) ∧ ∃ pick, S.Names O Γ pick
/-- Control: at each numbered row and scale, the check in integers refuses some rest of the right length. -/
def Refuses : Prop := ∀ r d, IsListed r → Derives r d → ∀ D, 0 < D → D ≤ 2520 →
  ∃ x, x.length = (Listed.rowOf d).l + (Listed.rowOf d).k ∧ Listed.check (Listed.rowOf d) x D = .error .Upper
/-- Control: some file of the right length passes no trial at any centred row and matrix, so Install with no kept pass never
takes it. One such trial ends. -/
def Fails : Prop := ∃ file : Bytes, file.length = 619072 ∧
  let S (r : params.Row) f A := Steering.keyOf f A [] r.dev2.val ((q - 1) / 2 ^ r.cell_bits.val) (some (Centred.decode file))
  (∀ r, IsListed r → r.dev0.val ≠ 0 → (∀ f A bd t, ∀ y ∈ Centred.trial (S r f A) r bd t, y.1 = false) ∧
    ∀ p A rows, ∀ y ∈ Centred.install p A rows (some r) file none, ∃ e, y = .error e) ∧
  ∃ r A bd, IsListed r ∧ r.dev0.val ≠ 0 ∧ ∃ t < 4096, ∃ ct, Centred.trial (S r .MlDsa65 A) r bd t = some (false, ct)

end Refine.Glaze.Gates
