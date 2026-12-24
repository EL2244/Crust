import Sylvanite.Spec.Code.Pw.Host
import Sylvanite.Gen.Pw.T.Vault
/-! Stores as maps in memory. The table meets `TableSpec` of Spec/Code/Pw/Defs.lean. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw
open Sylvanite.Pw

/-- A cache is a map to short strings. -/
def mapCache : gate.Cache (Bytes → Option Bytes) where
  get c id := .ok ((c (sV id)).map Coins.buf)

/-- A table is a map to pairs of words, and whether it refuses new names. -/
def mapTable : quota.Table ((Bytes → Array U64 2#usize) × Bool) where
  read t id := .ok ((t.1 (sV id), t.2), t)
  write t id new c := .ok (.Ok (), if c then Function.update t.1 (sV id) new else t.1, t.2)

def mapTable_spec : TableSpec mapTable where
  view t id := ((t.1 id).val[0]!.val, (t.1 id).val[1]!.val)
  full := Prod.snd
  read _ _ _ := (WP.spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩
  write t id new c _ := (WP.spec_ok _).2 ⟨rfl, rfl, by
    cases c
    · rfl
    · funext x; by_cases e : x = sV id <;> simp [e]⟩

def mapCell : vault.Cell (Option Buf) where
  read t := .ok (.Ok t, t)
  write _ new := .ok (.Ok (), new)

end Sylvanite.Impl.Pw
