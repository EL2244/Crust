import RecursiveGate.Ends
/-! One key names one registry: files, shapes, bands; or a collision on the two registries' own strings. -/
namespace RecursiveGate
open LedgerRules.BackendDecider CompiledCircuits CompiledCircuits.DerivationTables
/-- BLAKE2b on the two key messages, or BLAKE3 on two planes or two images -/
def Hit (k : ByteArray) (S : Array Sp) (k' : ByteArray) (S' : Array Sp) : Prop := Clash (b2 0x6765727170) (msg k S) (msg k' S') ∨
  (∃ i, ∃ (u : i < (LedgerRules.BackendDecider.wide k).size) (v : i < (LedgerRules.BackendDecider.wide k').size), Clash hsh (LedgerRules.BackendDecider.wide k)[i] (LedgerRules.BackendDecider.wide k')[i]) ∨ ∃ i, ∃ (u : i < S.size) (v : i < S'.size), Clash hsh (img k (wW k) S[i]) (img k' (wW k') S'[i])
theorem Gt.binds {g g' : Gt} (t : g.ok = true) (t' : g'.ok = true) (e : g.key = g'.key) : (g.k = g'.k ∧ g.S = g'.S) ∨ Hit g.k g.S g'.k g'.S := okB_binds (okR_b (sp t).1) (e ▸ okR_b (sp t').1)
attribute [-instance] shpBuilt
theorem rec_binds {S S' : Shp} {c c' z z' ct ct' a a' key} (t : (gtH (S := S) c z ct a key).ok = true) (t' : (gtH (S := S') c' z' ct' a' key).ok = true) :
    (z.k = z'.k ∧ ∀ i ∈ ids, z.b i = z'.b i ∧ S.shape i = S'.shape i ∧ S.rk i = S'.rk i) ∨ Hit z.k (reg (S := S) z.b) z'.k (reg (S := S') z'.b) :=
  (Gt.binds t t' rfl).imp_left fun h => ⟨h.1, fun i m => have e := List.map_inj_left.1 (List.toArray_inj h.2) i m; ⟨congrArg Sp.b e, congrArg Sp.e e, congrArg Sp.r0 e⟩⟩
#print axioms Gt.binds
#print axioms rec_binds
end RecursiveGate
