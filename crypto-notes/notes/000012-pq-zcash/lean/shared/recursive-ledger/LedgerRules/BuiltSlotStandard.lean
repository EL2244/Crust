import LedgerRules.BuiltSlotGames
import LedgerRules.RecursiveGamesMet
/-! The built slot (cv = true, 16,384 rows; tag split, order with ends; on bytes field by field hQuad: blt_same) at the 16 standard settings, without a disk. -/
namespace LedgerRules.ChainCircuits.BuiltSettings
open Safe SortingForm
abbrev HB (s : Sw) := hB s.par s.two 13 8 16384
abbrev S (s : Sw) : Design := @nodeS endOrd s.par (HB s) true
variable (s : Sw) (mde : Mode)
theorem par (W : Type) [DecidableEq W] (o : Ops W) : Params (core o s.par (HB s) fun _ => 0) = true := (SettingsGames.pQuad s W o true :)
theorem laws (W : Type) [DecidableEq W] (o : Ops W) : ∀ D ∈ [node s.par (HB s) true none, nodeC s.par (HB s) true, S s], Wire (D W o) ∧ PostLaw (D W o) ∧ Params (D W o) = true := by
  simp only [List.forall_mem_cons]
  exact ⟨⟨X.wireP wire_blt _, Nd.post, par s W o⟩, ⟨wire_blt, Vw.post, par s W o⟩, letI := endOrd; ⟨X.wireL wire_blt, BuiltSlotGames.post, par s W o⟩, nofun⟩
/-- node 24, recursive view 25 (agg) -/
theorem met (g) (h : g ∉ [.delegAll, .order, .syncList, .sync, .stateless]) : (g ≠ .agg → LedgerRules.Met (node s.par (HB s) true none) mde g) ∧ LedgerRules.Met (nodeC s.par (HB s) true) mde g :=
  ⟨fun u => SettingsGames.met (par s Term symOps) (Nd.games_blt (s.quadOk true _) mde g (by revert h u; cases g <;> decide) fun _ => .inr rfl).meets (by revert h; cases g <;> decide),
   SettingsGames.met (par s Term symOps) (Vw.games_blt (s.quadOk true _) mde g (by revert h; cases g <;> decide)).meets (by revert h; cases g <;> decide)⟩
/-- recursive view and service: 27 -/
theorem met_served (g) (n : g ≠ .stateless) (h : g ∉ [.delegAll, .order]) : LedgerRules.Met (S s) mde g :=
  have a := fun g h => (BuiltSlotGames.games_blt (em := true) (s.quadOk true 16384) mde g h).meets
  ⟨par s Term symOps, a g h, by cases g <;> first | trivial | exact a _ (by decide) | exact absurd rfl n⟩
/-- class I, any words, hash and order -/
theorem class_one (g : Game) (h : g.classI = true) : let b := BuiltFileCheck.sB s.par s.two 13 8 16384
    MeetsAll (node s.par (HB s) true none) mde g 0 (2 ^ 256) 1 (BuiltFileCheck.calls (Nd.kind _ _ true none) b) ∧ MeetsAll (nodeC s.par (HB s) true) mde g 0 (2 ^ 256) 1 (BuiltFileCheck.calls (Vw.kind _ _ true) b) ∧
    MeetsAll (S s) mde g 0 (2 ^ 256) 1 (BuiltFileCheck.calls (@BuiltSlotGames.kind endOrd _ _ true) b) :=
  have b := BuiltFileCheck.owesB (s.quadOk true 16384)
  ⟨BuiltFileCheck.node s.ok.ok s.ok.vt b mde g h, BuiltFileCheck.rec_view s.ok.ok s.ok.vt b mde g h, @BuiltFileCheck.served _ _ _ _ s.ok.ok s.ok.vt b mde g h endOrd⟩
end LedgerRules.ChainCircuits.BuiltSettings
#print axioms LedgerRules.ChainCircuits.BuiltSettings.laws
#print axioms LedgerRules.ChainCircuits.BuiltSettings.met
#print axioms LedgerRules.ChainCircuits.BuiltSettings.met_served
#print axioms LedgerRules.ChainCircuits.BuiltSettings.class_one
