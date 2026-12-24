import HostLayer.LostGames
import LedgerRules.RecursiveGamesMet
/-! The objects as one design each (core, host disk, device signD): what they meet of Passes, less its privacy clauses. The host is an archive host: its disk memoises the chain, it keeps no served row. Game by game: met_A, met_B, refee_on. -/
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits LedgerRules.SortingForm
/-- Passes without Oblivious, PrivOn, Extract; x: the hard games left out -/
def Games (D : Design) (mde : Mode) (x : List Game) (calls : Game → Finder D) : Prop :=
  (∀ (W : Type) [DecidableEq W] (o : Ops W), Wire (D W o) ∧ Params (D W o) = true) ∧ (∀ lt, StrictTotal lt → PostLaw (D Term (symOps lt))) ∧
  (∀ g, g.soft = false → g ∉ x → Meets D mde g) ∧ ∀ g, g.classI = true → MeetsAll D mde g 0 (2 ^ 256) 1 (calls g)
theorem Games.passes {D mde adm adm' L L' calls} (h : Games D mde [] calls)
    (p : Oblivious D ∧ PrivOn D mde adm L ∧ PrivOn D mde adm' L' ∧ Extract D mde adm L ∧ Extract D mde adm' L') : Passes D mde adm adm' L L' 0 (2 ^ 256) 1 calls :=
  ⟨h.1, h.2.1, fun g s => h.2.2.1 g s nofun, by decide, by decide, h.2.2.2, p⟩
variable (s : Sw) (mde : Mode)
/-- B, public disk: all 26 hard games, on S1 and on Sb (unsplit) read with ends -/
theorem games_B : (Games (objB s.par (S1 s) false) mde [] fun g W _ o E ms => (BuiltSlotGames.calls s.par s.two true s.rows g W o E ((ms.map StrictDevice.reM).map reM)).map fun a => .h a.1 a.2) ∧
    Games (@objB s.par (Sb s).ended endOrd false) mde [] fun _ W _ o E ms => BuiltFileCheck.calls (@BuiltSlotGames.kind endOrd _ _ true) (BuiltFileCheck.sE s.par s.two 13 8 16384) W o E ((ms.map StrictDevice.reM).map reM) :=
  have m := fun (g : Game) (h : g.soft = false) => met_B s mde false g (by revert h; cases g <;> decide) fun _ => rfl
  ⟨⟨fun W _ o => ⟨(obj_laws s false W o _ (.tail _ (.tail _ (.head _)))).1, (SettingsGames.pGap s W o :)⟩, fun _ _ => (obj_laws s false _ _ _ (.tail _ (.tail _ (.head _)))).2,
    fun g h _ => (m g h).1.2.1, fun g h => (obj_any s mde false g h).2⟩,
   ⟨fun W _ o => ⟨(obj_laws s false W o _ (.tail _ (.tail _ (.tail _ (.head _))))).1, (SettingsGames.pQuad s W o false :)⟩, fun _ _ => (obj_laws s false _ _ _ (.tail _ (.tail _ (.tail _ (.head _))))).2,
    fun g h _ => (m g h).2.2.1, fun g h => letI := endOrd
      StrictDevice.any_hash (devL_law s.ok.ok (dkL_law s.ok.ok false)) (meets_theft _ (dkL_law s.ok.ok false) (fun _ _ _ => rfl) h (SettingsGames.class_one_quad s mde g h).2.2.2)⟩⟩
/-- A, public disk: all but agg (lost); on Sb sync is not shown -/
theorem games_A : (Games (objA s.par (S1 s) false) mde [.agg] fun g W _ o E ms => (Nd.calls s.par s.two true s.rows none g W o E ((ms.map StrictDevice.reM).map reM)).map fun a => .h a.1 a.2) ∧
    Games (objA s.par (Sb s).ended false) mde [.agg, .sync] fun _ W _ o E ms => BuiltFileCheck.calls (Nd.kind _ _ true none) (BuiltFileCheck.sE s.par s.two 13 8 16384) W o E ((ms.map StrictDevice.reM).map reM) :=
  ⟨⟨fun W _ o => ⟨(obj_laws s false W o _ (.head _)).1, (SettingsGames.pGap s W o :)⟩, fun _ _ => (obj_laws s false _ _ _ (.head _)).2,
    fun g h x => (met_A s mde false g (by revert h x; cases g <;> decide) fun _ => rfl).1, fun g h => (obj_any s mde false g h).1⟩,
   ⟨fun W _ o => ⟨(obj_laws s false W o _ (.tail _ (.head _))).1, (SettingsGames.pQuad s W o false :)⟩, fun _ _ => (obj_laws s false _ _ _ (.tail _ (.head _))).2,
    fun g h x => ((met_A s mde false g (by revert h x; cases g <;> decide) fun _ => rfl).2 (by revert x; cases g <;> decide)).2.2.1, fun g h =>
      StrictDevice.any_hash (devN_law s.ok.ok (dkN_law s.ok.ok false)) (meets_theft _ (dkN_law s.ok.ok false) (fun _ _ _ => rfl) h (SettingsGames.class_one_quad s mde g h).2.1)⟩⟩
/-- C: B's design on Sb (unsplit, with ends) with approvals of any length n >= 2 epochs: 28 games met -/
theorem met_C (n : U) (hn : 2 ≤ n.toNat ∧ n.toNat < 2 ^ 63) (g) (h : g ∉ [Game.delegAll, .order]) :
    Met (@objB (s.par.far n) (hQuad (s.par.far n) s.two false 13 8 16384).ended endOrd false) mde g := letI := endOrd
  have x := (SettingsGames.far (s.quadOk false 16384) (SettingsGames.pQuad s Term symOps false) n (.inr hn)).1; have k := SettingsGames.far_games s mde n (.inr hn)
  have m := fun g h => StrictDevice.meets (mde := mde) (g := g) (devL_law x.ok (dkL_law x.ok false)) (serve_on _ (dkL_law x.ok false) x.ok x.live.vt (fun _ => (hQuad_pub ..).ended)
    (fun _ t => (Nd.duties_end x t).choose.toSound) ((solo_iff fun _ => rfl).2 (k g h).2)).all.meets
  met_of ((k g h).1 :) (m g h) (hasDisk_of (by obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := s <;> kernel_rfl)) fun _ => m _ (by decide)
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.games_A
#print axioms LedgerRules.HostCore.games_B
#print axioms LedgerRules.HostCore.met_C
