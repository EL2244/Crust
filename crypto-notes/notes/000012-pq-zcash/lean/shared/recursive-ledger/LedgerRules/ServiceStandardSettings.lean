import LedgerRules.ServiceAnyHash
import LedgerRules.ServiceAggregation
import LedgerRules.ServiceGamesAnyOrder
import LedgerRules.ServiceAggGame
import LedgerRules.ServiceWireEnds
import LedgerRules.ServiceLostSyncList
/-! The node with a service at the 16 standard settings of the dials. S1, Sb: recursive view; L1, LG: tower view; S1, L1 on hGap; Sb, LG on hQuad at 16,384 rows, read with ends. -/
namespace LedgerRules.ChainCircuits.ServiceSetupsGrid
open Safe SortingForm
abbrev S1 (s : Sw) : Design := nodeS s.par (hGap s.par s.two s.rows) true
abbrev L1 (s : Sw) : Design := nodeL s.par (hGap s.par s.two s.rows) true none
abbrev Sb (s : Sw) : Design := @nodeS endOrd s.par (hQuad s.par s.two false 13 8 16384).ended true
abbrev LG (s : Sw) : Design := @nodeL endOrd s.par (hQuad s.par s.two false 13 8 16384).ended true none
local macro "dials" s:ident : tactic => `(tactic| obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := $s)
variable (s : Sw) (mde : Mode)
theorem params : ∀ D ∈ [S1 s, Sb s, L1 s, LG s], Params (D Term symOps) = true := by
  have a : Params (S1 s Term symOps) = true := SortingForm.params s Term symOps
  have b : Params (Sb s Term symOps) = true := by dials s <;> decide +kernel
  simp only [List.forall_mem_cons]; exact ⟨a, b, a, b, nofun⟩
/-- recursive view with a service: 28 games, every order, both modes -/
theorem rec_view (g) (h : g ∉ [Game.delegAll, .order]) : Meets (S1 s) mde g ∧ Meets (Sb s) mde g := by
  refine ⟨?_, (BuiltSlotGames.games_end (s.quadOk false _) mde g h).meets⟩
  by_cases a : g = .agg
  · exact a ▸ BuiltSlotGames.agg s.ok.ok s.ok.vt s.ok.lag mde
  · exact (BuiltSlotGames.games s.ok.ok s.ok.toLive s.ok.lag mde g (by revert h a; cases g <;> decide)).meets
/-- tower view with a service: 27 games -/
theorem tower (g) (k : g ∉ [Game.delegAll, .agg, .order]) : Meets (L1 s) mde g ∧ Meets (LG s) mde g :=
  ⟨(ServiceGameFiles.games s.ok.ok s.ok.toLive s.ok.lag mde g k fun _ => .inr rfl).meets, (ServiceGameFiles.games_end (s.quadOk false _) mde g k fun _ => .inr rfl).meets⟩
theorem met_sync : ∀ D ∈ [S1 s, Sb s, L1 s, LG s], Met D mde .sync ∧ Met D mde .syncList := fun D m =>
  have k : ∀ g ∉ [Game.delegAll, .agg, .order], Meets D mde g := fun g h => by
    have c := rec_view s mde g (by revert h; cases g <;> decide); have t := tower s mde g h
    revert D; simp only [List.forall_mem_cons]; exact ⟨c.1, c.2, t.1, t.2, nofun⟩
  ⟨⟨params s D m, k _ (by decide), k _ (by decide)⟩, params s D m, k _ (by decide), trivial⟩
/-- not idle: at the standard dials a fair run reaches a list session over a closed epoch -/
theorem listed : Boxed.Listed (S1 s) mde Term.lt ∧ Boxed.Listed (Sb s) mde Term.lt :=
  have c := rec_view s mde .syncList (by decide)
  let ⟨law, dl, _⟩ := Nd.duties_end (s.quadOk false 16384) Boxed.ord
  ⟨Boxed.run_X (Y := BuiltSlotGames.kind _ _ true) Boxed.ord Variants.lvL s.ok.ok s.ok.toLive (hGap_law _ _ s.ok.ok _ (ord_of Boxed.ord) (numInj_sym _) s.ok.lag)
      (fun _ => (decl_hGap s.ok.ok s.ok.lag).any _) (by dials s <;> decide) (by dials s <;> cases mde <;> decide +kernel) c.1,
    letI := endOrd
    Boxed.run_X (Y := BuiltSlotGames.kind _ _ true) Boxed.ord Variants.lvL s.ok.ok s.ok.toLive law dl (by dials s <;> decide) (by dials s <;> cases mde <;> decide +kernel) c.2⟩
end LedgerRules.ChainCircuits.ServiceSetupsGrid
#print axioms LedgerRules.ChainCircuits.ServiceSetupsGrid.rec_view
#print axioms LedgerRules.ChainCircuits.ServiceSetupsGrid.tower
#print axioms LedgerRules.ChainCircuits.ServiceSetupsGrid.met_sync
#print axioms LedgerRules.ChainCircuits.ServiceSetupsGrid.listed
