import HostLayer.DesignSummary
import HostLayer.QuietLosses
import LedgerRules.BuiltSlotStandard
/-! objA (private reads), objB (service), each with host disk and device signD, on the instantiated slot. priv: the private disk. -/
namespace LedgerRules.HostCore.OwnFileObjects
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.SortingForm LedgerRules.ChainCircuits.Late LedgerRules.ChainCircuits.BuiltSettings List
open Boxed (ord)
local macro "dials" s:ident : tactic => `(tactic| obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := $s)
section
variable {P : Par} {two : Bool} {d m R : Nat} [Flo P (hQuad P two true d m R)] (x : P.QuadOk two true d m R) (mde : Mode) (priv : Bool) (g : Game) (f : g = .refee → priv = false)
include x f
theorem meetsA (h : g ∉ [Game.delegAll, .order, .syncList, .agg, .sync]) : Meets (objA P (hB P two d m R) priv) mde g := by
  have L := dkN_law (Hs := hB P two d m R) x.ok priv
  refine StrictDevice.meets (devN_law x.ok L) ?_
  by_cases u : g = .refee
  · subst u; cases f rfl
    exact (meets_on _ L (fun _ _ _ => cover_N true none) (fun _ _ _ t => Variants.PrivateDiskNode.dutyN knows_sym ChainCircuits.BuiltLaws.pubL.ended (virtPub_empty x.live.vt) x.ok
      (duties_blt x t).choose.toSound) (Nd.games_blt x mde _ (by decide) fun _ => .inr rfl)).all.meets
  · exact LedgerRules.Solo.meets fun lt _ _ _ _ t => let ⟨_, L⟩ := L Term (symOps lt)
      theft_parts t x.ok x.live (open_blt (by rw [x.live.vt]; rfl)) (duties_blt x t) L (by revert h u; clear f; cases g <;> decide) fun e => absurd (by subst e; decide) h
theorem meetsB (h : g ∉ [Game.delegAll, .order]) : Meets (@objB P (hB P two d m R) endOrd priv) mde g := by
  letI := endOrd
  have L := dkL_law (Hs := hB P two d m R) x.ok priv
  refine StrictDevice.meets (devL_law x.ok L) ?_
  by_cases u : g = .refee
  · subst u; cases f rfl
    exact (serve_on _ L x.ok x.live.vt (fun _ => ChainCircuits.BuiltLaws.pubL.ended) (fun _ t => (duties_blt x t).choose.toSound) (BuiltSlotGames.games_blt x mde _ h)).all.meets
  · exact LedgerRules.Solo.meets fun lt _ _ _ _ t => let ⟨_, L⟩ := L Term (symOps lt)
      theft_serve t x.ok x.live (open_blt (by rw [x.live.vt]; rfl)) (sync_blt x t).kept.1 (duties_blt x t) L (by revert h u; clear f; cases g <;> decide) (sync_blt x t).ended
omit f
variable (p : ∀ W [DecidableEq W] (o : Ops W), Params (core o P (hB P two d m R) fun _ => 0) = true)
include p
theorem gamesB : Games (@objB P (hB P two d m R) endOrd false) mde [] fun _ W _ o E ms => BuiltFileCheck.calls (@BuiltSlotGames.kind endOrd P (hB P two d m R) true) (BuiltFileCheck.sB P two d m R) W o E ((ms.map StrictDevice.reM).map reM) :=
  letI := endOrd
  have b := fun W [DecidableEq W] (o : Ops W) => serve_laws (P := P) (Hs := hB P two d m R) (em := true) W o (X.wireL wire_blt) _ (.tail _ (.head _))
  ⟨fun W _ o => ⟨(b W o).1, (b W o).2.2.trans (p W o)⟩, fun lt _ => (b Term (symOps lt)).2.1, fun g h _ => meetsB x mde false g (fun _ => rfl) (by revert h; cases g <;> decide),
    fun g h => StrictDevice.any_hash (devL_law x.ok (dkL_law x.ok false)) (meets_theft (dkL P (hB P two d m R) false) (dkL_law x.ok false) (fun _ _ _ => rfl) h (BuiltFileCheck.served x.ok x.live.vt (BuiltFileCheck.owesB x) mde g h))⟩
theorem gamesA : Games (objA P (hB P two d m R) false) mde [.agg, .sync] fun _ W _ o E ms => BuiltFileCheck.calls (Nd.kind P (hB P two d m R) true none) (BuiltFileCheck.sB P two d m R) W o E ((ms.map StrictDevice.reM).map reM) :=
  have a := fun W [DecidableEq W] (o : Ops W) => node_laws (P := P) (Hs := hB P two d m R) (em := true) (cap := none) W o (X.wireP wire_blt _) _ (.tail _ (.head _))
  ⟨fun W _ o => ⟨(a W o).1, (p W o :)⟩, fun lt _ => (a Term (symOps lt)).2.1, fun g h y => meetsA x mde false g (fun _ => rfl) (by revert h y; cases g <;> decide),
    fun g h => StrictDevice.any_hash (devN_law x.ok (dkN_law x.ok false)) (meets_theft (dkN P (hB P two d m R) false) (dkN_law x.ok false) (fun _ _ _ => rfl) h (BuiltFileCheck.node x.ok x.live.vt (BuiltFileCheck.owesB x) mde g h))⟩
end
variable (s : Sw) (mde : Mode) (priv : Bool)
abbrev A := objA s.par (HB s) priv
abbrev B := @objB s.par (HB s) endOrd priv
/-- A: 25 met (private disk 24); B: 28 (27) -/
theorem met (g) (f : g = .refee → priv = false) : (g ∉ [Game.delegAll, .order, .syncList, .agg, .sync] → LedgerRules.Met (A s priv) mde g) ∧ (g ∉ [Game.delegAll, .order] → LedgerRules.Met (B s priv) mde g) :=
  ⟨fun h => met_of (par s Term symOps :) (meetsA (s.quadOk true _) mde priv g f h) (hasDisk_of (by clear * - s priv; dials s <;> cases priv <;> kernel_rfl)) fun e => absurd (by subst e; decide) h,
   fun h => met_of (par s Term symOps :) (meetsB (s.quadOk true _) mde priv g f h) (hasDisk_of (by clear * - s priv; dials s <;> cases priv <;> kernel_rfl))
    fun _ => meetsB (s.quadOk true _) mde priv _ nofun (by decide)⟩
/-- C: B with approvals of any length n >= 2 epochs -/
theorem met_C (n : U) (hn : 2 ≤ n.toNat ∧ n.toNat < 2 ^ 63) (g) (f : g = .refee → priv = false) (h : g ∉ [Game.delegAll, .order]) :
    LedgerRules.Met (@objB (s.par.far n) (hB (s.par.far n) s.two 13 8 16384) endOrd priv) mde g :=
  have k := SettingsGames.far (s.quadOk false 16384) (SettingsGames.pQuad s Term symOps false) n (.inr hn)
  have x : (s.par.far n).QuadOk s.two true 13 8 16384 := ⟨k.1.ok, k.1.live, k.1.start, k.1.wid⟩
  have u := Flo.of k.2; have : Flo (s.par.far n) (hQuad (s.par.far n) s.two true 13 8 16384) := ⟨u.n, u.v, u.life⟩
  met_of (k.2 :) (meetsB x mde priv g f h) (hasDisk_of (by clear * - s priv n; dials s <;> cases priv <;> kernel_rfl)) fun _ => meetsB x mde priv _ nofun (by decide)
/-- Passes less privacy, public disk: B all 26 hard games; A all but agg (lost) and sync -/
theorem games : (Games (B s false) mde [] fun _ W _ o E ms => BuiltFileCheck.calls (@BuiltSlotGames.kind endOrd s.par (HB s) true) (BuiltFileCheck.sB s.par s.two 13 8 16384) W o E ((ms.map StrictDevice.reM).map reM)) ∧
    Games (A s false) mde [.agg, .sync] fun _ W _ o E ms => BuiltFileCheck.calls (Nd.kind s.par (HB s) true none) (BuiltFileCheck.sB s.par s.two 13 8 16384) W o E ((ms.map StrictDevice.reM).map reM) :=
  ⟨gamesB (s.quadOk true _) mde (par s), gamesA (s.quadOk true _) mde (par s)⟩
theorem quiet : (∀ g ∈ [Game.order, .delegAll, .syncList], ¬ QuietG (node s.par (HB s) true none) mde g) ∧ ∀ g ∈ [Game.order, .delegAll], ¬ QuietG (S s) mde g := by
  obtain ⟨law, dl, -⟩ := duties_blt (s.quadOk true 16384) ord
  have a := @viewsQ _ _ true none mde endOrd _ s.ok.ok s.ok.toLive law dl (by clear dl law; dials s <;> cases mde <;> decide +kernel)
  simp only [forall_mem_cons]
  refine ⟨⟨a.1, deleg_ofQ (nv s.ok) (fun _ _ => rfl) (Nd.games_blt (s.quadOk true _) mde _ (by decide) nofun) ?_,
    fun k => Boxed.Listed.no (fun _ _ _ _ _ _ _ _ _ l e => by cases e; exact Boxed.many l) (Boxed.run_Q (Y := Nd.kind _ _ true none) ord (Variants.lvV.prof none) s.ok.ok s.ok.toLive law dl ?_ ?_ k), nofun⟩,
    a.2, @delegSQ _ _ _ endOrd _ (nv s.ok) (fun _ _ => rfl) (BuiltSlotGames.games_blt (s.quadOk true _) mde _ (by decide)) ?_, nofun⟩ <;> clear * - s mde <;> dials s <;> cases mde <;> decide +kernel
/-- LOST (delegAll: with the short job) -/
theorem lost : (∀ g ∈ [Game.order, .delegAll, .syncList], ¬ Meets (A s priv) mde g) ∧ ∀ g ∈ [Game.order, .delegAll], ¬ Meets (B s priv) mde g :=
  ⟨fun g m => (kept (dkN_law s.ok.ok priv) (devN_law s.ok.ok (dkN_law s.ok.ok priv)) (by revert m; cases g <;> decide) ((quiet s mde).1 g m)).2,
   fun g m => letI := endOrd; (kept (dkL_law s.ok.ok priv) (devL_law s.ok.ok (dkL_law s.ok.ok priv)) (by revert m; cases g <;> decide) ((quiet s mde).2 g m)).2⟩
end LedgerRules.HostCore.OwnFileObjects
#print axioms LedgerRules.HostCore.OwnFileObjects.met
#print axioms LedgerRules.HostCore.OwnFileObjects.met_C
#print axioms LedgerRules.HostCore.OwnFileObjects.games
#print axioms LedgerRules.HostCore.OwnFileObjects.lost
