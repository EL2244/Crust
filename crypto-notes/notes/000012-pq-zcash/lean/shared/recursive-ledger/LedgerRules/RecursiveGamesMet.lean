import LedgerRules.SortingFormGames
import LedgerRules.NodeAnyHash
import LedgerRules.NodeAggregation
import LedgerRules.NodeOrderWithEnds
import LedgerRules.ViewAnyHash
import LedgerRules.ViewAggGame
import LedgerRules.ViewWireEnds
import LedgerRules.ServiceLostOrder
import LedgerRules.ServiceAnyHashLemmas
import LedgerRules.StandardLosses
import LedgerRules.StandardDialAgg
import LedgerRules.ViewAggBytes
import LedgerRules.BuiltFilePrivacy
import LedgerRules.EitherOrderSyncList
import LedgerRules.EitherOrderAggLost
import LedgerRules.EitherOrderLosesOrder
import LedgerRules.KeptRowsStandard
import LedgerRules.SignerOnNode
import LedgerRules.PressRefinesSigner
import LedgerRules.SignerRefinement
import LedgerRules.RefusingDevice
/-! What the recursive design meets of the 30 games at the 16 standard settings, in both modes. Stated as Met (Params, Meets, and the clause for stateless, sync).
    N: the node (wire order, sorted, no empty stamp); pool packs show the tower's parts. C: the same without parts (recursive view). L: N with a list service; S: C with it. O: either order, rows kept.
    History slots: H1, gap files (hGap); Ht, 4-ary files (hQuad) at 16,384 rows with the tag unsplit (cv = false); HE, Ht read in the order with ends (equal arguments on bytes: ended_same). -/
namespace LedgerRules.SettingsGames
open LedgerRules.ChainCircuits LedgerRules.SortingForm
abbrev H1 (s : Sw) := hGap s.par s.two s.rows
abbrev Ht (s : Sw) (cv := false) := hQuad s.par s.two cv 13 8 16384
abbrev HE (s : Sw) := (Ht s).ended
abbrev N (s : Sw) (H : Hist) : Design := node s.par H true none
abbrev C (s : Sw) (H : Hist) : Design := nodeC s.par H true
abbrev L (s : Sw) (H : Hist) : Design := nodeL s.par H true none
abbrev S1 := ServiceSetupsGrid.S1
abbrev SE := ServiceSetupsGrid.Sb
abbrev O (s : Sw) (H : Hist) (full : Bool) : Design := nodeO s.par H full
def stdSetting : Sw := ⟨false, false, true, true⟩
local macro "dials" s:ident : tactic => `(tactic| obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := $s)
/-- Meets on the orders with a least and a greatest word (bytes have them) -/
def MeetsE (D : Design) (mde : Mode) (g : Game) : Prop := ∀ lt accts roles ms w, StrictTotal lt → Ends (symOps lt) →
  run (symEnv accts roles lt) (World.start (D Term (symOps lt))) ms = some w → winJ mde (D Term (symOps lt)).pays (symEnv accts roles lt) w g = false
theorem met {D : Design} {mde g} (p : Params (D Term symOps) = true) (h : Meets D mde g) (n : g ∉ [.stateless, .sync]) : Met D mde g :=
  ⟨p, h, by cases g <;> first | trivial | exact absurd (by decide) n⟩
def _root_.LedgerRules.ChainCircuits.Par.far (P : Par) (n : U) : Par := { P with win := n }
theorem far {P : Par} {two d m R} (x : P.QuadOk two false d m R) (p : Params (core symOps P (hQuad P two false d m R) fun _ => 0) = true) (n : U) (hn : n = 0 ∨ 2 ≤ n.toNat ∧ n.toNat < 2 ^ 63) :
    (P.far n).QuadOk two false d m R ∧ Params (core symOps (P.far n) (hQuad (P.far n) two false d m R) fun _ => 0) = true := by
  refine ⟨⟨⟨x.ok.1, x.ok.2, x.ok.3, x.ok.4, x.ok.5, x.ok.6, x.ok.7, x.ok.8⟩, ⟨x.live.vt, x.live.n, hn.elim (· ▸ (by decide : (0 : U).toNat < 2 ^ 63)) (·.2), x.live.dI⟩, x.start, x.wid⟩, ?_⟩
  simp only [Params, Bool.and_eq_true] at p ⊢
  refine ⟨⟨⟨⟨⟨p.1.1.1.1.1, ?_⟩, p.1.1.1.2⟩, p.1.1.2⟩, p.1.2⟩, p.2⟩
  show (if n = 0 then none else some n.toNat).all _ = true
  split; rfl; simpa using (hn.resolve_left ‹_›).1
variable (s : Sw) (mde : Mode)
theorem pGap (W : Type) [DecidableEq W] (o : Ops W) : Params (core o s.par (H1 s) fun _ => 0) = true := params s W o
theorem pQuad (W : Type) [DecidableEq W] (o : Ops W) (cv) : Params (core o s.par (Ht s cv) fun _ => 0) = true :=
  (show Params (core symOps s.par (Ht s false) fun _ => 0) = true by dials s <;> decide +kernel :)
/-- Wire, PostLaw, Params for every word type and hash -/
theorem laws (W : Type) [DecidableEq W] (o : Ops W) (cv) : ∀ D ∈ [N s (H1 s), N s (Ht s cv), N s (HE s), C s (H1 s), C s (Ht s cv), C s (HE s), L s (H1 s), L s (Ht s cv)],
    Wire (D W o) ∧ PostLaw (D W o) ∧ Params (D W o) = true := by
  simp only [List.forall_mem_cons]
  exact ⟨⟨Nd.wire, Nd.post, pGap s W o⟩, ⟨Nd.wireQuad, Nd.post, pQuad s W o cv⟩, ⟨Nd.wire_end, Nd.post, pQuad s W o false⟩, ⟨Vw.wire, Vw.post, pGap s W o⟩, ⟨Vw.wireQuad, Vw.post, pQuad s W o cv⟩,
    ⟨Vw.wire_end, Vw.post, pQuad s W o false⟩, ⟨ServiceGameFiles.wire, ServiceGameFiles.post, pGap s W o⟩, ⟨ServiceGameFiles.wireQuad, ServiceGameFiles.post, pQuad s W o cv⟩, nofun⟩
theorem params_short (cv) : Params (N stdSetting (hQuad stdSetting.par false cv 13 8 16380) Term symOps) = false := by cases cv <;> decide +kernel
/-- the node has no disk: stateless is n/a here (with a disk: LedgerRules.HostCore.met_stateless) -/
theorem no_disk (H) : ¬ HasDisk (N s H) ∧ ¬ HasDisk (C s H) := by
  constructor <;> rintro ⟨_, _, _, w, p, _, h⟩ <;> refine absurd h (Nat.not_lt.2 ?_) <;>
    exact ((List.nodup_range.filter _).subperm (l₂ := [0]) fun d m => List.mem_singleton.2 (by
      cases d with | zero => rfl | succ d => exact absurd rfl (bne_iff_ne.1 (List.all_eq_true.1 (List.mem_filter.1 m).2 0 (by simp))))).length_le
/-- The node: every game outside the listed ones is met on H1 and on HE, some of them as n/a; on Ht some are met under every order and the rest only under orders with ends. -/
theorem node_games (g) (h : g ∉ [.delegAll, .agg, .order, .syncList]) : Meets (N s (H1 s)) mde g ∧ (g ≠ .sync → Meets (N s (HE s)) mde g) ∧
    (g ∉ [.stateless, .sync] → Met (N s (H1 s)) mde g ∧ Met (N s (HE s)) mde g) ∧
    (g ∉ Variants.fifteen → Met (N s (Ht s)) mde g) ∧ MeetsE (N s (Ht s)) mde g := by
  have a := (Nd.games (R := s.rows) (em := true) (cap := none) s.ok.ok s.ok.toLive s.ok.lag mde g h fun _ => .inr rfl).meets
  have b := fun u : g ≠ .sync => (Nd.games_end (em := true) (cap := none) (s.quadOk false 16384) mde g (by revert h u; cases g <;> decide) fun _ => .inr rfl).meets
  have c := Nd.built (em := true) (s.quadOk false 16384) mde (.inr rfl)
  have d := fun u : g ∉ Variants.fifteen => (c.1 g (by revert h u; cases g <;> decide)).meets
  exact ⟨a, b, fun n => ⟨met (pGap s Term symOps) a n, met (pQuad s Term symOps false) (b fun e => n (by simp [e])) n⟩, fun u => met (pQuad s Term symOps false) (d u) (by revert u; cases g <;> decide),
    fun lt x y ms w t e r => if u : g ∈ Variants.fifteen then (winJ_solo _ _ _ _ rfl _).trans (c.2 g u lt x y ms w t e r) else d u lt x y ms w t r⟩
/-- Recursive view: agg is met too -/
theorem rec_games (g) (h : g ∉ [.delegAll, .order, .syncList]) : Meets (C s (H1 s)) mde g ∧ (g ≠ .sync → Meets (C s (HE s)) mde g) ∧
    (g ∉ [.stateless, .sync] → Met (C s (H1 s)) mde g ∧ Met (C s (HE s)) mde g) ∧
    (g ∉ Variants.fifteen → Met (C s (Ht s)) mde g) ∧ MeetsE (C s (Ht s)) mde g := by
  have a : Meets (C s (H1 s)) mde g := if e : g = .agg then e ▸ Vw.agg s.ok.ok s.ok.vt s.ok.lag mde else
    (Vw.games s.ok.ok s.ok.toLive s.ok.lag mde g (by revert h e; cases g <;> decide)).meets
  have b := fun u : g ≠ .sync => (Vw.games_end (em := true) (s.quadOk false 16384) mde g (by revert h u; cases g <;> decide)).meets
  have c := Vw.built (em := true) (s.quadOk false 16384) mde
  have d : g ∉ Variants.fifteen → Meets (C s (Ht s)) mde g := fun u => if e : g = .agg then e ▸ Vw.agg_built (s.quadOk false _) mde else
    (c.1 g (by revert h u e; cases g <;> decide)).meets
  exact ⟨a, b, fun n => ⟨met (pGap s Term symOps) a n, met (pQuad s Term symOps false) (b fun e => n (by simp [e])) n⟩, fun u => met (pQuad s Term symOps false) (d u) (by revert u; cases g <;> decide),
    fun lt x y ms w t e r => if u : g ∈ Variants.fifteen then (winJ_solo _ _ _ _ rfl _).trans (c.2 g u lt x y ms w t e r) else d u lt x y ms w t r⟩
/-- With the service: sync and syncList are Met on H1 -/
theorem served_games (g) (h : g ∉ [.delegAll, .agg, .order]) : Meets (L s (H1 s)) mde g ∧ (g ≠ .stateless → Met (L s (H1 s)) mde g) ∧ MeetsE (L s (Ht s)) mde g := by
  have a := fun g h => (ServiceGameFiles.games (R := s.rows) (em := true) (cap := none) s.ok.ok s.ok.toLive s.ok.lag mde g h fun _ => .inr rfl).meets
  have c := ServiceGameFiles.built (em := true) (s.quadOk false 16384) mde (.inr rfl)
  exact ⟨a g h, fun n => ⟨pGap s Term symOps, a g h, by cases g <;> first | trivial | exact absurd rfl n | exact a _ (by decide)⟩,
    fun lt x y ms w t e r => (winJ_solo _ _ _ _ rfl _).trans (if u : g ∈ Variants.ServiceNodeGames.sixteen then c.2 g u lt x y ms w t e r
      else c.1 g (by revert h u; cases g <;> decide) lt x y ms w t r)⟩
/-- One recursive design with the recursive view and the service: every game outside the listed ones is met (stateless: with a disk) -/
theorem joined_games (g) (h : g ∉ [.delegAll, .order, .stateless]) : Met (S1 s) mde g ∧ Met (SE s) mde g :=
  have a := ServiceSetupsGrid.rec_view s mde g (by revert h; cases g <;> decide); have b := ServiceSetupsGrid.rec_view s mde .syncList (by decide)
  ⟨⟨pGap s Term symOps, a.1, by cases g <;> first | trivial | exact b.1 | exact absurd (by decide) h⟩,
   ⟨pQuad s Term symOps false, a.2, by cases g <;> first | trivial | exact b.2 | exact absurd (by decide) h⟩⟩
/-- the same design with approvals of any declared length n (0: no end) -/
theorem far_games (n : U) (hn : n = 0 ∨ 2 ≤ n.toNat ∧ n.toNat < 2 ^ 63) (g) (h : g ∉ [.delegAll, .order]) :
    let D : Design := @nodeS endOrd (s.par.far n) (hQuad (s.par.far n) s.two false 13 8 16384).ended true; Params (D Term symOps) = true ∧ Meets D mde g :=
  have k := far (s.quadOk false 16384) (pQuad s Term symOps false) n hn
  have := Flo.of k.2
  ⟨k.2, (BuiltSlotGames.games_end k.1 mde g h).meets⟩
/-- With rows kept in the block (one word a cell outside the body; the row is bare by declaration): order is met; delegAll with the full job -/
theorem either_games (full g) (h : g ∉ [.agg, .syncList, .sync, .stateless]) (d : g = .delegAll → full = true) : Met (O s (H1 s) full) mde g ∧ Met (O s (HE s) full) mde g :=
  have a := Variants.EitherOrderNode.at_standard s mde full g d
  ⟨met (pGap s Term symOps) (a.1 (by revert h; cases g <;> decide)) (by revert h; cases g <;> decide), met (pQuad s Term symOps false) (a.2 (by revert h; cases g <;> decide)) (by revert h; cases g <;> decide)⟩
/-- Lost. order: the sign-then-prove designs; delegAll: their short job (it withholds a witness); syncList: no service; order also where the host strips the row -/
theorem lost : (∀ D ∈ [N s (H1 s), C s (H1 s), N s (HE s), C s (HE s)], ∀ g ∈ [Game.order, .delegAll, .syncList], ¬ Meets D mde g) ∧
    (∀ D ∈ [S1 s, SE s, ServiceSetupsGrid.L1 s, ServiceSetupsGrid.LG s], ¬ Meets D mde .order ∧ ¬ Meets D mde .delegAll) ∧ ∀ full, ¬ Meets (designW s.par s.two s.rows full) mde .order := by
  have a := Late.order_lostGap s mde; have b := Late.order_lostQuad s mde; have c := Late.deleg_lostGap s mde; have d := Late.deleg_lostQuad s mde
  have e := Boxed.list_lostGap s mde; have f := Boxed.list_lostQuad s mde
  simp only [List.forall_mem_cons (p := fun g => ¬ Meets _ mde g), List.forall_mem_cons (p := fun D => ¬ Meets D mde _ ∧ _ ∧ _)]
  exact ⟨⟨⟨a.1, c.1, e.1, nofun⟩, ⟨a.2, c.2, e.2, nofun⟩, ⟨b.1, d.1, f.1, nofun⟩, ⟨b.2, d.2, f.2, nofun⟩, nofun⟩, Late.serve_lost s mde, fun u => (Late.order_lostW s mde u).1⟩
/-- LOST, a hard game: agg where pool packs show the tower's leaves (16 leaves; met to 15, and all clauses but size: Nd.aggGap, agg_but) -/
theorem agg_lost : ∀ H ∈ [H1 stdSetting, Ht stdSetting, HE stdSetting], ¬ Meets (N stdSetting H) mde .agg := by
  simp only [List.forall_mem_cons]; exact ⟨(Fast.agg_lost.1 mde).1, (Fast.agg_lost.2.1 mde).1, (Fast.agg_lost.2.2 mde).1, nofun⟩
/-- class I on the files of 16,384 rows (hash unsplit), any words, hash and order -/
theorem class_one_quad (g : Game) (h : g.classI = true) : let a := BuiltFileCheck.sQuad s.par s.two 13 8 16384; let b := BuiltFileCheck.sE s.par s.two 13 8 16384
    MeetsAll (N s (Ht s)) mde g 0 (2 ^ 256) 1 (BuiltFileCheck.calls (Nd.kind _ _ true none) a) ∧ MeetsAll (N s (HE s)) mde g 0 (2 ^ 256) 1 (BuiltFileCheck.calls (Nd.kind _ _ true none) b) ∧
    MeetsAll (C s (Ht s)) mde g 0 (2 ^ 256) 1 (BuiltFileCheck.calls (Vw.kind _ _ true) a) ∧ MeetsAll (SE s) mde g 0 (2 ^ 256) 1 (BuiltFileCheck.calls (@BuiltSlotGames.kind endOrd _ _ true) b) :=
  have a := BuiltFileCheck.owesQuad (s.quadOk false 16384); have b := BuiltFileCheck.owesE (s.quadOk false 16384)
  ⟨BuiltFileCheck.node s.ok.ok s.ok.vt a mde g h, BuiltFileCheck.node s.ok.ok s.ok.vt b mde g h, BuiltFileCheck.rec_view s.ok.ok s.ok.vt a mde g h, @BuiltFileCheck.served _ _ _ _ s.ok.ok s.ok.vt b mde g h endOrd⟩
/-- class I in the form MeetsAll, any words and hash (H1; for Ht: Nd.gamesQuad, bytesQuad) -/
theorem class_one (g : Game) (h : g.classI = true) :
    (MeetsAll (N s (H1 s)) mde g 0 (2 ^ 256) 1 fun W _ o E ms => (Nd.calls _ _ true _ none g W o E ms).map fun a => .h a.1 a.2) ∧
    (MeetsAll (C s (H1 s)) mde g 0 (2 ^ 256) 1 fun W _ o E ms => (Vw.calls _ _ true _ g W o E ms).map fun a => .h a.1 a.2) ∧
    MeetsAll (L s (H1 s)) mde g 0 (2 ^ 256) 1 fun W _ o E ms => (ServiceGameFiles.calls _ _ true _ none g W o E ms).map fun a => .h a.1 a.2 :=
  ⟨Nd.class_one s.ok.ok s.ok.toLive s.ok.lag mde g h, Vw.class_one s.ok.ok s.ok.toLive s.ok.lag mde g h, ServiceGameFiles.class_one s.ok.ok s.ok.toLive s.ok.lag mde g h⟩
/-- nine more games, and agg on the view C, for any words and hash, up to the finder. On bytes the coalition knows every word (deleg is then void). -/
theorem any_hash (g) (h : g ∈ [Game.once, .graft, .twin, .spend, .burn, .receive, .survive, .roadblock, .sync]) :
    MeetsK (N s (H1 s)) mde g (Nd.calls _ _ true _ none g) ∧ MeetsK (C s (H1 s)) mde g (Vw.calls _ _ true _ g) ∧
    MeetsK (C s (H1 s)) mde .agg (Vw.aggCalls _ _ true _) :=
  ⟨Nd.any_hash s.ok.ok s.ok.toLive s.ok.lag mde g (by revert h; cases g <;> decide), Vw.any_hash s.ok.ok s.ok.toLive s.ok.lag mde g (by revert h; cases g <;> decide),
    Vw.agg_any s.ok.ok s.ok.vt s.ok.lag mde⟩
end LedgerRules.SettingsGames
#print axioms LedgerRules.SettingsGames.laws
#print axioms LedgerRules.SettingsGames.no_disk
#print axioms LedgerRules.SettingsGames.node_games
#print axioms LedgerRules.SettingsGames.rec_games
#print axioms LedgerRules.SettingsGames.served_games
#print axioms LedgerRules.SettingsGames.class_one
#print axioms LedgerRules.SettingsGames.any_hash
#print axioms LedgerRules.SettingsGames.joined_games
#print axioms LedgerRules.SettingsGames.far_games
#print axioms LedgerRules.SettingsGames.either_games
#print axioms LedgerRules.SettingsGames.lost
#print axioms LedgerRules.SettingsGames.agg_lost
#print axioms LedgerRules.SettingsGames.class_one_quad
