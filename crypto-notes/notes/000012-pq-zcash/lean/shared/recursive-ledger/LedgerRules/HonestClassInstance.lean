import LedgerRules.StandardPayment
import LedgerRules.LivenessLaws
/-! At the standard settings, with terms as words: the honest class has twins and holds runs of a deposit, in the base design, the refusing core and the node; on the built slot such a run has unique names.
    For any words, the design whose plans carry cc words meets the liveness laws. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 300
namespace LedgerRules.Law.StandardPayment.Games
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Criterion.UnseenMerges LedgerRules.Sort List
open NonVoidWitness (accts rd)
abbrev honest := inPool (dialOf P false 16400)
theorem twins : Twins P false 16400 (dialOf P false 16400) .fresh honest := twins_Q 16400 dials.ok rfl dials.lag dials.win .fresh
/-- the first k requests: plan, join, press, prove, send -/
theorem play (k) (l : k < 6) : ∃ p : Play V accts [.pool], p.good .fresh cl = true ∧ p.x.map Ev.req = (range k).map (rd 0 4 · |>.1) ∧ ∀ m ∈ p.ms, m.input = .nil :=
  let ⟨p, _, h, _⟩ := both (lw := fun _ _ => false) (q := fun _ => (0, [])) k l
  have s := (h _ _ _ (.inl rfl)).1; ⟨p, s.2.1, congrArg Prod.fst s.1, s.2.2⟩
/-- the hypotheses of any_V and any_N, on classes that hold a run -/
theorem twins_met : Dials P false ∧ Twins P false 16400 (dialOf P false 16400) .fresh honest ∧
    (∃ u : KP P false 16400 accts [.pool], u.good .fresh honest = true ∧ u.x.map Ev.req = (range 5).map (rd 0 4 · |>.1)) ∧
    (∃ p : Play V accts [.pool], p.good .fresh (cook true honest) = true ∧ p.x.map Ev.req = (range 5).map (rd 0 4 · |>.1) ∧ ∀ m ∈ p.ms, m.input = .nil) ∧
    ∃ p : Play (designN P false 16400 true none) accts [.pool], p.good .fresh (chain [.pool] (cook true honest)) = true ∧
      p.x.map Ev.req = (range 4).map (rd 0 4 · |>.1) ∧ ∀ m ∈ p.ms, m.input = .nil := by
  refine ⟨dials, twins, ?_, play 5 (by decide), ?_⟩
  · obtain ⟨p, g, x, -⟩ := play 5 (by decide)
    obtain ⟨g, c⟩ := good_and.1 g
    obtain ⟨u, a⟩ := (RefuseUnsorted.sim (R := 16400) (em := true) dials.ok dials.vt dials.lag accts [.pool]).1 p c
    exact ⟨u, a.good ▸ g, a.ev.1 ▸ x⟩
  · obtain ⟨u, g, x, i⟩ := play 4 (by decide)
    have dk : PoolPartsShown.dark [.pool] u.x = true := by
      rw [show PoolPartsShown.dark [.pool] u.x = PoolPartsShown.dark [.pool] (u.x.map Ev.req) by
        rw [PoolPartsShown.dark, PoolPartsShown.dark, all_map]; refine congrArg _ (funext fun e => ?_); cases e <;> rfl, x]; decide
    have c : NearestNode.dk true [.pool] u.x = true := Bool.and_eq_true_iff.2 ⟨dk, (good_and.1 g).2⟩
    obtain ⟨p, a⟩ := (NearestNode.sim (R := 16400) (em := true) dials.ok dials.vt dials.lag accts [.pool]).2 u c
    refine ⟨p, node_eq true [.pool] honest ▸ good_and.2 ⟨a.good ▸ g, a.ev.1 ▸ c⟩, a.ev.1 ▸ x, ?_⟩
    rw [← forall_mem_map (f := Move.input) (P := (· = .nil)), a.inp]; exact forall_mem_map.2 i
/-- any_V and any_N on these classes -/
theorem any_met : AnyOrd V .fresh (cook true honest) accts [.pool] ∧ AnyOrd (designN P false 16400 true none) .fresh (chain [.pool] (cook true honest)) accts [.pool] :=
  ⟨any_V true 16400 accts [.pool] .fresh dials twins, any_N true 16400 accts [.pool] .fresh dials twins⟩
end LedgerRules.Law.StandardPayment.Games
namespace LedgerRules.Law.StandardPayment.Trees
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Criterion.UnseenMerges LedgerRules.Sort LedgerRules.PassiveSlot LedgerRules.Priv LedgerRules.Priv.DeliverySim LedgerRules.Priv.TallyMatch List
open NonVoidWitness (accts rd)
local instance : BuiltQuadSlot.Dm := ⟨13, 8⟩
theorem shut : (run (symEnv accts [.pool] le) (World.start (V Term (symOps le))) ((mv 0 4).take 5)).all (fun u =>
    let y := (CoreLeakView.run (dialOf P false 16384) u.ev.reverse).t.plan 0; y.no == 0 && y.closed) = true := by
  rw [show V Term (symOps le) = _ from Fast.quickV_eq (symOps le) P true _
    (hQuad_law (two := false) (symOps le) fit.ok nofun 13 8 16384 (Safe.ord_of le_ok.1) (numInj_sym _) (split_plain _ _) (by decide) (by decide))]; decide +kernel
/-- on the built slot: after the five requests the world follows the leak, names are unique, and plan 0 is closed -/
theorem uq_met : ∃ lt, ∃ w : World (QuadFileSlot.cD lt P false 16384), let s := CoreLeakView.run (dialOf P false 16384) w.ev.reverse
    w.ev.reverse.map Ev.req = (range 5).map (rd 0 4 · |>.1) ∧ QuadFileSlot.SimP (symEnv accts [.pool] lt) w s ∧ QuadFileSlot.Uq (symEnv accts [.pool] lt) w s ∧
    ∃ x, QuadFileSlot.Cl w 0 x := by
  obtain ⟨v, r, h⟩ := (Option.any_eq_true ..).1 (all_eq_true.1 met 5 (by decide)); obtain ⟨_, -, h⟩ := (Option.any_eq_true ..).1 h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have sh := Bool.and_eq_true_iff.1 ((Option.all_eq_true ..).1 shut v r)
  let p : Play V accts [.pool] := ⟨_, le_ok.1, _, v, r⟩
  obtain ⟨x, g, -⟩ := (side (lw := fun _ _ => false) (q := fun _ => (0, [])) r h.1.1).1
  obtain ⟨g, e⟩ := EndedOrderLaw.gdE_iff.1 g; obtain ⟨g, c⟩ := good_and.1 g
  obtain ⟨u, a⟩ := (Criterion.PlanWorlds.WireOrder.RefusingCore.sim (em := true) fit.ok rfl (hQuad_plaw fit.ok fit.start) accts [.pool]).1 p c
  have g : u.good .fresh (inPool (dialOf P false 16384)) = true := a.good.symm.trans g
  have e : ends u.lt := a.lt ▸ (show ends p.lt from e)
  have D := dial_ok (two := false) fit.ok fit.live.vt 16384
  have dl : QuadFileSlot.Dials (dialOf P false 16384) u.lt P false 16384 := by
    have := (hQuad_start fit.start).1; have := fit.live.win; have : _ ∧ Ends (symOps u.lt) := ⟨fit.start, e⟩; have := u.ord
    constructor <;> first | assumption | exact fl.life | repeat' constructor
  simp only [Play.good, inPool, inPas, Bool.and_eq_true] at g
  have pa : pasv u.w.ev = true := by simpa only [pasv, Play.x, all_reverse] using g.2.1.1.1.1
  have f := (QuadFileSlot.tally_gives_verdict D dl (.inr (by have := g.2.2; rwa [Play.x, reverse_reverse] at this)) u.ok pa g.1.1.1 g.2.1.1.2).fol
  exact ⟨u.lt, u.w, (congrArg _ a.ev.1.symm).trans (congrArg Prod.fst x), f.sim.p, QuadFileSlot.uq f.sim.p D f.reach f.pas, by
    rw [show v.ev.reverse = u.w.ev.reverse from a.ev.1] at sh
    cases k : u.w.plan? 0 with
    | none => exact absurd (beq_iff_eq.1 sh.1) (f.sim.p.no 0 k)
    | some y => exact ⟨y, k, (f.sim.p.yes 0 y k).st.2.2.1.symm.trans sh.2⟩⟩
end LedgerRules.Law.StandardPayment.Trees
namespace LedgerRules.ChainCircuits.Variants.CoreGames
/-- for any hash, history slot and low word -/
def lvStd {W : Type} [DecidableEq W] (o : Ops W) (Hs : Hist) (low : W → U) (full : Bool) :
    Lv (Safe.X.SignedPlans.extB o .stdFour true Hs low (arch o .stdFour Hs) full) := lvB (by decide)
end LedgerRules.ChainCircuits.Variants.CoreGames
#print axioms LedgerRules.Law.StandardPayment.Games.twins_met
#print axioms LedgerRules.Law.StandardPayment.Games.any_met
#print axioms LedgerRules.Law.StandardPayment.Trees.uq_met
#print axioms LedgerRules.ChainCircuits.Variants.CoreGames.lvStd
