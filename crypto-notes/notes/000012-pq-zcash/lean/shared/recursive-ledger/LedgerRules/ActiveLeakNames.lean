import LedgerRules.CoalitionPlays
import LedgerRules.PassiveSimInterface
import LedgerRules.PassiveSimFrame
import LedgerRules.PassiveSimShowMoves
import LedgerRules.PassiveSimAskJobSend
import LedgerRules.PassiveSimPackMoves
import LedgerRules.PassiveSimMining
import LedgerRules.PassiveSimRun
import LedgerRules.PassiveNamedPlans
import LedgerRules.PassiveWordWorld
import LedgerRules.PassiveUniqueness
import LedgerRules.PassivePlanMoves
import LedgerRules.PassiveJoinPlan
import LedgerRules.PassiveShowBags
import LedgerRules.PassiveShowObjects
import LedgerRules.PassiveShowCover
import LedgerRules.PassiveAssemblyLemmas
import LedgerRules.DeliveredNoteNamesLemmas
import LedgerRules.ActiveSimInterface
/-! The design's leak: plays with objects of the coalition. Names (ShN, KX); heights with forged blocks. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim.QuadFileSlot.HostPresses
open LedgerRules.BuiltQuadSlot LedgerRules.Priv.DeliverySim.PostAnswers
variable [Dm]
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.TallyMatch LedgerRules.Priv.PassiveNames
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role} {g : CoreLeakView.Dial}
  {w : World (cD lt P two Kc)} {s : CoreLeakView.S}
theorem shn (h : SimP (symEnv accts roles lt) w s) {τ z e d} (a : Show (symEnv accts roles lt) g w s τ z e d) : ShN g s z e := by
  have nb {ns ms} (k : NB w s ns ms) : LfN g s (.notes ns) := (DeliverySim.QuadFileSlot.shn h (.seed (τ := τ) 0 k)).1 _ (.tail _ (.head _))
  have hf {fs} (k : HF w s fs) : LfN g s (.held fs) := held_iff.2 fun f m => let ⟨r, _, c, q⟩ := k f m; ⟨r, cln h c, q⟩
  cases a <;> (try exact DeliverySim.QuadFileSlot.shn h ‹_›) <;>
    simp only [ShN, flat, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, opens, not_false_eq_true]
  case pressX => exact ⟨trivial, _, rfl, rfl⟩
  case answer => trivial
  case credit => trivial
  case offer => exact ⟨nofun, hf ‹_›⟩
  case forgeNo => exact ⟨trivial, rfl, nofun⟩
  case forge => exact ⟨trivial, hf ‹_›, nb ‹_›⟩
  case mixed =>
    refine ⟨fun st m => ?_, hf ‹_›, nb ‹_›⟩
    obtain ⟨a, n, rfl⟩ := List.mem_map.1 m; obtain ⟨_, _, k | ⟨_, _, _, rfl, _⟩⟩ := MoveVerdicts.mem ‹All2 (SA w s τ) _ _› a n
    · exact (DeliverySim.QuadFileSlot.shn h (.send [] k ⟨[], .nil, .refl _⟩)).1 _ (.head _)
    · nofun
theorem kx {X τ} {c : Cx} (hP : P.Ok) (wi : P.win.toNat = g.win) (W : Wk w s X) (v : Sim (symEnv accts roles lt) g w s τ)
    (e : c.X = X ∧ c.ix = ixK s ∧ c.rx = rxK τ ∧ c.on = CoreLeakView.on g ∧ c.T = CoreLeakView.lower g s c.C) : KX g s c := by
  obtain ⟨rfl, hi, hr, on⟩ := e; have h := v.p
  refine ⟨on, h.ok, v.ex, fun z m => ?_, W.wf, ⟨W.sk.1, W.sk.2.1, W.sk.2.2.1, W.sk.2.2.2.1, W.sk.2.2.2.2.1, hi⟩,
    fun r => ⟨(W.so r).1, (W.so r).2.1, (W.so r).2.2.1, (W.so r).2.2.2.1⟩, fun _ _ e => rxK_inj v.k.tau.2.1 (hr ▸ e), fun k u => ?_,
    fun y m => let ⟨a, b, _, d⟩ := W.seeds y m; ⟨a, b, fun j e => by rw [d, e]; rfl⟩, fun k r t e => ?_⟩
  · obtain ⟨_, _, a⟩ := MoveVerdicts.mem v.view z (List.mem_reverse.1 m); exact shn h a
  · obtain ⟨x, e⟩ := has_plan hP h u.1; obtain ⟨l, _, _, tf, gd, net⟩ := W.plan k x e
    obtain ⟨_, d, _, f, _⟩ := (h.more.plan k x e).frm; have M := (h.yes k x e).hd
    rw [(h.more.plan k x e).x1, wi, M.2.2.2.2.2.2.2.1, ← M.2.2.2.2.1, f.hd.2.2, show ({ d.hd with As := x.plan.q.hd.As } : Hd Term).vbal = _ from f.run.D.hd.1, ← M.2.2.1] at l
    exact ⟨tf, gd, fun t p => (l.own t p).1, net, (W.so _).2.2.2.2, l.nums⟩
  · rcases W.sd k r t e with ⟨i, b, m⟩ | ⟨i, j, b⟩ <;> injection b with b1 b2
    · exact .inr ⟨i, Prod.ext b1 b2, m⟩
    · exact .inl (by omega)
end LedgerRules.Priv.DeliverySim.QuadFileSlot.HostPresses
