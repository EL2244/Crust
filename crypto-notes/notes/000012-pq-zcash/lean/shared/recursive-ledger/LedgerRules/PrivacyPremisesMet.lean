import LedgerRules.StandardPayment
import LedgerRules.FairRunsFollow
import LedgerRules.ViewByteBound
/-! The hypotheses of twQuad, tag_eq, held_ok and bytes_of_oeq are met. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 300
namespace LedgerRules.Priv.PremisesMet
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.PassiveSlot LedgerRules.Priv.DeliverySim LedgerRules.Priv.TallyMatch LedgerRules.Law List
section
open LedgerRules.Law.StandardPayment
abbrev g := dialOf .stdFour false 16384
theorem dial_std : DialOk g .stdFour := dial_ok stdFour_ok rfl _
/-- the law of either history slot at the standard settings -/
@[reducible] def lawQuad : HL .stdFour (hQuad .stdFour false false 13 8 16384) := Law1.weak (hQuad_plaw Trees.fit.ok Trees.fit.start)
@[reducible] def lawGap : HL .stdFour (hGap .stdFour false 16400) := Law1.weak (hGap_plaw stdFour_ok nofun)
/-- twQuad at the standard settings, on a class in which a deposit of five moves is a good play, under an order with ends -/
theorem twins_std : (∀ mde, EndedOrderLaw.Tw .stdFour (hQuad .stdFour false false 13 8 16384) mde (inPool g)) ∧
    ∃ p : PlanWorlds.KP .stdFour (hQuad .stdFour false false 13 8 16384) NonVoidWitness.accts [.pool], ends p.lt ∧ p.good .fresh (inPool g) = true ∧ p.ms.length = 5 := by
  have an := @Bool.and_eq_true_iff; have h := Trees.fit
  let _ : BuiltQuadSlot.Dm := ⟨13, 8⟩
  have dl : ∀ lt, StrictTotal lt → ends lt → QuadFileSlot.Dials g lt .stdFour false 16384 := fun lt t e => by
    have := (hQuad_start h.start).1; have := h.live.win; have : 2 ^ 24 ≤ life (QuadFileSlot.cD lt .stdFour false 16384) := Trees.fl.life
    have : _ ∧ Ends (symOps lt) := ⟨h.start, e⟩
    constructor <;> first | assumption | repeat' constructor
  refine ⟨fun _ => PlanWorlds.twQuad h dial_std dl (fun x b => (an.1 b).1) fun x b => .inr (an.1 b).2, ?_⟩
  obtain ⟨p, _, s, -⟩ := Trees.both (lw := fun _ _ => false) (q := fun _ => (0, [])) 5 (by decide)
  have s := (s 0 4 p (.inl rfl)).1; obtain ⟨k, e⟩ := EndedOrderLaw.gdE_iff.1 s.2.1; obtain ⟨k, c⟩ := LedgerRules.Criterion.UnseenMerges.good_and.1 k
  obtain ⟨u, a⟩ := (PlanWorlds.WireOrder.RefusingCore.sim (em := true) h.ok rfl (hQuad_plaw h.ok h.start) NonVoidWitness.accts [.pool]).1 p c
  exact ⟨u, a.lt ▸ e, a.good ▸ k, a.len.1.symm.trans ((length_map _).symm.trans (congrArg length (EndedOrderLaw.Exp.nils s)))⟩
end
/-! At toy sizes, a deposit is planned, approved and proved; the form in its pack is the honest plan's. -/
section
open NonVoidWitness (P0 accts ord0 dials)
abbrev c := cD Term.lt P0 false 8
abbrev g0 := dialOf P0 false 8
def ms : List (Move c) :=
  [.plan 0 0 0 { ins := [], outs := [(.acct (1, 0), 4, 0), (.acct (0, 0), 5, 0)], pub := -11, cap := 2, chg := .acct (0, 0), ext := { coin := 1 } } 0,
   .join 0 [] [], .press 0 [], .prove 0 0 0 1 0 [], .send 0 [.pool]]
def form : IForm := { plan := some 0, ver := some 0, tag := 0, fee := 1, pub := -11, ins := [], outs := [], chg := [] }
theorem ran : ((run (symEnv accts [.pool]) (World.start c) ms).any fun w => (fair .fresh w && CoalitionObjects.inAct g0 w.ev.reverse) && w.ev.all (·.tape == 0) &&
    1 ≤ ((CoreLeakView.run g0 w.ev.reverse).t.plan 0).q.cap && (w.pack? 0).any fun k => match (k.pack : Pack Term) with
      | [y] => some 0 == planOf w (c.head y.1).txid && 1 == (c.head y.1).fee | _ => false) = true := by decide +kernel
theorem held_met : ∃ (w : World c) (s : CoreLeakView.S) (r : PackRec c) (k : Pack Term), w.pack? 0 = some r ∧ r.pack = k ∧ SimP (symEnv accts [.pool]) w s ∧ Uq (symEnv accts [.pool]) w s ∧
    (∀ f ∈ [form], ∀ r, f.plan = some r → f.fee ≤ (s.t.plan r).q.cap ∧ f.tag + 1 < 2 ^ 64) ∧
    BG (fun (f : IForm) (y : Body Term × Nat × Term) => f.plan = planOf w (c.head y.1).txid ∧ f.fee = (c.head y.1).fee) [form] k := by
  obtain ⟨w, r, h⟩ := (Option.any_eq_true ..).1 ran
  simp only [Bool.and_eq_true, all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨f, a⟩, t⟩, cap⟩, h⟩ := h; obtain ⟨k, e, h⟩ := (Option.any_eq_true ..).1 h
  have d : DialOk g0 P0 := dial_ok dials.ok rfl 8
  have s := (CoalitionObjects.fol_run d (dial_all (two := false) nofun dials.win 8 _ ord0) r f a).sim.p
  refine ⟨w, _, k, _, e, rfl, s, uqU s d ⟨_, r⟩ t, forall_mem_singleton.2 fun _ q => by cases q; exact ⟨cap, by decide⟩, ?_⟩
  generalize (k.pack : Pack Term) = l at h
  obtain _ | ⟨y, _ | _⟩ := l <;> first | cases h; done | exact ⟨[y], .cons ((Bool.and_eq_true_iff.1 h).imp beq_iff_eq.1 beq_iff_eq.1) .nil, .refl _⟩
end
/-! Two commitments under one secret, to 4 and to 7, on 256-bit words. -/
open GapFileSlot
def enc : Enc W256 GK := ⟨codeK.c, codeK.tg, fun x => ∃ w, x = codeK.un w, codeK.Tg,
  by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩ e; rw [codeK.c_un, codeK.c_un] at e; rw [e], codeK.ti⟩
def com (v : Nat) : Term := .h 1 (.cons (.seed 0) (.cons (.num v) .nil))
def sw (u v : Nat) : Term → Term
  | .cons a b => .cons (sw u v a) (sw u v b) | .h t a => if .h t a = com u then com v else .h t (sw u v a) | t => t
theorem no_seed (u) : ∀ r : Term, r.run [com u] ≠ .seed 0
  | .seed 0 | .seed (_ + 1) | .coin .. | .adv _ | .num _ | .nil | .cons .. | .h .. => nofun
theorem sw_run (u v) : ∀ r : Term, sw u v (r.run [com u]) = r.run [com v]
  | .seed 0 => if_pos rfl
  | .seed (_ + 1) | .coin .. | .adv _ | .num _ | .nil => rfl
  | .cons a b => by simp only [Term.run, sw, sw_run]
  | .h t a => by
    have : Term.h t (a.run [com u]) ≠ com u := fun e => by
      have e := (Term.h.inj e).2
      rcases a with (_ | _) | _ | _ | _ | _ | ⟨x, _⟩ | _ <;> first | exact no_seed u x (Term.cons.inj e).1 | cases e
    simp only [Term.run, sw, if_neg this, sw_run]
theorem bytes_met : OEq Term.lt (fun a b => (sw 7 4 a).lt (sw 7 4 b)) (.w (com 4)) (.w (com 7)) ∧ (∀ x ∈ [com 4] ++ [com 7], Pu TypedClosure.aK enc false x) ∧ com 4 ≠ com 7 :=
  ⟨⟨rfl, fun r s _ _ => ⟨⟨fun e => (sw_run 4 7 r).symm.trans ((congrArg _ e).trans (sw_run 4 7 s)), fun e => (sw_run 7 4 r).symm.trans ((congrArg _ e).trans (sw_run 7 4 s))⟩,
      by simp only [Doc.words, sw_run]⟩⟩,
    forall_mem_cons.2 ⟨⟨⟨by decide, by decide⟩, by decide, trivial, ⟨4, rfl⟩, trivial⟩, forall_mem_singleton.2 ⟨⟨by decide, by decide⟩, by decide, trivial, ⟨7, rfl⟩, trivial⟩⟩, by decide⟩
theorem bytes_com : GapFileSlot.Bytes TypedClosure.aK enc (.w (com 4)) (.w (com 7)) := bytes_of_oeq bytes_met.1 bytes_met.2.1
end LedgerRules.Priv.PremisesMet
