import HostLayer.StrictDeviceWins
import HostLayer.StolenPrivateDisk
import LedgerRules.SignerRefinement
/-! The device signD in the place of sign: transfer of games, and its law on a core with any lawful disk. -/
namespace LedgerRules.StrictDevice
open List LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Criterion.TwoOrders
section
variable {W : Type} {c : Core W} {Y : Swap c}
def upM : Move c → Move Y.core
  | .plan a b d e f => .plan a b d e f | .part a b => .part a b | .join a b d e => .join a b d e | .press a b => .press a b
  | .pressX a b => .pressX a b | .prove a b d e f g => .prove a b d e f g | .job a b d e f => .job a b d e f
  | .send a b => .send a b | .agg a b d e => .agg a b d e | .ask a b d e f g => .ask a b d e f g | .serve a b d => .serve a b d
  | .answer a b d e f => .answer a b d e f | .mine a b => .mine a b | .forge a b d => .forge a b d | .offer a b => .offer a b
  | .deliver a b d => .deliver a b d | .credit a b d e => .credit a b d e | .reveal x => .reveal x | .nop => .nop
def hostile : Move c → Bool | .pressX .. => true | _ => false
theorem re_up : ∀ ms : List (Move c), ms.any hostile = false → (ms.map (upM (Y := Y))).map reM = ms
  | [], _ => rfl
  | m :: r, h => by
    rw [any_cons, Bool.or_eq_false_iff] at h; rw [map_cons, map_cons, re_up r h.2]; cases m <;> first | rfl | cases h.1
theorem theft_re (m : Move Y.core) : HostCore.theft (reM m) = HostCore.theft m := by cases m <;> first | rfl | (rename_i x; cases x <;> rfl)
variable [DecidableEq W] {E : Env W} {Gd}
theorem down (S : Y.Law E Gd) {ms w} (r : run E (World.start Y.core) ms = some w) :
    ∃ v, run E (World.start c) (ms.map reM) = some v ∧ ∀ mde g, win mde E v g = win mde E w g := (run_both S ms).left r
/-- losses are kept: a play without a hostile press runs alike -/
theorem up (S : Y.Law E Gd) {ms v} (h : ms.any hostile = false) (r : run E (World.start c) ms = some v) :
    ∃ w, run E (World.start Y.core) (ms.map upM) = some w ∧ ∀ mde g, win mde E v g = win mde E w g := by
  have := run_both S (ms.map upM); rw [re_up ms h, r] at this
  generalize run E (World.start Y.core) _ = x at this; cases this with | some q => exact ⟨_, rfl, q⟩
end
abbrev Fam (D : Design) := (W : Type) → [DecidableEq W] → (o : Ops W) → Swap (D W o)
abbrev Fam.design {D : Design} (X : Fam D) : Design := fun W _ o => (X W o).core
def Fam.Law {D : Design} (X : Fam D) : Prop := ∀ W [DecidableEq W] o, (D W o).joint = false ∧ ∀ E, ∃ Gd, (X W o).Law E Gd
section
variable {D : Design} {X : Fam D} (L : X.Law) {mde g}
include L
theorem on {priv} (h : HostCore.MeetsOn priv D mde g) : HostCore.MeetsOn priv X.design mde g := fun lt a r _ _ t ad e =>
  let ⟨_, S⟩ := (L Term (symOps lt)).2 _; let ⟨v, e, q⟩ := down S e
  (q ..).symm.trans (h lt a r _ v t (fun p => forall_mem_map.2 fun m u => (theft_re m).trans (ad p m u)) e)
theorem meets (h : Meets D mde g) : Meets X.design mde g :=
  (on L (priv := false) fun lt a r ms w t _ => (solo_iff fun _ => (L ..).1).2 h lt a r ms w t).all.meets fun _ => (L ..).1
theorem met (d : HasDisk X.design) (h : Met D mde g) : Met X.design mde g := ⟨h.1, meets L h.2.1, by
  have := h.2.2; cases g <;> first | exact trivial | exact d | exact meets L this⟩
theorem any_hash {u v z calls} (h : MeetsAll D mde g u v z calls) : MeetsAll X.design mde g u v z fun W _ o E ms => calls W o E (ms.map reM) :=
  fun W _ o E a b d e f i j k _ _ r y => let ⟨_, S⟩ := (L W o).2 E; let ⟨x, s, q⟩ := down S r
    h W o E a b d e f i j k _ x s ((winJ_solo _ _ _ _ (L W o).1 g).trans ((q ..).trans ((winJ_solo (c := X.design W o) _ _ _ _ (L W o).1 g).symm.trans y)))
theorem lost {lt a r ms v} (t : StrictTotal lt) (h : any ms hostile = false) (e : run (symEnv a r lt) (World.start (D Term (symOps lt))) ms = some v)
    (z : win mde (symEnv a r lt) v g = true) : ¬ Meets X.design mde g := fun m =>
  let ⟨_, S⟩ := (L Term (symOps lt)).2 _; let ⟨w, e, q⟩ := up S h e
  Bool.eq_false_iff.1 ((solo_iff (D := X.design) fun _ => (L ..).1).2 m lt a r _ w t e) ((q ..).symm.trans z)
end
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {E : Env W}
variable (o P) in
/-- a request that is not whole, balanced and fully shown gets a range past its head -/
def spoil (q : SReq W) : SReq W := if q.one o P then q else { q with lo := q.hd.As.length }
theorem spoil_sign (hP : P.Ok) (sd q) : signD o P sd q = sign o P box (fun _ => SReq.plain) sd (spoil o P q) := by
  unfold spoil; split; exact signD_one ‹_›
  next h =>
    rw [signD, Bool.eq_false_iff.2 h, Option.filter_eq_none_iff.2 (by simp)]
    refine (if_neg fun a => ?_).symm
    simp only [SReq.cks, hP.on, Bool.false_or, all_cons, Bool.and_eq_true] at a
    obtain ⟨a, -, -, -, -, -, -, b, -⟩ := a
    cases e : q.cells <;> simp [e] at a b
theorem spoil_words (q : SReq W) : (dSReq (spoil o P q)).words = (dSReq q).words := by unfold spoil; split <;> rfl
theorem step_inv {c : Core W} {Y : HostCore.Cached c} {priv I} (L : Y.Law priv I) {w v : World Y.core} {Z G m} (h : HostCore.Ok priv I E w) (i : Inv E (HostCore.put w Z) G)
    (e : step E w m = some v) : ∃ Z G, Inv E (HostCore.put v Z) G := by
  cases t : HostCore.theft m with
  | false => obtain ⟨_, s, _, _, rfl, -⟩ := (HostCore.step_sim (X := Z) L h m fun _ => t).left e; exact ⟨_, _, (LedgerRules.step_ok i s).inv⟩
  | true => match m, t with
    | .reveal (.disk p d), _ =>
      cases (ite_none e).2
      have g := i.goods (diskOf_wits (p := p) (d := d)); rw [HostCore.put_disk] at g
      exact ⟨_ :: Z, G, (((i.ok.kf g).pak _).emit (.reveal (.disk p d)) _).inv⟩
theorem law_K {X : Safe.X.Ext o P Hs} (V : Variants.Lv X) (hP : P.Ok) {Y : HostCore.Cached (Safe.X.coreX X)} {priv I} (L : Y.Law priv I) (S : Swap Y.core)
    (sg : ∀ sd q, S.sg sd q = Y.core.sign sd (S.sp q)) (ws : ∀ q, (Y.core.docSReq (S.sp q)).words = (Y.core.docSReq q).words)
    (one : ∀ (pl : Plan W) p, pl.q.one o P = true → S.sp (Y.core.sreq pl p) = Y.core.sreq pl p) :
    S.Law E fun w => HostCore.Ok priv I E w ∧ ∃ Z G, Inv E (HostCore.put w Z) G :=
  ⟨sg, ws, ⟨.start, [], _, (HostCore.rch_start (E := E)).inv⟩, fun ⟨h, _, _, i⟩ e => ⟨HostCore.step_ok L h e, step_inv L h i e⟩, fun a ⟨h, Z, G, i⟩ => ⟨h.got _, Z, G, (i.ok.got a).inv⟩,
   fun {_ r x} ⟨_, _, _, i⟩ e _ => let ⟨_, _, _, _, _, _, _, _, b⟩ := Variants.plan_built V hP i (r := r) (x := HostCore.reP x) (by rw [HostCore.put_plan, e]; rfl); one _ _ (b.one hP),
   fun {_ r x _ _ _} ⟨h, _, _, i⟩ e nj j => by
    obtain ⟨b, mb, _, k⟩ := i.plan r (HostCore.reP x) (by rw [HostCore.put_plan, e]; rfl)
    obtain ⟨n, dk, dk', hn, fu, pt⟩ := (i.born b mb).made
    have := k.opn (Bool.eq_false_iff.2 fun c => let ⟨_, _, _, _, m⟩ := h.shut r x e (.inl c); nj _ _ _ _ m)
    rw [← this] at pt fu
    exact one _ _ (part_one (low := X.low) hP ((V.part ..).symm.trans pt) (fun y m => (Variants.funded_pk V hP i fu y m).2.2) j)⟩
end LedgerRules.StrictDevice
#print axioms LedgerRules.StrictDevice.law_K
#print axioms LedgerRules.StrictDevice.lost
