import Gyre.Async.Proof.Runs.CorruptSim
import Gyre.Async.Witness.Keygen.Nice
noncomputable section
namespace Gyre.Async
namespace JoinRun.Kg
open Gyre.Async.Basic Gyre.Async.Corrupt
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] {c : Ctx K A ℕ} {σ τ : State ℕ A}

def Veiled : Pay ℕ A → Prop | .mulVec .. | .proof .. | .proofEcho .. => True | _ => False
def Open : Fact ℕ A → Prop | .made _ _ pay | .sent _ _ pay => ¬ Veiled pay | _ => True
omit [CommRing A] [DecidableEq A] in
theorem open_of_kind {y : Fact ℕ A} (h : factKind y ≠ 3 ∧ factKind y ≠ 108 ∧ factKind y ≠ 109) : Open y := by
  cases y with
  | made _ _ pay => cases pay <;> simp_all [factKind, payKind, Open, Veiled]
  | sent => simp [factKind] at h
  | _ => trivial
theorem act_open {au x b r pid} (h : c.act .none au x b = some r) (hn : Nice (.loc pid b)) (hx : ∀ y ∈ x.mem, Open y) :
    ∀ y ∈ r.facts, Open y := by
  have hk := act_kinds h
  have byKind : (∀ n ∈ actKinds b, n ≠ 3 ∧ n ≠ 108 ∧ n ≠ 109) → ∀ y ∈ r.facts, Open y := fun hb y hy =>
    open_of_kind (hb _ (hk y hy))
  cases b with
  | deal a => exact byKind (by cases a <;> simp [actKinds, dealKinds])
  | attempts a => exact byKind (by simp [actKinds])
  | out a => exact byKind (by cases a <;> simp [actKinds, outKinds])
  | join => exact byKind (by simp [actKinds])
  | echo => exact byKind (by simp [actKinds])
  | hold => exact byKind (by simp [actKinds])
  | send s l pay =>
    simp only [Ctx.act, Ctx.actSend, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, h⟩ := h
    obtain ⟨hc, rfl⟩ := ite_some h
    simp only [Bool.and_eq_true, Proc.has, decide_eq_true_eq] at hc
    simpa [Open] using hx _ hc.1.1
  | arith a =>
    cases a <;> first | exact hn.elim | skip
    all_goals
      simp only [Ctx.act, Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec, Ctx.actPart,
        Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actCheck, Ctx.actTake, Ctx.actFallback, Ctx.actProofHold,
        Ctx.actEndsShow, Ctx.actEndsDec, Ctx.actMulKing, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
        Option.some.injEq] at h
      repeat (obtain ⟨_, h⟩ := h)
      intro y hy
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_ite_nil_right, List.mem_ite_nil_left, List.not_mem_nil,
        apply_ite (y ∈ ·), toAll] at hy
      try split_ifs at hy
      all_goals casesm* _ ∨ _, ∃ _, _, _ ∧ _
      all_goals first | contradiction | (subst y; (try split_ifs) <;> first | trivial | exact id)
theorem steps_open (h : Steps c .none .init σ) : ∀ x ∈ σ.procs, ∀ y ∈ x.mem, Open y := by
  induction h with
  | refl => simp [State.init]
  | tail _ h ih =>
    obtain ⟨a, hn, h⟩ := h
    intro x' hx' y hy
    obtain ⟨n, hn'⟩ := List.mem_iff_getElem?.1 hx'
    rcases mem_origin h hn' hy with ⟨x, hx, hy⟩ | ⟨x, fs, hx, hA, hy⟩
    · exact ih x (List.mem_of_getElem? hx) y hy
    have hxm := List.mem_of_getElem? (running_some.1 hx).1
    have took : ∀ au q m, y ∈ c.take .none au x q m → Open y := fun au q m hy => by
      have := take_kinds y hy
      exact open_of_kind (by omega)
    cases a with
    | loc _ b => obtain ⟨-, r, hr, rfl⟩ := hA; exact act_open hr hn (ih x hxm) y hy
    | approve => obtain ⟨-, -, rfl⟩ := hA; rw [List.mem_singleton.1 hy]; trivial
    | arrive => obtain ⟨-, _, -, -, rfl⟩ := hA; exact took _ _ _ hy
    | inject => obtain ⟨-, -, rfl⟩ := hA; exact took _ _ _ hy
    | _ => exact hA.elim
theorem Steps.reach (h : Steps c .none .init σ) : c.Reachable .none σ := JoinRun.Steps.reach .refl h.old
theorem inject_nice (h : Steps c .none .init σ) {y} (hy : y ∈ σ.net) (a q) : Nice (.inject a q y.x.2) := by
  obtain ⟨x, hx, -, hok⟩ := net_reach c σ h.reach y hy
  rcases y with ⟨_, _, _, ⟨s, i, _, l, _, pay⟩ | _ | _⟩ <;> try trivial
  cases pay <;> try trivial
  rcases hok.2.2.2 with e | e
  · cases e
  · exact steps_open h x (List.mem_of_getElem? hx) _ e trivial
theorem step_asCorrupt {p g : ℕ} (hcor : ∀ q, c.cor q = false) (hg : g ≠ p) {υ : State ℕ A} {act : Act ℕ A}
    (hR : Steps c .none .init σ) (ih : Steps (c.withCor fun q => decide (q = p)) Faults.none υ (asCorrupt p g σ))
    (hn : Nice act) (h : c.step Faults.none act σ = some τ) :
    Steps (c.withCor fun q => decide (q = p)) Faults.none υ (asCorrupt p g τ) := by
  have hw := auth_wider (σ := σ) (p := p) (g := g) hcor
  have hS := signed_reach hcor σ hR.reach
  cases act with
  | start q life =>
    simp only [Ctx.step, hcor, Bool.false_eq_true, if_false, none_apply, Option.some.injEq] at h
    subst h
    refine ih.trans (Steps.act (a := .start (if q = p then g else q) life) ?_)
    by_cases e : q = p <;> simp [Ctx.step, Ctx.withCor, asCorrupt, idle, e, hg]
  | stop a =>
    simp only [Ctx.step, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    by_cases e : x.party = p
    · rwa [asCorrupt, set_idle (x' := { x with up := false }) (running_some.1 hx).1 e rfl rfl]
    · refine ih.trans (Steps.act (a := .stop a) ?_)
      simp only [Ctx.step, running_keep hx e, Option.map_some]
      simp [asCorrupt, List.map_set, idle, e]
  | approve a y =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨hy, rfl⟩ := ite_some h
    by_cases e : x.party = p
    · rwa [add_idle hx e]
    · refine ih.trans (Steps.act (a := .approve a y) ?_ hn)
      simp only [none_apply, Ctx.looseCommittee_none, Bool.false_or] at hy
      simp only [Ctx.step, running_keep hx e, Option.bind_some, mayApprove_one hy, Bool.or_true, if_true, add_keep e]
  | loc a b =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, r, hr, rfl⟩ := h
    by_cases e : x.party = p
    · rwa [add_idle hx e]
    · refine ih.trans (Steps.act (a := .loc a b) ?_ hn)
      simp only [Ctx.step, running_keep hx e, Option.bind_some, act_cor,
        act_wider hw (hS x (List.mem_of_getElem? (running_some.1 hx).1)) hr, Option.map_some, add_keep e]
  | arrive a i =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    obtain ⟨hq, rfl⟩ := ite_some h
    by_cases e : x.party = p
    · rwa [add_idle hx e]
    by_cases e0 : c.take Faults.none (c.auth σ) x y.p y.x.2 = []
    · rwa [e0, add_nothing hx]
    by_cases e1 : y.p = p
    · refine ih.trans (Steps.act (a := .inject a y.p y.x.2) ?_ (inject_nice hR (List.mem_of_getElem? hy) _ _))
      simp only [Ctx.step, running_keep hx e, Option.bind_some, take_cor, take_wider hw e0, add_keep e]
      simp [Ctx.withCor, e1]
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (show y ∈ (asCorrupt p g σ).net from
        List.mem_filter.2 ⟨List.mem_of_getElem? hy, by simpa using e1⟩)
      refine ih.trans (Steps.act (a := .arrive a j) ?_)
      simp only [Ctx.step, running_keep hx e, Option.bind_some, hj, take_cor, take_wider hw e0, add_keep e, hq, if_true]
  | inject a q m =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, h⟩ := h
    simp [hcor] at h
  | read a w en =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨hv, rfl⟩ := ite_some h
    by_cases e : x.party = p
    · rw [asCorrupt, set_idle (running_some.1 hx).1 e]
      exacts [ih, rfl, rfl]
    · refine ih.trans (Steps.act (a := .read a w en) ?_)
      simp only [none_apply, Bool.false_or] at hv
      simp only [Ctx.step, running_keep hx e, Option.bind_some, valid_cor, valid_wider hw hv, Bool.or_true, if_true]
      simp [asCorrupt, List.map_set, idle, e]
theorem steps_asCorrupt {p g : ℕ} (hcor : ∀ q, c.cor q = false) (hg : g ≠ p) (h : Steps c .none .init σ) :
    Steps (c.withCor fun q => decide (q = p)) .none .init (asCorrupt p g σ) := by
  induction h with
  | refl => exact .refl
  | tail h1 h ih => exact h.elim fun _ h => step_asCorrupt hcor hg h1 ih h.1 h.2
theorem Has0.asCorrupt {y g} (h : Has0 σ y) : (Async.Corrupt.asCorrupt 3 g σ).Had y := by
  obtain ⟨x, hx, hp, hy⟩ := h
  exact ⟨x, List.mem_map.2 ⟨x, hx, by simp [idle, hp]⟩, hy⟩
end JoinRun.Kg
end Gyre.Async
