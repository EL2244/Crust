import Gyre.Async.Proof.Model.BasicGroup
import Gyre.Async.Proof.Model.DealingInv
import Gyre.Async.Witness.Keygen.Nice
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Digests.Witness
open Gyre.Async.Basic Gyre.Async.JoinRun.Kg Classical
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] {c : Ctx K A ℕ}

def Backs (S : Stmt ℕ A → Prop) (m : List (Fact ℕ A)) : Fact ℕ A → Prop
  | .made _ _ (.stmt st) => S st
  | .got _ _ (.stmt st) => S st
  | .made s _ (.ask H _) => ∃ i, .first s i H ∈ m
  | .made s _ (.forward _ H _) => ∃ i, .first s i H ∈ m
  | .made _ _ (.answer _ D _) => ∀ z ∈ D, S z.2
  | .made _ _ (.digest dg) => .digestEchoed dg ∈ m
  | .made _ _ (.check _ pf) => ∃ dg, pf.dg = some dg ∧ .digestHeld dg ∈ m
  | .digestHeld dg => .digestEchoed dg ∈ m
  | .digestEchoed dg => ∃ s st run pub, .used s st run pub ∈ m ∧ dg.deal = pub.deal
  | _ => True
variable {S S' : Stmt ℕ A → Prop} {m m' : List (Fact ℕ A)} {y : Fact ℕ A}
theorem Backs.mono (h : Backs S m y) (hS : ∀ st, S st → S' st) (hm : ∀ z ∈ m, z ∈ m') : Backs S' m' y := by
  cases y with
  | made s l pay =>
    cases pay with
    | stmt => exact hS _ h
    | ask => exact h.imp fun _ => hm _
    | forward => exact h.imp fun _ => hm _
    | answer => exact fun z hz => hS _ (h z hz)
    | digest => exact hm _ h
    | check => exact h.imp fun _ e => ⟨e.1, hm _ e.2⟩
    | _ => trivial
  | got s l pay => cases pay <;> first | exact hS _ h | trivial
  | digestHeld => exact hm _ h
  | digestEchoed => obtain ⟨s, st, run, pub, a, b⟩ := h; exact ⟨s, st, run, pub, hm _ a, b⟩
  | _ => trivial
theorem backs_of_kind (h : factKind y ∉ [26, 27, 103, 104, 108, 110, 111, 112, 204]) : Backs S m y := by
  cases y with
  | made _ _ pay => cases pay <;> first | trivial | simp [factKind, payKind] at h
  | got _ _ pay => cases pay <;> first | trivial | simp [factKind, payKind] at h
  | digestHeld => simp [factKind] at h
  | digestEchoed => simp [factKind] at h
  | _ => trivial
theorem backs_toPosition {s j l pay} (h1 : Backs S m (.got s j pay)) (h2 : Backs S m (.made s l pay)) :
    Backs S m (toPosition s j l pay) := by
  unfold toPosition
  split
  exacts [h1, h2]
variable {au : ℕ → Signed ℕ A → Bool} {x : Proc ℕ A} {r : Res ℕ A}
theorem stmtsOf_signed (hau : ∀ s b h st, Ctx.stmtOk .none au s b h st = true → S st)
    (hx : ∀ z ∈ x.mem, Backs S x.mem z) {s b l st} (h : st ∈ Ctx.stmtsOf .none au x s b l) : S st := by
  obtain ⟨z, hz, h⟩ := List.mem_flatMap.1 h
  split at h
  · split at h
    · rw [List.mem_singleton.1 h]; exact hx _ hz
    · cases h
  · split at h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
      exact hau _ _ _ _ (Bool.and_eq_true_iff.1 (List.mem_filter.1 hw).2).2
    · cases h
  · cases h
theorem echoedDigest_mem {s st dg} (h : x.echoedDigest s st = some dg) : .digestEchoed dg ∈ x.mem := by
  obtain ⟨z, hz, e⟩ := List.exists_of_findSome?_eq_some h
  split at e
  · obtain ⟨-, rfl⟩ := ite_some e; exact hz
  · cases e
theorem heldDigest_mem {s st dg} (h : x.heldDigest s st = some dg) : .digestHeld dg ∈ x.mem := by
  obtain ⟨z, hz, e⟩ := List.exists_of_findSome?_eq_some h
  split at e
  · obtain ⟨-, rfl⟩ := ite_some e; exact hz
  · cases e
theorem startedOn_used {s st run pub} (h : x.startedOn s st run = some pub) : ∃ s st run, .used s st run pub ∈ x.mem := by
  obtain ⟨z, hz, e⟩ := List.exists_of_findSome?_eq_some h
  split at e
  · obtain ⟨-, rfl⟩ := ite_some e; exact ⟨_, _, _, hz⟩
  · cases e
theorem deal_backs {a} (h : c.actDealing .none au x a = some r)
    (hau : ∀ s b h st, Ctx.stmtOk .none au s b h st = true → S st) (hx : ∀ z ∈ x.mem, Backs S x.mem z)
    (hs : ∀ st, .stmt st ∈ r.sigs → S' st) (hS : ∀ st, S st → S' st) : ∀ y ∈ r.facts, Backs S' (r.facts ++ x.mem) y := by
  have hk := (deal_adds h).1.kinds
  cases a with
  | state s b l u =>
    simp only [Ctx.actDealing, Ctx.actState, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, h⟩ := h
    obtain ⟨-, rfl⟩ := ite_some h
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · trivial
    obtain ⟨l, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := mem_toAll hz <;> exact hs _ (List.mem_singleton_self _)
  | ask s b i =>
    simp only [Ctx.actDealing, Ctx.actAsk, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, H, hH, h⟩ := h
    obtain ⟨-, rfl⟩ := ite_some h
    intro z hz
    rw [List.mem_singleton.1 hz]
    exact backs_toPosition trivial ⟨i, List.mem_append_right _ (Dealing.firstHd_mem hH).1⟩
  | answer s b i =>
    simp only [Ctx.actDealing, Ctx.actAnswer, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, H, -, pay, -, h⟩ := h
    split at h
    · obtain ⟨-, rfl⟩ := ite_some h
      intro z hz
      rw [List.mem_singleton.1 hz]
      refine backs_toPosition trivial fun w hw => ?_
      obtain ⟨l, -, e⟩ := List.mem_filterMap.1 hw
      obtain ⟨st, e', rfl⟩ := Option.map_eq_some_iff.1 e
      exact hS _ (stmtsOf_signed hau hx (List.mem_reverse.1 (List.mem_of_find?_eq_some e')))
    · cases h
  | forward s b i l =>
    simp only [Ctx.actDealing, Ctx.actForward, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, H, hH, pay, -, h⟩ := h
    split at h
    · obtain ⟨lf, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨-, rfl⟩ := ite_some h
      intro z hz
      simp only [none_apply, Bool.false_eq_true, if_false, List.mem_singleton] at hz
      rw [hz]
      exact backs_toPosition trivial ⟨i, List.mem_append_right _ (Dealing.firstHd_mem hH).1⟩
    · cases h
  | _ =>
    refine fun y hy => backs_of_kind ?_
    have := hk y hy
    simp only [dealKinds, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    omega
theorem calc_backs {a pid} (h : c.actCalc .none au x a = some r) (hn : Nice (.loc pid (.arith a))) :
    ∀ y ∈ r.facts, Backs S (r.facts ++ x.mem) y := by
  cases a
  case mulSend => exact hn.elim
  case proofEcho => exact hn.elim
  case digestEcho s st =>
    simp only [Ctx.actCalc, Ctx.actDigestEcho, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, pub, hp, h⟩ := h
    obtain ⟨-, rfl⟩ := ite_some h
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · obtain ⟨s', st', run, e⟩ := startedOn_used (Option.filter_eq_some_iff.1 hp).1
      exact ⟨s', st', run, pub, List.mem_append_right _ e, rfl⟩
    obtain ⟨l, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := mem_toAll hz
    exacts [trivial, List.mem_append_left _ List.mem_cons_self]
  case digestHold s st =>
    simp only [Ctx.actCalc, Ctx.actDigestHold, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, dg, hd, h⟩ := h
    obtain ⟨-, rfl⟩ := ite_some h
    intro z hz
    rw [List.mem_singleton.1 hz]
    exact List.mem_append_right _ (echoedDigest_mem hd)
  case check s st =>
    simp only [Ctx.actCalc, Ctx.actCheck, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, pub, -, dg, hd, h⟩ := h
    obtain ⟨-, rfl⟩ := ite_some h
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · trivial
    obtain ⟨l, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := mem_toAll hz
    exacts [trivial, ⟨dg, rfl, List.mem_append_right _ (heldDigest_mem hd)⟩]
  all_goals
    simp only [Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec, Ctx.actPart,
      Ctx.actKingSum, Ctx.actTake, Ctx.actFallback, Ctx.actProofHold, Ctx.actEndsShow, Ctx.actEndsDec, Ctx.actMulKing,
      Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    repeat (obtain ⟨_, h⟩ := h)
    intro y hy
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, apply_ite (y ∈ ·), toAll] at hy
    try split_ifs at hy
    all_goals casesm* _ ∨ _, ∃ _, _, _ ∧ _
    all_goals first | contradiction | (subst y; (try split_ifs) <;> trivial)
end Gyre.Async.Digests.Witness
