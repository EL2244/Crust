import Gyre.Async.Quantum.Proof.Hashed.LocalActs
import Gyre.Async.Quantum.Proof.Hashed.LocalInv
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Loc
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling.Luck Classical
open Gyre.Async.Base.Luck (readsAct calc_why pfT)
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {c : Ctx Fq (V L) ℕ} {h : In (V L) → Ans L}
  {U : In (V L) → Prop} {x : Proc ℕ (V L)} {way : Way (V L)} {au : ℕ → Signed ℕ (V L) → Bool} {r : Res ℕ (V L)}
  {b : Async.Local ℕ (V L)}
theorem tree_pts (g : guard c x way (digs p h h) b) {z} (hz : z ∈ trees c x b) :
    rootPts p h z.1 z.2.2.2.2 ⊆ actPts p h c x way b := fun y hy => (mem_actPts ..).2 (.inr (.inl (by
  rw [woodPts, if_pos g]
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hz, hy⟩))))
theorem vec_pts {s st j k e} (hz : (s, st, j, k, e) ∈ vecs c x b) : In.vec (s, st, j, k) e ∈ actPts p h c x way b :=
  (mem_actPts ..).2 (.inr (.inr (.inr (.inl (List.mem_map.2 ⟨_, hz, rfl⟩)))))
theorem chain_pts : chainPts p h c x b ⊆ actPts p h c x way b := fun _ hy => (mem_actPts ..).2 (.inr (.inr (.inr (.inr hy))))
theorem tot_pts : totPts p h c x b ⊆ actPts p h c x way b := fun _ hy => (mem_actPts ..).2 (.inr (.inr (.inl hy)))
theorem take_header {D : Digs ℕ (V L)} {s i prev N keys sh} : (header D c s i prev N keys sh).roots.take s.n =
    s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then rootOn D s (prev.length + 1) i l
      (c.mkRoot s i prev N l (keyOf keys l) (c.mkItem s i prev N keys sh l)) else [] :=
  List.take_left' (by simp [Sid.positions])
theorem need_of_kind {y : Fact ℕ (V L)} (k : Basic.factKind y ∉ [0, 2, 6, 7, 8, 15, 17, 24, 101, 208]) : Need p c h U x y := by
  cases y with
  | made s l y | got s l y => cases y <;> first | trivial | simp [Basic.factKind, Basic.payKind] at k
  | _ => first | trivial | simp [Basic.factKind] at k
variable (k : Inv p c h U x) (hU : ∀ y ∈ actPts p h c x way b, U y)
include k hU
theorem good_need {s i H y key item} (hy : c.live x s = some y) (hp : pass (digs p h h) c way s i H y.1 key item = true)
    (g : guard c x way (digs p h h) b) (hz : (s, H.b, i, y.1, c.mkRoot s i H.prev H.N y.1 key item) ∈ trees c x b) (hc : chainPts p h c x b = ptsD h s i H) :
    ∀ z ∈ c.goodFacts s i H y.1 key item, Need p c h U x z := by
  simp only [goodFacts, List.forall_mem_cons, Need, (k.live hy).2.1]
  exact ⟨⟨(k.live hy).1, fun z e => hU z (chain_pts (hc ▸ e)), fun _ => ⟨(pass_parts hp).2.2, fun z e => hU z (tree_pts g hz e)⟩⟩,
    trivial, fun _ e => (List.not_mem_nil e).elim⟩
theorem deal_need {a} (hb : b = .deal a) (e : dealing (digs p h h) c au x way a = some r) :
    ∀ y ∈ r.facts, Need p c h U x y ∧ Basic.factKind y ∉ [2, 16, 17, 23, 24] := by
  subst hb
  cases a with
  | state s n l u | ask s n i | help s n i | helped s n i hs =>
    intro y hy
    have := Basic.act_kinds (b := .deal _) e y hy
    refine ⟨need_of_kind ?_, ?_⟩ <;> simp only [Basic.actKinds, Basic.dealKinds, List.mem_cons, List.not_mem_nil, or_false] at this ⊢ <;> omega
  | deal s n keys N =>
    have hs : (c.actDeal .none x s n keys N).isSome := by rw [← deal_some (D := digs p h h) (au := au) (way := way), e]; rfl
    simp only [dealing, Option.bind_eq_some_iff] at e
    obtain ⟨y, hy, prev, hp, e⟩ := e
    obtain rfl := (Basic.ite_some e).2
    obtain ⟨j, e1, -⟩ := k.live hy
    simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, Need, Basic.factKind, Basic.payKind, e1]
    have ch : ∀ z ∈ ptsD h s y.1 (header (digs p h h) c s y.1 prev N keys y.2), U z := fun z e => hU z (chain_pts (by
      simpa only [chainPts, hy, hp, Option.filter_some, hs, if_true, Option.bind_some, Option.map_some, Option.getD_some] using e))
    refine ⟨⟨⟨⟨j, ch, fun w hw z e => hU z (tot_pts ?_)⟩, by simp⟩, ⟨j, by simp⟩, ⟨⟨j, ch, by simp⟩, by simp⟩, by simp,
      fun _ e => (List.not_mem_nil e).elim⟩, fun l hl => ⟨⟨j, fun z e => hU z (tree_pts (b := .deal (.deal s n keys N)) guard_deal
        (z := (s, prev.length + 1, y.1, l, _)) ?_ e)⟩, by simp⟩⟩
    · cases ((Option.ite_none_right_eq_some.1 hy).2.symm.trans hw : some y = some w)
      simp only [totPts, sums, hy, hp, Option.filter_some, hs, if_true, Option.bind_some, Option.map_some, Option.toList_some,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact e
    · simp only [trees, hy, hp, Option.filter_some, hs, if_true, Option.bind_some, Option.map_some, Option.getD_some]
      exact List.mem_map.2 ⟨l, hl, rfl⟩
  | good s i H =>
    simp only [dealing, Option.bind_eq_some_iff] at e
    obtain ⟨y, hy, pay, hf, e⟩ := e
    split at e
    swap
    · cases e
    obtain ⟨hp, rfl⟩ := Basic.ite_some e
    simp only [Bool.and_eq_true] at hp
    exact fun z hz => ⟨good_need k hU hy hp.2 (guard_good hy hf (of_decide_eq_true hp.1.1.1) (pass_parts hp.2).1 (pass_parts hp.2).2.1) (by simp [trees, hy, hf]) rfl z hz, by
      simp only [goodFacts, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> simp [Basic.factKind]⟩
  | answer s n i | forward s n i l =>
    simp only [dealing, Option.bind_eq_some_iff] at e
    obtain ⟨y, hy, H, -, pay, hf, e⟩ := e
    split at e
    swap
    · cases e
    try simp only [Option.bind_eq_some_iff] at e
    try obtain ⟨_, -, e⟩ := e
    obtain rfl := (Basic.ite_some e).2
    simp only [List.forall_mem_singleton, toPosition]
    split <;> simp [Need, Basic.factKind, Basic.payKind]
  | rebuild s n i hs =>
    simp only [dealing, Option.bind_eq_some_iff] at e
    obtain ⟨y, hy, H, hH, q, -, e⟩ := e
    split_ifs at e with h1 h2 <;> obtain rfl := Option.some.inj e
    · simp [Need, Basic.factKind]
    · simp only [List.forall_mem_cons, List.forall_mem_map, toPosition]
      refine ⟨by simp [Need, Basic.factKind], fun l _ => ?_⟩
      split <;> simp [Need, Basic.factKind, Basic.payKind]
  | confirm s n i l =>
    simp only [dealing, Option.bind_eq_some_iff] at e
    obtain ⟨y, hy, H, -, q, -, zs, -, e⟩ := e
    obtain rfl := (Basic.ite_some e).2
    simp [Need, Basic.factKind]
  | relay s n i l hs =>
    simp only [dealing, Option.bind_eq_some_iff] at e
    obtain ⟨y, hy, H, -, q, -, e⟩ := e
    obtain rfl := (Basic.ite_some e).2
    simp only [List.forall_mem_singleton, toPosition]
    split <;> simp [Need, Basic.factKind, Basic.payKind]
omit k hU in
theorem toAll_need {s j} {pay : ℕ → Pay ℕ (V L)} (e : ∀ l, Basic.payKind (pay l) = 8 ∧ ∀ st pf, pay l ≠ .check st pf) :
    ∀ y ∈ toAll s j pay, Need p c h U x y := fun y hy => by
  rcases Opening.mem_toAll hy with rfl | ⟨l, rfl⟩
  · have := (e j).2
    generalize pay j = y at this
    cases y <;> first | trivial | exact absurd rfl (this _ _)
  · have := (e l).1
    generalize pay l = y at this
    cases y <;> first | trivial | cases this
omit k hU in
theorem no_took {a : Calc ℕ (V L)} (h : c.actCalc .none au x a = some r) (hn : ¬ Changed (.arith a)) {s st j k Ds pf xs}
    (hm : .took s st j k Ds pf xs ∈ r.facts) : False := by
  have no : ∀ {s' : Sd L} {i : ℕ} {pay : ℕ → Pay ℕ (V L)}, Fact.took s st j k Ds pf xs ∉ toAll s' i pay := by
    intro s' i pay hz
    obtain ⟨l, -, e⟩ := List.mem_map.1 hz
    split at e <;> cases e
  cases a
  case mulKing => exact hn trivial
  all_goals
    simp only [Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec,
      Ctx.actPart, Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actCheck, Ctx.actTake, Ctx.actFallback,
      Ctx.actMulSend, Ctx.actProofEcho, Ctx.actProofHold, Ctx.actEndsShow, Ctx.actEndsDec,
      Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    repeat' (first
      | (subst h)
      | (obtain rfl := Option.some.inj h)
      | (split at h)
      | (obtain ⟨_, _, h⟩ := h)
      | (obtain ⟨_, h⟩ := h)
      | (cases h))
    all_goals simp [no, ite_eq_iff] at hm

theorem calc_need {a} (hb : b = .arith a) (hn : ¬ Changed b) (e : c.actCalc .none au x a = some r) :
    ∀ y ∈ r.facts, Need p c h U x y := by
  subst hb
  have dig : ∀ dg, (readsAct c x (.arith a)).dig = some dg → U (.kings dg) := fun dg hd => hU _ (chain_pts (by
    cases a <;> simp only [readsAct, Luck.Reads.empty, reduceCtorEq] at hd
    · split at hd
      · next h1 h2 h3 =>
        split_ifs at hd <;> cases hd
        simp only [chainPts, h1, h2, h3, Option.bind_some, Option.map_some, Option.getD_some]
        exact List.mem_cons_self
      · cases hd
    · simp [chainPts, hd]
    · split_ifs at hd with h0
      subst h0
      split at hd
      · next h1 h2 =>
        simp only at hd
        simp only [chainPts, h2, ptsK, hd, Option.map_some, Option.getD_some]
        exact List.mem_cons_self
      · cases hd))
  have k6 : ∀ w ∈ (readsAct c x (.arith a)).k6, ∀ s st j pf, w.pf c = pfT s st j pf → ∀ y ∈ ptsK h s st j pf, U y :=
    fun w hd s st j ⟨_, _, _, _⟩ e y hy => hU _ (chain_pts (by
    cases a <;> simp only [readsAct, Luck.Reads.empty, reduceCtorEq, Option.mem_def] at hd
    · split at hd
      · next h1 h2 h3 =>
        split_ifs at hd <;> cases hd
        simp only [Luck.K6.pf, pfT, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
        simpa only [chainPts, h1, h2, h3, Option.bind_some, Option.map_some, Option.getD_some, ptsK, checkOn, mkCheck] using hy
      · cases hd
    · split_ifs at hd with h0
      subst h0
      split at hd
      · next h1 h2 =>
        cases hd
        simp only [Luck.K6.pf, pfT, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
        simpa only [chainPts, h2, Option.map_some, Option.getD_some, ptsK] using hy
      · cases hd))
  intro y hy
  have w := calc_why e y hy
  obtain ⟨_, -, ad⟩ := Calc.adds e
  have ar := ad.arith y hy
  cases y with
  | made s l y => cases y <;> first | trivial | cases ar
  | got s l y =>
    cases y <;> try trivial
    obtain ⟨z, hz, e⟩ := w _ _ rfl
    exact k6 z hz _ _ _ _ e
  | tookSums dg => exact dig dg w
  | proofHeld => exact fun n => k.need _ (w n)
  | tookCheck => exact w.elim (k.need _) fun n => k.need _ n rfl
  | took => exact (no_took e hn hy).elim
  | _ => first | trivial | cases ar
end Gyre.Async.Hashed.Loc
