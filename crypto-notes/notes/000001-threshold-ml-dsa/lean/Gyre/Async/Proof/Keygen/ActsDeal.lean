import Gyre.Async.Proof.Keygen.ActsMem
import Gyre.Async.Proof.Signing.ActsDeal
open Gyre.Async.Both.Move
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace Gyre.Async.Both.Three
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c d : Ctx K A P} {μ : Move₃ K A P} {x : Proc P A} {au : P → Signed P A → Bool}

theorem pts_moved {s : Sid P A} {i j : ℕ} {H : Header P A} (hl : μ.lay = c.layout) {f g : Val → A}
    (h : ∀ v ∈ c.layout s H.prev, g v = f v + μ.lag s j • μ.Δ s H.b i v) :
    (c.layout s H.prev).map g = μ.pts s i j H ((c.layout s H.prev).map f) := by
  unfold Move₂.pts
  rw [hl]
  exact map_shift _ f g _ _ _ h

theorem ptFrom_list (h : Agrees₃ c (alt₃ c d) μ x) {s : Sid P A} {j : ℕ} {sh : Share A} (hl : c.live x s = some (j, sh))
    {i : ℕ} {H : Header P A} (ht : Tests x s i H) {l : ℕ} {key item : List A} (hp : c.pass s i H l key item = true) :
    (c.layout s H.prev).map ((alt₃ c d).ptFrom s i H l key item) =
      μ.pts s i l H ((c.layout s H.prev).map (c.ptFrom s i H l key item)) :=
  pts_moved h.lay fun v hv => h.point s j sh i H l key item hl ht hp v hv

theorem goodFacts_moved (h : Agrees₃ c (alt₃ c d) μ x) {s : Sid P A} {j : ℕ} {sh : Share A} (hl : c.live x s = some (j, sh))
    {i : ℕ} {H : Header P A} (ht : Tests x s i H) {key item : List A} (hp : c.pass s i H j key item = true) :
    (alt₃ c d).goodFacts s i H j key item = (c.goodFacts s i H j key item).map (μ.fact x) := by
  simp only [Ctx.goodFacts, List.map_cons, List.map_nil, Move₃.fact, Move₂.fact, position_live x c hl, layout_alt₃]
  rw [ptFrom_list h hl ht hp]

theorem pass_eq (h : Agrees₃ c (alt₃ c d) μ x) {s : Sid P A} {j : ℕ} {sh : Share A} (hl : c.live x s = some (j, sh))
    {i : ℕ} {H : Header P A} (ht : Tests x s i H) (l : ℕ) (key item : List A) :
    (alt₃ c d).pass s i H l key item = c.pass s i H l key item := h.pass s j sh i H l key item hl ht

theorem deal_eq (h : Agrees₃ c (alt₃ c d) μ x) {s : Sid P A} {n : ℕ} {keys : List (List A)} {N : List ℕ}
    (hv : (c.actDeal .none x s n keys N).isSome → Values₃ c (alt₃ c d) μ x (.deal (.deal s n keys N))) :
    (alt₃ c d).actDeal .none (μ.proc x) s n keys N = (c.actDeal .none x s n keys N).map (μ.res x) := by
  have er : (alt₃ c d).circ.rows = c.circ.rows := rfl
  unfold Ctx.actDeal at hv ⊢
  simp only [Move₃.live_proc μ x c d, Move₃.prevFor_proc, Move₃.dealtHd_proc, Ctx.asDealer, none_flag, er,
    μ.has_proc x (y := .fellBack s) rfl, Bool.false_eq_true, if_false, Bool.false_or, Bool.false_and, Bool.or_false] at hv ⊢
  rcases e0 : c.live x s with _ | ⟨j, sh⟩
  · rfl
  rcases e1 : c.prevFor .none x s n with _ | prev
  · rfl
  simp only [e0, e1, Option.map_some, Option.bind_some] at hv ⊢
  split_ifs at hv ⊢ with hq
  · obtain ⟨h1, h2, h3⟩ := (hv rfl).deal s j sh n keys N prev rfl e0 e1
    simp only [Option.map_some, Move₃.res, List.map_append, List.map_cons, List.map_nil, List.map_map, Move₃.fact, Move₂.fact,
      position_live x c e0, layout_alt₃, h1]
    congr 3
    · congr 4
      exact congrArg _ (pts_moved (c := c) (H := c.mkHeader s j prev N keys sh) h.lay fun v hv => h3 v hv)
    · refine List.map_congr_left fun l hl => ?_
      simp only [List.mem_filter, decide_eq_true_eq] at hl
      rw [h2 l hl.1 hl.2]
      rfl
  · rfl

theorem good_eq (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (i : ℕ) (H : Header P A) :
    (alt₃ c d).actGood .none (μ.proc x) s i H = (c.actGood .none x s i H).map (μ.res x) := by
  unfold Ctx.actGood
  simp only [Move₃.live_proc μ x c d, Move₃.frame_proc, Move₃.goodOn_proc, Move₃.countedHere_proc, Move₃.onHeld_proc,
    Ctx.passLoose_none, Ctx.testHd, none_flag, Bool.false_eq_true, if_false, Bool.false_or]
  rcases e0 : c.live x s with _ | ⟨j, sh⟩
  · rfl
  · simp only [Option.map_some, Option.bind_some]
    rcases e1 : x.frame s i (1, none, H.b, 0) with _ | pay
    · rfl
    · simp only [Option.bind_some]
      cases pay with
      | deal H' key item =>
        by_cases hc : H = H' ∨ Ctx.countedHere .none x s H.b i = some H
        · have ht : Tests x s i H := by
            rcases hc with rfl | hc
            · exact Or.inl ⟨key, item, e1⟩
            · exact Or.inr hc
          simp only [pass_eq h e0 ht]
          split_ifs with hq
          · simp only [Bool.and_eq_true] at hq
            simp only [Option.map_some, Move₃.res, List.map_nil, goodFacts_moved h e0 ht hq.2]
          · rfl
        · simp [hc]
      | _ => rfl

theorem plain_toPosition (s : Sid P A) (j l : ℕ) {pay : Pay P A} (h : quiet pay = true) : calm (toPosition s j l pay) = true := by
  unfold toPosition; split_ifs <;> simp [calm, still, h]
theorem map_res_plain {o : Option (Res P A)} (h : ∀ r ∈ o, r.posts = [] ∧ ∀ y ∈ r.facts, calm y = true) :
    o.map (μ.res x) = o := by
  cases o with
  | none => rfl
  | some r => exact congrArg some (μ.res_plain x (h r rfl).2 (h r rfl).1)
theorem state_eq (s : Sid P A) (b : ℕ) (left undone : List ℕ) :
    (alt₃ c d).actState .none au (μ.proc x) s b left undone = (c.actState .none au x s b left undone).map (μ.res x) := by
  have e : (alt₃ c d).actState .none au (μ.proc x) s b left undone = c.actState .none au x s b left undone := by
    unfold Ctx.actState
    simp only [Move₃.live_proc μ x c d, Move₃.aboutNow_proc, Move₃.lastSaid_proc, Move₃.dealtHd_proc, Move₃.lg_proc]
    rcases c.live x s with _ | ⟨j, sh⟩ <;> rfl
  rw [e, map_res_plain]
  intro r hr
  unfold Ctx.actState at hr
  rcases e' : c.live x s with _ | ⟨j, sh⟩ <;> rw [e'] at hr <;> dsimp only [Option.bind] at hr
  · cases hr
  · split_ifs at hr with hc
    · cases hr
      refine ⟨rfl, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · rfl
      · exact Move₃.plain_toAll _ _ (fun _ => rfl) y hy
    · cases hr

theorem ask_eq (s : Sid P A) (b i : ℕ) :
    (alt₃ c d).actAsk .none au (μ.proc x) s b i = (c.actAsk .none au x s b i).map (μ.res x) := by
  have e : (alt₃ c d).actAsk .none au (μ.proc x) s b i = c.actAsk .none au x s b i := by
    unfold Ctx.actAsk
    simp only [Move₃.live_proc μ x c d, Move₃.firstHd_proc, Move₃.countsGood_proc, Move₃.goodCount_proc, Move₃.madeTo_proc]
    rcases c.live x s with _ | ⟨j, sh⟩ <;> rfl
  rw [e, map_res_plain]
  intro r hr
  simp only [Ctx.actAsk, Option.mem_def, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    none_flag, Bool.false_eq_true, if_false, Bool.false_or, Bool.or_false] at hr
  obtain ⟨_, -, H, -, -, rfl⟩ := hr
  exact ⟨rfl, fun y hy => by rw [List.mem_singleton.1 hy]; exact plain_toPosition _ _ _ rfl⟩

theorem answer_eq (s : Sid P A) (b i : ℕ) :
    (alt₃ c d).actAnswer .none au (μ.proc x) s b i = (c.actAnswer .none au x s b i).map (μ.res x) := by
  have e : (alt₃ c d).actAnswer .none au (μ.proc x) s b i = c.actAnswer .none au x s b i := by
    unfold Ctx.actAnswer
    simp only [Move₃.live_proc μ x c d, Move₃.dealtHd_proc, Move₃.frame_proc, Move₃.firstGood_proc, Move₃.goodCount_proc,
      Move₃.madeTo_proc]
    rcases c.live x s with _ | ⟨j, sh⟩ <;> rfl
  rw [e, map_res_plain]
  intro r hr
  simp only [Ctx.actAnswer, Option.mem_def, Option.bind_eq_some_iff] at hr
  obtain ⟨_, -, H, -, pay, -, hp⟩ := hr
  split at hp
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    refine ⟨rfl, fun y hy => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy; exact plain_toPosition _ _ _ rfl
  · cases hp

theorem forward_eq (s : Sid P A) (b i l : ℕ) :
    (alt₃ c d).actForward .none (μ.proc x) s b i l = (c.actForward .none x s b i l).map (μ.res x) := by
  have e : (alt₃ c d).actForward .none (μ.proc x) s b i l = c.actForward .none x s b i l := by
    unfold Ctx.actForward
    simp only [Move₃.live_proc μ x c d, Move₃.firstHd_proc, Move₃.frame_proc, Move₃.madeTo_proc]
    rcases c.live x s with _ | ⟨j, sh⟩ <;> rfl
  rw [e, map_res_plain]
  intro r hr
  simp only [Ctx.actForward, Option.mem_def, Option.bind_eq_some_iff] at hr
  obtain ⟨_, -, H, -, pay, -, hp⟩ := hr
  split at hp
  · simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at hp
    obtain ⟨lf, -, -, rfl⟩ := hp
    refine ⟨rfl, fun y hy => ?_⟩
    simp only [none_flag, Bool.false_eq_true, if_false, List.mem_singleton] at hy; subst hy; exact plain_toPosition _ _ _ rfl
  · cases hp

theorem stubsOk_alt₃ : (alt₃ c d).stubsOk = c.stubsOk := by rfl
theorem leafOk_alt₃ : (alt₃ c d).leafOk = c.leafOk := by rfl
theorem mkLeaf_alt₃ : (alt₃ c d).mkLeaf = c.mkLeaf := by rfl
theorem cols_alt₃ : (alt₃ c d).cols = c.cols := by rfl
theorem slice_alt₃ : (alt₃ c d).slice = c.slice := by rfl
theorem atPosition_alt₃ : (alt₃ c d).atPosition = c.atPosition := by rfl
theorem onDeg_alt₃ : (alt₃ c d).onDeg = c.onDeg := by rfl
theorem fromSlices_alt₃ : (alt₃ c d).fromSlices = c.fromSlices := by rfl
theorem testHere_eq (h : Agrees₃ c (alt₃ c d) μ x) {s : Sid P A} {j : ℕ} {sh : Share A} (hl : c.live x s = some (j, sh))
    {b i : ℕ} {H : Header P A} (hH : Ctx.countedHere .none x s b i = some H) {l : ℕ} {lvs : List (Leaf P A)}
    (hok : c.stubsOk .none s i H l lvs = true) :
    (alt₃ c d).testHere .none (μ.proc x) s i H l lvs = c.testHere .none x s i H l lvs := by
  simp only [Ctx.testHere, Ctx.agreeOn, Move₃.onHeld_proc, keyFrom_alt₃,
    h.agree s j sh i H l _ hl (tests_counted hH) (stubsOk_position hok).1 (stubsOk_position hok).2]
theorem rebuild_eq (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (b i : ℕ) (hs : List ℕ) :
    (alt₃ c d).actRebuild .none (μ.proc x) s b i hs = (c.actRebuild .none x s b i hs).map (μ.res x) := by
  unfold Ctx.actRebuild
  simp only [Move₃.live_proc μ x c d, Move₃.frame_proc, Move₃.countedHere_proc, Move₃.ptsOn_isNone, Move₃.prevFor_proc,
    Move₃.madeTo_proc, leavesOk_alt₃, Ctx.testHd, none_flag, Bool.false_eq_true, if_false, Bool.false_or, List.append_nil]
  rcases e0 : c.live x s with _ | ⟨j, sh⟩
  · rfl
  simp only [Option.map_some, Option.bind_some]
  rcases e1 : Ctx.countedHere .none x s b i with _ | H
  · rfl
  simp only [Option.bind_some]
  rcases e2 : s.party i with _ | q
  · rfl
  simp only [Option.bind_some]
  generalize (hs.filterMap _ : List (Leaf P A)) = lvs
  split
  · rename_i h1
    simp only [Bool.and_eq_true] at h1
    have hok := Dealing.stubsOk_of_leavesOk h1.1.2
    rw [testHere_eq h e0 e1 hok]
    split
    · rename_i h2
      simp only [Ctx.testHere, Ctx.agreeOn, Bool.and_eq_true] at h2
      simp only [Option.map_some, Move₃.res, List.map_cons, List.map_nil, Move₃.fact, Move₂.fact, position_live x c e0,
        keyFrom_alt₃, itemFrom_alt₃, layout_alt₃]
      rw [pts_moved (c := c) h.lay fun v hv => h.keyed s j sh i H j _ _ e0 (tests_counted e1)
        (stubsOk_position hok).1 (stubsOk_position hok).2 h2.2 v hv]
    · refine (map_res_plain fun r hr => ?_).symm
      cases hr
      refine ⟨rfl, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · rfl
      · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
        exact plain_toPosition _ _ _ rfl
  · rfl
theorem confirm_eq (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (b i l : ℕ) :
    (alt₃ c d).actConfirm .none (μ.proc x) s b i l = (c.actConfirm .none x s b i l).map (μ.res x) := by
  have e : (alt₃ c d).actConfirm .none (μ.proc x) s b i l = c.actConfirm .none x s b i l := by
    unfold Ctx.actConfirm
    simp only [Move₃.live_proc μ x c d, Move₃.countedHere_proc, Move₃.prevFor_proc, Move₃.complaintOf_proc, stubsOk_alt₃,
      none_flag, Bool.false_eq_true, if_false, Bool.false_or]
    rcases e0 : c.live x s with _ | ⟨j, sh⟩
    · rfl
    simp only [Option.map_some, Option.bind_some]
    rcases e1 : Ctx.countedHere .none x s b i with _ | H
    · rfl
    simp only [Option.bind_some]
    refine congrArg _ (funext fun q => congrArg _ (funext fun lvs => ?_))
    rw [μ.has_proc x (y := .failed s b i q) rfl]
    cases hok : c.stubsOk .none s i H l lvs
    · simp
    · rw [testHere_eq h e0 e1 hok]
  rw [e, map_res_plain]
  intro r hr
  simp only [Ctx.actConfirm, Option.mem_def, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
    Option.some.injEq] at hr
  obtain ⟨_, -, H, -, q, -, lvs, -, -, rfl⟩ := hr
  refine ⟨rfl, fun y hy => ?_⟩
  rw [List.mem_singleton.1 hy]; rfl
theorem help_eq (s : Sid P A) (b i : ℕ) :
    (alt₃ c d).actHelp .none (μ.proc x) s b i = (c.actHelp .none x s b i).map (μ.res x) := by
  have e : (alt₃ c d).actHelp .none (μ.proc x) s b i = c.actHelp .none x s b i := by
    unfold Ctx.actHelp
    simp only [Move₃.live_proc μ x c d, Move₃.countedHere_proc, Move₃.madeTo_proc, Ctx.helpWith, Move₃.goodOn_proc,
      mkLeaf_alt₃, none_flag, Bool.false_eq_true, if_false, fun q => μ.has_proc x (y := .failed s b i q) rfl]
    rcases c.live x s with _ | ⟨j, sh⟩ <;> rfl
  rw [e, map_res_plain]
  intro r hr
  simp only [Ctx.actHelp, Option.mem_def, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
    Option.some.injEq] at hr
  obtain ⟨_, -, H, -, q, -, g, -, -, rfl⟩ := hr
  refine ⟨rfl, fun y hy => ?_⟩
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
  exact plain_toPosition _ _ _ rfl
theorem helpFrom_eq (h : Agrees₃ c (alt₃ c d) μ x) {s : Sid P A} {j : ℕ} {sh : Share A} (hl : c.live x s = some (j, sh))
    {b i : ℕ} {H : Header P A} (hH : Ctx.countedHere .none x s b i = some H) {q : P} (hq : s.party i = some q)
    (hf : x.has (.failed s b i q) = true) :
    (alt₃ c d).helpFrom .none (μ.proc x) s b i H j = c.helpFrom .none x s b i H j := by
  funext l
  have es : ∀ k u, (alt₃ c d).stream s H.b i l k u = c.stream s H.b i l k u := fun k u => by
    rw [countedHere_b hH]; exact h.failed s b i q (of_decide_eq_true hf) hq l _ u
  simp only [Ctx.helpFrom, Move₃.frame_proc, Ctx.testHd, none_flag, Bool.false_eq_true, if_false, Bool.false_or,
    leafOk_alt₃, slice_alt₃, es]
  refine congrArg _ (funext fun pay => ?_)
  cases pay with
  | help i' b' k lf =>
    cases hok : c.leafOk .none s i H l j lf
    · simp [hok]
    · simp only [hok, h.agree s j sh i H l k hl (tests_counted hH) (Dealing.leafOk_spec hok).1 (Dealing.leafOk_spec hok).2.1]
  | _ => rfl
theorem relay_eq (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (b i l : ℕ) (hs : List ℕ) :
    (alt₃ c d).actRelay .none (μ.proc x) s b i l hs = (c.actRelay .none x s b i l hs).map (μ.res x) := by
  rw [relay_congr (c := c) (x := x) (by rw [Move₃.live_proc μ x c d, Option.map_map]; rfl) (Move₃.countedHere_proc ..)
    (fun q => μ.has_proc x rfl) (Move₃.onHeld_proc ..) (Move₃.complaintOf_proc ..) (Move₃.madeTo_proc ..) cols_alt₃ atPosition_alt₃
    fun _ _ _ _ e0 e1 e2 hf => helpFrom_eq h e0 e1 e2 hf, map_res_plain]
  intro r hr
  simp only [Ctx.actRelay, Option.mem_def, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
    Option.some.injEq] at hr
  obtain ⟨_, -, H, -, q, -, -, rfl⟩ := hr
  refine ⟨rfl, fun y hy => ?_⟩
  rw [List.mem_singleton.1 hy]
  exact plain_toPosition _ _ _ rfl
theorem helped_eq (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (b i : ℕ) (hs : List ℕ) :
    (alt₃ c d).actHelped .none (μ.proc x) s b i hs = (c.actHelped .none x s b i hs).map (μ.res x) := by
  unfold Ctx.actHelped
  simp only [Move₃.live_proc μ x c d, Move₃.countedHere_proc, Move₃.ptsOn_isNone, Move₃.onHeld_proc, Move₃.relayFrom_proc,
    cols_alt₃, onDeg_alt₃, fromSlices_alt₃, layout_alt₃, none_flag, Bool.false_eq_true, if_false]
  rcases e0 : c.live x s with _ | ⟨j, sh⟩
  · rfl
  simp only [Option.map_some, Option.bind_some]
  rcases e1 : Ctx.countedHere .none x s b i with _ | H
  · rfl
  simp only [Option.bind_some]
  split_ifs with hq
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hq
    obtain ⟨⟨⟨⟨-, hm⟩, hn⟩, ha⟩, -⟩ := hq
    have hz := h.relayed s j sh b i hs e0 hm hn ha
    simp only [Option.map_some, Move₃.res, List.map_cons, List.map_nil, Move₃.fact, Move₂.fact, position_live x c e0]
    congr 4
    exact pts_moved (c := c) h.lay fun v hv => by simp [countedHere_b e1, hz]
  · rfl
theorem dealing_eq (h : Agrees₃ c (alt₃ c d) μ x) {a : DealAct P A}
    (hv : (c.actDealing .none au x a).isSome → Values₃ c (alt₃ c d) μ x (.deal a)) :
    (alt₃ c d).actDealing .none au (μ.proc x) a = (c.actDealing .none au x a).map (μ.res x) := by
  cases a with
  | deal s b keys N => exact deal_eq h hv
  | good s i H => exact good_eq h s i H
  | state s b left undone => exact state_eq s b left undone
  | ask s b i => exact ask_eq s b i
  | answer s b i => exact answer_eq s b i
  | forward s b i l => exact forward_eq s b i l
  | rebuild s b i hs => exact rebuild_eq h s b i hs
  | confirm s b i l => exact confirm_eq h s b i l
  | help s b i => exact help_eq s b i
  | relay s b i l hs => exact relay_eq h s b i l hs
  | helped s b i hs => exact helped_eq h s b i hs
end Gyre.Async.Both.Three
