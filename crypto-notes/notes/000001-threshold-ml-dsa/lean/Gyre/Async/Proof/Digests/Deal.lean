import Gyre.Async.Proof.Digests.DealAux
open Gyre.Async.Dealing
set_option linter.unusedSectionVars false
namespace Gyre.Async.Rename
open Classical Function Gyre.Async.Rename.Mv Gyre.Async.Rename.DA
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {m : Mv K A P} {c' : Ctx K A P} {x : Proc P A} {au au' : P → Signed P A → Bool}

namespace DA
theorem ite_map' {α β : Type} {p q : Prop} [Decidable p] [Decidable q] {f : α → β} {a : β} {b : α} (h : p ↔ q)
    (e : q → a = f b) : (if p then some a else none) = (if q then some b else none).map f := by
  by_cases hq : q
  · rw [if_pos hq, if_pos (h.2 hq), e hq]; rfl
  · rw [if_neg hq, if_neg fun hp => hq (h.1 hp)]; rfl
theorem live_joined {c : Ctx K A P} {s : Sid P A} {y : ℕ × Share A} (h : c.live x s = some y) : x.joinedAt s = some y := by
  unfold Ctx.live at h; split_ifs at h; exact h
theorem toPosition_fact {s : Sid P A} {j : ℕ} {q : P} (hj : position q s = j) (hy : m.c.honest s j = true) (l : ℕ) (p : Pay P A) :
    m.fact q (toPosition s j l p) = toPosition s j l (m.pay true s j l p) := by
  unfold toPosition; split_ifs with h
  · subst h; simp only [Mv.fact, hj, hy]
  · simp only [Mv.fact, hj]
theorem toAll_fact {s : Sid P A} {j : ℕ} {q : P} (hj : position q s = j) (hy : m.c.honest s j = true) (p : ℕ → Pay P A) :
    (toAll s j p).map (m.fact q) = toAll s j fun l => m.pay true s j l (p l) := by
  simp only [toAll, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  simp only [comp_apply]
  split_ifs with h
  · subst h; simp only [Mv.fact, hj, hy]
  · simp only [Mv.fact, hj]
theorem pay_stmt (ex : Bool) (s : Sid P A) (a b : ℕ) (st : Stmt P A) : m.pay ex s a b (.stmt st) = .stmt (onStmt m.leaf st) := rfl
theorem about_ne (a b : List (Option (Say P A))) :
    a.map (·.map (onSay m.leaf)) ≠ b.map (·.map (onSay m.leaf)) ↔ a ≠ b :=
  not_congr (List.map_injective_iff.2 (Option.map_injective (onSay_injective leaf_inj))).eq_iff

theorem state_key (R : Rel m c') (X : Here m x) (ha : ∀ q b, au' q (onSigned m.leaf b) = au q b) (s : Sid P A)
    (b : ℕ) (left undone : List ℕ) :
    c'.actState .none au' (m.proc x) s b left undone = (m.c.actState .none au x s b left undone).map (m.res x.party) := by
  unfold Ctx.actState
  rw [live_proc x R]
  cases hy : m.c.live x s with
  | none => rfl
  | some y =>
    have hj : position x.party s = y.1 := X.position s y (live_joined hy)
    have hh : m.c.honest s y.1 = true := X.honest s y (live_joined hy)
    simp only [Option.bind_some, dealtHd_proc, Option.isSome_map, lg_proc, decision_map leaf_inj, Option.isNone_map, onStmt_count,
      lastSaid_proc, aboutNow_proc ha, lagged_map, Option.map_map, comp_def, Option.all_map]
    refine ite_map' ?_ fun hc => ?_
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true]
      refine and_congr Iff.rfl (forall_congr' fun old => forall_congr' fun _ => ?_)
      simp only [onStmt, about_ne]
    · simp only [res, List.map_cons, List.map_nil, Mv.fact, toAll_fact hj hh, pay_stmt, onSigned]
      rfl
theorem ask_key (R : Rel m c') (X : Here m x) (ha : ∀ q b, au' q (onSigned m.leaf b) = au q b) (s : Sid P A) (b i : ℕ) :
    c'.actAsk .none au' (m.proc x) s b i = (m.c.actAsk .none au x s b i).map (m.res x.party) := by
  unfold Ctx.actAsk
  rw [live_proc x R]
  cases hy : m.c.live x s with
  | none => rfl
  | some y =>
    have hj : position x.party s = y.1 := X.position s y (live_joined hy)
    have hh : m.c.honest s y.1 = true := X.honest s y (live_joined hy)
    simp only [Option.bind_some, firstHd_proc]
    cases x.firstHd s b i with
    | none => rfl
    | some H =>
      simp only [Option.map_some, Option.bind_some, countsGood_proc ha, goodCount_proc ha, madeTo_proc]
      refine ite_map' Iff.rfl fun _ => ?_
      simp only [res, List.map_cons, List.map_nil, toPosition_fact hj hh]
      rfl
theorem frame_name {s : Sid P A} {h : ℕ} {nm : Name} {p : Pay P A} (e : x.frame s h nm = some p) : p.name = nm := by
  simpa using List.find?_some e
theorem hd_iff {H H' : Header P A} : onHd m.leaf H = onHd m.leaf H' ↔ H = H' := (onHd_injective leaf_inj).eq_iff
theorem stays (R : Rel m c') {s : Sid P A} {j : ℕ} (e : m.c.honest s j = false) {lf : Leaf P A} (h1 : lf.sid = s)
    (h2 : lf.i = j ∨ lf.l = j ∨ lf.h = j ∧ j ∈ s.members) : m.leaf lf = lf := by
  subst h1
  rcases h2 with rfl | rfl | ⟨rfl, h3⟩
  · exact Alg.leaf_other fun a => by rw [a.2.1] at e; cases e
  · exact Alg.leaf_other fun a => by rw [a.2.2] at e; cases e
  · exact Alg.leaf_cor R (by have := (Dealing.members_bounds h3).1; omega) e
theorem whole_eq {ex : Bool} {lf : Leaf P A} (h : ex = false → m.leaf lf = lf) : m.whole ex lf = m.leaf lf := by
  cases ex
  · exact (h rfl).symm
  · rfl
theorem whole_h (ex : Bool) (lf : Leaf P A) : (m.whole ex lf).h = lf.h := by
  cases ex
  · rfl
  · exact (Alg.leaf_names lf).2.2.2.2.1
theorem leavesOk_whole (R : Rel m c') {s : Sid P A} {i l : ℕ} {ex : Leaf P A → Bool} {lvs : List (Leaf P A)}
    (hs : ∀ lf ∈ lvs, ex lf = false → lf.sid = s → lf.l = l → lf.h ∈ s.members → m.leaf lf = lf) (H : Header P A) :
    c'.leavesOk .none s i (onHd m.leaf H) l (lvs.map fun lf => m.whole (ex lf) lf) = m.c.leavesOk .none s i H l lvs ∧
      (m.c.leavesOk .none s i H l lvs = true → (lvs.map fun lf => m.whole (ex lf) lf) = lvs.map m.leaf) := by
  refine ⟨?_, fun e => List.map_congr_left fun lf hl => whole_eq fun e' => ?_⟩
  · simp only [Ctx.leavesOk, Ctx.placesOk, List.map_map, comp_def, whole_h, List.length_map, List.all_map]
    congr 1
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun lf hl => by rw [Alg.leafOk_whole R fun a b _ d _ g => hs lf hl a b d g]
  · simp only [Ctx.leavesOk, Bool.and_eq_true, List.all_eq_true] at e
    obtain ⟨a, -, -, d, -, g⟩ := Alg.leafOk_names (e.2 lf hl)
    exact hs lf hl e' a d g
theorem stubsOk_whole (R : Rel m c') {s : Sid P A} {i l : ℕ} {lvs : List (Leaf P A)} (H : Header P A) :
    c'.stubsOk .none s i (onHd m.leaf H) l (lvs.map (m.whole (m.c.honest s l))) = m.c.stubsOk .none s i H l lvs ∧
      (m.c.stubsOk .none s i H l lvs = true → lvs.map (m.whole (m.c.honest s l)) = lvs.map m.leaf) := by
  refine ⟨?_, fun e => List.map_congr_left fun lf hl => whole_eq fun e' => ?_⟩
  · simp only [Ctx.stubsOk, Ctx.placesOk, List.map_map, comp_def, whole_h, List.length_map, List.all_map,
      Alg.totalAt_key R]
    congr 2
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun lf _ => by rw [Alg.stubOk_whole fun a b _ d _ _ => stays R a b (.inr (.inl d))]
  · obtain ⟨a, -, -, d, -⟩ := (Alg.stubsOk_names e).1 lf hl
    exact stays R e' a (.inr (.inl d))
theorem onHeld_key (R : Rel m c') (s : Sid P A) (H : Header P A) :
    c'.onHeld .none (m.proc x) s (onHd m.leaf H) = m.c.onHeld .none x s H := by
  simp only [Ctx.onHeld, prevFor_key R, onHd_b, onHd_prev]
theorem goodFacts_key (R : Rel m c') {s : Sid P A} (hs : m.ok s) {i y : ℕ} {q : P} (hj : position q s = y) {H : Header P A}
    {k : List A} (hk : k ≠ []) (item : List A) :
    c'.goodFacts s i (onHd m.leaf H) y (m.key s H.b i y k) item = (m.c.goodFacts s i H y k item).map (m.fact q) := by
  simp only [Ctx.goodFacts, List.map_cons, List.map_nil, Mv.fact, Alg.ptFrom_key R hs hk, hj, Alg.same_layout R, onHd_prev]
theorem testHere_key (R : Rel m c') {s : Sid P A} (hs : m.ok s) {i l : ℕ} {H : Header P A} {lvs : List (Leaf P A)}
    (e : (∀ lf ∈ lvs, lf.sid = s ∧ lf.b = H.b ∧ lf.i = i ∧ lf.l = l ∧ lf.h ∈ s.positions) ∧ (lvs.map (·.h)).Nodup ∧
      lvs.length = s.f + 1) :
    c'.testHere .none (m.proc x) s i (onHd m.leaf H) l (lvs.map m.leaf) = m.c.testHere .none x s i H l lvs := by
  simp only [Ctx.testHere, onHeld_key R, Alg.agreeOn_key R hs e.1 e.2.1 e.2.2]

theorem answer_key (R : Rel m c') (X : Here m x) (ha : ∀ q b, au' q (onSigned m.leaf b) = au q b) (s : Sid P A) (b h : ℕ) :
    c'.actAnswer .none au' (m.proc x) s b h = (m.c.actAnswer .none au x s b h).map (m.res x.party) := by
  unfold Ctx.actAnswer
  rw [live_proc x R]
  cases hy : m.c.live x s with
  | none => rfl
  | some y =>
  have hj : position x.party s = y.1 := X.position s y (live_joined hy)
  have hh : m.c.honest s y.1 = true := X.honest s y (live_joined hy)
  have hs : m.ok s := X.ok s y (live_joined hy)
  simp only [Option.bind_some, dealtHd_proc, frame_proc]
  cases x.dealtHd s b with
  | none => rfl
  | some H =>
  cases x.frame s h (17, none, b, 0) with
  | none => rfl
  | some p =>
  cases p <;> try rfl
  rename_i H' ls
  simp only [Option.map_some, Option.bind_some, Mv.pay, onPay, hd_iff, goodCount_proc ha, madeTo_proc, firstGood_proc ha,
    Option.isNone_map, Faults.none, Bool.false_eq_true, if_false]
  refine ite_map' Iff.rfl fun _ => ?_
  simp only [res, List.map_cons, List.map_nil, toPosition_fact hj hh, Mv.pay, onSts, List.map_filterMap, Option.map_map,
    comp_def, Alg.leafAt_key]
  rfl
theorem forward_key (R : Rel m c') (X : Here m x) (s : Sid P A) (b i l : ℕ) :
    c'.actForward .none (m.proc x) s b i l = (m.c.actForward .none x s b i l).map (m.res x.party) := by
  unfold Ctx.actForward
  rw [live_proc x R]
  cases hy : m.c.live x s with
  | none => rfl
  | some y =>
  have hj : position x.party s = y.1 := X.position s y (live_joined hy)
  have hh : m.c.honest s y.1 = true := X.honest s y (live_joined hy)
  have hs : m.ok s := X.ok s y (live_joined hy)
  simp only [Option.bind_some, firstHd_proc, frame_proc]
  cases x.firstHd s b i with
  | none => rfl
  | some H =>
  cases x.frame s i (18, none, b, 0) with
  | none => rfl
  | some p =>
  cases p <;> try rfl
  rename_i b' D lvs
  have hl : ∀ lf, c'.leafOk .none s i (onHd m.leaf H) l y.1 (m.whole (m.c.honest s i) lf) = m.c.leafOk .none s i H l y.1 lf :=
    fun lf => Alg.leafOk_whole R fun a h1 h2 _ _ _ => stays R a h1 (.inl h2)
  simp only [Option.map_some, Option.bind_some, Mv.pay, List.find?_map, comp_def, hl, madeTo_proc]
  cases hf : lvs.find? fun lf => m.c.leafOk .none s i H l y.1 lf with
  | none => rfl
  | some lf =>
  obtain ⟨h1, -, h2, -⟩ := Alg.leafOk_names (List.find?_some hf)
  simp only [Option.map_some, Option.bind_some, Faults.none, Bool.false_eq_true, if_false]
  refine ite_map' Iff.rfl fun _ => ?_
  simp only [res, List.map_cons, List.map_nil, toPosition_fact hj hh, Mv.pay, whole_eq fun a => stays R a h1 (.inl h2)]
  rfl
theorem good_key (R : Rel m c') (X : Here m x) (s : Sid P A) (i : ℕ) (H : Header P A) :
    c'.actGood .none (m.proc x) s i (onHd m.leaf H) = (m.c.actGood .none x s i H).map (m.res x.party) := by
  unfold Ctx.actGood
  rw [live_proc x R]
  cases hy : m.c.live x s with
  | none => rfl
  | some y =>
  have hj : position x.party s = y.1 := X.position s y (live_joined hy)
  have hh : m.c.honest s y.1 = true := X.honest s y (live_joined hy)
  have hs : m.ok s := X.ok s y (live_joined hy)
  simp only [Option.bind_some, frame_proc, onHd_b]
  cases hp : x.frame s i (1, none, H.b, 0) with
  | none => rfl
  | some p =>
  cases p <;> try rfl
  rename_i H' k it
  have hb : H'.b = H.b := by simpa [Pay.name] using frame_name hp
  have hc : (Ctx.countedHere .none x s H.b i).map (onHd m.leaf) = some (onHd m.leaf H) ↔ Ctx.countedHere .none x s H.b i = some H :=
    (Option.map_injective (onHd_injective leaf_inj)).eq_iff (b := some H)
  have ht : ∀ (z : Proc P A) (G : Header P A), Ctx.testHd .none z Flag.ptsOwnHeader s i G = G := fun _ _ => rfl
  simp only [Option.map_some, Option.bind_some, Mv.pay, hd_iff, countedHere_proc, hc, goodOn_proc, Option.isNone_map,
    onHeld_key R, ht, Ctx.passLoose_none, hj, hb, pass_key R hs]
  refine ite_map' Iff.rfl fun e => ?_
  simp only [Bool.and_eq_true] at e
  have hk : k ≠ [] := fun e' => by have := (Dealing.pass_spec e.2).2.2.1; simp [e'] at this
  simp only [res, goodFacts_key R hs hj hk, List.map_nil]
theorem relayFrom_proc (s : Sid P A) (b i r : ℕ) : Ctx.relayFrom (m.proc x) s b i r = Ctx.relayFrom x s b i r := by
  simp only [Ctx.relayFrom, frame_proc]
  cases x.frame s r (23, none, b, i) with
  | none => rfl
  | some p => cases p <;> rfl
theorem helped_key (R : Rel m c') (s : Sid P A) (b i : ℕ) (js : List ℕ) :
    c'.actHelped .none (m.proc x) s b i js = (m.c.actHelped .none x s b i js).map (m.res x.party) := by
  unfold Ctx.actHelped
  rw [live_proc x R]
  cases hy : m.c.live x s with
  | none => rfl
  | some y =>
  simp only [Option.bind_some, countedHere_proc]
  cases Ctx.countedHere .none x s b i with
  | none => rfl
  | some H =>
  simp only [Option.map_some, Option.bind_some, relayFrom_proc, ptsOn_proc, onHeld_key R, Alg.same_layout R,
    Alg.same_cols R, Alg.same_onDeg R, Alg.same_fromSlices R, onHd_prev]
  exact ite_map' Iff.rfl fun _ => rfl
theorem complaintOf_proc (s : Sid P A) (b i : ℕ) (H : Header P A) (l : ℕ) :
    Ctx.complaintOf .none (m.proc x) s b i (onHd m.leaf H) l =
      (Ctx.complaintOf .none x s b i H l).map (·.map (m.whole (m.c.honest s l))) := by
  simp only [Ctx.complaintOf, gateDeal_proc, frame_proc]
  cases Ctx.gateDeal .none x s b with
  | none => rfl
  | some D =>
  cases x.frame s l (5, none, b, i) with
  | none => rfl
  | some p =>
  cases p <;> try rfl
  simp only [Option.map_some, Option.bind_some, Mv.pay, onSts, List.any_map, comp_def, goodOn_onStmt leaf_inj]
  split_ifs <;> rfl
theorem has_failed (s : Sid P A) (b i : ℕ) (q : P) : (m.proc x).has (.failed s b i q) = x.has (.failed s b i q) :=
  has_fact x (.failed s b i q)
theorem confirm_key (R : Rel m c') (X : Here m x) (s : Sid P A) (b i l : ℕ) :
    c'.actConfirm .none (m.proc x) s b i l = (m.c.actConfirm .none x s b i l).map (m.res x.party) := by
  unfold Ctx.actConfirm
  rw [live_proc x R]
  cases hy : m.c.live x s with
  | none => rfl
  | some y =>
  have hs : m.ok s := X.ok s y (live_joined hy)
  simp only [Option.bind_some, countedHere_proc]
  cases Ctx.countedHere .none x s b i with
  | none => rfl
  | some H =>
  cases s.party i with
  | none => rfl
  | some q =>
  simp only [Option.map_some, Option.bind_some, complaintOf_proc]
  cases Ctx.complaintOf .none x s b i H l with
  | none => rfl
  | some lvs =>
  obtain ⟨h1, h2⟩ := stubsOk_whole (s := s) (i := i) (l := l) (lvs := lvs) R H
  have hf : ∀ g : Flag, Faults.none g = false := fun _ => rfl
  simp only [Option.map_some, Option.bind_some, hf, Bool.false_eq_true, if_false, prevFor_key R, has_failed, h1,
    Bool.false_or]
  by_cases e : m.c.stubsOk .none s i H l lvs = true
  · rw [h2 e, testHere_key R hs (Alg.stubsOk_names e)]
    exact ite_map' Iff.rfl fun _ => rfl
  · simp [e]
theorem goodOn_mem {s : Sid P A} {i : ℕ} {H : Header P A} {g : List A × List A} (h : x.goodOn s i H = some g) :
    Fact.good s i H g.1 g.2 ∈ x.mem := by
  obtain ⟨y, hy, e⟩ := List.exists_of_findSome?_eq_some h
  cases y <;> simp at e
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e
  exact hy
theorem help_key (R : Rel m c') (X : Here m x) (s : Sid P A) (b i : ℕ) :
    c'.actHelp .none (m.proc x) s b i = (m.c.actHelp .none x s b i).map (m.res x.party) := by
  unfold Ctx.actHelp
  rw [live_proc x R]
  cases hy : m.c.live x s with
  | none => rfl
  | some y =>
  have hj : position x.party s = y.1 := X.position s y (live_joined hy)
  have hh : m.c.honest s y.1 = true := X.honest s y (live_joined hy)
  simp only [Option.bind_some, countedHere_proc]
  cases hH : Ctx.countedHere .none x s b i with
  | none => rfl
  | some H =>
  cases s.party i with
  | none => rfl
  | some q =>
  have hb := countedHere_b hH
  have hw : ∀ (z : Proc P A) (G : Header P A), Ctx.helpWith .none z s b i G = z.goodOn s i G := fun _ _ => rfl
  simp only [Option.map_some, Option.bind_some, hw, goodOn_proc]
  cases hg : x.goodOn s i H with
  | none => rfl
  | some g =>
  simp only [Option.map_some, Option.bind_some, has_failed, madeTo_proc]
  refine ite_map' Iff.rfl fun e => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  have hk : g.1.length = s.f + 1 := (X.good s i H g.1 g.2 (goodOn_mem hg)).resolve_left (hj ▸ e.1.2)
  have hne : g.1 ≠ [] := fun e' => by simp [e'] at hk
  simp only [res, List.map_map, List.map_nil, Res.mk.injEq, and_true]
  refine List.map_congr_left fun r hr => ?_
  have hr' : r ∈ s.positions := (List.mem_filter.1 (List.mem_filter.1 hr).1).1
  simp only [comp_apply, toPosition_fact hj hh, Mv.pay, Mv.whole, if_true, Alg.mkLeaf_key R i _ _ _ (fun _ => hk) _ hr', hj,
    Alg.key_k0 s _ i y.1 hne, Alg.same_mkLeaf R, onHd_prev, onHd_N, ← hb]
  rfl
theorem helpFrom_key (R : Rel m c') {s : Sid P A} (hs : m.ok s) {b i : ℕ} {H : Header P A} (hb : H.b = b) (r h : ℕ) :
    c'.helpFrom .none (m.proc x) s b i (onHd m.leaf H) r h = m.c.helpFrom .none x s b i H r h := by
  have ht : ∀ (z : Proc P A) (G : Header P A), Ctx.testHd .none z Flag.helpOwnHeader s i G = G := fun _ _ => rfl
  simp only [Ctx.helpFrom, frame_proc, ht]
  cases hp : x.frame s h (6, none, b, i) with
  | none => rfl
  | some p =>
  cases p <;> try rfl
  rename_i i' b' k lf
  obtain ⟨rfl, rfl⟩ : b' = H.b ∧ i' = i := by simpa [Pay.name, hb] using frame_name hp
  have hl := Alg.leafOk_whole (s := s) (i := i') (l := h) (H := H) (h := r) (lf := lf) (ex := m.c.honest s h) R
    fun a h1 _ h2 _ _ => stays R a h1 (.inr (.inl h2))
  simp only [Option.map_some, Option.bind_some, Mv.pay, hl, Alg.agree_key R hs, Alg.whole_frag, Alg.same_slice R,
    onHd_prev, onHd_b, Alg.stream_k0 R hs]
theorem relay_key (R : Rel m c') (X : Here m x) (s : Sid P A) (b i l : ℕ) (js : List ℕ) :
    c'.actRelay .none (m.proc x) s b i l js = (m.c.actRelay .none x s b i l js).map (m.res x.party) := by
  unfold Ctx.actRelay
  rw [live_proc x R]
  cases hy : m.c.live x s with
  | none => rfl
  | some y =>
  have hj : position x.party s = y.1 := X.position s y (live_joined hy)
  have hh : m.c.honest s y.1 = true := X.honest s y (live_joined hy)
  have hs : m.ok s := X.ok s y (live_joined hy)
  simp only [Option.bind_some, countedHere_proc]
  cases hH : Ctx.countedHere .none x s b i with
  | none => rfl
  | some H =>
  cases s.party i with
  | none => rfl
  | some q =>
  simp only [Option.map_some, Option.bind_some, has_failed, onHeld_key R, complaintOf_proc, Option.isSome_map,
    helpFrom_key R hs (countedHere_b hH), madeTo_proc, Alg.same_atPosition R, Alg.same_cols R, onHd_prev]
  refine ite_map' Iff.rfl fun _ => ?_
  simp only [res, List.map_cons, List.map_nil, toPosition_fact hj hh]
  rfl
def forwarded (x : Proc P A) (s : Sid P A) (b i : ℕ) (js : List ℕ) : List (Leaf P A) :=
  js.filterMap fun h => (x.frame s h (3, none, b, i)).bind fun pay => match pay with
    | .forward _ _ lf => if lf.h = h then some lf else none
    | _ => none
theorem forwarded_proc (s : Sid P A) (b i : ℕ) (js : List ℕ) :
    forwarded (m.proc x) s b i js = (forwarded x s b i js).map fun lf => m.whole (m.c.honest s lf.h) lf := by
  rw [forwarded, forwarded, List.map_filterMap]
  congr 1
  funext h
  rw [frame_proc]
  cases x.frame s h (3, none, b, i) with
  | none => rfl
  | some p =>
  cases p <;> try rfl
  simp only [Option.map_some, Option.bind_some, Mv.pay, whole_h]
  split_ifs with h0
  · simp only [Option.map_some, h0]
  · rfl
theorem actRebuild_eq (c : Ctx K A P) (x : Proc P A) (s : Sid P A) (b i : ℕ) (js : List ℕ) :
    c.actRebuild .none x s b i js = (c.live x s).bind fun y => (Ctx.countedHere .none x s b i).bind fun H =>
      (s.party i).bind fun q =>
        if decide (y.1 ≠ i) && (x.ptsOn s i H).isNone && (c.prevFor .none x s b).isSome &&
            c.leavesOk .none s i H y.1 (forwarded x s b i js) && !(s.members.any fun h => x.madeTo s y.1 h (5, none, b, i)) then
          if c.testHere .none x s i H y.1 (forwarded x s b i js) then
            some { facts := ([.keyed s i H ((c.keyFrom s (forwarded x s b i js)).headD 0), .pts s i H
              ((c.layout s H.prev).map (c.ptFrom s i H y.1 (c.keyFrom s (forwarded x s b i js))
                (c.itemFrom s i H y.1 (forwarded x s b i js))))] ++ []) }
          else some { facts := (.failed s b i q :: (s.members.filter fun h => decide (h ≠ i)).map fun h =>
            toPosition s y.1 h (.complaint i b (forwarded x s b i js))) }
        else none := rfl
theorem rebuild_key (R : Rel m c') (X : Here m x) (s : Sid P A) (b i : ℕ) (js : List ℕ) :
    c'.actRebuild .none (m.proc x) s b i js = (m.c.actRebuild .none x s b i js).map (m.res x.party) := by
  rw [actRebuild_eq, actRebuild_eq, live_proc x R, forwarded_proc]
  generalize forwarded x s b i js = lvs
  cases hy : m.c.live x s with
  | none => rfl
  | some y =>
  have hj : position x.party s = y.1 := X.position s y (live_joined hy)
  have hh : m.c.honest s y.1 = true := X.honest s y (live_joined hy)
  have hs : m.ok s := X.ok s y (live_joined hy)
  simp only [Option.bind_some, countedHere_proc]
  cases Ctx.countedHere .none x s b i with
  | none => rfl
  | some H =>
  cases s.party i with
  | none => rfl
  | some q =>
  obtain ⟨h1, h2⟩ := leavesOk_whole (i := i) (l := y.1) (lvs := lvs) (ex := fun lf => m.c.honest s lf.h) R
    (fun lf _ a b _ g => stays R a b (.inr (.inr ⟨rfl, g⟩))) H
  simp only [Option.map_some, Option.bind_some, h1, ptsOn_proc, prevFor_key R, madeTo_proc, List.append_nil]
  by_cases e : m.c.leavesOk .none s i H y.1 lvs = true
  · obtain ⟨n1, n2, n3⟩ := Alg.leavesOk_names e
    rw [h2 e, testHere_key R hs ⟨n1, n2, n3⟩, Alg.keyFrom_key R n1 n2 n3, Alg.itemFrom_key R,
      Alg.ptFrom_key R hs (Alg.keyFrom_ne _ _ _), Alg.key_k0 s _ i y.1 (Alg.keyFrom_ne _ _ _), Alg.same_layout R]
    split_ifs
    · simp only [Option.map_some, res, List.map_cons, List.map_nil, Mv.fact, hj, onHd_prev]
    · simp only [Option.map_some, res, List.map_cons, List.map_map, List.map_nil, comp_def, toPosition_fact hj hh, Mv.pay]
      rfl
    · rfl
  · simp [e]
theorem dealt_key (R : Rel m c') (X : Here m x) (s : Sid P A) (b : ℕ) (ks : List (List A)) (N : List ℕ) :
    c'.actDeal .none (m.proc x) s b (m.keys s b (position x.party s) ks) N =
      (m.c.actDeal .none x s b ks N).map (m.res x.party) := by
  unfold Ctx.actDeal
  rw [live_proc x R]
  cases hy : m.c.live x s with
  | none => rfl
  | some y =>
  have hj : position x.party s = y.1 := X.position s y (live_joined hy)
  have hh : m.c.honest s y.1 = true := X.honest s y (live_joined hy)
  have hs : m.ok s := X.ok s y (live_joined hy)
  simp only [Option.bind_some, prevFor_key R]
  cases hp : m.c.prevFor .none x s b with
  | none => rfl
  | some prev =>
  have ha : ∀ c : Ctx K A P, c.asDealer .none = c := fun _ => rfl
  have hf : ∀ g : Flag, Faults.none g = false := fun _ => rfl
  have hc : c'.circ = m.c.circ := by rw [R.same]; rfl
  have hb : (m.proc x).has (.fellBack s) = x.has (.fellBack s) := has_fact x (.fellBack s)
  simp only [Option.bind_some, ha, hf, hc, hb, dealtHd_proc, Option.isNone_map, hj, Bool.false_or, Bool.false_and,
    Bool.or_false, Bool.false_eq_true, if_false]
  refine ite_map' ?_ fun e => ?_
  · have : ((m.keys s b y.1 ks).all fun g => decide (g.length = s.f + 1)) = ks.all fun g => decide (g.length = s.f + 1) := by
      rw [Bool.eq_iff_iff]
      simp only [Mv.keys, List.all_eq_true, List.forall_mem_iff_getElem, List.getElem_mapIdx, List.length_mapIdx,
        Alg.key_length]
    rw [this, Mv.keys, List.length_mapIdx]
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at e
    obtain ⟨⟨⟨⟨-, h1⟩, h2⟩, hN⟩, h3⟩ := e
    obtain ⟨r1, r2, r3⟩ := X.committee s y (live_joined hy)
    obtain rfl : b = prev.length + 1 := by have := prevFor_length hp; omega
    have hl : ∀ v, ∀ l ∈ Ctx.strPositions s y.1 N v, l ∈ s.positions := fun v l hl =>
      (List.mem_filter.1 ((strPositions_spec r1 r2 r3 hN v).2 l hl).1).1
    have hB : (m.c.mkHeader s y.1 prev N ks y.2).b = prev.length + 1 := rfl
    have hP : (m.c.mkHeader s y.1 prev N ks y.2).prev = prev := rfl
    simp only [mkHeader_key R hs _ _ _ ⟨h1, h2⟩ hl, Alg.dealPt_key R hs ⟨h1, h2⟩ hl, Alg.same_layout R, res, List.map_append,
      List.map_cons, List.map_nil, List.map_map, Mv.fact, hj, hB, Alg.key_nil, Res.mk.injEq, and_true]
    congr 1
    refine List.map_congr_left fun l hm => ?_
    have hl' : l ∈ s.positions := (List.mem_filter.1 (List.mem_filter.1 hm).1).1
    simp only [comp_apply, Mv.fact, Mv.pay, hj, hB, Alg.mkItem_key R hs ⟨h1, h2⟩ hl hl',
      Alg.keyOf_keys s _ _ ks (mem_positions.1 hl').1]
end DA

theorem deal_key (R : Rel m c') (X : Here m x) (ha : ∀ q b, au' q (onSigned m.leaf b) = au q b) (a) :
    c'.act .none au' (m.proc x) (m.local x.party (.deal a)) = (m.c.act .none au x (.deal a)).map (m.res x.party) := by
  cases a with
  | deal s b ks N => exact dealt_key R X s b ks N
  | good s i H => exact good_key R X s i H
  | state s b left undone => exact state_key R X ha s b left undone
  | ask s b i => exact ask_key R X ha s b i
  | answer s b h => exact answer_key R X ha s b h
  | forward s b i l => exact forward_key R X s b i l
  | rebuild s b i js => exact rebuild_key R X s b i js
  | confirm s b i l => exact confirm_key R X s b i l
  | help s b i => exact help_key R X s b i
  | relay s b i l js => exact relay_key R X s b i l js
  | helped s b i js => exact helped_key R s b i js
end Gyre.Async.Rename
