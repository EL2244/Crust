import MoulinProg.ODef
import MoulinProg.LFacts
import Model.PB.TrLin
/-! The steps after the outputs, as Own, Auth, tests and the next step. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable (o : Ops) (U : Setup)

theorem len_nil {v : E2E.Vec} (h : v.Len (0, 0)) : v = .nil := by
  obtain ⟨p, q⟩ := v
  obtain ⟨a, b⟩ := h
  simp only [List.length_eq_zero_iff] at a b
  subst a b; rfl
theorem word_none {w : Word} (h : wordForm w (0, 0)) : w = .none := by
  cases w <;> first | rfl | exact absurd (congrArg (·.1) h) (by dsimp only; decide) | exact absurd (congrArg (·.1) h.1) (by dsimp only; decide) | exact h.elim
theorem receive_congr {P : SP} {x : RReply} {sum : Bytes} {rc : List Y} {k k' : Common → Y → Spec.Res}
    (h : ∀ th, k { x.x.com with aux := [rc] } th = k' { x.x.com with aux := [rc] } th) :
    receive o U P x sum rc k = receive o U P x sum rc k' := by
  unfold Spec.receive; dsimp only; rw [h]
theorem judge_eq {P : SP} {nm : Tn} {pre : Prop} {ok : Place → Bool} {e : Place → E2E.Vec} {len : Nat × Nat} {bad : Place → Prop} [DecidablePred bad]
    (k : (Place → E2E.Vec) → Spec.Res) (h : ∀ j ∈ (P.at U).G, j ≠ P.i → (ok j = true ↔ ¬ bad j)) :
    onOk P ((P.at U).judge [] nm pre ok e len) k = if ¬ pre then refuse P else
      match (P.at U).G.filter fun j => j ≠ P.i ∧ bad j with
      | j :: _ => refuse P (some j)
      | [] => if FitV (P.at U).f (P.at U).G e len then k e else refuse P := by
  unfold At.judge
  by_cases c : pre
  · rw [if_neg (not_not_intro c), if_neg (not_not_intro c),
      List.filter_congr (q := fun j => decide (j ≠ P.i ∧ bad j)) fun j hj => decide_eq_decide.2 ⟨fun a => ⟨a.1, Classical.not_not.1 fun b =>
        a.2 ⟨(h j hj a.1).2 b, .inl rfl⟩⟩, fun a => ⟨a.1, fun b => (h j hj a.1).1 b.1 a.2⟩⟩]
    generalize List.filter _ _ = l
    cases l with
    | nil => dsimp only; split <;> rfl
    | cons j l => rfl
  · rw [if_pos c, if_pos c]; rfl
theorem echoIn_eq {P : SP} {th : Y} {nm : Tn} {sent : E2E.Vec} {n : Nat × Nat} {key rc : Nat} {y : Got} (k : (Place → E2E.Vec) → Spec.Res)
    (hy : (echoPlan U P n key rc).Fits y) :
    echoIn o U P th nm sent n y.1 k = if ¬ y.1.x.com.ents P.i = sent then refuse P else
      match (P.at U).G.filter fun j => j ≠ P.i ∧ y.1.tags j ≠ tag o P th nm j P.i j (y.1.x.com.ents j) with
      | j :: _ => refuse P (some j)
      | [] => if FitV (P.at U).f (P.at U).G y.1.x.com.ents n then k y.1.x.com.ents else refuse P := by
  obtain ⟨h1, -, h2, -, h3, -⟩ := hy
  have cl : RO.Clean (P.at U).G y.1.x.com := fun j hj => len_nil (by have := (h3 j).1; simpa only [echoPlan, on, if_neg hj] using this)
  have pre : ∀ j ∈ (P.at U).G, (y.1.x.com.ents j).Len n := fun j hj => by have := (h3 j).1; simpa only [echoPlan, on, if_pos hj] using this
  unfold Spec.echoIn At.echo
  rw [if_neg (not_not_intro cl), judge_eq U k (bad := fun j => y.1.tags j ≠ tag o P th nm j P.i j (y.1.x.com.ents j))
    fun j hj hi => by simp [Spec.checks, hj, hi]]
  exact ite_congr (propext (not_congr ⟨fun a => a.2.2.2, fun a => ⟨h1, word_none h2, pre, a⟩⟩)) (fun _ => rfl) fun _ => rfl
theorem spreadIn_eq {P : SP} {th : Y} {nm : Tn} {sent : E2E.Vec} {n : Nat × Nat} {key rc : Nat} {y : Got} (k : (Place → E2E.Vec) → Spec.Res)
    (hy : (spreadPlan U P n key rc).Fits y) (hn : n = (groups (P.at U).f sent.p.length, groups (P.at U).f sent.q.length)) :
    let e := fun j => if j = P.i then syms (P.at U).f sent P.i else y.1.x.prv.sym j
    spreadIn o U P th nm sent y.1 k =
      match (P.at U).G.filter fun j => j ≠ P.i ∧ y.1.tags j ≠ tag o P th nm j P.i j (e j) with
      | j :: _ => refuse P (some j)
      | [] => if FitV (P.at U).f (P.at U).G e n then k e else refuse P := by
  obtain ⟨h1, -, h2, -, h3, -⟩ := hy
  intro e
  have cl : RO.Clean [] y.1.x.com := fun j _ => len_nil (h3 j).1
  have pre : ∀ j ∈ (P.at U).G, j ≠ P.i → (y.1.x.prv.sym j).Len n := fun j hj hi => by
    have := (h3 j).2.2.2.1
    simp only [spreadPlan, on] at this
    rwa [if_pos (List.mem_filter.2 ⟨hj, by simpa using hi⟩)] at this
  subst hn
  unfold Spec.spreadIn At.spread
  rw [if_neg (not_not_intro cl), judge_eq U k (bad := fun j => y.1.tags j ≠ tag o P th nm j P.i j (e j))
    fun j hj hi => by simp [Spec.checks, hj, hi, e], if_neg (not_not_intro ⟨h1, word_none h2, pre⟩)]
  rfl
theorem groups_zero (f : Nat) : groups f 0 = 0 := by unfold groups; exact Nat.div_eq_of_lt (by omega)
theorem fitV_zero (f : Nat) (G : List Place) (e : Place → E2E.Vec) : FitV f G e (0, 0) := ⟨fun _ _ h => by omega, fun _ _ h => by omega⟩

theorem reply_post {P : SP} {rid : Y} {cs : List Common} {px sx kt : Vec} {pl : Plan} {y : Got} (hr : P.rid = some rid)
    (h : Post o U P rid cs px sx kt) (hi : P.i ∈ (P.at U).G) (hp : stepPlan U P = some pl) (hy : pl.Fits y) :
    reply o U P y.1 y.2.1 y.2.2 = receive o U P y.1 y.2.1 y.2.2 fun c th =>
      if ¬ OwnOk U P cs.length y.1 then refuse P else match badTags o U P cs.length y.1 with
        | j :: _ => refuse P (some j)
        | [] => if Tests U P cs y.1 then Next o U P rid cs y.1 c th else refuse P := by
  have hc := h.cs_eq
  have hl := h.len
  have pe0 : ¬ Spreads U P cs.length → postEnts U P cs.length y.1 = y.1.x.com.ents := fun s => funext fun j => if_neg s
  have pe1 : Spreads U P cs.length → postEnts U P cs.length y.1 = fun j => if j = P.i then syms (P.at U).f P.sent P.i else y.1.x.prv.sym j :=
    fun s => funext fun j => if_pos s
  simp only [stepPlan, hr, hc] at hp
  simp only [reply, hr, hc]
  cases hk : P.hd.kind <;> simp only [hk] at hp hl ⊢
  · cases Option.some.inj hp
    clear hp
    unfold keygen
    by_cases c26 : cs.length = 26
    · rw [if_pos (by omega)]
      simp only [c26, Nat.reduceEqDiff, if_false] at hy
      refine receive_congr o U fun th => ?_
      have pe := c26 ▸ pe0 (by simp [Spreads, hk, c26])
      rw [echoIn_eq o U _ hy]
      simp only [OwnOk, badTags, Tests, Next, Spreads, postName, postLen, hk, c26, pe, reduceCtorEq, Nat.reduceEqDiff, false_and, and_false,
        true_and, and_true, false_or, or_false, true_or, or_true, if_true, if_false, not_true, false_imp_iff, true_imp_iff, imp_true_iff, fitV_zero]
      rfl
    rw [if_neg (by omega)]
    refine receive_congr o U fun th => ?_
    dsimp only
    by_cases c22 : cs.length = 22
    · simp only [c22, if_true] at hy
      obtain ⟨h1, -, h2, -, h3, -⟩ := hy
      have pe := c22 ▸ pe0 (by simp [Spreads, hk, c22])
      rw [if_pos c22, if_neg (not_not_intro ⟨h1, word_none h2, fun j _ => len_nil (h3 j).1⟩)]
      simp only [OwnOk, badTags, Tests, Next, Spreads, postName, postLen, hk, c22, pe, reduceCtorEq, Nat.reduceEqDiff, false_and, and_false,
        true_and, and_true, false_or, or_false, true_or, or_true, if_true, if_false, not_true, false_imp_iff, true_imp_iff, imp_true_iff, fitV_zero]
    by_cases c23 : cs.length = 23
    · simp only [c23, Nat.reduceEqDiff, if_false, if_true] at hy
      have pe := c23 ▸ pe0 (by simp [Spreads, hk, c23])
      rw [if_neg c22, if_pos c23, echoIn_eq o U _ hy]
      simp only [OwnOk, badTags, Tests, Next, Spreads, postName, postLen, hk, c23, pe, reduceCtorEq, Nat.reduceEqDiff, false_and, and_false,
        true_and, and_true, false_or, or_false, true_or, or_true, if_true, if_false, not_true, false_imp_iff, true_imp_iff, imp_true_iff, fitV_zero, tieRows]
    by_cases c24 : cs.length = 24
    · simp only [c24, Nat.reduceEqDiff, if_false, if_true] at hy
      have s := h.sent.1 hk c24
      have pe := c24 ▸ pe1 (.inl ⟨hk, c24⟩)
      rw [if_neg c22, if_neg c23, if_pos c24, spreadIn_eq o U _ hy (by rw [s.1, s.2, groups_zero])]
      simp only [OwnOk, badTags, Tests, Next, Spreads, postName, postLen, hk, c24, pe, reduceCtorEq, Nat.reduceEqDiff, false_and, and_false,
        true_and, and_true, false_or, or_false, true_or, or_true, if_true, if_false, not_true, false_imp_iff, true_imp_iff, imp_true_iff, fitV_zero]
    have c25 : cs.length = 25 := by omega
    simp only [c25, Nat.reduceEqDiff, if_false, if_true] at hy
    have pe := c25 ▸ pe0 (by simp [Spreads, hk, c25])
    rw [if_neg c22, if_neg c23, if_neg c24, echoIn_eq o U _ hy]
    simp only [OwnOk, badTags, Tests, Next, Spreads, postName, postLen, hk, c25, pe, reduceCtorEq, Nat.reduceEqDiff, false_and, and_false,
        true_and, and_true, false_or, or_false, true_or, or_true, if_true, if_false, not_true, false_imp_iff, true_imp_iff, imp_true_iff, fitV_zero, opened, sdOf]
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    split
    · rfl
    · split
      · next a =>
        split
        · next b => rw [if_neg fun c => b c.2]
        · next b => rw [if_pos ⟨a, Classical.not_not.1 b⟩]
      · next a => rw [if_neg fun b => a b.1]
  · unfold batch
    rw [if_neg (by omega)]
    refine receive_congr o U fun th => ?_
    dsimp only
    by_cases c7 : cs.length = (U.par P.hd).k + 7
    · rw [if_pos c7] at hp
      cases Option.some.inj hp
      have s := h.sent.2 hk c7
      have pe := c7 ▸ pe1 (.inr ⟨hk, c7⟩)
      rw [if_pos c7, spreadIn_eq o U _ hy (by rw [s.1, s.2])]
      simp only [OwnOk, badTags, Tests, Next, Spreads, postName, postLen, hk, c7, pe, reduceCtorEq, Nat.reduceEqDiff, false_and, and_false,
        true_and, and_true, false_or, or_false, true_or, or_true, if_true, if_false, not_true, false_imp_iff, true_imp_iff, imp_true_iff, fitV_zero]
    · rw [if_neg c7, if_pos (by omega)] at hp
      cases Option.some.inj hp
      have pe := pe0 (by simp [Spreads, hk, c7])
      rw [if_neg c7, echoIn_eq o U _ hy]
      simp only [OwnOk, badTags, Tests, Next, Spreads, postName, postLen, hk, c7, pe, reduceCtorEq, Nat.reduceEqDiff, false_and, and_false,
        true_and, and_true, false_or, or_false, true_or, or_true, if_true, if_false, not_true, false_imp_iff, true_imp_iff, imp_true_iff, fitV_zero]
  · cases Option.some.inj hp
    refine receive_congr o U fun th => ?_
    have pe := pe0 (by simp [Spreads, hk])
    rw [echoIn_eq o U _ hy]
    simp only [OwnOk, badTags, Tests, Next, Spreads, postName, postLen, hk, hc, pe, reduceCtorEq, Nat.reduceEqDiff, false_and, and_false,
        true_and, and_true, false_or, or_false, true_or, or_true, if_true, if_false, not_true, false_imp_iff, true_imp_iff, imp_true_iff, fitV_zero]
    rfl
theorem k_plain {R : Par} (hk : R.kind = .batch) : R.k = if R.kap = 0 then 9 else 10 := by
  unfold Par.k Par.lens Par.pk
  by_cases c : R.kap = 0 <;> simp [c, hk]
theorem rowOf_append {F : Type} [Lean.Grind.Field F] (ns : List Nat) (xs ys : List (Nat → F)) (h : ns.length ≤ xs.length) :
    Pg.rowOf ns (xs ++ ys) = Pg.rowOf ns xs := by
  induction ns generalizing xs with
  | nil => funext t; cases xs <;> cases ys <;> rfl
  | cons n ns ih =>
    cases xs with
    | nil => simp at h
    | cons x xs => funext t; simp only [List.cons_append, Pg.rowOf]; rw [ih xs (by simpa using h)]
theorem getD_append {cs : List Common} (c : Common) {n : Nat} (h : n < cs.length) : (cs ++ [c]).getD n .nil = cs.getD n .nil := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem stable {R : Par} {cs : List Common} (hk : R.kind = .batch) (hl : R.k + 7 ≤ cs.length) (c : Common) :
    R.cand (cs ++ [c]) = R.cand cs ∧ ∀ A, wpub A R (cs ++ [c]) = wpub A R cs := by
  have k9 : 9 ≤ R.k := by rw [k_plain hk]; split <;> omega
  refine ⟨?_, fun A => ?_⟩
  · funext a
    unfold Par.cand Par.candP Par.opened
    rw [getD_append c (by omega)]
  · funext a m
    unfold wpub
    rw [getD_append c (by omega)]
/-- Later common parts change neither the candidates nor w^pub. -/
theorem Kept.append {R : Par} {k : Key} {cs : List Common} {px : Vec} (hk : R.kind = .batch) (hl : R.k + 7 ≤ cs.length) (h : Kept o R k cs px)
    (c : Common) : Kept o R k (cs ++ [c]) px := by
  obtain ⟨a, b⟩ := stable hk hl c
  refine ⟨fun e => ?_, fun e => absurd (hk.symm.trans e) (by decide)⟩
  rw [a, b]; exact h.1 e
theorem wd_moved {p : Nat} [FermatPrime p] {s : Nat} {a b : Vec} {u o n : Nat} {f : Nat → Zp p} (h : Wd s a o n f) (hs : u + o + s * n ≤ b.size)
    (e : ∀ k, o ≤ k → k < o + s * n → rd b (u + k) = rd a k) : Wd s b (u + o) n f := by
  refine ⟨hs, fun i hi => ?_⟩
  rw [← h.2 i hi]
  have hi' : s * i + s ≤ s * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  refine le_same fun k hk => ?_
  rw [getD_toList, getD_toList, show u + o + s * i + k = u + (o + s * i + k) by omega, e _ (by omega) (by omega)]
end Threshold.JPf
