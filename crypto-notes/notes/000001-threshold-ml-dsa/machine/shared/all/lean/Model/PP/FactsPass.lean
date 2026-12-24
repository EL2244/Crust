import Model.PP.Defs
import Model.PE.Facts
set_option linter.unusedSectionVars false
namespace E2E.PP
open Lean.Grind MM Fields Classical
open E2E.PE (mach Inv Le Case NoPass step_case mem_hon upd_eq emit_tr emit_join disclose_frozen inv_st st_le step_le take_prefix)
attribute [local irreducible] Par.sendP Par.testP view Par.task Par.onS Par.onW Par.onQ
variable {R : Par} {ω : Om} {t : RunSt}

theorem not_reshare (k : R.pk) : R.kind ≠ .reshare := by rw [k.1]; decide
theorem k_eq (k : R.pk) : R.k = 10 := by simp [Par.k, k]
theorem stop_S (k : R.pk) {i : Id} (hi : i ∈ R.S) : R.stop i = 17 := by simp [Par.stop, not_reshare k, hi, k_eq k]
theorem stop_N (k : R.pk) {i : Id} (hi : i ∉ R.S) : R.stop i = 16 := by simp [Par.stop, not_reshare k, hi, k, k_eq k]
theorem keeps_iff (k : R.pk) (i : Id) : R.keeps i ↔ i ∈ R.S := by simp [Par.keeps, not_reshare k, k]
theorem send_eq (k : R.pk) (v key i tr) : R.send v key i tr = R.sendP v i tr := by simp [Par.send, not_reshare k, k]
theorem test_eq (k : R.pk) (cs c) : R.test cs c = R.testP cs c := by simp [Par.test, not_reshare k, k]
theorem lst_eq (k : R.pk) (r : Nat) : R.lst r = R.lstP r := by simp [Par.lst, k]
theorem form_eq (k : R.pk) (i r x) : R.Form i r x = R.FormP i r x := by simp [Par.Form, k]
theorem conv_eq (k : R.pk) (v i o) : R.conv v i o = .nil := by simp [Par.conv, k.1]
theorem cand_eq (_ : R.pk) (cs : List Common) : R.cand cs = R.candP cs := rfl
theorem outAt_eq (k : R.pk) (ω t cs j) : R.outAt ω t cs j = R.outP cs (atW R ω t j) (atQ R ω t j) := by
  unfold Par.outAt atW atQ; simp only [k.1]
theorem out_eq (k : R.pk) (v i tr) : R.out v i tr =
    (R.outP (tr.map (·.com)) (R.onW v i tr) (R.onQ v i tr)).add (R.priv v i) := by
  unfold Par.out; simp only [k.1]
theorem viewAt_eq {i : Id} {J : Join} (e : t.join i = some J) (ω : Om) : R.viewAt ω t i = view R.C ω i J := by
  simp [Par.viewAt, e]
theorem S_sub : R.S ⊆ R.places := fun _ x => List.mem_append_left _ x
theorem D_subS (k : R.pk) : R.D ⊆ R.S := by
  unfold Par.D; rw [if_neg (not_reshare k)]; exact fun _ x => List.mem_of_mem_take x
theorem hon_places {i : Id} (hi : i ∈ R.hon R.S) : i ∈ R.hon R.places := mem_hon.2 ⟨S_sub (mem_hon.1 hi).1, (mem_hon.1 hi).2⟩
theorem lst_snd (k : R.pk) {r : Nat} {L : Lst} (e : R.lst r = some L) : L.snd ⊆ R.places := by
  have : R.D ⊆ R.places := fun _ x => S_sub (D_subS k x)
  rw [lst_eq k] at e; unfold Par.lstP at e
  repeat' split at e
  all_goals cases e
  all_goals first | exact this | exact fun _ x => x

theorem getD_take (cs : List Common) {r m : Nat} (h : r < m) : (cs.take m).getD r .nil = cs.getD r .nil := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, if_true]
theorem pDraw_take (R : Par) (cs : List Common) {m : Nat} (hm : 2 ≤ m) : R.pDraw (cs.take m) = R.pDraw cs := by
  unfold Par.pDraw; rw [getD_take cs (by omega)]
theorem live_take (R : Par) (cs : List Common) {m : Nat} (hm : 2 ≤ m) : R.live (cs.take m) = R.live cs := by
  funext a; unfold Par.live; rw [pDraw_take R cs hm]
theorem opened_take (R : Par) (cs : List Common) {m : Nat} (hm : 10 ≤ m) : R.opened (cs.take m) = R.opened cs := by
  funext j h; unfold Par.opened; rw [getD_take cs (by omega)]
theorem uSum_take (cs : List Common) {m : Nat} (hm : 6 ≤ m) : Par.uSum (cs.take m) = Par.uSum cs := by
  funext x; unfold Par.uSum; rw [getD_take cs (by omega)]
theorem pCoin_take (R : Par) (cs : List Common) {r m : Nat} (hm : r < m) (e : Nat) : R.pCoin (cs.take m) r e = R.pCoin cs r e := by
  unfold Par.pCoin; rw [getD_take cs hm]
theorem pCoinQ_take (R : Par) (cs : List Common) {m : Nat} (hm : 11 ≤ m) : R.pCoinQ (cs.take m) = R.pCoinQ cs := by
  unfold Par.pCoinQ; rw [getD_take cs (by omega)]
theorem lay_take (R : Par) (cs : List Common) {m : Nat} (hm : 15 ≤ m) : R.lay (cs.take m) = R.lay cs := by
  unfold Par.lay
  rw [live_take R cs (by omega), opened_take R cs (by omega), uSum_take cs (by omega), pCoin_take R cs (r := 10) (by omega),
    pCoin_take R cs (r := 10) (by omega), pCoin_take R cs (r := 12) (by omega), pCoin_take R cs (r := 14) (by omega),
    getD_take cs (r := 11) (by omega), getD_take cs (r := 13) (by omega)]
theorem candP_take (R : Par) (cs : List Common) {m : Nat} (hm : 10 ≤ m) : R.candP (cs.take m) = R.candP cs := by
  funext a; unfold Par.candP; rw [opened_take R cs hm]
theorem outP_take (R : Par) (cs : List Common) {m : Nat} (hm : 15 ≤ m) (b u) : R.outP (cs.take m) b u = R.outP cs b u := by
  unfold Par.outP
  rw [lay_take R cs hm, candP_take R cs (by omega), uSum_take cs (by omega), live_take R cs (by omega)]

theorem Inv.tr_hon (hi : Inv R ω t) {j : Id} (e : t.tr j ≠ []) : j ∈ R.hon R.places ∧ ∃ J, t.join j = some J := by
  cases z : t.join j with
  | none => exact absurd (hi.nil j z) e
  | some J => exact ⟨mem_hon.2 (hi.hon j J z), J, rfl⟩
theorem echo_all (k : R.pk) (hi : Inv R ω t) {j : Id} (hj : j ∈ R.S) {r : Nat} {nm len}
    (hl : R.lstP r = some ⟨some nm, R.places, R.S, len⟩) (e : r < (t.tr j).length) :
    ∀ i ∈ R.hon R.places, (∃ J, t.join i = some J) ∧ r ≤ (t.tr i).length ∧
      ((t.tr i).map (·.com)).take r = ((t.tr j).map (·.com)).take r := fun i hS => by
  obtain ⟨_, J, a⟩ := Inv.tr_hon hi (j := j) (by intro z; rw [z] at e; cases e)
  by_cases z : i = j
  · subst z; exact ⟨⟨J, a⟩, by omega, rfl⟩
  · have t3 := (hi.took j J r _ a (List.getElem?_eq_getElem e)).2.2.1
    have tl : ((t.tr j).take r).length = r := by simp; omega
    unfold Par.falseTags at t3
    rw [tl, lst_eq k, hl] at t3
    simp only [hj, if_true, List.filter_eq_nil_iff, decide_eq_true_eq] at t3
    have v := Classical.not_not.1 fun n => t3 i (mem_hon.1 hS).1 ⟨z, n⟩
    rcases v.2 with w | w
    · rw [(mem_hon.1 hS).2] at w; cases w
    · obtain ⟨J', r', b1, b2, b3, _⟩ := hi.tag _ w.2
      simp only at b1 b2 b3
      have : r' = r := by have := congrArg List.length b3; simp only [List.length_map, tl, List.length_take] at this; omega
      subst this
      exact ⟨⟨J', b1⟩, b2, by rw [← List.map_take, ← List.map_take, b3]⟩
theorem held_all (k : R.pk) (hi : Inv R ω t) {j : Id} (hj : j ∈ R.S) (e : 10 ≤ (t.tr j).length) :
    ∀ i ∈ R.hon R.places, (∃ J, t.join i = some J) ∧ 9 ≤ (t.tr i).length ∧
      ((t.tr i).map (·.com)).take 9 = ((t.tr j).map (·.com)).take 9 := echo_all k hi hj (r := 9) rfl e

theorem pass_shape (k : R.pk) {x : RunIn} {o cs first} (e : (R.step ω t x).1 = .pass o cs first) :
    ∃ i y J, x = .reply i y ∧ t.join i = some J ∧ (t.tr i).length = 16 ∧ i ∈ R.S ∧
      (R.step ω t x).2 = { t with tr := E2E.upd t.tr i (t.tr i ++ [y]) } ∧ cs = (t.tr i ++ [y]).map (·.com) ∧
      o = (R.outAt ω (R.step ω t x).2 (cs.take 16) i).add (R.priv (R.viewAt ω (R.step ω t x).2 i) i) ∧ first = .nil := by
  have c := step_case R ω t x
  generalize R.step ω t x = r at c e
  cases c with
  | idle => cases e
  | drop _ _ _ z => rcases z with rfl | ⟨_, rfl⟩ <;> cases e
  | «show» => cases e
  | peek => cases e
  | join i =>
    unfold Par.emit at e; split at e
    · rename_i z; rw [stop_S k ((keeps_iff k i).1 z.2)] at z; simp at z
    · cases e
  | take i y J a =>
    unfold Par.emit at e ⊢; split at e
    · rename_i z; rw [if_pos z]
      have iS := (keeps_iff k i).1 z.2
      rw [stop_S k iS] at z
      cases e
      have v : R.viewAt ω { t with tr := E2E.upd t.tr i (t.tr i ++ [y]) } i = view R.C ω i J := viewAt_eq (by exact a) ω
      refine ⟨i, y, J, rfl, a, by simpa using z.1, iS, rfl, rfl, ?_, conv_eq k _ _ _⟩
      rw [outAt_eq k, outP_take R _ (by omega), out_eq k]
      unfold atW atQ
      rw [v]; simp only [upd_eq]
    · cases e

theorem first_pass (k : R.pk) (hi : Inv R ω t) {x : RunIn} {o cs first} (e : (R.step ω t x).1 = .pass o cs first) :
    Struct R (R.step ω t x).2 (cs.take 16) ∧ Owned R ω (R.step ω t x).2 (cs.take 16) ∧ Par.actor x ∈ R.hon R.S := by
  obtain ⟨i, y, J, rfl, a1, a2, iS0, a3, a4, _⟩ := pass_shape k e
  have hv := hi.step (.reply i y)
  generalize (R.step ω t (.reply i y)).2 = u at a3 hv
  have uj : u.join i = some J := by rw [a3]; exact a1
  have ut : u.tr i = t.tr i ++ [y] := by rw [a3]; exact upd_eq _ _ _
  have iS : i ∈ R.hon R.S := mem_hon.2 ⟨iS0, (hi.hon i J a1).2⟩
  have cl : (cs.take 16).length = 16 := by rw [a4]; simp; omega
  have all : ∀ j ∈ R.hon R.places, (∃ J, u.join j = some J) ∧ ((u.tr j).map (·.com)).take 16 = cs.take 16 := fun j hj => by
    have := echo_all k hv iS0 (r := 16) rfl (by rw [ut]; simp; omega) j hj
    exact ⟨this.1, by rw [this.2.2, a4, ut]⟩
  have at' : ∀ j ∈ R.hon R.places, ∀ r, r < 16 → ∃ z, (u.tr j)[r]? = some z ∧ (cs.take 16).getD r .nil = z.com ∧
      (cs.take 16).take r = ((u.tr j).take r).map (·.com) ∧ ((u.tr j).take r).length = r := fun j hj r hr => by
    have q := (all j hj).2
    have l : 16 ≤ (u.tr j).length := by have := congrArg List.length q; rw [cl] at this; simp at this; omega
    refine ⟨(u.tr j)[r], List.getElem?_eq_getElem _, ?_, ?_, by simp; omega⟩
    · rw [← q]; simp [List.getD_eq_getElem?_getD, hr, List.getElem?_eq_getElem (show r < (u.tr j).length by omega)]
    · rw [← q, List.take_take, List.map_take, Nat.min_eq_left (by omega)]
  refine ⟨⟨cl, fun j hj => (all j hj).1, fun j hj => (all j hj).2, fun r hr => ?_⟩, fun r L hr hL j hj => ?_, iS⟩
  · obtain ⟨z, b1, b2, b3, _⟩ := at' i (hon_places iS) r hr
    obtain ⟨d1, _, _, d4⟩ := hv.took i J r z uj b1
    rw [form_eq k] at d1
    rw [b2, b3, ← test_eq k]; exact ⟨d4, d1.2.1, d1.1⟩
  · have hj' : j ∈ R.hon R.places := mem_hon.2 ⟨lst_snd k hL (mem_hon.1 hj).1, (mem_hon.1 hj).2⟩
    obtain ⟨z, b1, b2, _, b4⟩ := at' j hj' r hr
    obtain ⟨J', e'⟩ := (all j hj').1
    rw [b2, viewAt_eq e', ← send_eq k _ J'.key]
    exact (hv.took j J' r z e' b1).2.1 L (by rw [b4]; exact hL) (mem_hon.1 hj).1

theorem Struct.long {c0 : List Common} (s : Struct R t c0) {j : Id} (hj : j ∈ R.hon R.places) : 16 ≤ (t.tr j).length := by
  have := congrArg List.length (s.coms j hj); rw [s.len] at this; simp at this; omega

theorem no_disclose (k : R.pk) {ω₀ : Om} (hi : Inv R ω₀ t) {u : RunSt} {c0} (s : Struct R u c0) {x : RunIn}
    (le : Le (R.step ω t x).2 u ∨ Le u t) (v : View) : (R.step ω t x).1 ≠ .disclose v := fun e => by
  have := k_eq k
  rcases le with le | le
  · obtain ⟨i, J, _, a, b, c⟩ := disclose_frozen e le
    have := s.long (mem_hon.2 (hi.hon i J a))
    rw [b] at this; omega
  · obtain ⟨i, J, _, a, _, c⟩ := disclose_frozen e (.refl _)
    have := s.long (mem_hon.2 (hi.hon i J a))
    have := (le.tr i).length_le; omega

theorem noPass_step (k : R.pk) (n : NoPass R t) {x : RunIn} (e : ∀ o cs f, (R.step ω t x).1 ≠ .pass o cs f) :
    NoPass R (R.step ω t x).2 := by
  have c := step_case R ω t x
  have hk := k_eq k
  generalize R.step ω t x = r at c e
  cases c with
  | idle => exact n
  | drop => exact n
  | «show» => exact n
  | peek => exact n
  | join i => intro j; rw [emit_tr]; simp only [E2E.upd]; split; simp; exact n j
  | take i y J _ _ hl =>
    intro j; rw [emit_tr]; simp only [E2E.upd]; split
    · by_cases iS : i ∈ R.S
      · rw [stop_S k iS] at hl
        refine Nat.lt_of_le_of_ne (by simp; omega) fun z => ?_
        unfold Par.emit at e; rw [if_pos ⟨by rw [stop_S k iS]; omega, (keeps_iff k i).2 iS⟩] at e
        exact e _ _ _ rfl
      · rw [stop_N k iS] at hl; simp; omega
    · exact n j

theorem pass_len (k : R.pk) {x : RunIn} {o cs first} (e : (R.step ω t x).1 = .pass o cs first) :
    ((R.step ω t x).2.tr (Par.actor x)).length = 17 := by
  obtain ⟨i, y, J, rfl, _, a2, _, a3, _⟩ := pass_shape k e
  rw [a3]; simp only [Par.actor, upd_eq]; simp; omega

theorem headD_take {α : Type} (l : List α) (d : α) {m : Nat} (hm : 1 ≤ m) : (l.take m).headD d = l.headD d := by
  cases l <;> cases m <;> simp_all
theorem trD_take (tr : List Reply) {r m : Nat} (h : r < m) : (tr.take m).getD r .nil = tr.getD r .nil := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, if_true]
theorem onW_take (R : Par) (v i) (tr : List Reply) {m : Nat} (hm : 5 ≤ m) : R.onW v i (tr.take m) = R.onW v i tr := by
  funext n; unfold Par.onW; rw [headD_take _ _ (by omega), trD_take tr (by omega)]
theorem onQ_take (R : Par) (v i) (tr : List Reply) {m : Nat} (hm : 1 ≤ m) : R.onQ v i (tr.take m) = R.onQ v i tr := by
  funext n; unfold Par.onQ; rw [headD_take _ _ hm]
theorem onS_take (R : Par) (v i) (tr : List Reply) {m : Nat} (hm : 9 ≤ m) : R.onS v i (tr.take m) = R.onS v i tr := by
  funext n; unfold Par.onS; rw [headD_take _ _ (by omega)]
  have : ((List.range 8).flatMap fun r => returned R.places (R.toS (r + 3)) R.f ((tr.take m).getD (r + 1) .nil).prv.gS i)
      = (List.range 8).flatMap fun r => returned R.places (R.toS (r + 3)) R.f (tr.getD (r + 1) .nil).prv.gS i := by
    rw [List.flatMap_def, List.flatMap_def]; congr 1
    exact List.map_congr_left fun r hr => by rw [trD_take tr (by have := List.mem_range.1 hr; omega)]
  rw [this]

end E2E.PP
