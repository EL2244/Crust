import Model.PE.OutK
import Model.PE.Facts
import Model.PE.Plain
set_option linter.unusedSectionVars false
namespace E2E.PE
open Lean.Grind MM MM.Pg Fields Classical
attribute [local irreducible] keygen keygenShape Par.sendKB Par.conv Par.testKB view
variable {R : Par} {ω : Om} {t : RunSt}

theorem stop_eq [Plain R] (k : R.kind ≠ .reshare) (i : Id) : R.stop i = R.k + 7 := by simp [stop_plain R, k]
theorem send_eq [Plain R] (k : R.kind ≠ .reshare) (v key i tr) : R.send v key i tr = R.sendKB v i tr := by simp [send_plain R, k]
theorem test_eq [Plain R] (k : R.kind ≠ .reshare) (cs c) : R.test cs c = R.testKB cs c := by simp [test_plain R, k]
theorem places_eq (h : R.Ok) [Plain R] (k : R.kind ≠ .reshare) : R.places = R.S := by simp [Par.places, N_plain R h k]
theorem viewAt_eq {i : Id} {J : Join} (e : t.join i = some J) (ω : Om) : R.viewAt ω t i = view R.C ω i J := by
  simp [Par.viewAt, e]
theorem lst_snd (h : R.Ok) [Plain R] (k : R.kind ≠ .reshare) {r : Nat} {L : Lst} (e : R.lst r = some L) : L.snd ⊆ R.S := by
  have := D_sub h; have p := places_eq h k
  unfold Par.lst at e; simp only [k, npk R, if_false] at e
  repeat' split at e
  all_goals cases e
  all_goals first | exact this | exact fun _ x => x | (rw [p]; exact fun _ x => x)
theorem k_pos (R : Par) : 1 ≤ R.k := by unfold Par.k; split <;> omega
theorem lst_locked [Plain R] (k : R.kind ≠ .reshare) : R.lst (R.k + 6) = some ⟨some .locked, R.S, R.S, fun _ => (0, 0)⟩ := by
  unfold Par.lst; simp [k, npk R]

theorem rowOf_take {F : Type} [Field F] (ns : List Nat) (xs : List (Nat → F)) {m : Nat} (hm : ns.length ≤ m) :
    rowOf ns (xs.take m) = rowOf ns xs := by
  induction ns generalizing xs m with
  | nil => funext t; cases xs.take m <;> cases xs <;> rfl
  | cons n ns ih =>
    cases m with
    | zero => simp at hm
    | succ m => cases xs with
      | nil => rfl
      | cons x xs => funext t; simp only [List.take_succ_cons, rowOf, ih xs (m := m) (by simpa using hm)]
theorem zp_takeF (R : Par) [Plain R] (cs : List Common) {m : Nat} (hm : R.k ≤ m) : R.zp (cs.take m) = R.zp cs := by
  rw [k_plain R] at hm; unfold Par.zp
  rw [List.drop_take, List.map_take, rowOf_take _ _ (by omega)]
theorem outOn_take (R : Par) [Plain R] (cs : List Common) {m : Nat} (hm : R.k + 1 ≤ m) (s u) : outOn R (cs.take m) s u = outOn R cs s u := by
  unfold outOn
  rw [outK_congr (zp_takeF R cs (by omega)) rfl]
theorem outAt_eq (R : Par) [Plain R] (ω t cs j) : R.outAt ω t cs j = outOn R cs (shAtP R ω t j) (shAtQ R ω t j) :=
  outAt_plain R ω t cs j

theorem pass_shape [Plain R] (k : R.kind ≠ .reshare) {x : RunIn} {o cs first} (e : (R.step ω t x).1 = .pass o cs first) :
    ∃ i y J, x = .reply i y ∧ t.join i = some J ∧ (t.tr i).length = R.k + 6 ∧
      (R.step ω t x).2 = { t with tr := E2E.upd t.tr i (t.tr i ++ [y]) } ∧ cs = (t.tr i ++ [y]).map (·.com) ∧
      o = (R.outAt ω (R.step ω t x).2 (cs.take (R.k + 6)) i).add (R.priv (R.viewAt ω (R.step ω t x).2 i) i) ∧
      first = R.conv (R.viewAt ω (R.step ω t x).2 i) i (R.outAt ω (R.step ω t x).2 (cs.take (R.k + 6)) i) := by
  have c := step_case R ω t x
  generalize R.step ω t x = r at c e
  cases c with
  | idle => cases e
  | peek => cases e
  | drop _ _ _ z => rcases z with rfl | ⟨_, rfl⟩ <;> cases e
  | «show» => cases e
  | join i =>
    unfold Par.emit at e; split at e
    · rename_i z; rw [stop_eq k] at z; simp at z
    · cases e
  | take i y J a =>
    unfold Par.emit at e ⊢; split at e
    · rename_i z; rw [if_pos z]; rw [stop_eq k] at z
      cases e
      have v : R.viewAt ω { t with tr := E2E.upd t.tr i (t.tr i ++ [y]) } i = view R.C ω i J := viewAt_eq (by exact a) ω
      have o : R.out (view R.C ω i J) i (t.tr i ++ [y]) = (R.outAt ω { t with tr := E2E.upd t.tr i (t.tr i ++ [y]) }
          (((t.tr i ++ [y]).map (·.com)).take (R.k + 6)) i).add (R.priv (view R.C ω i J) i) := by
        rw [outAt_eq, outOn_take R _ (by omega)]
        rw [out_plain R]; unfold shAtP shAtQ outOn
        rw [v]; simp only [upd_eq]
      exact ⟨i, y, J, rfl, a, by simpa using z.1, rfl, rfl, by rw [v]; exact o, by rw [v, o, conv_priv]⟩
    · cases e

theorem first_pass (h : R.Ok) [Plain R] (k : R.kind ≠ .reshare) (hi : Inv R ω t) {x : RunIn} {o cs first}
    (e : (R.step ω t x).1 = .pass o cs first) :
    Struct R (R.step ω t x).2 (cs.take (R.k + 6)) ∧ Owned R ω (R.step ω t x).2 (cs.take (R.k + 6)) ∧ Par.actor x ∈ R.hon R.S := by
  obtain ⟨i, y, J, rfl, a1, a2, a3, a4, _⟩ := pass_shape k e
  have hv := hi.step (.reply i y)
  generalize (R.step ω t (.reply i y)).2 = u at a3 hv
  have uj : u.join i = some J := by rw [a3]; exact a1
  have ut : u.tr i = t.tr i ++ [y] := by rw [a3]; exact upd_eq _ _ _
  have iS : i ∈ R.hon R.S := mem_hon.2 ⟨places_eq h k ▸ (hi.hon i J a1).1, (hi.hon i J a1).2⟩
  have c0 : cs.take (R.k + 6) = ((u.tr i).take (R.k + 6)).map (·.com) := by rw [a4, ut, List.map_take]
  have cl : (cs.take (R.k + 6)).length = R.k + 6 := by rw [a4]; simp; omega
  have all : ∀ j ∈ R.hon R.S, (∃ J, u.join j = some J) ∧ ((u.tr j).map (·.com)).take (R.k + 6) = cs.take (R.k + 6) := fun j hj => by
    by_cases z : j = i
    · subst z; exact ⟨⟨J, uj⟩, by rw [c0, List.map_take]⟩
    · have t3 := (hv.took i J (R.k + 6) y uj (by rw [ut, ← a2]; simp)).2.2.1
      have tl : ((u.tr i).take (R.k + 6)).length = R.k + 6 := by rw [ut]; simp; omega
      unfold Par.falseTags at t3
      rw [tl, lst_locked k] at t3
      simp only [(mem_hon.1 iS).1, if_true, List.filter_eq_nil_iff, decide_eq_true_eq] at t3
      have v := Classical.not_not.1 fun n => t3 j (mem_hon.1 hj).1 ⟨z, n⟩
      rcases v.2 with w | w
      · rw [(mem_hon.1 hj).2] at w; cases w
      · obtain ⟨J', r, b1, b2, b3, _⟩ := hv.tag _ w.2
        simp only at b1 b2 b3
        have : r = R.k + 6 := by have := congrArg List.length b3; simp only [List.length_map, tl, List.length_take] at this; omega
        subst this
        exact ⟨⟨J', b1⟩, by rw [c0, b3, List.map_take]⟩
  have at' : ∀ j ∈ R.hon R.S, ∀ r, r < R.k + 6 → ∃ z, (u.tr j)[r]? = some z ∧ (cs.take (R.k + 6)).getD r .nil = z.com ∧
      (cs.take (R.k + 6)).take r = ((u.tr j).take r).map (·.com) ∧ ((u.tr j).take r).length = r := fun j hj r hr => by
    have q := (all j hj).2
    have l : R.k + 6 ≤ (u.tr j).length := by have := congrArg List.length q; rw [cl] at this; simp at this; omega
    refine ⟨(u.tr j)[r], List.getElem?_eq_getElem _, ?_, ?_, by simp; omega⟩
    · rw [← q]; simp [List.getD_eq_getElem?_getD, hr, List.getElem?_eq_getElem (show r < (u.tr j).length by omega)]
    · rw [← q, List.take_take, List.map_take, Nat.min_eq_left (by omega)]
  refine ⟨⟨cl, fun j hj => (all j hj).1, fun j hj => (all j hj).2, fun r hr => ?_⟩, fun r L hr hL j hj => ?_, iS⟩
  · obtain ⟨z, b1, b2, b3, _⟩ := at' i iS r hr
    obtain ⟨d1, _, _, d4⟩ := hv.took i J r z uj b1
    rw [b2, b3, ← test_eq k]; rw [form_plain R] at d1; exact ⟨d4, d1.2.1, d1.1⟩
  · have hj' : j ∈ R.hon R.S := mem_hon.2 ⟨lst_snd h k hL (mem_hon.1 hj).1, (mem_hon.1 hj).2⟩
    obtain ⟨z, b1, b2, _, b4⟩ := at' j hj' r hr
    obtain ⟨J', e'⟩ := (all j hj').1
    rw [b2, viewAt_eq e', ← send_eq k _ J'.key]
    exact (hv.took j J' r z e' b1).2.1 L (by rw [b4]; exact hL) (mem_hon.1 hj).1

theorem Struct.long {c0 : List Common} (s : Struct R t c0) {j : Id} (hj : j ∈ R.hon R.S) : R.k + 6 ≤ (t.tr j).length := by
  have := congrArg List.length (s.coms j hj); rw [s.len] at this; simp at this; omega

theorem no_disclose (h : R.Ok) [Plain R] (k : R.kind ≠ .reshare) {ω₀ : Om} (hi : Inv R ω₀ t) {u : RunSt} {c0} (s : Struct R u c0) {x : RunIn}
    (le : Le (R.step ω t x).2 u ∨ Le u t) (v : View) : (R.step ω t x).1 ≠ .disclose v := fun e => by
  rcases le with le | le
  · obtain ⟨i, J, _, a, b, c⟩ := disclose_frozen e le
    have := s.long (mem_hon.2 ⟨places_eq h k ▸ (hi.hon i J a).1, (hi.hon i J a).2⟩)
    rw [b] at this; omega
  · obtain ⟨i, J, _, a, _, c⟩ := disclose_frozen e (.refl _)
    have := s.long (mem_hon.2 ⟨places_eq h k ▸ (hi.hon i J a).1, (hi.hon i J a).2⟩)
    have := (le.tr i).length_le; omega

theorem NoPass.step [Plain R] (k : R.kind ≠ .reshare) (n : NoPass R t) {x : RunIn} (e : ∀ o cs f, (R.step ω t x).1 ≠ .pass o cs f) :
    NoPass R (R.step ω t x).2 := by
  have c := step_case R ω t x
  generalize R.step ω t x = r at c e
  cases c with
  | idle => exact n
  | peek => exact n
  | drop => exact n
  | «show» => exact n
  | join i => intro j; rw [emit_tr]; simp only [E2E.upd]; split; simp; exact n j
  | take i y J _ _ hl =>
    intro j; rw [emit_tr]; simp only [E2E.upd]; split
    · rw [stop_eq k] at hl
      refine Nat.lt_of_le_of_ne (by simp; omega) fun z => ?_
      unfold Par.emit at e; rw [if_pos ⟨by rw [stop_eq k]; exact z, (keeps_plain R _).2 (.inl k)⟩] at e
      exact e _ _ _ rfl
    · exact n j

section Hist
variable (h : R.Ok) [Plain R] (k : R.kind ≠ .reshare)
include h k
theorem Inv.tr_hon (hi : Inv R ω t) {j : Id} (e : t.tr j ≠ []) : j ∈ R.hon R.S ∧ ∃ J, t.join j = some J := by
  cases z : t.join j with
  | none => exact absurd (hi.nil j z) e
  | some J => exact ⟨mem_hon.2 ⟨places_eq h k ▸ (hi.hon j J z).1, (hi.hon j J z).2⟩, J, rfl⟩
theorem Inv.dealt_all (hi : Inv R ω t) {j : Id} (e : 2 ≤ (t.tr j).length) :
    ∀ i ∈ R.hon R.S, (t.join i).isSome ∧ 1 ≤ (t.tr i).length := fun i hS => by
  obtain ⟨jS, J, a⟩ := hi.tr_hon h k (j := j) (by intro z; rw [z] at e; cases e)
  by_cases z : i = j
  · subst z; exact ⟨by rw [a]; rfl, by omega⟩
  · have t3 := (hi.took j J 1 _ a (List.getElem?_eq_getElem (by omega))).2.2.1
    have tl : ((t.tr j).take 1).length = 1 := by simp; omega
    unfold Par.falseTags at t3
    rw [tl, lst_one R, places_eq h k] at t3
    simp only [(mem_hon.1 jS).1, if_true, List.filter_eq_nil_iff, decide_eq_true_eq] at t3
    have v := Classical.not_not.1 fun n => t3 i (mem_hon.1 hS).1 ⟨z, n⟩
    rcases v.2 with w | w
    · rw [(mem_hon.1 hS).2] at w; cases w
    · obtain ⟨J', r, b1, b2, b3, _⟩ := hi.tag _ w.2
      simp only at b1 b2 b3
      have := congrArg List.length b3
      simp only [List.length_map, tl, List.length_take] at this
      exact ⟨by rw [b1]; rfl, by omega⟩
omit h in
theorem pass_len {x : RunIn} {o cs first} (e : (R.step ω t x).1 = .pass o cs first) :
    ((R.step ω t x).2.tr (Par.actor x)).length = R.k + 7 := by
  obtain ⟨i, y, J, rfl, _, a2, a3, _⟩ := pass_shape k e
  rw [a3]; simp only [Par.actor, upd_eq]; simp; omega
end Hist

end E2E.PE
