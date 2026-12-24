import Model.AB.Gen
/-! Steps of the ideal run. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast

variable {b : LR} {s : VS} {x : RunIn} {u : Id → Vec} {X : Explain}
attribute [local irreducible] Par.step
theorem go_some (j : Id) : ((b.go u x).2.t.join j).isSome = ((b.R.step b.v (Par.rekey b.t u) (blankIn x)).2.join j).isSome :=
  PB.rekey_isSome _ _ j
theorem go_eq : (b.go u x).2 = { b with t := (b.go u x).2.t } := rfl
theorem go_join {i} (e : ((b.go u x).2.t.join i).isSome) : (b.t.join i).isSome ∨ ∃ J, x = .join i J := by
  rw [go_some] at e
  rcases PB.step_join_cases b.R b.v (Par.rekey b.t u) (blankIn x) with c | ⟨i', J, c1, _, _, _, c5⟩
  · rw [c.1, PB.rekey_isSome] at e; exact .inl e
  · by_cases q : i = i'
    · subst q; cases x <;> cases c1; exact .inr ⟨_, rfl⟩
    · rw [c5, PB.upd_ne _ _ q, PB.rekey_isSome] at e; exact .inl e
theorem go_pass {o cs f} (e : (b.go u x).1 = .pass o cs f) : ∃ i y, x = .reply i y ∧ ∀ j, ((b.go u x).2.t.join j).isSome = (b.t.join j).isSome := by
  obtain ⟨i, y, J, c1, _, c3, _⟩ := PB.step_pass (R := b.R) (ω := b.v) (t := Par.rekey b.t u) (x := blankIn x) e
  refine ⟨i, y, by cases x <;> cases c1; rfl, fun j => ?_⟩
  rw [go_some, c3, PB.rekey_isSome]
/-- The state before the plain step. -/
theorem mode_cases (s : VS) (x : RunIn) : (¬ s.1.Turn x ∧ mode s x = s) ∨ (s.1.Turn x ∧
    let H := s.1.R.hon s.1.R.S; let K := extS H fun j => (s.2.key j).sec; let a := secOf H fun j => (s.2.key j).sec
    (FitS s.1.R.f olds K a ∧ mode s x = (s.1.arm K, { s.2 with K := K, κ := a.vec.sec })) ∨
      (¬ FitS s.1.R.f olds K a ∧ mode s x = ({ s.1 with md := some false }, s.2))) := by
  by_cases c : s.1.Turn x
  · refine .inr ⟨c, ?_⟩
    intro H K a
    by_cases d : FitS s.1.R.f olds K a
    · exact .inl ⟨d, (if_neg (fun q => q c)).trans (if_pos d)⟩
    · exact .inr ⟨d, (if_neg (fun q => q c)).trans (if_neg d)⟩
  · exact .inl ⟨c, if_pos c⟩
theorem load_fst : (load s x).1 = s.1 := by
  cases x with
  | join i J => show (if _ then _ else _ : VS).1 = _; split <;> rfl
  | _ => rfl
theorem rel_join {C w t i j} (e : ((release C w t i).join j).isSome) : (t.join j).isSome := by
  have e : (if j = i then none else (t.join j).map (freeze C w i j)).isSome := e
  split at e
  · cases e
  · rwa [Option.isSome_map] at e
theorem rel_tr (C w t i j) : ((release C w t i).tr j).length ≤ (t.tr j).length := by
  show (E2E.upd t.tr i [] j).length ≤ _
  unfold E2E.upd; split
  · exact Nat.zero_le _
  · exact Nat.le_refl _
theorem corruption_tr (i T lt j) : ((b.corruption X i T lt).2.t.tr j).length ≤ (b.t.tr j).length := by
  unfold LR.corruption; split <;> exact rel_tr ..
theorem corruption_keeps (i T lt) : let r := (b.corruption X i T lt).2
    r.R = b.R.addC i ∧ r.cs = b.cs ∧ r.md = b.md ∧ ∀ j, (r.t.join j).isSome → (b.t.join j).isSome := by
  unfold LR.corruption; split <;> exact ⟨rfl, rfl, rfl, fun _ => rel_join⟩
/-- A corruption reads the share only if it moves, and the late values only in a batch. -/
theorem corruption_congr {i T T' lt lt'} (h : b.Moves i → (b.R.kind = .reshare ∨ i.val < 128) → T = T' ∧ (b.R.kind = .batch → lt = lt')) :
    b.corruption X i T lt = b.corruption X i T' lt' := by
  unfold LR.corruption; split
  · rfl
  · rename_i c
    by_cases m : b.Moves i
    · obtain ⟨rfl, e⟩ := h m (by by_cases q : b.R.kind = .reshare; exact .inl q; exact .inr (Nat.lt_of_not_le fun l => c ⟨q, l⟩))
      have : ∀ v, shown b.R v lt = shown b.R v lt' := fun v => by
        by_cases q : b.R.kind = .batch
        · rw [e q]
        · unfold shown; rw [if_neg q, if_neg q]
      simp only [this]
    · simp only [m, not_false_eq_true, if_true, if_false]
theorem moves_all (T) (pl : List (Nat × Id)) (l : List VS) : (moves X T pl l).2.length = l.length ∧ ∀ (n : Nat) r', (moves X T pl l).2[n]? = some r' →
    ∃ r, l[n]? = some r ∧ r'.2 = r.2 ∧ r'.1.R = more pl n r.1.R ∧ r'.1.cs = r.1.cs ∧ r'.1.md = r.1.md ∧
      (∀ j, (r'.1.t.join j).isSome → (r.1.t.join j).isSome) ∧ ∀ j, (r'.1.t.tr j).length ≤ (r.1.t.tr j).length := by
  induction pl generalizing l with
  | nil => exact ⟨rfl, fun n r e => ⟨r, e, rfl, (more_nil _ _).symm, rfl, rfl, fun _ q => q, fun _ => Nat.le_refl _⟩⟩
  | cons x pl ih =>
    obtain ⟨m, i⟩ := x
    unfold moves
    cases e : l[m]? with
    | none =>
      refine ⟨(ih l).1, fun n r' q => ?_⟩
      obtain ⟨r, a, c1, c2, c3⟩ := (ih l).2 n r' q
      exact ⟨r, a, c1, c2.trans (more_ne (fun z => by rw [z, a] at e; cases e) i _).symm, c3⟩
    | some r =>
      refine ⟨(ih _).1.trans List.length_set, fun n r' q => ?_⟩
      obtain ⟨r1, a, c1, c2, c3, c4, c5, c6⟩ := (ih _).2 n r' q
      by_cases z : m = n
      · subst z
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1] at a; cases a
        obtain ⟨k1, k2, k3, k4⟩ := corruption_keeps (b := r.1) (X := X) i (T m r i).1 (T m r i).2
        exact ⟨r, e, c1, by rw [c2, more_self]; exact congrArg _ k1, c3.trans k2, c4.trans k3, fun j w => k4 j (c5 j w),
          fun j => Nat.le_trans (c6 j) (corruption_tr ..)⟩
      · rw [List.getElem?_set_ne z] at a
        exact ⟨r1, a, c1, c2.trans (more_ne z i _).symm, c3, c4, c5, c6⟩
theorem moves_tr (T) (pl : List (Nat × Id)) {l : List VS} {n : Nat} {r r'} (e' : (moves X T pl l).2[n]? = some r') (e : l[n]? = some r) (j : Id) :
    (r'.1.t.tr j).length ≤ (r.1.t.tr j).length := by
  obtain ⟨r1, a, _, _, _, _, _, c⟩ := (moves_all T pl l).2 n r' e'
  cases e.symm.trans a; exact c j
theorem moves_get (T) (pl : List (Nat × Id)) (l : List VS) : (moves X T pl l).2.length = l.length ∧ ∀ (n : Nat) r', (moves X T pl l).2[n]? = some r' →
    ∃ r, l[n]? = some r ∧ r'.2 = r.2 ∧ r'.1.R = more pl n r.1.R ∧ r'.1.cs = r.1.cs ∧ r'.1.md = r.1.md ∧
      ∀ j, (r'.1.t.join j).isSome → (r.1.t.join j).isSome := 
  ⟨(moves_all T pl l).1, fun n r' e => let ⟨r, a, c1, c2, c3, c4, c5, _⟩ := (moves_all T pl l).2 n r' e; ⟨r, a, c1, c2, c3, c4, c5⟩⟩
theorem fit_interp {F : Type} [Field F] {pt : Id → F} {f : Nat} {L H : List Id} {K o : Id → F} {a : F} (fit : Fit pt f L K a) (sub : H ⊆ L)
    (d : Distinct pt H) (len : f + 1 ≤ H.length) (e : ∀ j ∈ H, o j = K j) : (∀ j ∈ L, interp pt H o (pt j) = K j) ∧ interp pt H o 0 = a := by
  obtain ⟨g, g1, g2, g3⟩ := fit
  have : ∀ x, interp pt H o x = g x := fun x =>
    (interp_congr (fun i hi => (e i hi).trans (g2 i (sub hi))) x).trans (interp_poly d g1 len x)
  exact ⟨fun j hj => (this _).trans (g2 j hj).symm, (this _).trans g3⟩
/-- The polynomial through more than f points of a family is the family. -/
theorem ext_fit {f : Nat} {L H : List Id} {K o : Id → Sec} {a : Sec} (fit : FitS f L K a) (sub : H ⊆ L) (dP : Distinct ptP H) (dQ : Distinct ptQ H)
    (len : f + 1 ≤ H.length) (e : ∀ j ∈ H, o j = K j) : (∀ j ∈ L, extS H o j = K j) ∧ secOf H o = a := by
  have p := fun n => fit_interp (o := fun j => (o j).p n) (fit.1 n) sub dP len fun j hj => by rw [e j hj]
  have q := fun n => fit_interp (o := fun j => (o j).q n) (fit.2 n) sub dQ len fun j hj => by rw [e j hj]
  exact ⟨fun j hj => PB.Tr.Sec.ext' (fun n => (p n).1 j hj) fun n => (q n).1 j hj, PB.Tr.Sec.ext' (fun n => (p n).2) fun n => (q n).2⟩
theorem least_congr {C : List Id} {K K' : Id → Sec} (e : ∀ c ∈ C, K c = K' c) : least C K = least C K' := by
  have a : extS C K = extS C K' := funext fun j => PB.Tr.Sec.ext' (fun n => interp_congr (fun i hi => by rw [e i hi]) _)
    fun n => interp_congr (fun i hi => by rw [e i hi]) _
  have c : secOf C K = secOf C K' := PB.Tr.Sec.ext' (fun n => interp_congr (fun i hi => by rw [e i hi]) _)
    fun n => interp_congr (fun i hi => by rw [e i hi]) _
  unfold least; rw [a, c]
theorem mem_olds {j : Id} : j ∈ olds ↔ j.val < 128 := by simp [olds]

end E2E.AB
