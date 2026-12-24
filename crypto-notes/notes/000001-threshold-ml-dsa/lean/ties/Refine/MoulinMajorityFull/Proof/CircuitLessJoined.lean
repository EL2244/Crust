import Refine.MoulinMajorityFull.Proof.CircuitLessPush
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Prog Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Moulin.Fp} {c : program.Program} {m : Prog}

theorem joined_drop (m : Prog) {l : List (ℕ × ℕ)} {j : ℕ} (h : 2 * j + 1 < l.length) (b : ℕ) :
    let s := m.sum [(l[2 * j].1, 1), (b, 1)]
    let n := if 2 * j + 2 = l.length then 1 else 2
    let r := s.2.joined (l.drop (2 * (j + 1))) (b + n)
    m.joined (l.drop (2 * j)) b = ((s.1, if 2 * j + 2 = l.length then missing else b + 1) :: r.1, r.2) ∧
      (facs (l.drop (2 * j))).length = n + (facs (l.drop (2 * (j + 1)))).length := by
  rw [List.drop_eq_getElem_cons (l := l) (i := 2 * j) (by omega), List.drop_eq_getElem_cons h, joined, facs_cons]
  simp only [joinSize, List.drop_eq_nil_iff, show l.length ≤ 2 * j + 1 + 1 ↔ 2 * j + 2 = l.length by omega]
  exact ⟨rfl, rfl⟩
theorem joined_short (m : Prog) : ∀ {l : List (ℕ × ℕ)}, l.length ≤ 1 → ∀ b, m.joined l b = (l, m)
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | _ :: _ :: _, h, _ => by simp at h
theorem joined_spec (h : Is c m) (f : m.Fine pts) (l : Slice (U32 × U32)) {w : program.Wires} {b N : ℕ} (first : Usize)
    (hw : wv w = Wv.run b N) (made : b + N ≤ m.wires) (hf : first.val + (facs (twos l.val)).length ≤ N)
    (hl : ∀ z ∈ twos l.val, z.1 < m.wires) (fit : m.Fits (l.val.length / 2)) :
    circuit.joined c l w first ⦃ r c' => Is c' (m.joined (twos l.val) (b + first.val)).2 ∧ Ext c c' ∧
      twos r.1.val = (m.joined (twos l.val) (b + first.val)).1 ∧ r.2.val = first.val + (facs (twos l.val)).length ⦄ := by
  have len : (twos l.val).length = l.val.length := by simp [twos]
  have room := h.room.1.1
  have := big
  have lmax : l.val.length ≤ Usize.max := l.property
  have loop (k : Usize) (hk : k.val = l.val.length / 2) (out : alloc.vec.Vec (U32 × U32)) (e0 : out.val = []) :
      circuit.joined_loop ⟨0#usize, k⟩ c l w l.len first out ⦃ c1 next o => ∃ m1, Added pts c m c1 m1 k.val ∧
        m.joined (twos l.val) (b + first.val) = (twos o.val ++ (twos l.val).drop (2 * k.val), m1) ∧
        next.val = first.val + (facs (twos l.val)).length ∧ o.val.length = k.val ⦄ := by
    unfold circuit.joined_loop
    refine span_loop _ (fun j (s : program.Program × Usize × alloc.vec.Vec (U32 × U32)) => ∃ m1, Added pts c m s.1 m1 j ∧
      m.joined (twos l.val) (b + first.val) = (twos s.2.2.val ++ (m1.joined ((twos l.val).drop (2 * j)) (b + s.2.1.val)).1,
        (m1.joined ((twos l.val).drop (2 * j)) (b + s.2.1.val)).2) ∧
      s.2.1.val + (facs ((twos l.val).drop (2 * j))).length = first.val + (facs (twos l.val)).length ∧ s.2.2.val.length = j)
      _ _ _ _ (by simp) ⟨m, .refl h f _, by simp [twos, e0], by simp, by simp [e0]⟩ ?_ ?_
    · rintro j it it' ⟨c1, next, o⟩ _ hj e ⟨m1, a, h1, h2, h3⟩
      dsimp only at a h1 h2 h3
      have hj' : 2 * j.val + 1 < l.val.length := by omega
      obtain ⟨d1, d2⟩ := joined_drop m1 (len ▸ hj') (b + next.val)
      rw [d1] at h1
      rw [d2] at h2
      simp only [len] at h1 h2
      have g1 := a.adds.grows
      have M : m1.Made (Wv.run b N) := fun i hi => by rw [get_run]; have := g1.wires.1; have : i < N := hi; omega
      have n1 : next.val < N := by split at h2 <;> omega
      unfold circuit.joined_loop.body
      simp only [e, bind_tc_ok]
      step with at_spec a.is (isW_run c1 hw) M next n1 as ⟨q, hq⟩
      step as ⟨nx, hnx⟩; step as ⟨i, hi⟩; step as ⟨i1, hi1⟩
      rw [get_run] at hq
      have mid : (if i1 != l.len then do
            let eq_eq1 ← c1.at w nx
            let next3 ← nx + 1#usize
            ok (next3, eq_eq1)
          else ok (nx, circuit.MISSING)) ⦃ (n2 : Usize) (u : U32) => n2.val = next.val + (if 2 * j.val + 2 = l.val.length then 1 else 2) ∧
            u.val = if 2 * j.val + 2 = l.val.length then missing else b + next.val + 1 ⦄ := by
        split
        · next z =>
          have z : 2 * j.val + 2 ≠ l.val.length := by scalar_tac
          rw [if_neg z] at h2
          step with at_spec a.is (isW_run c1 hw) M nx (show _ < N by omega) as ⟨u, hu⟩
          step as ⟨n3, hn3⟩
          rw [get_run] at hu
          simp only [if_neg z]; omega
        · next z =>
          have z : 2 * j.val + 2 = l.val.length := by scalar_tac
          exact (spec_ok _).2 (by simp only [uncurry', if_pos z]; exact ⟨hnx, missing_val⟩)
      step with mid as ⟨n2, u, hn2, hu⟩
      step as ⟨i2, hi2⟩
      step as ⟨x, y, hxy⟩
      have ex : (twos l.val)[2 * j.val]'(by omega) = (x.val, y.val) := by simp [twos, ← hi2, ← hxy]
      rw [ex] at h1
      simp only [lift]
      erw [bind_tc_ok]
      have fit1 : m1.Fits 1 := (fit.mono (k := j.val + 1) (by omega)).after g1
      have xm : x.val < m1.wires := (hl _ (ex ▸ List.getElem_mem _)).trans_le g1.wires.1
      apply spec_bind (sum_list a.is [(x, field.Fp.ONE), (q, field.Fp.ONE)] _ rfl (by simp) (t := [(x.val, 1), (b + next.val, 1)])
        (by rw [← hq, ← one_fp.2]; rfl) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> exact one_fp.1)
        ⟨fit1.1, by have := g1.wires.1; simp [xm]; omega⟩)
      rintro ⟨r, c2⟩ ⟨a1, a2, a3⟩
      dsimp only at a1 a2 a3 ⊢
      step as ⟨o1, ho1⟩
      refine ⟨_, rfl, _, a.trans ⟨a1, a3, sum_adds a.adds.fine _⟩, ?_, by dsimp only; omega, by simp [ho1, h3]⟩
      rw [h1, hn2, ← add_assoc]
      simp [twos, ho1, a2, hu]
    · rintro it it' ⟨c1, next, o⟩ e ⟨m1, a, h1, h2, h3⟩
      unfold circuit.joined_loop.body
      simp only [e, bind_tc_ok]
      have s : ((twos l.val).drop (2 * k.val)).length ≤ 1 := by simp only [List.length_drop]; omega
      rw [joined_short _ s] at h1
      rw [facs_short s] at h2
      exact (spec_ok _).2 ⟨_, rfl, m1, a, h1, h2, h3⟩
  unfold circuit.joined
  step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨k, hk⟩
  have hk : k.val = l.val.length / 2 := by simpa using hk
  step with loop k hk (alloc.vec.Vec.with_capacity _ i1) rfl as ⟨c1, next, o, m1, a, h1, h2, h3⟩
  step as ⟨i3, hi3⟩
  have hi3 : i3.val = l.val.length % 2 := by simpa using hi3
  rw [h1]
  split
  · next z =>
    have z : l.val.length % 2 = 1 := by scalar_tac
    step as ⟨i4, hi4⟩; step as ⟨p, hp⟩; step as ⟨o2, ho2⟩
    have hi4 : i4.val = 2 * k.val := by have : l.len.val = l.val.length := by simp
                                        omega
    refine ⟨a.is, a.ext, ?_, h2⟩
    rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
    simp [twos, ho2, hp, hi4]
  · next z =>
    have z : l.val.length % 2 = 0 := by scalar_tac
    exact (spec_ok _).2 ⟨a.is, a.ext, by rw [List.drop_of_length_le (by omega), List.append_nil], h2⟩
end Refine.MoulinMajorityFull.Circ
