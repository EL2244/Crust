import Faest.QProof.IcmInjCubeDefs
/-! One cipher call and the second difference. -/
namespace Faest.QI.Cube
open Prog hiding pure bind
open Ideal Ideal.Inj
variable {κ m d b : Nat} {α : Type}

/-- The weight of the basis states that call key `k`. -/
noncomputable def onK (u : SuperQ κ 128 d) (k : BitVec κ) (φ : QState d) : Rat :=
  lsum (List.finRange d) fun w => ind ((u.c w).key = k) * (φ w * φ w)

theorem onK_sup (u : SuperQ κ 128 d) (g k) (φ : QState d) : onK u k (sup u g φ) = onK u k φ := by
  have := H3.lsum_invol (fun w => u.put (g (u.c w)) w) (fun w => by rw [(u.keeps _ w).1, (u.keeps _ w).2])
    fun w => ind ((u.c w).key = k) * (φ w * φ w)
  simp only [(u.keeps _ _).1] at this
  exact this

theorem avg_onK (u : SuperQ κ 128 d) (φ : QState d) : avg (fun k => onK u k φ) = 1 / 2 ^ κ * qnorm φ := by
  unfold onK
  rw [avg_lsum, H3.qn_eq, ← lsum_mul_left]
  refine lsum_congr fun w _ => ?_
  rw [avg_mul_right]
  have : (fun k => ind ((u.c w).key = k)) = fun k => ind (k = (u.c w).key) := funext fun k => ind_congr eq_comm
  rw [this, avg_ind_eq]
  simp

theorem sq_sub_le (x y : Rat) : (x - y) * (x - y) ≤ 2 * (x * x) + 2 * (y * y) := by
  have := sq_pos (x + y); grind

theorem four (u : SuperQ κ 128 d) {k k' : BitVec κ} (hk : k ≠ k') {g11 g10 g01 g00 : CipherQ κ 128 → Block}
    (h1 : ∀ c, c.key ≠ k' → g11 c = g10 c ∧ g01 c = g00 c) (h2 : ∀ c, c.key ≠ k → g11 c = g01 c ∧ g10 c = g00 c)
    (a11 a10 a01 a00 : QState d) :
    Tri (qnorm fun w => sup u g11 a11 w - sup u g10 a10 w - sup u g01 a01 w + sup u g00 a00 w)
      (qnorm fun w => a11 w - a10 w - a01 w + a00 w) 1
      (4 * onK u k (qsub a01 a00) + 4 * onK u k' (qsub a10 a00)) := by
  let D : QState d := fun w => a11 w - a10 w - a01 w + a00 w
  let A : QState d := fun w => sup u g11 a11 w - sup u g10 a10 w - sup u g01 a01 w + sup u g00 a00 w
  have t := (Kb_QF (d := d) true ()).tri (sup u g11 D) (qsub A (sup u g11 D))
  have e : qadd (sup u g11 D) (qsub A (sup u g11 D)) = A := funext fun w => by simp only [qadd, qsub]; grind
  simp only [Kb, b2r, ite_true, Rat.one_mul, e, qn_sup] at t
  refine t.scale ?_
  have le : qnorm (qsub A (sup u g11 D)) ≤ 2 * onK u k (sup u g11 (qsub a01 a00)) + 2 * onK u k (sup u g00 (qsub a01 a00)) +
      (2 * onK u k' (sup u g11 (qsub a10 a00)) + 2 * onK u k' (sup u g00 (qsub a10 a00))) := by
    unfold onK
    rw [H3.qn_eq, ← lsum_mul_left, ← lsum_mul_left, ← lsum_mul_left, ← lsum_mul_left, ← lsum_add, ← lsum_add, ← lsum_add]
    refine lsum_mono fun w _ => ?_
    simp only [A, D, qsub, sup]
    by_cases e1 : (u.c w).key = k
    · have e2 : (u.c w).key ≠ k' := fun e => hk (e1.symm.trans e)
      rw [ind_true e1, ind_false e2, ← (h1 _ e2).1, (h1 _ e2).2]
      have := sq_sub_le (a01 (u.put (g11 (u.c w)) w) - a00 (u.put (g11 (u.c w)) w))
        (a01 (u.put (g00 (u.c w)) w) - a00 (u.put (g00 (u.c w)) w))
      grind
    · by_cases e2 : (u.c w).key = k'
      · rw [ind_false e1, ind_true e2, ← (h2 _ e1).1, (h2 _ e1).2]
        have := sq_sub_le (a10 (u.put (g11 (u.c w)) w) - a00 (u.put (g11 (u.c w)) w))
          (a10 (u.put (g00 (u.c w)) w) - a00 (u.put (g00 (u.c w)) w))
        grind
      · rw [ind_false e1, ind_false e2, ← (h2 _ e1).2, ← (h2 _ e1).1, ← (h1 _ e2).1]
        grind
  simp only [onK_sup] at le
  grind

theorem answer_other (E : Cipher κ 128) {k} (l) {c : CipherQ κ 128} (e : c.key ≠ k) :
    (program E k l).answer c = E.answer c := by
  unfold Cipher.answer; rw [(program_other E l e).1, (program_other E l e).2]

theorem program_same {E E' : Cipher κ 128} {k} (l) (h : E.enc k = E'.enc k ∧ E.dec k = E'.dec k) :
    (program E k l).enc k = (program E' k l).enc k ∧ (program E k l).dec k = (program E' k l).dec k := by
  induction l generalizing E E' with
  | nil => exact h
  | cons a l ih =>
    refine ih ⟨funext fun z => ?_, funext fun z => ?_⟩ <;> simp only [swapOut, ite_true, h.1, h.2]

theorem step_one (u : SuperQ κ 128 d) (l) {k k' : BitVec κ} (hk : k ≠ k') (Φ : CState κ 128 d) (E) :
    Tri (qnorm (dd l k k' (fun E => sup u E.answer (Φ E)) E)) (qnorm (dd l k k' Φ E)) 1
      (4 * onK u k (qsub (Φ (program E k' l)) (Φ E)) + 4 * onK u k' (qsub (Φ (program E k l)) (Φ E))) := by
  refine four u hk (fun c e => ⟨answer_other _ l e, answer_other _ l e⟩) (fun c e => ⟨?_, answer_other _ l e⟩) _ _ _ _
  by_cases e' : c.key = k'
  · have := program_same l (program_other E l (Ne.symm hk))
    unfold Cipher.answer; rw [e', this.1, this.2]
  · rw [answer_other _ l e', answer_other _ l e', answer_other _ l e]

theorem onK_nonneg (u : SuperQ κ 128 d) (k φ) : 0 ≤ onK u k φ :=
  lsum_nonneg fun _ _ => Rat.mul_nonneg (ind_nonneg _) (sq_pos _)

theorem avg_keys (u : SuperQ κ 128 d) (l) (Φ : CState κ 128 d) :
    avg (fun k => avg fun k' => icm fun E => onK u k' (qsub (Φ (program E k l)) (Φ E))) =
      1 / 2 ^ κ * avg fun k => dist (fun E => Φ (program E k l)) Φ := by
  rw [← avg_mul_left]
  refine avg_congr fun k => ?_
  unfold dist icm
  rw [← expect_avg_comm, ← expect_mul_left]
  simp only [avg_onK]

theorem DD_super (hb : b ≤ 4) (u : SuperQ κ 128 d) (Φ : CState κ 128 d) :
    Tri (DD hb fun E => sup u E.answer (Φ E)) (DD hb Φ) 1 (8 / 2 ^ κ * infl hb Φ) := by
  have t : Tri (DD hb fun E => sup u E.answer (Φ E)) (DD hb Φ) 1
      (avg fun X : Block => avg fun v : Vector Block b => avg fun k : BitVec κ => avg fun k' : BitVec κ =>
        4 * icm (fun E => onK u k (qsub (Φ (program E k' (prs hb X v))) (Φ E))) +
        4 * icm fun E => onK u k' (qsub (Φ (program E k (prs hb X v))) (Φ E))) := by
    refine Tri.avg fun X => Tri.avg fun v => Tri.avg fun k => Tri.avg fun k' => ?_
    by_cases hk : k = k'
    · rw [ind_false (fun e => e hk), Rat.zero_mul, Rat.zero_mul]
      refine Tri.refl Rat.le_refl (Rat.add_nonneg ?_ ?_) <;>
        exact Rat.mul_nonneg (by decide) (expect_nonneg _ fun _ => onK_nonneg ..)
    · rw [ind_true hk, Rat.one_mul, Rat.one_mul]
      have := Tri.expect (idealCipher κ 128) fun E => step_one u (prs hb X v) hk Φ E
      rwa [expect_add, expect_mul_left, expect_mul_left] at this
  refine t.scale (Std.le_of_eq ?_)
  refine congrArg (1 * 1 * ·) ?_
  unfold infl
  rw [← avg_mul_left]
  refine avg_congr fun X => ?_
  rw [← avg_mul_left]
  refine avg_congr fun v => ?_
  simp only [avg_add, avg_mul_left]
  rw [avg_comm, avg_keys]
  grind

/-- The states `x` and `y` are split by the answers `g` and `g'`. -/
theorem split_two (g g' : Block) (x y : QState d) :
    Tri (lsum Enum.elems fun r => qnorm fun w => (if g = r then x w else 0) - if g' = r then y w else 0)
      (qnorm (qsub x y)) 1 (4 * qnorm y) := by
  have t := Tri.lsum (l := Enum.elems) fun (r : Block) _ => (Kb_QF (d := d) true ()).tri
    (fun w => if g = r then x w - y w else 0) (fun w => (if g = r then y w else 0) - if g' = r then y w else 0)
  have e (r : Block) : qadd (fun w => if g = r then x w - y w else 0)
      (fun w => (if g = r then y w else 0) - if g' = r then y w else 0) =
      fun w => (if g = r then x w else 0) - if g' = r then y w else 0 := funext fun w => by simp only [qadd]; grind
  simp only [Kb, b2r, ite_true, Rat.one_mul, e] at t
  have z : ∀ (g r : Block) (x : QState d), (qnorm fun w => if g = r then x w else 0) = ind (g = r) * qnorm x := fun g r x => by
    by_cases h : g = r
    · simp only [h, ite_true, ind_true, Rat.one_mul]
    · simp only [h, ite_false, qnorm_zero, ind_false, not_false_eq_true, Rat.zero_mul]
  rw [lsum_congr fun r _ => z g r fun w => x w - y w, lsum_pick g fun _ => qnorm fun w => x w - y w] at t
  refine t.scale ?_
  have : lsum Enum.elems (fun r => qnorm fun w => (if g = r then y w else 0) - if g' = r then y w else 0) ≤
      lsum Enum.elems fun r => 2 * (ind (g = r) * qnorm y) + 2 * (ind (g' = r) * qnorm y) := by
    refine lsum_mono fun r _ => ?_
    rw [← z, ← z]
    simp only [H3.qn_eq, ← lsum_mul_left, ← lsum_add]
    exact lsum_mono fun w _ => sq_sub_le _ _
  rw [lsum_add, lsum_mul_left, lsum_mul_left, lsum_pick g fun _ => qnorm y, lsum_pick g' fun _ => qnorm y] at this
  grind

theorem call_one (c : CipherQ κ 128) (l) {k k' : BitVec κ} (hk : k ≠ k') (Φ : CState κ 128 d) (E) :
    Tri (lsum Enum.elems fun r => qnorm (dd l k k' (part c r Φ) E)) (qnorm (dd l k k' Φ E)) 1
      (4 * (ind (c.key = k) * qnorm (qsub (Φ (program E k' l)) (Φ E))) +
        4 * (ind (c.key = k') * qnorm (qsub (Φ (program E k l)) (Φ E)))) := by
  have o := @answer_other κ
  by_cases e : c.key = k
  · have e' : c.key ≠ k' := fun a => hk (e.symm.trans a)
    have := split_two ((program E k l).answer c) (E.answer c) (qsub (Φ (program (program E k l) k' l)) (Φ (program E k l)))
      (qsub (Φ (program E k' l)) (Φ E))
    rw [ind_true e, ind_false e']
    refine (this.mono (Std.le_of_eq ?_) (Std.le_of_eq ?_) ⟨by decide, Rat.le_refl⟩
      ⟨Rat.mul_nonneg (by decide) (qnorm_nonneg _), by grind⟩)
    · exact lsum_congr fun r _ => congrArg _ (funext fun w => by simp only [dd, part, qsub, o _ l e']; grind)
    · exact congrArg _ (funext fun w => by simp only [dd, qsub]; grind)
  · have s : (program (program E k l) k' l).answer c = (program E k' l).answer c := by
      by_cases e' : c.key = k'
      · have := program_same l (program_other E l (Ne.symm hk))
        unfold Cipher.answer; rw [e', this.1, this.2]
      · rw [o _ l e', o _ l e', o _ l e]
    by_cases e' : c.key = k'
    · have := split_two ((program E k' l).answer c) (E.answer c) (qsub (Φ (program (program E k l) k' l)) (Φ (program E k' l)))
        (qsub (Φ (program E k l)) (Φ E))
      rw [ind_true e', ind_false e]
      refine (this.mono (Std.le_of_eq ?_) (Std.le_of_eq ?_) ⟨by decide, Rat.le_refl⟩
        ⟨Rat.mul_nonneg (by decide) (qnorm_nonneg _), by grind⟩)
      · exact lsum_congr fun r _ => congrArg _ (funext fun w => by simp only [dd, part, qsub, s, o _ l e]; grind)
      · exact congrArg _ (funext fun w => by simp only [dd, qsub]; grind)
    · rw [ind_false e', ind_false e]
      refine Tri.of_le' (Std.le_of_eq ?_) (qnorm_nonneg _) (by grind)
      rw [split_part (f := fun _ ψ => qnorm ψ) (fun _ => qnorm_zero) c (dd l k k' Φ) E]
      exact lsum_congr fun r _ => congrArg _ (funext fun w => by simp only [dd, part, o _ l e, o _ l e']; grind)

theorem DD_call (hb : b ≤ 4) (c : CipherQ κ 128) (Φ : CState κ 128 d) :
    Tri (lsum Enum.elems fun r => DD hb (part c r Φ)) (DD hb Φ) 1 (8 / 2 ^ κ * infl hb Φ) := by
  have t : Tri (lsum Enum.elems fun r => DD hb (part c r Φ)) (DD hb Φ) 1
      (avg fun X : Block => avg fun v : Vector Block b => avg fun k : BitVec κ => avg fun k' : BitVec κ =>
        4 * (ind (k = c.key) * dist (fun E => Φ (program E k' (prs hb X v))) Φ) +
        4 * (ind (k' = c.key) * dist (fun E => Φ (program E k (prs hb X v))) Φ)) := by
    unfold DD
    simp only [← avg_lsum, lsum_mul_left]
    refine Tri.avg fun X => Tri.avg fun v => Tri.avg fun k => Tri.avg fun k' => ?_
    by_cases hk : k = k'
    · rw [ind_false (fun e => e hk), Rat.zero_mul, Rat.zero_mul]
      refine Tri.refl Rat.le_refl (Rat.add_nonneg ?_ ?_) <;>
        exact Rat.mul_nonneg (by decide) (Rat.mul_nonneg (ind_nonneg _) (expect_nonneg _ fun _ => qnorm_nonneg _))
    · rw [ind_true hk, Rat.one_mul, Rat.one_mul]
      have := Tri.expect (idealCipher κ 128) fun E => call_one c (prs hb X v) hk Φ E
      rwa [expect_add, expect_mul_left, expect_mul_left, expect_mul_left, expect_mul_left, expect_lsum,
        ind_congr (eq_comm (b := k)), ind_congr (eq_comm (b := k'))] at this
  refine t.scale (Std.le_of_eq ?_)
  refine congrArg (1 * 1 * ·) ?_
  unfold infl
  rw [← avg_mul_left]
  refine avg_congr fun X => ?_
  rw [← avg_mul_left]
  refine avg_congr fun v => ?_
  simp only [avg_add, avg_mul_left, avg_mul_right, avg_ind_eq, card_bitVec, Rat.natCast_pow, Rat.natCast_ofNat]
  grind

end Faest.QI.Cube
