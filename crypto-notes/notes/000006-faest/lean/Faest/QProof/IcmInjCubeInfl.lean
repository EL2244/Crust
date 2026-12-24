import Faest.QProof.IcmInjCubeDefs
/-! Total influence. -/
namespace Faest.QI.Cube
open Prog hiding pure bind
open Ideal Ideal.Inj
variable {κ m d b : Nat} {α : Type}

theorem icm_avg {β : Type} [Enum β] (f : Cipher κ 128 → β → Rat) :
    icm (fun E => avg (f E)) = avg fun a => icm fun E => f E a := expect_avg_comm _ _

/-- A uniform new value is a uniform transposition of inputs. -/
theorem step_avg (k : BitVec κ) (x : Block) (f : Cipher κ 128 → Cipher κ 128 → Rat) :
    icm (fun E => avg fun y => f (swapOut E k (E.enc k x) y) E) = avg fun t => icm fun E => f (E.swapIn (k, x, t)) E := by
  rw [← icm_avg]
  refine icm_congr fun E hE => ?_
  simp only [swapIn_eq hE]
  exact (avg_inj (E.enc k) (fun _ _ e => hE.inj e) fun y => f (swapOut E k (E.enc k x) y) E).symm

def pairs (xs : Nat → Block) {n : Nat} (v : Vector Block n) : List (Block × Block) := ((List.range n).map xs).zip v.toList

theorem program_push (E : Cipher κ 128) (k) (xs : Nat → Block) {n : Nat} (v : Vector Block n) (y) :
    program E k (pairs xs (v.push y)) =
      swapOut (program E k (pairs xs v)) k ((program E k (pairs xs v)).enc k (xs n)) y := by
  unfold pairs program
  rw [List.range_succ, List.map_append, Vector.toList_push, List.zip_append (by simp), List.foldl_append]
  rfl

theorem icm_pairs (k : BitVec κ) (xs : Nat → Block) (n : Nat) (g : Cipher κ 128 → Rat) :
    avg (fun v : Vector Block n => icm fun E => g (program E k (pairs xs v))) = icm g := by
  induction n generalizing g with
  | zero => rw [avg_vec_zero]; rfl
  | succ n ih =>
    rw [avg_vec_succ]
    simp only [program_push, ← icm_avg]
    rw [icm_avg, ih fun E => avg fun y => g (swapOut E k (E.enc k (xs n)) y), step_avg k (xs n) fun E _ => g E]
    simp only [icm_swapIn, avg_const]

theorem tri_sub (a b c : QState d) : Tri (qnorm (qsub a c)) (qnorm (qsub b c)) 1 (qnorm (qsub a b)) := by
  have h := (Kb_QF (d := d) true ()).tri (qsub b c) (qsub a b)
  have e : qadd (qsub b c) (qsub a b) = qsub a c := funext fun w => by simp only [qadd, qsub]; grind
  simpa only [e, Kb, b2r, ite_true, Rat.one_mul] using h

theorem tri_count {a j s S : Rat} {n : Nat} (h : Tri a j 1 s) (k : j ≤ n * S) (hs : 0 ≤ s) (hS : 0 ≤ S) :
    a ≤ (n + 1 : Nat) * (S + s) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := (h.right (b' := 0) (by simpa using k)).zero hs
    simp; grind
  have hN : (0 : Rat) < n := Rat.natCast_pos.2 hn
  have c : ((n + 1 : Nat) : Rat) = n + 1 := by push_cast; rfl
  have h1 := h.right k _ (one_div_pos hN)
  rw [c]
  generalize (n : Rat) = N at *
  have : N ≠ 0 := by grind
  have e1 : (1 + 1 / N) * (N * S) = (N + 1) * S := by grind
  have e2 : 1 / (1 / N) = N := by grind
  rw [e1, e2] at h1
  grind

theorem moved_nonneg (T : Triple κ 128) (Φ : CState κ 128 d) : 0 ≤ moved T Φ :=
  expect_nonneg _ fun _ => H3.qn_nonneg _

theorem dist_pairs (k : BitVec κ) (xs : Nat → Block) (Φ : CState κ 128 d) (n : Nat) :
    avg (fun v : Vector Block n => dist (fun E => Φ (program E k (pairs xs v))) Φ) ≤
      n * lsum (List.range n) fun j => avg fun t => moved (k, xs j, t) Φ := by
  induction n with
  | zero =>
    rw [avg_vec_zero]
    refine Rat.le_trans (expect_le _ (c := 0) fun E => ?_) (by simp)
    show qnorm (qsub (Φ E) (Φ E)) ≤ 0
    rw [H3.qn_eq]
    exact Rat.le_trans (lsum_mono fun w _ => (by simp [qsub, Rat.sub_self] : _ ≤ (0 : Rat))) (by rw [lsum_zero]; exact Rat.le_refl)
  | succ n ih =>
    rw [avg_vec_succ, List.range_succ, lsum_append]
    have e : (avg fun v : Vector Block n => avg fun y => icm fun E =>
        qnorm (qsub (Φ (program E k (pairs xs (v.push y)))) (Φ (program E k (pairs xs v))))) =
        avg fun t => moved (k, xs n, t) Φ := by
      simp only [program_push, ← icm_avg]
      rw [icm_avg, icm_pairs k xs n fun E => avg fun y => qnorm (qsub (Φ (swapOut E k (E.enc k (xs n)) y)) (Φ E)),
        step_avg k (xs n) fun E' E => qnorm (qsub (Φ E') (Φ E))]
      rfl
    have h := Tri.avg fun v : Vector Block n => Tri.avg fun y : Block => Tri.expect (idealCipher κ 128) fun E =>
      tri_sub (Φ (program E k (pairs xs (v.push y)))) (Φ (program E k (pairs xs v))) (Φ E)
    simp only [avg_const] at h
    have hs : 0 ≤ avg fun t => moved (k, xs n, t) Φ := avg_nonneg fun _ => moved_nonneg _ _
    have := tri_count (n := n) h ih (Rat.le_trans hs (Std.le_of_eq e.symm)) (lsum_nonneg fun _ _ => avg_nonneg fun _ => moved_nonneg _ _)
    refine Rat.le_trans this (Std.le_of_eq ?_)
    congr 2
    exact e.trans (by simp [lsum])

theorem ivAdd_inj (j : Nat) (X Y : Block) (e : Ctx.ivAdd X 0 j = Ctx.ivAdd Y 0 j) : X = Y := by
  have h := congrArg (fun z => Ctx.ivAdd z 0 ((2 ^ 32 - 1) * j)) e
  simp only [ivAdd_ivAdd] at h
  have w : ∀ (i : Nat) (Z : Block), Ctx.ivAdd Z 0 (2 ^ 32 * i) = Z := fun i Z => by
    induction i with
    | zero => have := ivAdd_wrap Z; simpa [Ctx.ivAdd] using this
    | succ i ih => rw [Nat.mul_succ, ← Nat.zero_add 0, ← ivAdd_ivAdd, ih, ivAdd_wrap]
  rwa [show j + (2 ^ 32 - 1) * j = 2 ^ 32 * j by omega, w, w] at h

theorem infl_le (hb : b ≤ 4) (Φ : CState κ 128 d) : infl hb Φ ≤ b * b * pot [] Φ := by
  have p : pot [] Φ = avg fun k : BitVec κ => avg fun X : Block => avg fun t => moved (k, X, t) Φ := by
    unfold pot
    rw [avg_prod]
    refine avg_congr fun k => ?_
    rw [avg_prod]
    refine avg_congr fun X => avg_congr fun t => ?_
    rw [ind_true (by simp [Miss]), Rat.one_mul]
  have h : infl hb Φ ≤ avg fun X : Block => avg fun k : BitVec κ =>
      b * lsum (List.range b) fun j => avg fun t => moved (k, Ctx.ivAdd X 0 j, t) Φ := by
    refine avg_mono fun X => ?_
    rw [avg_comm]
    exact avg_mono fun k => dist_pairs k (Ctx.ivAdd X 0) Φ b
  refine Rat.le_trans h (Std.le_of_eq ?_)
  rw [avg_comm, p, ← avg_mul_left]
  refine avg_congr fun k => ?_
  rw [avg_mul_left, avg_lsum, Rat.mul_assoc]
  congr 1
  rw [lsum_congr fun j _ => avg_inj (Ctx.ivAdd · 0 j) (ivAdd_inj j) fun X => avg fun t => moved (k, X, t) Φ, lsum_const,
    List.length_range]

end Faest.QI.Cube
