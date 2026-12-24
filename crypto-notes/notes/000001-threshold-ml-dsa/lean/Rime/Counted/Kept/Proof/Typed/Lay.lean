import Rime.Counted.Kept.Proof.Typed.Code
open Cost Rime.Counted.Answers
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 4000
namespace Rime.Counted.Kept.Typed
open Classical Cost.Val Rime.Counted Rime.Counted.Answers Cost.Circuit.Lazy
open Cost.Circuit
open Rime.Counted.Strings (underCode)
variable {L : Lent} {a g : ℕ} {b c c' : Code} {P Q : Shape → Prop} {i j k m m' n n' p q r s s' w M W : ℕ} {o : Op} {x : Caps}

theorem on_known (h : Gp L a g c P (Answers.Is i) m) (h' : Gp L a g c' P (Answers.Is j) m') (e : (o.run (num i) (num j)).1 = num k) (u : (o.run (num i) (num j)).2 ≤ n) :
    Gp L a g (ap o c c') P (Answers.Is k) (m + m' + n + 3) :=
  ((h.with h').then (.of (.of (op_two o (num i) (num j))) (fun _ q => ⟨q.1, q.2.1, q.2.2⟩) fun _ y _ _ z => (show y.out = .known _ from z).trans (congrArg Shape.known e))).gp fun _ => by omega
section
variable (h : Gp L a g c P (Answers.Is i) m) (h' : Gp L a g c' P (Answers.Is j) m') (hi : i.size ≤ p) (hj : j.size ≤ q)
include h h' hi hj
theorem known_add : Gp L a g (ap .add c c') P (Answers.Is (i + j)) (m + m' + (p + q + 1) + 3) := on_known h h' rfl (by simp only [Op.run, Val.nat]; omega)
theorem known_sub : Gp L a g (ap .sub c c') P (Answers.Is (i - j)) (m + m' + (p + q + 1) + 3) := on_known h h' rfl (by simp only [Op.run, Val.nat]; omega)
theorem known_mul : Gp L a g (ap .mul c c') P (Answers.Is (i * j)) (m + m' + (p + 1) * (q + 1) + 3) := on_known h h' rfl (grid_le hi hj)
theorem known_mod : Gp L a g (ap .mod c c') P (Answers.Is (i % j)) (m + m' + (p + 1) * (q + 1) + 3) := on_known h h' rfl (grid_le hi hj)
end
section
variable (h : Gp L a g c P (Answers.Num p s) m) (h' : Gp L a g c' P (Answers.Is k) m') (hk : k.size ≤ j) (hp : p + j < 2 ^ 30)
include h h' hk hp
theorem cut_low (e : min p k ≤ w) : Gp L a g (ap .low c c') P (Answers.Num w s) (m + m' + s + j + 4) :=
  (((h.with h').then (Lp.opBy (.of gt_lowBy))).into fun _ y => y.mono e (min_le_left ..)).gp fun _ => by omega
theorem cut_shr (e : p - k ≤ w) : Gp L a g (ap .shr c c') P (Answers.Num w s) (m + m' + s + j + 4) :=
  (((h.with h').then (Lp.opBy (.of gt_shrBy))).into fun _ y => y.mono e (Nat.sub_le ..)).gp fun _ => by omega
end
theorem lift_by (h : Gp L a g c P (Answers.Num p 0) m) (hp : p < 2 ^ 30) (hk : k < 2 ^ 8) : Gp L a g (by' .shl c k) P (Answers.Num (p + k) 0) (m + k + 13) :=
  have : k.size ≤ 8 := Nat.size_le.2 hk
  ((h.with gp_num).then (Lp.opBy (.of (lz_shl (k := k)).gt))).gp fun _ => by omega
theorem choose (B : Gp L a g b P (Answers.Num k r) m) (h : Gp L a g c P (Answers.Num w s) n) (h' : Gp L a g c' P (Answers.Num w s') n') (hw : w < 2 ^ 30) :
    Gp L a g (.ite b c c') P (Answers.Num w (max s s')) (m + n + n' + k + w + 2 * min s s' + 10) :=
  ((lp_ite B h h').into fun _ y => y.mono (by omega) (by split_ifs <;> omega)).gp fun d => by have := cut_most d (max w w + 1); omega
theorem nought : Gp L a g (.num 0) P (Answers.Num w 0) 1 := gp_num.into fun _ e => e ▸ num_zero
theorem sizes : Nat.size 208 = 8 ∧ Nat.size 1088 = 11 ∧ Nat.size 1168 = 11 ∧ Nat.size 64 = 7 ∧ Nat.size 136 = 8 ∧ Nat.size 736 = 10 ∧ Nat.size 368 = 9 ∧
    Nat.size 1066 = 11 ∧ Nat.size 22 = 5 ∧ Nat.size 23 = 5 ∧ Nat.size 3 = 2 ∧ Nat.size 8 = 4 ∧ Nat.size 2048 = 12 ∧ Nat.size 65 = 7 ∧ underU 5 = 4079 ∧ underU 4 = 2017 ∧
    (spell "rime/masked-65/session").size ≤ 176 := by decide +kernel
abbrev Full : Shape → Prop := Nd (Answers.Num 144 0) (Nd (Answers.Num 64 0) (Nd (Answers.Num 1 1) (Answers.Num 22 0)))
def Carry (t : Shape) : Prop := Answers.Is 0 t ∨ Full t
theorem Nd.whole {t : Shape} (h : Nd P Q t) : t.whole ≤ t.left.whole + t.right.whole + 2 := by
  match t, h.1 with
  | .node .., _ | .known (pair ..), _ =>
    simp only [Shape.whole, Shape.reads, Shape.text, Shape.left, Shape.right, Val.size, Val.fst, Val.snd, Need.fst, Need.snd]; omega
theorem Carry.whole {t : Shape} (h : Carry t) : t.whole ≤ 257 := by
  rcases h with rfl | h; · decide
  have := Nd.whole h; have := Nd.whole h.2.2; have := Nd.whole h.2.2.2.2
  have := h.2.1.whole.1; have := h.2.2.2.1.whole.1; have := h.2.2.2.2.2.1.whole.1; have := h.2.2.2.2.2.2.whole.1; omega
theorem zero_fst : Gp L a g .fst (Answers.Is 0) (Answers.Is 0) 1 := fun t e => by
  subst e; exact fine_laid rfl (fun _ => le_rfl) fun _ _ _ _ v => nomatch v
theorem zero_snd : Gp L a g .snd (Answers.Is 0) (Answers.Is 0) 1 := fun t e => by
  subst e; exact fine_laid rfl (fun _ => le_rfl) fun _ _ _ _ v => nomatch v
theorem on_carry (h : Gp L a g c (Answers.Is 0) (Answers.Is 0) n) (h' : Gp L a g c Full (Answers.Num w s) n) : Gp L a g c Carry (Answers.Num w s) n :=
  fun t e => e.elim ((h.into fun _ e => e ▸ num_zero) t) (h' t)

theorem barrel_lay (hW : W ≤ 144) : ∀ k ≤ 8, ∀ p ≤ 2048, Gp L a g (barrel W k) (Nd (Answers.Num 65 9) (Answers.Num p 0)) (Answers.Num W 0) (k * (W + 89) + 8 * 2 ^ k + 6)
  | 0, _, p, hp => (cut_low gp_snd gp_num (j := 8) (Nat.size_le.2 (by omega)) (by omega) (min_le_right ..)).gp fun _ => by omega
  | k + 1, h, p, hp => by
    have : 2 ^ k ≤ 2 ^ 7 := Nat.pow_le_pow_right two_pos (by omega)
    have := Nat.two_pow_pos k
    have u : (W + 8 * 2 ^ k - 8).size ≤ 11 := Nat.size_le.2 (by omega)
    have t := cut_low (cut_shr (gp_fst (L := L) (a := a) (g := g) (P := Answers.Num 65 9) (Q := Answers.Num p 0)) (gp_num (i := k)) (j := 3) (Nat.size_le.2 (by omega)) (by omega)
      (Nat.sub_le ..)) gp_num Nat.size_one.le (by omega) (min_le_right ..)
    have y := cut_low (cut_shr gp_snd (gp_num (L := L) (a := a) (g := g) (P := Nd (Answers.Num 65 9) (Answers.Num p 0)) (i := 8 * 2 ^ k)) (j := 11) (Nat.size_le.2 (by omega)) (by omega)
      (Nat.sub_le ..)) gp_num u (by omega) (min_le_right ..)
    refine ((gp_fst.with (choose t y (cut_low gp_snd gp_num u (by omega) (min_le_right ..)) (by omega))).then (barrel_lay hW k (by omega) _ (by omega))).gp fun _ => ?_
    rw [Nat.add_mul k, pow_succ]; omega
theorem pick_lay (hW : W ≤ 144) (hp : p ≤ 2048) : Gp L a g (pickC W) (Nd (Answers.Num 65 9) (Answers.Num p 0)) (Answers.Num W 0) (9 * W + 2853) :=
  (choose (cut_shr gp_fst gp_num (j := 4) sizes.2.2.2.2.2.2.2.2.2.2.2.1.le (by omega) (w := 57) le_rfl) nought (barrel_lay hW 8 le_rfl p hp) (by omega)).gp fun _ => by omega
theorem spot_lay : Gp L a g spotC (Reg 1 7616) (Answers.Num 64 0) 600 := by
  obtain ⟨s1, s2, s3, s4, -, -, -, -, -, -, -, -, -, -, -, -, s5⟩ := sizes
  have i : Gp L a g .id (Reg 1 7616) (Answers.Num 7616 0) 1 := gp_id.into fun _ => Reg.num
  have f (k) (h : k.size ≤ 11) := cut_low (cut_shr i (gp_num (i := k)) h (by omega) (Nat.sub_le ..)) gp_num s4.le (by omega) (min_le_right ..)
  exact (choose (((cut_low i gp_num s1.le (by omega) (min_le_right ..)).with (lit_num s5)).then (gp_eq (by omega))) (f _ s2.le) (f _ s3.le) (by omega)).gp fun _ => by omega
abbrev Open (M : ℕ) : Shape → Prop := Nd (Answers.Is M) (Nd (Answers.Num 64 0) (Nd (Answers.Num 1088 0) Carry))
theorem open_lay : Gp L a g openC (Nd (Nd (Answers.Is m) (Answers.Num 1088 0)) (Nd (Reg 1 7616) Carry)) (Open (m * 136)) (630 + 9 * m.size) :=
  ((known_mul (gp_fst.then gp_fst) gp_num le_rfl sizes.2.2.2.2.1.le).with (((gp_snd.then gp_fst).then spot_lay).with
    ((gp_fst.then gp_snd).with (gp_snd.then gp_snd)))).gp fun _ => by omega
theorem block_lay : Gp L a g blockZ (Open M) (Answers.Num 1088 0) 5 := (gp_snd.then gp_snd).then gp_fst
theorem carry_lay : Gp L a g carryZ (Open M) Carry 5 := (gp_snd.then gp_snd).then gp_snd
theorem window_lay {old : Code} (hW : W ≤ 144) (hk : k < 2 ^ 9) (h : Gp L a g old Carry (Answers.Num W 0) n) :
    Gp L a g (windowC W k old) (Open M) (Answers.Num W 0) (12 * W + 3056 + n + 3 * M.size) := by
  have d : Gp L a g (by' .add spotZ k) (Open M) (Answers.Num 65 9) 81 :=
    (((gp_snd.then gp_fst).with (lit_num (Nat.size_le.2 hk))).then (gp_add (by omega))).gp fun _ => by omega
  have e := (gp_op d (gp_fst.into fun _ => is_num le_rfl) gt_sub).with (lift_by block_lay (k := W) (by omega) (by omega))
  have s := ((carry_lay.then h).with (e.then (pick_lay hW (by omega)))).then (gp_add (by omega))
  exact (cut_low s gp_num (j := 8) (Nat.size_le.2 (by omega)) (by omega) (min_le_right ..)).gp fun _ => by simp only [sumS, if_true]; omega
theorem fields_lay : Gp L a g fieldsC (Answers.Num 1111 0) (Answers.Num 1 1) 6157 := by
  obtain ⟨-, -, -, -, -, s1, s2, -, -, -, -, -, -, -, u5, u4, -⟩ := sizes
  have i : Gp L a g .id (Answers.Num 1111 0) (Answers.Num 1111 0) 1 := gp_id
  have x := (cut_low i gp_num s1.le (by omega) (w := 23 * 2 ^ 5) (by omega)).then (gp_under 5 (by omega))
  have y := (cut_low (cut_shr i gp_num s1.le (by omega) (Nat.sub_le ..)) gp_num s2.le (by omega) (w := 23 * 2 ^ 4) (by omega)).then (gp_under 4 (by omega))
  exact (choose x y nought (by omega)).gp fun _ => by omega
theorem fail_lay {S e : ℕ} (hS : S < 2 ^ 14) (he : e < 2 ^ 19) : Gp L a g (failC S e) (Open M) (Answers.Num 1 1) (7593 + 12 * M.size) := by
  obtain ⟨-, -, -, -, -, -, -, -, s1, s2, s3, -⟩ := sizes
  have z : (M * 2 ^ 3).size ≤ M.size + 3 := shl_size le_rfl le_rfl
  have b : Gp L a g bitsZ (Open M) (Answers.Is (M * 2 ^ 3)) (1 + 1 + (M.size + 6) + 3) := on_known gp_fst gp_num rfl (by simp only [Op.run, Val.nat]; omega)
  have t := ((carry_lay.then (on_carry ((zero_snd.then zero_snd).then zero_snd) ((gp_snd.then gp_snd).then gp_snd))).with
    (lift_by (block_lay (L := L) (a := a) (g := g) (M := M)) (k := 22) (by omega) (by omega))).then (gp_add (by omega))
  have u := cut_low t (known_sub (gp_num (i := e)) b (Nat.size_le.2 he) z) (j := 19) (Nat.size_le.2 (by omega)) (by omega) (min_le_left ..)
  have o := known_sub (known_add (known_sub (gp_num (i := S)) b (Nat.size_le.2 hS) z) gp_num (p := 14) (Nat.size_le.2 (by omega)) s1.le)
    (known_mod (known_sub b (gp_num (i := S)) z (Nat.size_le.2 hS)) gp_num (less_size (Nat.sub_le ..) z) s2.le) (p := 15) (q := 5) (Nat.size_le.2 (by omega)) (Nat.size_le.2 (by omega))
  have f := (cut_shr u o (j := 15) (Nat.size_le.2 (by omega)) (by omega) (Nat.sub_le ..)).then fields_lay
  refine (choose f (carry_lay.then (on_carry ((zero_snd.then zero_snd).then zero_fst) ((gp_snd.then gp_snd).then gp_fst))) (lit_num Nat.size_one.le) (by omega)).gp fun _ => ?_
  simp only [sumS, if_true]; omega
theorem row_places (r : x.ρ ∈ Rime.rows) : x.ρ.t ≤ 5 ∧ pubStart x ≤ 1128 ∧ pubImages x ≤ 44160 := by
  obtain ⟨o, -, f⟩ := row_facts r
  have n : x.ρ.n ≤ 5 := o.n
  have : x.ρ.n * (x.ρ.n + 1) ≤ 5 * 6 := Nat.mul_le_mul n (by omega)
  exact ⟨o.t.2, by rw [pubStart, mul_assoc]; omega, f⟩
theorem feed_lay (r : x.ρ ∈ Rime.rows) : Gp L a g (feedT x) (Nd (Nd (Answers.Is m) (Answers.Num 1088 0)) (Nd (Reg 1 7616) Carry)) Full (17004 + 27 * m.size) := by
  obtain ⟨h₁, h₂, h₃⟩ := row_places r
  have z : (m * 136).size ≤ m.size + 8 := mul_size le_rfl sizes.2.2.2.2.1.le
  refine (open_lay.then ((window_lay le_rfl (by omega) (on_carry zero_fst gp_fst)).with ((window_lay (by omega) (by omega) (on_carry (zero_snd.then zero_fst) (gp_snd.then gp_fst))).with
    ((fail_lay (by omega) (by omega)).with (cut_shr block_lay gp_num sizes.2.2.2.2.2.2.2.1.le (by omega) le_rfl))))).gp fun _ => ?_
  omega
end Rime.Counted.Kept.Typed
