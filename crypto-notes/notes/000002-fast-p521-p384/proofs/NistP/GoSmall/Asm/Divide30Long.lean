import NistP.GoSmall.Check.Divide30
import NistP.GoSmall.Asm.Divide30Spec
import NistP.GoSmall.Asm.DivideWords
import NistP.Cert.Inv.Ends
/-! # The update in limbs of 30 bits -/
namespace NistP.GoSmall.Asm.Divide30
open Isa NistP.Inversion NistP.Cert.Inv
open Neon (Md c1 c2 c1_toNat c2_toNat upW)
open Divide (mu)
set_option exponentiation.threshold 600
variable {F : Calls}

theorem sval_le (a : W) : |a.sval 32| ≤ 2 ^ 31 := by rw [abs_le]; simp only [W.sval]; split <;> omega

def dot (a b u v : W) : W := word (a.sval 32 * u.sval 32) + word (b.sval 32 * v.sval 32)
theorem dot_le {u v : W} (h : |u.sval 32| + |v.sval 32| ≤ 2 ^ 30) (a b : W) : |a.sval 32 * u.sval 32 + b.sval 32 * v.sval 32| ≤ 2 ^ 61 := by
  have := abs_row_le h (sval_le a) (sval_le b)
  rw [mul_comm (a.sval 32), mul_comm (b.sval 32)]; omega

theorem limb_spec {u v j c a b m : W} (h : |u.sval 32| + |v.sval 32| ≤ 2 ^ 30) (hj : j.toNat < 2 ^ 31) (hm : m.toNat < 2 ^ 30) (hc : c.toNat < 2 ^ 34) :
    ∃ o c', limb.eval F [u, v, j, c, a, b, m] = [o, c'] ∧ o.toNat < 2 ^ 30 ∧ c'.toNat < 2 ^ 34 ∧
      (o.toNat : ℤ) + 2 ^ 30 * (c'.toNat - 2 ^ 32) = c.toNat - 2 ^ 32 + (a.sval 32 * u.sval 32 + b.sval 32 * v.sval 32) + j.toNat * m.toNat := by
  have e : limb.eval F [u, v, j, c, a, b, m] = let s := c + (dot a b u v + (mu j m + word (2 ^ 62 - 2 ^ 32))); [c1 s 0 30, c1 s 30 34] := by kernel_rfl
  have p : j.toNat * m.toNat < 2 ^ 31 * 2 ^ 30 := Nat.mul_lt_mul'' hj hm
  have q : mu j m = word (j.toNat * m.toNat : ℕ) := by
    simp only [mu, Op.eval, Nat.mod_eq_of_lt (show j.toNat < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show m.toNat < 2 ^ 32 by omega)]; rfl
  have d := dot_le h a b
  rw [abs_le] at d
  rw [e, q, dot, ← word_of_toNat c, word_add, word_add, word_add, word_add, word_of_toNat c, ← Nat.cast_mul]
  generalize a.sval 32 * u.sval 32 + b.sval 32 * v.sval 32 = P at *
  generalize j.toNat * m.toNat = Q at *
  have := word_toNat (c.toNat + (P + (Q + (2 ^ 62 - 2 ^ 32))))
  refine ⟨_, _, rfl, ?_⟩
  rw [c1_toNat _ _ (by omega), c1_toNat _ _ (by omega)]; omega

def carry (F : Calls) (u v j : W) (a b m : ℕ → W) : ℕ → W
  | 0 => word (2 ^ 32)
  | k + 1 => (F.fn 11 [u, v, j, carry F u v j a b m k, a k, b k, m k]).getD 1 0
def limbs (F : Calls) (u v j : W) (a b m : ℕ → W) (k : ℕ) : W :=
  if k < 19 then (F.fn 11 [u, v, j, carry F u v j a b m k, a k, b k, m k]).getD 0 0 else carry F u v j a b m 19 - word (2 ^ 32)

theorem lane_eval (u v j : W) (a b m : ℕ → W) : column30.eval F ([u, v, j] ++ (List.range 19).flatMap fun k => [a k, b k, m k]) = (List.range 20).map (limbs F u v j a b m) := by
  kernel_rfl

theorem limbs_spec (H : ∀ x, F.fn 11 x = limb.eval F x) {u v j : W} {a b m : ℕ → W} (h : |u.sval 32| + |v.sval 32| ≤ 2 ^ 30) (hj : j.toNat < 2 ^ 31) (hm : ∀ k < 19, (m k).toNat < 2 ^ 30) :
    (∀ k < 19, (limbs F u v j a b m k).toNat < 2 ^ 30) ∧ (limbs F u v j a b m 0).toNat + 2 ^ 30 * num 30 (fun k => (limbs F u v j a b m (k + 1)).toInt) 0 19 =
      u.sval 32 * num 30 (fun k => (a k).sval 32) 0 19 + v.sval 32 * num 30 (fun k => (b k).sval 32) 0 19 + j.toNat * num 30 (fun k => (m k).toInt) 0 19 := by
  have small {w : W} (h : w.toNat < 2 ^ 30) : w.toInt = w.toNat := by rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]
  have go : ∀ n ≤ 19, (carry F u v j a b m n).toNat < 2 ^ 34 ∧ (∀ k < n, (limbs F u v j a b m k).toNat < 2 ^ 30) ∧
      num 30 (fun k => (limbs F u v j a b m k).toInt) 0 n + 2 ^ (30 * n) * ((carry F u v j a b m n).toNat - 2 ^ 32) =
        u.sval 32 * num 30 (fun k => (a k).sval 32) 0 n + v.sval 32 * num 30 (fun k => (b k).sval 32) 0 n + j.toNat * num 30 (fun k => (m k).toInt) 0 n := fun n => by
    induction n with
    | zero => exact fun _ => ⟨show (word (2 ^ 32)).toNat < _ by decide, nofun, by simp [num, carry, word_toNat]⟩
    | succ n ih =>
      intro hn
      obtain ⟨c, l, e⟩ := ih (by omega)
      obtain ⟨o, c', x, o1, c1, z⟩ := limb_spec (F := F) (a := a n) (b := b n) h hj (hm n hn) c
      have e1 : limbs F u v j a b m n = o := by rw [limbs, if_pos (by omega), H, x]; rfl
      have e2 : carry F u v j a b m (n + 1) = c' := by rw [carry, H, x]; rfl
      refine ⟨e2 ▸ c1, fun k hk => (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (l k) fun e => by rw [e, e1]; exact o1, ?_⟩
      simp only [num, Nat.zero_add, e1, e2, small o1, small (hm n hn), Nat.mul_succ, pow_add]
      linear_combination e + 2 ^ (30 * n) * z
  obtain ⟨c, l, e⟩ := go 19 le_rfl
  refine ⟨l, ?_⟩
  have t : (limbs F u v j a b m 19).toInt = (carry F u v j a b m 19).toNat - 2 ^ 32 := by
    rw [limbs, if_neg (by omega), ← word_of_toNat (carry ..), word_sub, word_toInt (by omega) (by omega), word_of_toNat]
  have s := num_shift 30 (fun k => (limbs F u v j a b m k).toInt) 0 19
  rw [num, Nat.zero_add, t, small (l 0 (by omega)), num_congr (s := 0 + 1) (s' := 0) (v' := fun k => (limbs F u v j a b m (k + 1)).toInt) fun i _ => by rw [Nat.zero_add, Nat.zero_add, add_comm]] at s
  linear_combination e - s

/-- Limbs that are read as signed halves. -/
theorem lane_sval {x : ℕ → W} (t : Fitted x) {l} (hl : l < 4) (b : |number x 4 l| ≤ 2 ^ 560) : num 30 (fun k => (x (4 + 4 * k + l)).sval 32) 0 19 = number x 4 l := by
  have low (k) (hk : k < 18) : (x (4 + 4 * k + l)).toInt = (x (4 + 4 * k + l)).toNat := by have := t l hl k hk; rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]
  obtain ⟨p, q⟩ := num_bounds (b := 30) (s := 0) (n := 18) (v := fun k => (x (4 + 4 * k + l)).toInt) fun k hk => by have := t l hl k hk; rw [Nat.zero_add, low k hk]; omega
  rw [number, num.eq_2 30 _ 0 18, abs_le] at b
  refine num_congr fun k hk => ?_
  have : |(x (4 + 4 * (0 + k) + l)).toInt| < 2 ^ 31 := by
    rw [abs_lt]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · have := t l hl k h; rw [Nat.zero_add, low k h]; omega
    · norm_num at *; omega
  generalize x _ = w at this
  have l := w.isLt
  rw [abs_lt, BitVec.toInt_eq_toNat_cond] at this
  simp only [W.sval, BitVec.toInt_eq_toNat_cond]; split_ifs at this ⊢ <;> omega

/-- The results of the update of x, with the rows from r on, m from m on and −1/m from i on. -/
def result (F : Calls) (x : ℕ → W) (r m i : ℕ) (f : ℕ → W → W) (n : ℕ) : W :=
  let l := n % 4
  (F.fn 12 ([x (r + l), x (r + 4 + l), f l ((F.fn 10 [x (r + l), x (r + 4 + l), x (4 + l), x (4 + (l ^^^ 1)), x (i + l)]).getD 0 0)] ++
    (List.range 19).flatMap fun k => [x (4 + 4 * k + l), x (4 + 4 * k + (l ^^^ 1)), x (m + 4 * k + l)])).getD (n / 4) 0

structure Long (F : Calls) : Prop where
  multiple : ∀ x, F.fn 10 x = multiple.eval F x
  limb : ∀ x, F.fn 11 x = limb.eval F x
  column : ∀ x, F.fn 12 x = column30.eval F x

theorem Long.spec (H : Long F) {x : ℕ → W} {r m i least : ℕ} {c : ℕ → W → W} (hl : least ≤ 2 ^ 30)
    (hc : ∀ l w, Md 30 (c l w) w.toNat ∧ (if l < 2 then 0 else least) ≤ (c l w).toNat ∧ (c l w).toNat < least + 2 ^ 30) {M P f g d e}
    (md : Modulus x m i M) (h : Holds x f g d e) (s : Small f g d e) (rows : Rows x r P) (le : P.RowsLe (2 ^ 30)) : Updated least M P f g d e (result F x r m i c) := by
  have one (l) (hl' : l < 4) {U V A B : ℤ} (hu : (x (r + l)).sval 32 = U) (hv : (x (r + 4 + l)).sval 32 = V) (le : |U| + |V| ≤ 2 ^ 30) (ha : number x 4 l = A) (hb : number x 4 (l ^^^ 1) = B)
      (sa : |A| ≤ 2 ^ 560) (sb : |B| ≤ 2 ^ 560) : (∀ k < 18, (result F x r m i c (4 + 4 * k + l)).toNat < 2 ^ 30) ∧
      ∃ j low : ℤ, ((if l < 2 then 0 else least : ℕ) ≤ j ∧ j < least + 2 ^ 30) ∧ (0 ≤ low ∧ low < 2 ^ 30) ∧ 2 ^ 30 * number (result F x r m i c) 4 l + low = U * A + V * B + j * number x m l ∧
        (2 : ℤ) ^ 30 ∣ j - (U * A + V * B) * (x (i + l)).toNat := by
    have x1 : l ^^^ 1 < 4 := by interval_cases l <;> decide
    have e : Divide30.multiple.eval F [x (r + l), x (r + 4 + l), x (4 + l), x (4 + (l ^^^ 1)), x (i + l)] = [mu (dot (x (4 + l)) (x (4 + (l ^^^ 1))) (x (r + l)) (x (r + 4 + l))) (x (i + l))] := by kernel_rfl
    have mj := (hc l _).1.congr ((Md.word (k := 30) (by omega) _).mu (show Md 30 (x (i + l)) (x (i + l)).toNat by simp [Md]) |> (word_add _ _ ▸ · : _ → Md 30 (mu (dot (x (4 + l)) (x (4 + (l ^^^ 1))) (x (r + l)) (x (r + 4 + l))) (x (i + l))) _))
    have rj := (hc l (mu (dot (x (4 + l)) (x (4 + (l ^^^ 1))) (x (r + l)) (x (r + 4 + l))) (x (i + l)))).2
    have y (n) (hn : n < 20) : result F x r m i c (4 * n + l) = limbs F (x (r + l)) (x (r + 4 + l)) (c l (mu (dot (x (4 + l)) (x (4 + (l ^^^ 1))) (x (r + l)) (x (r + 4 + l))) (x (i + l))))
        (fun k => x (4 + 4 * k + l)) (fun k => x (4 + 4 * k + (l ^^^ 1))) (fun k => x (m + 4 * k + l)) n := by
      simp only [result, show (4 * n + l) % 4 = l by omega, show (4 * n + l) / 4 = n by omega, H.multiple, e, List.getD_cons_zero, H.column, lane_eval]
      simp [List.getD_eq_getElem?_getD, hn]
    generalize c l _ = j at mj rj y
    obtain ⟨t, z⟩ := limbs_spec H.limb (j := j) (a := fun k => x (4 + 4 * k + l)) (b := fun k => x (4 + 4 * k + (l ^^^ 1))) (hu ▸ hv ▸ le) (by omega) (md.1 l hl')
    have a := lane_sval h.1 hl' (ha ▸ sa); have b := lane_sval h.1 x1 (hb ▸ sb)
    rw [a, b, ha, hb, hu, hv] at z
    refine ⟨fun k hk => by rw [show 4 + 4 * k + l = 4 * (k + 1) + l by omega, y _ (by omega)]; exact t _ (by omega), j.toNat, _, by omega, ⟨Int.natCast_nonneg _, by exact_mod_cast t 0 (by omega)⟩, ?_, ?_⟩
    · rw [number, number, ← z, add_comm]
      refine congrArg (_ + 2 ^ 30 * ·) (num_congr fun k hk => ?_)
      rw [Nat.zero_add, show 4 + 4 * k + l = 4 * (k + 1) + l by omega, y _ (by omega)]
    · obtain ⟨p, ep⟩ := num_two (b := 30) (s := 0) (n := 17) (v := fun k => (x (4 + 4 * k + l)).sval 32)
      obtain ⟨q, eq⟩ := num_two (b := 30) (s := 0) (n := 17) (v := fun k => (x (4 + 4 * k + (l ^^^ 1))).sval 32)
      rw [a, ha] at ep; rw [b, hb] at eq
      rw [hu, hv] at mj
      rw [ep, eq]
      convert Dvd.dvd.sub mj (Dvd.intro ((U * ((x (4 + 4 * (0 + 1) + l)).sval 32 + 2 ^ 30 * p) + V * ((x (4 + 4 * (0 + 1) + (l ^^^ 1))).sval 32 + 2 ^ 30 * q)) * (x (i + l)).toNat) rfl) using 1
      simp only [Nat.mul_zero, Nat.add_zero]; ring
  simp only [Rows, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map, List.cons.injEq, and_true, Nat.add_zero] at rows
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := rows
  obtain ⟨t0, j0, l0, -, b0, e0, -⟩ := one 0 (by omega) r0 r4 le.1 h.2.1 h.2.2.1 s.1 s.2.1
  obtain ⟨t1, j1, l1, -, b1, e1, -⟩ := one 1 (by omega) r1 r5 ((add_comm _ _).trans_le le.2) h.2.2.1 h.2.1 s.2.1 s.1
  obtain ⟨t2, j2, l2, a2, b2, e2, d2⟩ := one 2 (by omega) r2 r6 le.1 h.2.2.2.1 h.2.2.2.2 s.2.2.1 s.2.2.2
  obtain ⟨t3, j3, l3, a3, b3, e3, d3⟩ := one 3 (by omega) r3 r7 ((add_comm _ _).trans_le le.2) h.2.2.2.2 h.2.2.2.1 s.2.2.2 s.2.2.1
  obtain ⟨m2, i2⟩ := md.2.2.2 2 (by simp)
  obtain ⟨m3, i3⟩ := md.2.2.2 3 (by simp)
  rw [md.2.1] at e0; rw [md.2.2.1] at e1; rw [m2] at e2; rw [m3] at e3
  have none {T j low z I : ℤ} (b : 0 ≤ low ∧ low < 2 ^ 30) (e : 2 ^ 30 * z + low = T + j * M) (d : (2 : ℤ) ^ 30 ∣ j - T * I) (i : (2 : ℤ) ^ 30 ∣ I * M + 1) : low = 0 := by
    have : (2 : ℤ) ^ 30 ∣ low := by convert ((d.mul_right M).add (i.mul_left T)).sub (Dvd.intro z rfl) using 1; linear_combination e
    omega
  refine ⟨fun l hl => by interval_cases l; exacts [t0, t1, t2, t3], fun z hz => (eq_of_quotient hz (by linear_combination e0) b0.1 b0.2).1,
    fun z hz => (eq_of_quotient hz (by linear_combination e1) b1.1 b1.2).1, j2, j3, a2, a3, ?_, ?_⟩
  · rw [none b2 e2 d2 i2, add_zero] at e2; exact e2
  · rw [none b3 e3 d3 i3, add_zero] at e3; linear_combination e3

theorem cut_ok (l : ℕ) (w : W) : Md 30 (c1 w 0 30) w.toNat ∧ (if l < 2 then 0 else 0) ≤ (c1 w 0 30).toNat ∧ (c1 w 0 30).toNat < 0 + 2 ^ 30 := by
  unfold Md; rw [c1_toNat _ _ (by omega)]; split <;> omega

theorem Updated.congr {least M P f g d e} {y z : ℕ → W} (h : Updated least M P f g d e y) (e' : ∀ i < 80, z i = y i) : Updated least M P f g d e z := by
  have v (l) (hl : l < 4) : number z 4 l = number y 4 l := num_congr fun k hk => by rw [e' _ (by omega)]
  unfold Updated at *
  rw [v 0 (by omega), v 1 (by omega), v 2 (by omega), v 3 (by omega)]
  exact ⟨fun l hl k hk => by rw [e' _ (by omega)]; exact h.1 l hl k hk, h.2⟩

theorem Long.updates (H : Long F) {least} (hl : least ∈ [0, 2 ^ 29]) (x : List W) : Updates least x ((update least).eval F x) := fun M P f g d e md h s rows le => by
  have get (y : ℕ → W) (i) (hi : i < 80) : ((List.range 80).map y).getD i 0 = y i := by simp [List.getD_eq_getElem?_getD, hi]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · have e : (update 0).eval F x = (List.range 80).map (result F (x.getD · 0) 156 80 164 fun _ w => c1 w 0 30) := by kernel_rfl
    rw [e]; exact (H.spec (by omega) cut_ok md h s rows le).congr (get _)
  · have e : (update (2 ^ 29)).eval F x = (List.range 80).map (result F (x.getD · 0) 156 80 164 fun l w => if l < 2 then c1 w 0 30 else c1 (w - 2 ^ 29) 0 30 + 2 ^ 29) := by kernel_rfl
    rw [e]
    refine (H.spec (by omega) (fun l w => ?_) md h s rows le).congr (get _)
    have := w.isLt
    unfold Md
    split
    · rw [c1_toNat _ _ (by omega)]; omega
    · rw [BitVec.toNat_add, c1_toNat _ _ (by omega), BitVec.toNat_sub, show (2 ^ 29 : W).toNat = 2 ^ 29 from rfl]; omega

end NistP.GoSmall.Asm.Divide30
