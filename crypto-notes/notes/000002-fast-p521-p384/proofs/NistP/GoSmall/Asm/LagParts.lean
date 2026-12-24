import NistP.GoSmall.Check.Lag
import NistP.Cert.Inv.NeonShort
import NistP.Cert.Inv.Bridge
import NistP.Inversion.InverseLanes
/-! # The parts of divideNEON on numbers -/
namespace NistP.GoSmall.Asm.Lag
open Isa NistP.Inversion NistP.Word Isa.Word
open NistP.Cert.Inv (num num_congr)
open NistP.Cert.Inv.Neon hiding num step group Rep
variable {F : Calls}

def Gives (F : Calls) : Prop := ∀ i g, table[i]? = some (some g) → ∀ x, F.fn i x = g.eval F x

theorem asr_one (g : W) : asrW g 1 = sar g 1 := by
  have := g.toInt_lt; have := g.le_toInt
  rw [← word_of_toInt g, asrW_word (by omega) (by omega) (.inl rfl), sar_word (by omega) (by omega)]

theorem step_eval (a g c : W) : step.eval F [a, g, c] = let r := halvedStep ⟨a, g, c⟩; [r.a, r.g, r.c] := by
  have e : step.eval F [a, g, c] = let odd := zW (Op.eval .eqz (c1 g 0 1) 0 0); let keep := zW (mux odd (c1 c 63 1) 0)
      [mux keep a (asrW g 1 ^^^ word (-1)), asrW g 1 - mux odd (a ^^^ sar c 63) 0, mux keep (c - 1) (word (-2) - c)] := by kernel_rfl
  have lo : c1 g 0 1 = g &&& 1 := BitVec.eq_of_toNat_eq (by rw [c1_toNat _ _ (by omega), BitVec.toNat_and]; simp)
  have b : g &&& 1 = 0 ∨ g &&& 1 = 1 := by
    have := c1_toNat g 0 (show 1 ≤ 64 by omega)
    rw [lo] at this; generalize g &&& 1 = z at this; bv_omega
  have := c.toInt_lt; have := c.le_toInt
  have t : c1 c 63 1 = 0 ∧ sar c 63 = 0 ∨ c1 c 63 1 = 1 ∧ sar c 63 = BitVec.allOnes 64 := by
    rw [sign_bit]; conv => enter [1, 2, 1]; rw [← word_of_toInt c]
    conv => enter [2, 2, 1]; rw [← word_of_toInt c]
    by_cases h : c.toInt < 0
    · exact .inr ⟨by simp [h, W.ofBool], sar_63_neg (by omega) h⟩
    · exact .inl ⟨by simp [h, W.ofBool], sar_63_nonneg (by omega) (by omega)⟩
  have n1 : -(1 : W) = BitVec.allOnes 64 := rfl
  simp only [e, lo, asr_one, halvedStep, word_ones, show word (-2) = BitVec.allOnes 64 - 1 from rfl]
  rcases b with b | b <;> rcases t with ⟨t, u⟩ | ⟨t, u⟩ <;> simp only [b, t, u, n1, zW, mux, Op.eval, W.ofBool] <;>
    simp [BitVec.xor_allOnes, BitVec.and_allOnes, BitVec.not_eq_neg_add, -BitVec.reduceAllOnes] <;> grind

theorem steps_eval (G : Gives F) (a g c : W) : F.fn 1 [a, g, c] = let r := Nat.repeat halvedStep 30 ⟨a, g, c⟩; [r.a, r.g, r.c] := by
  have sat := steps.nodes_sat F [a, g, c] (by decide)
  have i0 := steps.nodes_in F [a, g, c]
  rw [G 1 steps rfl, Fn.eval]
  generalize steps.nodes F.fn _ = σ at sat i0
  exact (chained_sat (C := F) (σ := σ) (k := 3) (rest := []) (fun j w => w = let r := Nat.repeat halvedStep j ⟨a, g, c⟩; [r.a, r.g, r.c])
    (.replicate 29 0) 0 3 0 (nodes 0 3) (by rw [List.append_nil]; exact sat) (fun j d w hj hw => by
      obtain rfl : d = 0 := List.eq_of_mem_replicate (n := 30) (List.mem_of_getElem? hj)
      rw [hw, G 0 step rfl, step_eval]; rfl)
    (by simp [nodes, List.range_succ, Atom.eval, i0 0 (by decide), i0 1 (by decide), i0 2 (by decide), Nat.repeat])).1

theorem sx_congr {a b : W} {x : Int} (h : Md 32 a x) (k : Md 32 b x) : sx 32 a = sx32 b := by
  have := a.isLt; have := b.isLt
  unfold Md at h k
  have e : b <<< 32 = word ((if 2 * (a.toNat % 2 ^ 32) < 2 ^ 32 then (a.toNat % 2 ^ 32 : Nat) else (a.toNat % 2 ^ 32 : Nat) - (2 ^ 32 : Nat) : Int) * 2 ^ 32) := by
    rw [← word_of_toNat b, word_shl]; exact word_congr (by split <;> omega)
  rw [sx32, e, sar_word (by split <;> omega) (by split <;> omega), Int.mul_ediv_cancel _ (by norm_num)]; rfl

def words (T : Mat) : List W := [word T.u, word T.v, word T.q, word T.r]
theorem md_self (k : Nat) (a : W) : Md k a a.toNat := by simp [Md]

theorem group_eval (G : Gives F) (s : State) (ho : s.f % 2 = 1) (hy : |s.y| ≤ 2 ^ 40) :
    F.fn 3 [word (-s.f % 2 ^ 30), word (s.g % 2 ^ 30), word (-(s.y + 1))] = words (mat halfDelta s 30).conj ++ [word (-((run halfDelta s 30).y + 1))] := by
  have e (f g t : W) : group.eval F [f, g, t] =
      let n (i : W) := i * (2 - f * i); let i := n (n (n ((f + upW f 1 63) ^^^ 2))); let s := F.fn 1 [c1 f 1 63, g ||| word (2 ^ 61), t]
      let a := word (2 ^ 30) + upW (s.getD 0 0) 1 63; let v := asrW a 31; let r := asrW (word (2 ^ 30) + s.getD 1 0) 31
      [sx 32 (m32 (c2 (word (2 ^ 30)) 0 31 a 1 33 - g * v) i), v, sx 32 (m32 (upW (s.getD 1 0) 30 34 - g * r) i), r, s.getD 2 0] := by kernel_rfl
  obtain ⟨i0, fit⟩ := halvedInit_eq (N := 30) (by omega) (by omega) s ho
  obtain ⟨a, u, v, q, r, -⟩ := halvedGroup_holds (N := 30) (k := 30) (by omega) (by omega) (by omega) (by omega) s ho (by omega)
    (fh := word (-s.f / 2 ^ 30)) (gh := word (s.g / 2 ^ 30)) (dvd_word (by omega) (by simp)) (dvd_word (by omega) (by simp))
  obtain ⟨b1, b2⟩ := run_abs_le halfDelta (s.halvedPacked 30) fit.1 (B := 2 ^ 61 + 2 ^ 30) (by simp only [State.halvedPacked]; rw [abs_le]; omega)
    (by simp only [State.halvedPacked]; rw [abs_le]; omega) 30
  have h1 (f : W) : c1 f 1 63 = f >>> 1 := BitVec.eq_of_toNat_eq (by have := f.isLt; rw [c1_toNat _ _ (by omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega)
  have h2 : word (s.g % 2 ^ 30) ||| word (2 ^ 61) = word (s.g % 2 ^ 30) + word (2 ^ (2 * 30 + 1)) := by
    rw [word_add]; exact word_or_pow (by omega) (by omega) (by omega)
  have h3 (f : W) : f + upW f 1 63 = 3 * f := by rw [← word_of_toNat f, upW_one, word_add, show (3 : W) = word 3 from rfl, word_mul]; congr 1; ring
  simp only [halvedGroup, halvedFinish, halvedInit] at a u v q r i0
  rw [G 3 group rfl, e, h1, h2, h3, steps_eval G]
  simp only [words, ← a, ← u, ← v, ← q, ← r, List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append]
  rw [i0, halved_run fit 30 (by simp only [State.halvedPacked]; omega)]
  generalize run halfDelta (s.halvedPacked 30) 30 = t at b1 b2
  rw [abs_le] at b1 b2
  have ev : asrW (word (2 ^ 30) + upW (word ((-t.f - 1) / 2)) 1 63) 31 = sar (word ((-t.f - 1) / 2) + word (2 ^ (30 - 1))) 30 := by
    rw [upW_one, word_add, word_add, asrW_word (by omega) (by omega) (by omega), sar_word (by omega) (by omega)]; congr 1; omega
  have er : asrW (word (2 ^ 30) + word t.g) 31 = sar (word t.g + word (2 ^ 30)) (30 + 1) := by
    rw [word_add, word_add, asrW_word (by omega) (by omega) (by omega), sar_word (by omega) (by omega), add_comm]
  simp only [halvedRegs, ev, er]
  generalize sar (word ((-t.f - 1) / 2) + _) 30 = V
  generalize sar (word t.g + _) (30 + 1) = R
  generalize (-t.f - 1) / 2 = X
  change [sx 32 (m32 _ (inv40 _)), _, sx 32 (m32 _ (inv40 _)), _, _] = _
  generalize inv40 _ = I
  generalize word (s.g % 2 ^ 30) = g
  have sh (w : W) (k : Nat) : Md 32 (w <<< k) (2 ^ k * w.toNat) := by conv => enter [2]; rw [← word_of_toNat w, word_shl]
                                                                      exact (Md.word (by omega) _).congr (by simp [mul_comm])
  have col {A B : W} {z : Int} (w : W) (hA : Md 32 A (2 ^ 30 * z)) (hB : Md 32 B z) : sx 32 (m32 (A - g * w) I) = sx32 ((B - w <<< (30 + 1)) * I <<< 30 - w * (g * I)) :=
    sx_congr ((hA.sub (by omega) ((md_self 32 g).mul (by omega) (md_self 32 w))).m32 (md_self 32 I))
      ((((hB.sub (by omega) (sh w _)).mul (by omega) (sh I 30)).sub (by omega) ((md_self 32 w).mul (by omega) ((md_self 32 g).mul (by omega) (md_self 32 I)))).congr
        ⟨-(2 ^ 29 * w.toNat * I.toNat), by ring⟩)
  rw [col (z := 2 * X + 1) (B := 2 * word X + 1) V ?_ (((Md.word (by omega) 2).mul (by omega) (Md.word (by omega) X)).add (by omega) (Md.word (by omega) 1)),
    col (z := t.g) (B := word t.g) R (((Md.word (by omega) t.g).up (k := 30) (len := 34) (by omega)).mono (by omega)) (Md.word (by omega) _)]
  have := word_toNat (2 ^ 30 + 2 * X)
  rw [upW_one, word_add, Md, c2_toNat _ _ _ _ (by omega), show (word (2 ^ 30)).toNat = 2 ^ 30 from rfl]; omega

/-! ## Limbs -/

def half (w : W) (h : Nat) : W := c1 w (32 * h) 32
def veiled (w : W) : W := w ^^^ 0x5555555555555555
theorem half_veiled (w : W) {h : Nat} (k : h < 2) : half (veiled w) h = half w h ^^^ 0x55555555 := by
  apply BitVec.eq_of_toNat_eq
  rw [half, half, BitVec.toNat_xor, c1_toNat _ _ (by omega), c1_toNat _ _ (by omega), veiled, BitVec.toNat_xor, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]
  congr 1; interval_cases h <;> rfl
theorem half_pair (a b : W) : half (c2 a 0 32 b 0 32) 0 = t32W a ∧ half (c2 a 0 32 b 0 32) 1 = t32W b := by
  constructor <;> apply BitVec.eq_of_toNat_eq <;> rw [half, t32W, c1_toNat _ _ (by omega), c1_toNat _ _ (by omega), c2_toNat _ _ _ _ (by omega)] <;> omega
theorem sval_word {a : Int} (h : |a| < 2 ^ 31) : W.sval (word a) 32 = a := by
  have := word_toNat a; rw [abs_lt] at h; simp only [W.sval]; split <;> omega
theorem md_sval (a : W) : Md 32 a (a.sval 32) := by simp only [Md, W.sval]; split <;> omega
theorem sval_md {a : W} {x : Int} (h : Md 32 a x) (b : |x| < 2 ^ 31) : a.sval 32 = x := by rw [abs_lt] at b; unfold Md at h; simp only [W.sval]; split <;> omega

theorem low_eval {a b : W} {A B f g : Int} {T : Mat} (h : ∀ k < 2, ∀ w ∈ [a, b], 0 ≤ (half (veiled w) k).sval 32 ∧ (half (veiled w) k).sval 32 < 2 ^ 30)
    (hA : (2 : Int) ^ 60 ∣ (half (veiled a) 0).sval 32 + 2 ^ 30 * (half (veiled b) 0).sval 32 - A) (hB : (2 : Int) ^ 60 ∣ (half (veiled a) 1).sval 32 + 2 ^ 30 * (half (veiled b) 1).sval 32 - B)
    (e1 : 2 ^ 30 * f = T.u * A + T.v * B) (e2 : 2 ^ 30 * g = T.q * A + T.r * B) : low.eval F (words T ++ [a, b]) = [word (f % 2 ^ 30), word (g % 2 ^ 30)] := by
  have e : low.eval F (words T ++ [a, b]) = let j (k : Nat) := half (veiled a) k ||| upW (half (veiled b) k) 30 32
      [c1 (word T.u * j 0 + word T.v * j 1) 30 30, c1 (word T.q * j 0 + word T.r * j 1) 30 30] := by kernel_rfl
  have j {k} (hk : k < 2) {Z} (z : (2 : Int) ^ 60 ∣ (half (veiled a) k).sval 32 + 2 ^ 30 * (half (veiled b) k).sval 32 - Z) :
      Md 60 (half (veiled a) k ||| upW (half (veiled b) k) 30 32) Z := by
    have p := h k hk a (by simp); have q := h k hk b (by simp)
    have u (w : W) : (half w k).toNat < 2 ^ 32 := by rw [half, c1_toNat _ _ (by omega)]; omega
    have := u (veiled a); have := u (veiled b)
    generalize half (veiled a) k = x at *; generalize half (veiled b) k = y at *
    simp only [W.sval] at p q z
    rw [Md, BitVec.toNat_or, upW, c2_toNat _ _ _ _ (by omega)]
    split at p <;> split at q <;> try omega
    simp only [*, if_true] at z
    rw [show (0 : W).toNat / 2 ^ 0 % 2 ^ 30 = 0 from rfl, Nat.zero_add, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  have row {u v z : Int} (e : 2 ^ 30 * z = u * A + v * B) {x y} (hx : Md 60 x A) (hy : Md 60 y B) : c1 (word u * x + word v * y) 30 30 = word (z % 2 ^ 30) := by
    have := ((Md.word (by omega) u).mul (by omega) hx).add (by omega) ((Md.word (by omega) v).mul (by omega) hy)
    have t := word_toNat (z % 2 ^ 30)
    rw [← e, Md] at this
    apply BitVec.eq_of_toNat_eq; rw [c1_toNat _ _ (by omega)]; omega
  rw [e]; simp only [row e1 (j (by omega) hA) (j (by omega) hB), row e2 (j (by omega) hA) (j (by omega) hB)]

theorem multiple_eval (u v d e i : W) : ∃ j : Int, (0 ≤ j ∧ j < 2 ^ 30) ∧ multiple.eval F [u, v, d, e, i] = [word j] ∧
    (2 : Int) ^ 30 ∣ j - (u.sval 32 * d.sval 32 + v.sval 32 * e.sval 32) * i.toNat := by
  have e0 : multiple.eval F [u, v, d, e, i] = [c1 (m32 (t32W (m32 u d) + m32 v e) i) 0 30] := by kernel_rfl
  have := ((((md_sval u).m32 (md_sval d)).t32.add (by omega) ((md_sval v).m32 (md_sval e))).m32 (md_self 32 i)).mono (show 30 ≤ 32 by omega)
  rw [e0, this.cut]; exact ⟨_, by constructor <;> omega, rfl, by rw [← neg_sub]; exact Int.dvd_self_sub_emod.neg_right⟩

/-- The sums of the columns, each with the carry from below. -/
def sums (p : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => p k + sums p k / 2 ^ 30
theorem sums_num (p : Nat → Int) : ∀ n, num 30 p 0 n = num 30 (fun k => sums p (k + 1) % 2 ^ 30) 0 n + sums p n / 2 ^ 30 * 2 ^ (30 * n)
  | 0 => by simp [num, sums]
  | n + 1 => by
    have := Int.mul_ediv_add_emod (sums p (n + 1)) (2 ^ 30)
    rw [num, num, sums_num p n, Nat.zero_add, Nat.mul_succ, pow_add]
    rw [sums] at this ⊢; linear_combination (-2 ^ (30 * n) : Int) * this

def carried (F : Calls) (x : List W) : Nat → W
  | 0 => 0
  | k + 1 => (F.fn 5 [x.getD 0 0, x.getD 1 0, x.getD 2 0, carried F x k, x.getD (3 + 3 * k) 0, x.getD (4 + 3 * k) 0, x.getD (5 + 3 * k) 0]).getD 0 0

/-- A lane: what is dropped and the new limbs, from the products of the columns. -/
theorem lane_eval (G : Gives F) (x : List W) (p : Nat → Int)
    (hp : ∀ k < 18, p k = (x.getD 0 0).sval 32 * (x.getD (3 + 3 * k) 0).sval 32 + (x.getD 1 0).sval 32 * (x.getD (4 + 3 * k) 0).sval 32 + (x.getD 2 0).sval 32 * (x.getD (5 + 3 * k) 0).sval 32)
    (small : ∀ k < 18, |p k| ≤ 2 ^ 61 + 2 ^ 60) (top : |p 17| ≤ 2 ^ 60 + 2 ^ 51) :
    let y (k : Nat) := (t32W ((F.fn 6 x).getD k 0)).sval 32
    (∀ k < 18, 0 ≤ y k ∧ y k < 2 ^ 30) ∧ y 0 = p 0 % 2 ^ 30 ∧ num 30 p 0 18 = y 0 + 2 ^ 30 * num 30 y 1 18 := by
  have e : lane.eval F x = (List.range 18).map (fun k => c1 (carried F x (k + 1)) 0 30) ++ [c1 (carried F x 18) 30 32] := by kernel_rfl
  have l (u v j c a b m : W) : limb.eval F [u, v, j, c, a, b, m] = [sx 32 u * sx 32 a + sx 32 v * sx 32 b + sx 32 j * sx 32 m + sar c 30] := by kernel_rfl
  have c : ∀ k ≤ 18, carried F x k = word (sums p k) ∧ |sums p k| < 2 ^ 62 := fun k hk => by
    induction k with
    | zero => exact ⟨rfl, by simp [sums]⟩
    | succ k ih =>
      obtain ⟨i, b⟩ := ih (by omega)
      have := small k hk
      rw [abs_lt] at b ⊢; rw [abs_le] at this
      refine ⟨?_, by rw [sums]; omega⟩
      rw [carried, G 5 limb rfl, l, i, sar_word (by omega) (by omega), sums, hp k hk]
      simp only [List.getD_cons_zero, show ∀ w, sx 32 w = word (w.sval 32) from fun _ => rfl, word_mul, word_add]
  intro y
  have y1 : ∀ k < 18, y k = sums p (k + 1) % 2 ^ 30 := fun k hk => by
    simp only [y, G 6 lane rfl, e]
    rw [List.getD_append _ _ _ _ (by simpa), List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range, (c _ hk).1, (Md.word (by omega) _).cut]
    exact sval_md (Md.word (by omega) _).t32 (by rw [abs_lt]; omega)
  have y2 : y 18 = sums p 18 / 2 ^ 30 := by
    have := (c 17 (by omega)).2
    simp only [y, G 6 lane rfl, e]
    rw [List.getD_append_right _ _ _ _ (by simp), (c 18 le_rfl).1]
    exact sval_md (md_high ((c 18 le_rfl).2.trans (by norm_num))).t32 (by rw [sums]; rw [abs_lt] at *; rw [abs_le] at top; omega)
  refine ⟨fun k hk => by rw [y1 k hk]; omega, by rw [y1 0 (by omega)]; simp [sums], ?_⟩
  have s (v : Nat → Int) : ∀ n, num 30 v 0 (n + 1) = v 0 + 2 ^ 30 * num 30 v 1 n := fun n => by
    induction n with
    | zero => simp [num]
    | succ n ih => rw [num, ih, num, Nat.zero_add, Nat.add_comm 1 n]; ring
  rw [← s, num.eq_2 30 y 0 18, sums_num, Nat.zero_add, y2, num_congr (v := y) (s' := 0) fun i hi => by rw [Nat.zero_add, y1 i hi]]

end NistP.GoSmall.Asm.Lag
