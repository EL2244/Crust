import NistP.GoSmall.Check.Divide
import NistP.Cert.Inv.ByteSteps
import NistP.Cert.Inv.NeonShort
import NistP.Inversion.PackedScaled
/-! # A group of 24 steps on words, and its matrix (divide and divide30) -/
namespace NistP.GoSmall.Asm.Divide
open Isa NistP.Inversion NistP.Cert.Inv NistP.Cert.Inv.Neon
variable {F : Calls}

/-- The first words of a group, and the byte of the counter. -/
def wordF (f : ℤ) : W := word (64 * (f % 2 ^ 24))
def wordG (g : ℤ) : W := word (128 * (g % 2 ^ 24) + 2 ^ 62)
def Counts (y : W) (c : ℤ) : Prop := ((y.toNat % 256 : ℕ) : ℤ) = (128 - c) % 256

def mu (a b : W) : W := Op.eval .mul32u a b 0
theorem mu_eq (a b : W) : mu a b = m32 a b := by
  apply BitVec.eq_of_toNat_eq
  simp only [mu, Op.eval, m32, t32W, BitVec.toNat_mul, c1_toNat _ _ (show 32 ≤ 64 by omega), BitVec.toNat_ofNat]; simp
theorem _root_.NistP.Cert.Inv.Neon.Md.mu {k a b x y} (h : Md k a x) (g : Md k b y) (hk : k ≤ 32 := by omega) : Md k (mu a b) (x * y) := mu_eq a b ▸ h.m32 g hk

theorem c1_word {a : ℤ} (h0 : 0 ≤ a) (h1 : a < 2 ^ 63) {lo len : ℕ} (h : lo + len = 64) : c1 (word a) lo len = word (a / 2 ^ lo) := by
  rw [← sar_word (by omega) h1]
  apply BitVec.eq_of_toNat_eq
  have := word_toNat a
  rw [c1_toNat _ _ (by omega), sar, BitVec.sshiftRight_eq_of_msb_false (by rw [msb_word]; simp; omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_add, h]; exact BitVec.isLt _))

theorem md_eq {k a x} (h : Md k a x) (hk : k ≤ 64) : c1 a 0 k = word (x % 2 ^ k) := by
  have p : (0 : ℤ) < 2 ^ k := by positivity
  have l : (2 : ℤ) ^ k ≤ 2 ^ 64 := pow_le_pow_right₀ (by omega) hk
  have a0 := Int.emod_nonneg x p.ne'
  have a1 := Int.emod_lt_of_pos x p
  apply BitVec.eq_of_toNat_eq
  zify
  rw [c1_toNat _ _ hk, word_toNat, Int.emod_eq_of_lt a0 (by omega)]
  push_cast
  rw [Int.ediv_one]; exact (Int.emod_emod_of_dvd _ dvd_rfl).symm.trans ((Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h)) ▸ Int.emod_emod_of_dvd _ dvd_rfl)

theorem inverse_spec {f : ℤ} (ho : f % 2 = 1) : ∃ i I, inverse.eval F [wordF f] = [i] ∧ Md 32 i I ∧ (2 : ℤ) ^ 32 ∣ I * (f % 2 ^ 24) - 1 := by
  have e (a : W) : inverse.eval F [a] = let t := c1 a 6 58; let n := fun i => mu i (2 - mu i t); [n (n (n ((t + t + t) ^^^ 2)))] := by kernel_rfl
  have t : c1 (wordF f) 6 58 = word (f % 2 ^ 24) := by rw [wordF, c1_word (by omega) (by omega) rfl]; congr 1; omega
  have o : f % 2 ^ 24 % 2 = 1 := by omega
  simp only [e, t]
  generalize f % 2 ^ 24 = a at o
  have n {i I} (h : Md 32 i I) : Md 32 (mu i (2 - mu i (word a))) (I * (2 - a * I)) :=
    h.mu (((Md.word (by omega) 2).sub (by omega) (h.mu (Md.word (by omega) a))).congr ⟨0, by ring⟩)
  rw [show word a + word a + word a = 3 * word a by bv_omega]
  exact ⟨_, _, rfl, n (n (n (show Md 32 _ (3 * word a ^^^ 2).toNat by simp [Md]))), (by norm_num : (2 : ℤ) ^ 32 ∣ 2 ^ 40).trans (newton_inv (newton_inv (newton_inv (inv5 o))))⟩

theorem low_g (g : ℤ) : Md 32 (c1 (wordG g) 7 57) (g % 2 ^ 24) := by
  rw [wordG, c1_word (by omega) (by omega) rfl]; exact (Md.word (by omega) _).congr (by omega)

theorem marked_eq {a x} (h : Md 31 a (128 * x)) : c2 a 0 31 (2 ^ 31) 0 32 = wordG x := by
  have := word_toNat (128 * (x % 2 ^ 24) + 2 ^ 62)
  apply BitVec.eq_of_toNat_eq
  rw [c2_toNat _ _ _ _ (by omega), show (2 ^ 31 : W).toNat = 2 ^ 31 from rfl, wordG]
  unfold Md at h; omega

theorem joint_spec {f g v r z : ℤ} {c : W} (hf : |f| < 2 ^ 24) (hg : |g| < 2 ^ 24) (hv : |v| ≤ 2 ^ 24) (hr : |r| ≤ 2 ^ 24) (hc : Md 30 c (64 * z)) :
    Divide.joint.eval F [word (64 * (f + 2 ^ 31 * v)), word (128 * (g + 2 ^ 31 * r)), c] = [wordF (f + v * z), wordG (g + r * z)] := by
  have e (A G : W) : Divide.joint.eval F [A, G, c] = let v := sar (A + word (2 ^ 36)) 37; let r := sar (G + word (2 ^ 37)) 38
      [c1 (t32W A + t32W (t32W v * t32W c)) 0 30, c2 (G + upW (t32W r * t32W c) 1 32) 0 31 (2 ^ 31) 0 32] := by kernel_rfl
  rw [abs_lt] at hf hg; rw [abs_le] at hv hr
  have ev : sar (word (64 * (f + 2 ^ 31 * v)) + word (2 ^ 36)) 37 = word v := by rw [word_add, sar_word (by omega) (by omega)]; congr 1; omega
  have er : sar (word (128 * (g + 2 ^ 31 * r)) + word (2 ^ 37)) 38 = word r := by rw [word_add, sar_word (by omega) (by omega)]; congr 1; omega
  simp only [e, ev, er]
  have a := ((Md.word (k := 30) (by omega) (64 * (f + 2 ^ 31 * v))).t32.add (by omega) ((Md.word (by omega) v).m32 hc).t32).congr (y := 64 * (f + v * z)) ⟨128 * v, by ring⟩
  have u : Md 31 (upW (t32W (word r) * t32W c) 1 32) (2 * (r * (64 * z))) := by
    have := (Md.word (k := 30) (by omega) r).m32 hc
    simp only [m32] at this
    generalize t32W (word r) * t32W c = w at this ⊢
    unfold Md at this ⊢
    rw [upW, c2_toNat _ _ _ _ (by omega)]; simp; omega
  have b := ((Md.word (k := 31) (by omega) (128 * (g + 2 ^ 31 * r))).add (by omega) u).congr (y := 128 * (g + r * z)) ⟨128 * r, by ring⟩
  rw [marked_eq b, show t32W (word v) * t32W c = m32 (word v) c from rfl, md_eq a (by omega), wordF]
  congr 2; omega

/-- The functions of the table that a group calls. -/
structure Words (F : Calls) : Prop where
  next : ∀ j < 3, ∀ x, F.fn j x = (Byte.next j).eval F x
  steps : ∀ x, F.fn 3 x = (Byte.steps 0 1 23).eval F x
  inverse : ∀ x, F.fn 5 x = Divide.inverse.eval F x
  gamma : ∀ x, F.fn 6 x = Divide.gamma.eval F x
  joint : ∀ x, F.fn 7 x = Divide.joint.eval F x

/-- STATUS: the functions on words of a group give 1/f0, the packed run of 24 divsteps, and the first words of the next group. -/
theorem Words.spec (H : Words F) {s : State} (ho : s.f % 2 = 1) (hy : |s.y| ≤ 110) {y fh gh : W} (c : Counts y s.y) (hf : Md 24 fh (s.f / 2 ^ 24)) (hg : Md 24 gh (s.g / 2 ^ 24)) :
    let T := mat periodThree s 24
    let t := Inversion.run periodThree (s.low 24) 24
    let s' := Inversion.run periodThree s 24
    ∃ i I y' n, F.fn 5 [wordF s.f] = [i] ∧ Md 32 i I ∧ (2 : ℤ) ^ 32 ∣ I * (s.f % 2 ^ 24) - 1 ∧
      F.fn 3 [wordF s.f, wordG s.g, y, 0] = [word (64 * (t.f + 2 ^ 31 * T.v)), word (128 * (t.g + 2 ^ 31 * T.r)), y', n] ∧ Counts y' s'.y ∧
      F.fn 7 [word (64 * (t.f + 2 ^ 31 * T.v)), word (128 * (t.g + 2 ^ 31 * T.r)), (F.fn 6 [c1 (wordG s.g) 7 57, i, fh, gh]).getD 0 0] = [wordF s'.f, wordG s'.g] := by
  intro T t s'
  obtain ⟨i, I, e, mi, hi⟩ := inverse_spec (F := F) ho
  have o0 := s.low_odd ho (N := 24) (by omega)
  have fit := State.packed_fits (N := 24) (a := 31) (by omega) (by omega) (by omega) s ho
  have eg : wordG s.g = word (128 * (s.packed 24 31).g) := by rw [wordG, State.packed]; congr 1; ring
  have d : periodThree.drop 0 = periodThree := periodThree_drop 0
  obtain ⟨a, y', n, es, ra, ry, -⟩ := Byte.steps_rep H.next (f := 0) (k := 0) (t := 23) (x := [wordF s.f, wordG s.g, y, 0]) fit
    (by rw [d, show periodThree.incs 23 = 15 by decide]; simp only [State.packed]; omega) rfl (by
      rw [H.next 0 (by omega), Byte.next_eval _ (by omega), eg]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [(scaled_facts (.inl rfl) fit.2.2.2.1 fit.2.2.2.2).1]
      exact Byte.step_rep (k := 0) ⟨rfl, c, nofun⟩ (index_word _) rfl fit.1 (by simp only [State.packed]; omega))
  obtain ⟨em, ey⟩ := mat_low periodThree s ho 24
  have ep : Inversion.run periodThree (s.packed 24 31) 24 = _ := run_packed periodThree (s.low 24) o0 24 (2 ^ 31)
  rw [d, show 23 + 1 = 24 from rfl, ep, em] at es ra ry
  subst ra
  refine ⟨i, I, y', n, (H.inverse _).trans e, mi, hi, (H.steps _).trans es, ey ▸ ry, ?_⟩
  have g : Divide.gamma.eval F [c1 (wordG s.g) 7 57, i, fh, gh] = [upW (gh - mu (mu i (c1 (wordG s.g) 7 57)) fh) 6 58] := by kernel_rfl
  have z : Md 24 (gh - mu (mu i (c1 (wordG s.g) 7 57)) fh) _ := hg.sub (by omega) (((mi.mu (low_g s.g)).mono (by omega)).mu hf)
  generalize gh - _ = w at g z
  have u : Md 30 (upW w 6 58) (64 * (s.g / 2 ^ 24 - I * (s.g % 2 ^ 24) * (s.f / 2 ^ 24))) := by
    generalize s.g / 2 ^ 24 - _ = γ at z ⊢
    unfold Md at z ⊢
    rw [upW, c2_toNat _ _ _ _ (by omega)]; simp; omega
  obtain ⟨z1, z2⟩ := run_low_abs_lt periodThree s ho (N := 24) (by omega) 24
  obtain ⟨n1, n2⟩ := mat_rowsLe periodThree s 24
  have jt := Inversion.joint periodThree (s.low 24) o0 (N := 24) (j := 24) le_rfl (s.f / 2 ^ 24) (s.g / 2 ^ 24) (w := -I)
    (γ := s.g / 2 ^ 24 - I * (s.g % 2 ^ 24) * (s.f / 2 ^ 24)) (by convert ((by norm_num : (2 : ℤ) ^ 24 ∣ 2 ^ 32).trans hi).neg_right using 1; simp only [State.low]; ring)
    (by simp only [State.low]; exact ⟨0, by ring⟩)
  rw [show (⟨(s.low 24).y, (s.low 24).f + s.f / 2 ^ 24 * 2 ^ 24, (s.low 24).g + s.g / 2 ^ 24 * 2 ^ 24⟩ : State) = s by
    cases s; simp only [State.low, State.mk.injEq, true_and]; omega, em] at jt
  rw [H.gamma, g, H.joint, List.getD_cons_zero, joint_spec z1 z2 ((le_add_of_nonneg_left (abs_nonneg _)).trans n1) ((le_add_of_nonneg_left (abs_nonneg _)).trans n2) u, wordF, wordF, wordG, wordG,
    Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd jt.2.1), Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd jt.2.2)]

/-- The first entry of a row by a division modulo 2^32: z is the number after the group. -/
theorem first_entry {f g u v z I : ℤ} (hI : (2 : ℤ) ^ 32 ∣ I * f - 1) (h : 2 ^ 24 * z = u * f + v * g) {a b c i : W} (ha : Md 32 a (2 ^ 24 * z)) (hb : Md 32 b g) (hc : Md 32 c v)
    (hi : Md 32 i I) : Md 32 (mu (a - mu b c) i) u :=
  ((ha.sub (by omega) (hb.mu hc)).mu hi).congr (by convert hI.mul_left u using 1; linear_combination I * h)

theorem column_spec {f g u v z I : ℤ} (hI : (2 : ℤ) ^ 32 ∣ I * f - 1) (h : 2 ^ 24 * z = u * f + v * g) (hz : |z| < 2 ^ 24) (hu : |u| + |v| ≤ 2 ^ 24) {b i : W} (hb : Md 32 b g)
    (hi : Md 32 i I) : Divide.column.eval F [word (128 * (z + 2 ^ 31 * v)), b, i] = [word u, word v, word z] := by
  have e (a : W) : Divide.column.eval F [a, b, i] = let v := sar (a + word (2 ^ 37)) 38; let r := sar (upW a 26 38) 33
      [sar (upW (mu (upW r 24 40 - mu b v) i) 32 32) 32, v, r] := by kernel_rfl
  have := abs_nonneg u; have := abs_nonneg v
  have v1 : |v| ≤ 2 ^ 24 := by omega
  have u1 : |u| ≤ 2 ^ 24 := by omega
  rw [abs_lt] at hz; rw [abs_le] at v1 u1
  have ev : sar (word (128 * (z + 2 ^ 31 * v)) + word (2 ^ 37)) 38 = word v := by rw [word_add, sar_word (by omega) (by omega)]; congr 1; omega
  have up {a x k l} (h : Md l a x) (e : k + l = 64) : upW a k l = word (2 ^ k * x) := by
    have := md_eq (e ▸ h.up e.le) le_rfl
    rw [show c1 (upW a k l) 0 64 = upW a k l from BitVec.eq_of_toNat_eq (by rw [c1_toNat _ _ le_rfl]; simpa using BitVec.isLt _)] at this
    exact this.trans (word_congr (by omega))
  have er : sar (upW (word (128 * (z + 2 ^ 31 * v))) 26 38) 33 = word z := by
    rw [up ((Md.word (by omega) _).congr (y := 128 * z) ⟨v, by ring⟩) rfl, sar_word (by omega) (by omega)]; congr 1; omega
  simp only [e, ev, er]
  rw [up (first_entry hI h (((Md.word (by omega) z).up (k := 24) (len := 40) le_rfl).mono (by omega)) hb (Md.word (by omega) v) hi) rfl, sar_word (by omega) (by omega)]
  congr 2; omega

/-- STATUS: a group of divide gives the next words, the counter, and the rows of the matrix with the numbers after the run on the low bits. -/
theorem Words.group (H : Words F) (col : ∀ x, F.fn 8 x = Divide.column.eval F x) {s : State} (ho : s.f % 2 = 1) (hy : |s.y| ≤ 110) {y fh gh : W} (c : Counts y s.y)
    (hf : Md 24 fh (s.f / 2 ^ 24)) (hg : Md 24 gh (s.g / 2 ^ 24)) :
    let T := mat periodThree s 24
    let t := Inversion.run periodThree (s.low 24) 24
    let s' := Inversion.run periodThree s 24
    ∃ y', Divide.group.eval F [wordF s.f, wordG s.g, y, fh, gh] = [wordF s'.f, wordG s'.g, y', word T.u, word T.v, word t.f, word T.q, word T.r, word t.g] ∧ Counts y' s'.y := by
  intro T t s'
  obtain ⟨i, I, y', n, e1, mi, hi, e2, c', e3⟩ := H.spec ho hy c hf hg
  have e (a b : W) : Divide.group.eval F [a, b, y, fh, gh] =
      let i := (F.fn 5 [a]).getD 0 0; let g := c1 b 7 57; let s := F.fn 3 [a, b, y, 0]
      let j := F.fn 7 [s.getD 0 0, s.getD 1 0, (F.fn 6 [g, i, fh, gh]).getD 0 0]
      let p := F.fn 8 [s.getD 0 0 + s.getD 0 0, g, i]; let q := F.fn 8 [s.getD 1 0, g, i]
      [j.getD 0 0, j.getD 1 0, s.getD 2 0, p.getD 0 0, p.getD 1 0, p.getD 2 0, q.getD 0 0, q.getD 1 0, q.getD 2 0] := by kernel_rfl
  obtain ⟨z1, z2⟩ := run_low_abs_lt periodThree s ho (N := 24) (by omega) 24
  obtain ⟨n1, n2⟩ := mat_rowsLe periodThree s 24
  obtain ⟨m1, m2⟩ := mat_spec periodThree (s.low 24) (s.low_odd ho (by omega)) 24
  rw [(mat_low periodThree s ho 24).1] at m1 m2
  refine ⟨y', ?_, c'⟩
  simp only [e, e1, e2, List.getD_cons_zero, List.getD_cons_succ, e3, col, word_add]
  rw [show ∀ a : ℤ, 64 * a + 64 * a = 128 * a from fun a => by ring, column_spec hi m1 z1 n1 (low_g _) mi, column_spec hi m2 z2 n2 (low_g _) mi]; rfl

end NistP.GoSmall.Asm.Divide
