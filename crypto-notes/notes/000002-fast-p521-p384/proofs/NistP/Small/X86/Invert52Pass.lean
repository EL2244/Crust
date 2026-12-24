import NistP.Small.X86.Invert52Front
import NistP.Small.X86.Invert52Long
import NistP.Inversion.CountThree
/-! # INVERT with IFMA: the passes, the start and the end -/
namespace NistP.Small.X86.Inv52
open Isa NistP.Inversion NistP.Cert.Inv NistP.Cert.Inv.Neon NistP.Small.Inv
set_option exponentiation.threshold 700
set_option maxRecDepth 8000
variable {F : Calls} {m : ℕ}

/-! ## Each pass changes the signs -/

theorem run_flip (r : Rule) (s : State) (ho : s.f % 2 = 1) : ∀ n, run r (flip s) n = flip (run r s n)
  | 0 => rfl
  | n + 1 => by
    have := run_odd r s ho n
    rw [run, run, run_flip r s ho n]
    generalize run r s n = t at *
    obtain ⟨a, b, c, d⟩ := r n
    cases a <;> cases b <;> simp only [Inversion.step, flip, Inversion.sign, Bool.false_eq_true, if_true, if_false] <;> split_ifs <;> simp only [State.mk.injEq, true_and] <;> omega

def after (m X : ℤ) : ℕ → State
  | 0 => Inversion.start m X
  | i + 1 => flip (run periodThree (after m X i) 51)

theorem state_eq {m X : ℤ} (ho : m % 2 = 1) (i) : let s := run periodThree (Inversion.start m X) (51 * i); after m X i = s ∨ after m X i = flip s := by
  induction i with
  | zero => exact .inl rfl
  | succ i ih =>
    have o := run_odd periodThree (Inversion.start m X) ho (51 * i)
    have : periodThree.drop (51 * i) = periodThree := by rw [show 51 * i = 3 * (17 * i) by ring, periodThree_drop]
    rw [after, Nat.mul_succ, run_add, this]
    rcases ih with e | e <;> rw [e]
    · exact .inr rfl
    · rw [run_flip _ _ o]; exact .inl (by simp [flip])

theorem state_facts {m X : ℤ} (ho : m % 2 = 1) (h0 : 0 ≤ X) (hX : X ≤ m) (i) : let s := after m X i
    s.f % 2 = 1 ∧ |s.y| ≤ 51 * i ∧ |s.f| ≤ m ∧ |s.g| ≤ m ∧ (X = 0 → s.g = 0) := by
  have a := run_odd periodThree (Inversion.start m X) ho (51 * i)
  have b := run_y_abs_le periodThree (Inversion.start m X) (51 * i)
  have c := run_abs_le periodThree (Inversion.start m X) ho (B := m) (by simp only [Inversion.start]; rw [abs_le]; omega) (by simp only [Inversion.start]; rw [abs_le]; omega) (51 * i)
  have d : X = 0 → _ := fun h => (run_of_g_zero periodThree (Inversion.start m X) (Nat.zero_le (51 * i)) h).1
  simp only [Inversion.start, abs_zero, zero_add, Nat.cast_mul, Nat.cast_ofNat] at b
  rcases state_eq (X := X) ho i with e | e <;> simp only [e, flip, abs_neg, neg_eq_zero] <;> exact ⟨by omega, b, c.1, c.2, d⟩

/-! ## One lane of the update -/

def laneW (F : Calls) (u : ℕ) (args : List W) (t : List W → W) (a b m : ℕ → W) : List W :=
  let d := F.fn 15 args
  F.fn u ([d.getD 0 0, d.getD 1 0, d.getD 2 0, d.getD 3 0, d.getD 4 0] ++ t d :: vec a ++ vec b ++ vec m)

/-- The words give the row (P, Q) of the waiting matrix. -/
def Waits (F : Calls) (args : List W) (P Q : ℤ) : Prop := (P + Q) % 2 = 0 ∧ ∃ d0 k0 d1 k1, F.fn 15 args = [d0, k0, d1, k1, word ((P + Q) / 2 - 2 ^ 51)] ∧ Entry d0 k0 P ∧ Entry d1 k1 Q

variable {args : List W} {a b : ℕ → W} {P Q A B Z : ℤ} {short : Bool} {u : ℕ}

theorem lane_exact (hu : ∀ x, F.fn u x = (update (if short then 8 else 11)).eval F x) (h : Waits F args P Q) (ha : Held short a A) (hb : Held short b B) (e : 2 ^ 52 * Z = P * A + Q * B)
    (size : |Z| ≤ if short then 2 ^ 400 else 2 ^ 530) : let y := laneW F u args (fun _ => 0) a b fun _ => 0
    Held short (y.getD · 0) Z ∧ Md 26 (sar (y.getD 11 0) 26) (Z / 2 ^ 26) ∧ ∀ c, Md 52 (sar (y.getD 11 0) 26 - word c + upW (y.getD 12 0) 26 38) (Z / 2 ^ 26 - c) := by
  obtain ⟨ev, d0, k0, d1, k1, ed, h0, h1⟩ := h
  simp only [laneW, ed, hu, List.getD_cons_zero, List.getD_cons_succ]
  obtain ⟨l, w⟩ := held_spec (F := F) (t := 0) (m := fun _ => 0) (M := 0) h0 h1 ev ha hb (by decide) (fun _ => by norm_num) (by decide) (by simpa using e) size
  exact ⟨l, update_high rfl l w⟩

theorem lane_mod (I : Fixed F) (hu : ∀ x, F.fn u x = (update (if short then 8 else 11)).eval F x) (h : Waits F args P Q) (ha : Held short a A) (hb : Held short b B) {i : W} {l : ℕ → W} {M C : ℤ}
    (hm : Limbs l M) (sm : short → M < 2 ^ 416) (hi : (2 : ℤ) ^ 52 ∣ i.toNat * M + 1)
    (rows : |P| + |Q| ≤ 2 ^ 52) (m0 : 0 ≤ M) (sa : |A| ≤ C) (sb : |B| ≤ C) (size : C + M ≤ if short then 2 ^ 400 else 2 ^ 530) :
    ∃ Z t, Held short ((laneW F u args (fun d => (F.fn 17 [a 0, d.getD 0 0, b 0, d.getD 2 0, i]).getD 0 0) a b l).getD · 0) Z ∧ 2 ^ 52 * Z = P * A + Q * B + t * M ∧ |Z| ≤ C + M := by
  obtain ⟨ev, d0, k0, d1, k1, ed, h0, h1⟩ := h
  obtain ⟨t, et, ht, Z, e⟩ := factor_spec (F := F) h0 h1 ha.low hb.low hi
  have s := update_size (j := 0) (N := 52) (t := t.toNat) (d' := Z) m0 rows sa sb (by rw [abs_le]; omega) e.symm
  simp only [pow_zero, one_mul] at s
  simp only [laneW, ed, hu, I 17 _ rfl, et, List.getD_cons_zero, List.getD_cons_succ]
  exact ⟨Z, _, (held_spec (F := F) h0 h1 ev ha hb hm sm ht e.symm (s.trans size)).1, e.symm, s⟩

/-! ## A pass -/

def lanes (v : ℕ → W) (l j : ℕ) : W := v (27 + 4 * j + l)
def argsOf (v : ℕ → W) (p h : ℕ) : List W := [v (7 + h + p), v (11 + h + p), v (23 + h + p), v (15 + 4 * p + h), v (16 + 4 * p + h), v (19 - 4 * p + h), v (20 - 4 * p + h)]

/-- Before pass i: the matrix T waits, and leads to the state after 51 i steps; from i = 1 on the long numbers are those after 51 (i − 1) steps. -/
def At (F : Calls) (m c X : ℤ) (i : ℕ) (y : List W) (short : Bool := false) : Prop :=
  let v := (y.getD · 0)
  y.length = 71 ∧ Short (after m X i) v ∧ ∃ (A B D E : ℤ) (T : Mat), (∀ h, h = 0 ∨ h = 2 → Waits F (argsOf v 0 h) T.u T.v ∧ Waits F (argsOf v 1 h) T.r T.q) ∧ T.RowsLe (2 ^ 52) ∧
    (Held short (lanes v 0) A ∧ Held short (lanes v 1) B ∧ Held short (lanes v 2) D ∧ Held short (lanes v 3) E) ∧
    2 ^ 52 * (after m X i).f = T.u * A + T.v * B ∧ 2 ^ 52 * (after m X i).g = T.q * A + T.r * B ∧ Tracks m X c A D ∧ Tracks m X c B E ∧
    |D| ≤ (i + 4) * m ∧ |E| ≤ (i + 4) * m ∧ (X = 0 → m ∣ D ∧ T.v = 0) ∧ ∀ j, i = j + 1 → A = (after m X j).f ∧ B = (after m X j).g

theorem waits (I : Fixed F) {na nb sa sh u q v r : W} {T T' : Mat} (h1 : Column true na nb sa T'.u T'.v) (h2 : Column true na nb sh T'.q T'.r) (hu : Md 32 u T.u) (hq : Md 32 q T.q)
    (hv : Md 32 v T.v) (hr : Md 32 r T.r) (s : T.RowsLe (2 ^ 26)) (s' : T'.RowsLe (2 ^ 26)) {H : Mat} (e : T'.mul T = H.scale (-2)) (rows : H.RowsLe (2 ^ 51))
    (gt : -2 ^ 51 < H.u ∧ -2 ^ 51 < H.v ∧ -2 ^ 51 < H.q ∧ -2 ^ 51 < H.r) :
    Waits F [na, nb, sa, u, q, v, r] (H.scale (-2)).u (H.scale (-2)).v ∧ Waits F [na, nb, sh, v, r, u, q] (H.scale (-2)).r (H.scale (-2)).q := by
  have := abs_nonneg T.u; have := abs_nonneg T.v; have := abs_nonneg T.q; have := abs_nonneg T.r; have := s.1; have := s.2
  have := rows.1; have := rows.2; have := le_abs_self H.u; have := le_abs_self H.v; have := le_abs_self H.q; have := le_abs_self H.r
  have := abs_nonneg H.u; have := abs_nonneg H.v; have := abs_nonneg H.q; have := abs_nonneg H.r
  simp only [Mat.mul, Mat.scale, Mat.mk.injEq] at e
  simp only [Waits, Mat.scale, I 15 _ rfl]
  exact ⟨⟨by omega, product_spec (I 13 _ rfl) h1 s'.1 hu hq hv hr (by omega) e.1.symm e.2.1.symm (by omega) (by omega)⟩,
    by omega, product_spec (I 13 _ rfl) h2 s'.2 hv hr hu hq (by omega) e.2.2.2.symm e.2.2.1.symm (by omega) (by omega)⟩

/-- What is checked by computation of the numbers of a modulus; N: the passes. -/
def numbersOk (m scale N : ℕ) : Prop :=
  (m % 2 = 1 ∧ 1 < m ∧ m < 2 ^ 521 ∧ N ≤ 28 ∧ 1 ≤ N ∧ (m ≤ 2 ^ 384 ∧ 1014 ≤ 51 * (N - 1) ∨ 1377 ≤ 51 * (N - 1))) ∧ (2 : ℤ) ^ 64 ∣ (BitVec.ofNat 64 (negInv m 64)).toNat * m + 1 ∧
  Limbs (fun j => c1 ((modulus m).getD (j + 1) 0) 0 52) m ∧ ∀ v ∈ [2 * m, 0, 2 * (64 * scale % m)], Limbs ((limbs52 v (2 ^ 51)).getD · 0) (v + 2 ^ 571)
instance {m scale N} : Decidable (numbersOk m scale N) := by unfold numbersOk; infer_instance

theorem pass_by (I : Fixed F) (hu : ∀ x, F.fn u x = (update (if short then 8 else 11)).eval F x) (small : short → m < 2 ^ 384) {s N} (ok : numbersOk m s N) {X c : ℤ} (h0 : 0 ≤ X) (hX : X ≤ m)
    {i : ℕ} (hi : i < 28) {y : List W} (h : At F m c X i y short) : At F m c X (i + 1) ((pass u).eval F ((List.range 71).map (y.getD · 0) ++ (modulus m).flatMap fun w => [w, w])) short := by
  have e' (v : ℕ → W) (w : ℕ → W) : (pass u).eval F ((List.range 71).map v ++ ((List.range 12).map w).flatMap fun w => [w, w]) =
      let row (p h : ℕ) (t : List W → W) (m : ℕ → W) := laneW F u (argsOf v p h) t (lanes v (h + p)) (lanes v (h + 1 - p)) m
      let t (p : ℕ) (d : List W) := (F.fn 17 [lanes v (2 + p) 0, d.getD 0 0, lanes v (3 - p) 0, d.getD 2 0, w 0]).getD 0 0
      let f := row 0 0 (fun _ => 0) fun _ => 0; let g := row 1 0 (fun _ => 0) fun _ => 0
      let d := row 0 2 (t 0) fun j => c1 (w (j + 1)) 0 52; let e := row 1 2 (t 1) fun j => c1 (w (j + 1)) 0 52
      let s := F.fn 18 [v 0, v 1, v 2, v 3, v 4, v 5, v 6, sar (f.getD 11 0) 26, sar (g.getD 11 0) 26, sar (f.getD 11 0) 26 + upW (f.getD 12 0) 26 38,
        sar (g.getD 11 0) 26 - word (2 ^ 27) + upW (g.getD 12 0) 26 38]
      [0, 1, 2, 3, 4, 5, 6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 10, 9, 10, 11, 12, 11, 12, 13, 14, 13, 14].map (s.getD · 0) ++
        (List.range 11).flatMap fun j => [f.getD j 0, g.getD j 0, d.getD j 0, e.getD j 0] := by kernel_rfl
  obtain ⟨⟨odd, -, big, -⟩, inv, lm, -⟩ := ok
  have hM : (m : ℤ) % 2 = 1 := by omega
  have big : (m : ℤ) < 2 ^ 521 := by exact_mod_cast big
  obtain ⟨-, low, A, B, D, E, T, wait, rows, ⟨la, lb, ld, le⟩, e1, e2, td, te, sd, se, z, -⟩ := h
  obtain ⟨ho, hy, sf, sg, hz⟩ := state_facts hM h0 hX i
  have cap : 33 * (m : ℤ) ≤ if short then 2 ^ 400 else 2 ^ 530 := by split; exacts [by have := small ‹_›; omega, by omega]
  have room : ((i : ℤ) + 4) * m + m ≤ if short then 2 ^ 400 else 2 ^ 530 := by have : ((i : ℤ) + 4) * m ≤ 32 * m := mul_le_mul_of_nonneg_right (by omega) (by omega); omega
  have sm (h : short) : (m : ℤ) < 2 ^ 416 := by have := small h; omega
  have inv := (pow_dvd_pow 2 (by omega : 52 ≤ 64)).trans inv
  obtain ⟨lf, f1, f2⟩ := lane_exact hu (wait 0 (.inl rfl)).1 la lb e1 (by omega)
  obtain ⟨lg, g1, g2⟩ := lane_exact hu (wait 0 (.inl rfl)).2 lb la (e2.trans (add_comm ..)) (by omega)
  obtain ⟨D', j, ld', rd, sd'⟩ := lane_mod I hu (wait 2 (.inr rfl)).1 ld le lm sm inv rows.1 (by omega) sd se room
  obtain ⟨E', l, le', re, se'⟩ := lane_mod I hu (wait 2 (.inr rfl)).2 le ld lm sm inv (by have := rows.2; omega) (by omega) se sd room
  obtain ⟨n0, k1, k2, hu', hq, hv, hr⟩ := front_spec I ho (by omega) low f1 g1 (by simpa [word_zero] using f2 0) (g2 _)
  rw [show modulus m = (List.range 12).map ((modulus m).getD · 0) from rfl, e']
  have em : ((mat (periodThree.drop 26) (run periodThree (after m X i) 26) 25).scale (-2)).mul (mat periodThree (after m X i) 26) = (mat periodThree (after m X i) 51).scale (-2) := by
    rw [show 51 = 26 + 25 from rfl, mat_add]; simp only [Mat.scale, Mat.mul, Mat.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have twice {T : Mat} {k : ℤ} (h : T.RowsLe k) : (T.scale (-2)).RowsLe (2 * k) := by simp only [Mat.RowsLe, Mat.scale, abs_mul, abs_neg, abs_two] at *; omega
  have w := waits I k1 k2 hu' hq hv hr (mat_rowsLe ..) (twice (mat_rowsLe ..)) em (mat_rowsLe ..) (mat_entries_gt ..)
  obtain ⟨m1, m2⟩ := mat_spec periodThree (after m X i) ho 51
  refine ⟨rfl, n0, _, _, D', E', (mat periodThree (after m X i) 51).scale (-2), by rintro _ (rfl | rfl) <;> exact w, twice (mat_rowsLe ..),
    ⟨lf.congr fun j hj => by interval_cases j <;> kernel_rfl, lg.congr fun j hj => by interval_cases j <;> kernel_rfl, ld'.congr fun j hj => by interval_cases j <;> kernel_rfl,
      le'.congr fun j hj => by interval_cases j <;> kernel_rfl⟩, by simp only [after, flip, Mat.scale]; linear_combination -2 * m1, by simp only [after, flip, Mat.scale]; linear_combination -2 * m2,
    td.update (a := 1) (N := 52) (k := 52) hM te e1 ⟨j, by linear_combination rd⟩ (by simp), td.update (a := 1) (N := 52) (k := 52) hM te e2 ⟨l, by linear_combination re⟩ (by simp),
    by push_cast; linarith, by push_cast; linarith, fun h => ⟨odd_dvd_of_dvd_pow_mul hM 52 ?_, by simp [mat_of_g_zero _ _ (hz h), Mat.scale]⟩, fun j e => by rw [show j = i by omega]; exact ⟨rfl, rfl⟩⟩
  rw [rd, (z h).2, zero_mul, add_zero]; exact ((z h).1.mul_left _).add (Dvd.intro_left _ rfl)

theorem pass_spec (I : Fixed F) {s N} (ok : numbersOk m s N) {X c : ℤ} (h0 : 0 ≤ X) (hX : X ≤ m) {i : ℕ} (hi : i < 28) {y : List W} (h : At F m c X i y) :
    At F m c X (i + 1) ((passOf m).eval F y) := by
  have e (y : List W) : (passOf m).eval F y = (List.range 71).map ((F.fn 19 ((List.range 71).map (y.getD · 0) ++ (modulus m).flatMap fun w => [w, w])).getD · 0) := by kernel_rfl
  have := pass_by I (short := false) (I 16 _ rfl) nofun ok h0 hX hi h
  rwa [e, I 19 _ rfl, Cert.Inv.range_map_getD this.1]

theorem md_number : ∀ a : List W, Md 64 (a.getD 0 0) (number a)
  | [] => dvd_zero _
  | _ :: r => ⟨-number r, by simp [number]⟩

def laid (m : ℕ) (a : W) (f g d e : ℕ → W) : List W :=
  let h := upW a 6 26
  [word (64 * (m % 2 ^ 26)), h + h, h + word (2 ^ 59), word 128, word 0, word (64 * (m % 2 ^ 26)), h] ++
    [1, 1, 1, 1, 0, 0, 0, 0, 2 ^ 26, 0, 2 ^ 26, 0, 0, 2 ^ 26, 0, 2 ^ 26, 2 ^ 25, 2 ^ 58, 2 ^ 25, 2 ^ 58].map word ++ (List.range 11).flatMap fun j => [f j, g j, d j, e j]
def begun (F : Calls) (m : ℕ) (a : List W) (e : ℕ → W) : List W :=
  laid m (a.getD 0 0) ((limbs52 (2 * m) (2 ^ 51)).getD · 0) ((F.fn 21 ((List.range 9).map (a.getD · 0))).getD · 0) ((limbs52 0 (2 ^ 51)).getD · 0) e

theorem laid_spec (I : Fixed F) {a : List W} {f g d e : ℕ → W} {c : ℤ} (lf : Held short f (2 * m)) (lg : Held short g (2 * number a)) (ld : Held short d 0) (le : Held short e (2 * c)) (c0 : 0 ≤ c) (c2 : c ≤ 2 * m) :
    At F m c (number a) 0 (laid m (a.getD 0 0) f g d e) short := by
  have a0 := md_number a
  have eh : upW (a.getD 0 0) 6 26 = word (64 * (number a % 2 ^ 26)) := by
    have := word_toNat (64 * (number a % 2 ^ 26))
    generalize a.getD 0 0 = x at *
    apply BitVec.eq_of_toNat_eq; rw [upW, c2_toNat _ _ _ _ (by omega)]; unfold Md at a0; simp only [BitVec.toNat_zero, show (0 : W) = 0#64 from rfl]; omega
  have col (w : W) (U V : ℤ) (h : sar w 33 = word V ∧ (2 : ℤ) ^ 32 ∣ (u32 (word 0) (sar w 33) + u32 (word 1) w).toNat - U) : Column true (word 1) (word 0) w U V :=
    fun F => ⟨_, by rw [column_eval, if_pos rfl, ← h.1], h.2⟩
  have w (na nb sa u q v r : W) {U V A B C D P Q} := product_spec (F := F) (na := na) (nb := nb) (w := sa) (a := u) (b := q) (c := v) (d := r) (U := U) (V := V)
    (A := A) (B := B) (C := C) (D := D) (P := P) (Q := Q) (I 13 _ rfl)
  simp only [laid]
  rw [eh]
  refine ⟨rfl, ⟨0, 0, rfl, ?_, ?_, rfl, rfl, rfl, rfl, by simp, .inl ⟨rfl, rfl⟩⟩, 2 * m, 2 * number a, 0, 2 * c, ⟨2 ^ 51, 0, 0, 2 ^ 51⟩, ?_, by simp [Mat.RowsLe],
    ⟨lf.congr fun j hj => by interval_cases j <;> kernel_rfl, lg.congr fun j hj => by interval_cases j <;> kernel_rfl, ld.congr fun j hj => by interval_cases j <;> kernel_rfl,
      le.congr fun j hj => by interval_cases j <;> kernel_rfl⟩, by simp only [after, Inversion.start]; ring, by simp only [after, Inversion.start]; ring,
    ⟨-2 * c, by ring⟩, ⟨0, by ring⟩, by simp, by rw [abs_le]; omega, fun _ => ⟨dvd_zero _, rfl⟩, nofun⟩
  · exact ((md_w _).add (by omega) (md_w _)).congr (by simp only [after, Inversion.start]; omega)
  · exact (word_add ..).trans (congrArg word (by simp only [after, Inversion.start, marked]; omega))
  · have k1 := col (word (2 ^ 25)) (2 ^ 25) 0 (by decide); have k2 := col (word (2 ^ 58)) 0 (2 ^ 25) (by decide)
    rintro _ (rfl | rfl) <;> exact ⟨⟨by decide, I 15 _ rfl _ ▸ w _ _ _ _ _ _ _ k1 (by simp) (md_w (2 ^ 26)) (md_w 0) (md_w 0) (md_w (2 ^ 26)) (by simp) (by simp) (by simp) (by simp) (by simp)⟩,
      by decide, I 15 _ rfl _ ▸ w _ _ _ _ _ _ _ k2 (by simp) (md_w 0) (md_w (2 ^ 26)) (md_w (2 ^ 26)) (md_w 0) (by simp) (by simp) (by simp) (by simp) (by simp)⟩

/-- The state before the first pass, also in eight limbs -/
def Begun (F : Calls) (m : ℕ) (c X : ℤ) (y : List W) : Prop := At F m c X 0 y ∧ (m < 2 ^ 384 → At F m c X 0 (shorten.eval F y) true)

theorem begun_spec (I : Fixed F) {s N} (ok : numbersOk m s N) {a : List W} (l : a.length = 9) (h : number a < m) {e : ℕ → W} {c : ℤ} (le : Long e (2 * c)) (c0 : 0 ≤ c) (c2 : c ≤ 2 * m) :
    Begun F m c (number a) (begun F m a e) := by
  obtain ⟨⟨odd, m1, big, -⟩, -, -, lc⟩ := ok
  simp only [List.forall_mem_cons] at lc
  have lg := enter_spec (F := F) l (by omega)
  have lf : Long ((limbs52 (2 * m) (2 ^ 51)).getD · 0) (2 * m) := by exact_mod_cast lc.1
  have ld : Long ((limbs52 0 (2 ^ 51)).getD · 0) 0 := by exact_mod_cast lc.2.1
  let s (v : ℕ → W) (j) := if 8 ≤ j then 0 else if j = 7 then v 7 ||| word (2 ^ 51) else v j
  have z (a f g d e) : shorten.eval F (laid m a f g d e) = laid m a (s f) (s g) (s d) (s e) := by kernel_rfl
  rw [begun, I 21 _ rfl, Cert.Inv.range_map_getD l]
  exact ⟨laid_spec I lf lg ld le c0 c2, fun _ => z .. ▸ laid_spec I (lf.short (by omega) (by omega)) (lg.short (by omega) (by omega)) (ld.short le_rfl (by norm_num)) (le.short (by omega) (by omega)) c0 c2⟩

theorem start_begun (I : Fixed F) {s N} (ok : numbersOk m s N) {a : List W} (l : a.length = 9) (h : number a < m) :
    Begun F m (64 * s % m : ℕ) (number a) ((start m s).eval F a) := by
  have e (a : List W) : (start m s).eval F a = begun F m a ((limbs52 (2 * (64 * s % m)) (2 ^ 51)).getD · 0) := by kernel_rfl
  have := Nat.mod_lt (64 * s) (show 0 < m by omega)
  exact e a ▸ begun_spec I ok l h (by exact_mod_cast ok.2.2.2 _ (.tail _ (.tail _ (.head _)))) (by omega) (by omega)

theorem start_spec (I : Fixed F) {s N} (ok : numbersOk m s N) {a : List W} (l : a.length = 9) (h : number a < m) : At F m (64 * s % m : ℕ) (number a) 0 ((start m s).eval F a) := (start_begun I ok l h).1

theorem test_spec {y : List W} {B : ℤ} (h : Long (lanes (y.getD · 0) 1) B) (t : (test.eval F y).getD 0 0 ≠ 0) : B = 0 := by
  have e : test.eval F y = let v := lanes (y.getD · 0) 1; let or (a b c : W) := Op.eval (.tern 254) a b c
      [Op.eval .eqz (Op.eval .eqz (upW (Op.eval .eqz (or (or (or (or (or (v 10 ^^^ word (2 ^ 51)) (v 1) (v 0)) (v 3) (v 2)) (v 5) (v 4)) (v 7) (v 6)) (v 9) (v 8)) 0 0) 1 1) 0 0) 0 0] := by kernel_rfl
  have or (a b c : W) : Op.eval (.tern 254) a b c = a ||| b ||| c := by
    simp only [Op.eval, ternBit]; ext i; simp [Nat.testBit]; cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl
  have z (x : W) (h : Op.eval .eqz (Op.eval .eqz (upW (Op.eval .eqz x 0 0) 1 1) 0 0) 0 0 ≠ 0) : x = 0#64 := by
    by_contra c
    rw [show Op.eval .eqz x 0 0 = 0 by simp only [Op.eval, show (0 : W) = 0#64 from rfl, c]; rfl] at h; exact h rfl
  rw [e] at t
  have := z _ t
  have v := h.2
  generalize lanes (y.getD · 0) 1 = v at *
  simp only [or, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff] at this
  simp only [Cert.Inv.num, Nat.reduceAdd, this, show (word (2 ^ 51)).toNat = 2 ^ 51 from rfl] at v
  norm_num at v; omega

/-- What the end takes of the state after j + 1 passes -/
def Ends (m c X : ℤ) (j : ℕ) (y : List W) : Prop :=
  ∃ D, Md 2 (y.getD 27 0) (after m X j).f ∧ Long (lanes (y.getD · 0) 2) D ∧ Tracks m X c (after m X j).f D ∧ |D| ≤ (j + 1 + 4) * m ∧ (X = 0 → m ∣ D)
theorem At.ends {m c X j y} (h : At F m c X (j + 1) y) : Ends m c X j y := by
  obtain ⟨-, -, A, B, D, E, T, -, -, ⟨la, -, ld, -⟩, -, -, td, -, sd, -, z, last⟩ := h
  obtain ⟨rfl, -⟩ := last j rfl
  exact ⟨D, la.low.mono (by omega), ld, td, by exact_mod_cast sd, fun h => (z h).1⟩
/-- A last pass without steps -/
theorem At.closes {m c X j y z} (h : At F m c X j y short) (k : At F m c X (j + 1) z short) : Ends m c X j ((closing short).eval F (y ++ z)) := by
  obtain ⟨ly, ⟨_, _, e, -⟩, -⟩ := h
  obtain ⟨lz, -, A, B, D, E, T, -, -, ⟨-, -, ld, -⟩, -, -, td, -, sd, -, z0, last⟩ := k
  obtain ⟨rfl, -⟩ := last j rfl
  rw [← Cert.Inv.range_map_getD ly, ← Cert.Inv.range_map_getD lz]
  refine ⟨D, ?_, ?_, td, by exact_mod_cast sd, fun h => (z0 h).1⟩
  · rw [show List.getD _ 27 _ = c1 (y.getD 0 0) 6 58 by cases short <;> kernel_rfl, show y.getD 0 0 = _ from e]
    exact (md_cut (lo := 6) (k := 2) (md_w _) (by omega) (by omega)).congr (by omega)
  · cases short
    · exact Limbs.congr ld fun j hj => by interval_cases j <;> kernel_rfl
    · exact Limbs.congr ld.long fun j hj => by interval_cases j <;> kernel_rfl

/-- After j + 1 passes, where these are all or g is zero after 51 j steps. -/
theorem tail_of (I : Fixed F) [hp : _root_.Fact m.Prime] {s₀ s N : ℕ} {c₀ : ℤ} (ok : numbersOk m s₀ N) (c' : (m : ℤ) ∣ 64 * s - c₀) {rd} (hr : ∀ x, F.fn rd x = (reduceRef (wordsOf m)).eval F x) {X : ℕ} (hx : X < m) {j y}
    (hj : j + 1 ≤ N) (h : Ends m c₀ X j y) (fin : j = N - 1 ∨ (after m X j).g = 0) : number ((tail m rd).eval F y) = ((s : ZMod m) / X).val := by
  have e : (tail m rd).eval F y = let v := (y.getD · 0); let w := F.fn 23 ((F.fn 22 [lanes v 0 0]).getD 0 0 :: vec (lanes v 2))
      let z := F.fn 25 ((F.fn 24 [BitVec.ofNat 64 (negInv m 64), w.getD 0 0]).getD 0 0 :: (List.range 9).map (w.getD · 0) ++ wordsOf m)
      (List.range 9).map ((F.fn rd ((List.range 9).map (z.getD · 0))).getD · 0) := by kernel_rfl
  obtain ⟨⟨odd, m1, big, n28, -, hN⟩, inv, -⟩ := ok
  have hM : (m : ℤ) % 2 = 1 := by omega
  obtain ⟨D, la, ld, td, sd, z⟩ := h
  obtain ⟨A, last⟩ : ∃ A, A = (after m X j).f := ⟨_, rfl⟩
  rw [← last] at la td
  have : (j + 1 + 4 : ℤ) * m ≤ 32 * m := mul_le_mul_of_nonneg_right (by omega) (by omega)
  obtain ⟨σ, hs, e1, k⟩ := sign_spec (F := F) (lanes (y.getD · 0) 0 0)
  have c1 := signed_spec (F := F) hs ld
  have lw : (signed.eval F (word σ :: vec (lanes (y.getD · 0) 2))).length = 9 := by kernel_rfl
  simp only [e, I 22 _ rfl, I 23 _ rfl, I 24 _ rfl, I 25 _ rfl, hr, e1, List.getD_cons_zero]
  generalize signed.eval F (word σ :: vec (lanes (y.getD · 0) 2)) = w at *
  obtain ⟨t, e2, t0, t1, ht⟩ := multiple_spec (F := F) (BitVec.ofNat 64 (negInv m 64)) (w.getD 0 0)
  rw [e2, List.getD_cons_zero, Cert.Inv.range_map_getD lw]
  obtain ⟨l, l0, l1, small, c2⟩ := sixth_spec (F := F) (t := t) (by omega) lw (show (wordsOf m).length = 9 by simp [wordsOf]) rfl
  have lz : (sixth.eval F (t :: w ++ wordsOf m)).length = 10 := by kernel_rfl
  generalize sixth.eval F (t :: w ++ wordsOf m) = Y at *
  have eY : (List.range 9).map (Y.getD · 0) = Y.take 9 := List.ext_getElem (by simp [lz]) fun i h _ => by simp at h; simp [show i < Y.length by omega]
  have w0 := md_number w
  rw [eY, number_wordsOf (by omega)] at *
  obtain ⟨lr, er⟩ := reduceRef_number (F := F) (m := m) (by omega) (Y.take 9)
  rw [Cert.Inv.range_map_getD lr, er, show words (Y.take 9) (List.range 9) = Y.take 9 from Cert.Inv.range_map_getD (by simp [lz])]
  generalize number (Y.take 9) = Z at *
  have big : (m : ℤ) < 2 ^ 521 := by exact_mod_cast big
  have tm : 32 * (m : ℤ) ≤ t.toNat * m ∧ (t.toNat : ℤ) * m ≤ 95 * m := by constructor <;> exact mul_le_mul_of_nonneg_right (by omega) (by omega)
  rw [abs_le] at sd
  have c : l + 64 * Z = (1 + 2 * σ) * D + t.toNat * m := by
    have := c2.add c1
    generalize (t.toNat : ℤ) * m = u at *
    have small : (Z : ℤ) < 2 ^ 570 := by exact_mod_cast small
    rcases hs with rfl | rfl <;> omega
  have l64 : l = 0 := by
    have p : (2 : ℤ) ^ 6 ∣ 2 ^ 64 := by norm_num
    have : (2 : ℤ) ^ 6 ∣ number w + t.toNat * m := by
      convert ((Dvd.dvd.mul_right ht m).add ((p.trans inv).mul_left (w.getD 0 0).toNat)).sub (p.trans w0) using 1; ring
    have := ((by norm_num : (2 : ℤ) ^ 6 ∣ 2 ^ 576).trans c2).add this
    omega
  have z2 : (Z : ℤ) < 2 * m := by rcases hs with rfl | rfl <;> omega
  refine val_of (by split <;> omega) ?_
  rw [show ((if Z < m then Z else Z - m : ℕ) : ZMod m) = Z by split; rfl; rw [Nat.cast_sub (by omega)]; simp]
  have y2 : (m : ℤ) ∣ 64 * Z - (1 + 2 * σ) * D := ⟨t.toNat, by linear_combination c - l64⟩
  have cast : ∀ {a : ℤ}, (m : ℤ) ∣ a → (a : ZMod m) = 0 := fun h => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  by_cases x0 : X = 0
  · have := cast (odd_dvd_of_dvd_pow_mul (M := m) (a := Z) hM 6 (by convert y2.add ((z (by omega)).mul_left (1 + 2 * σ)) using 1; ring))
    rw [x0]; simpa using this
  · have gcd : Int.gcd m X = 1 := by
      rw [Int.gcd_natCast_natCast]; exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have unit : A = 1 ∨ A = -1 := by
      have : (run periodThree (Inversion.start m X) (51 * j)).f = 1 ∨ (run periodThree (Inversion.start m X) (51 * j)).f = -1 := by
        rcases fin with rfl | fin
        · rcases hN with ⟨b, hN⟩ | hN
          · exact periodThree_384_unit (.of_le hM (by omega) (by omega) (by exact_mod_cast b)) gcd hN
          · exact periodThree_521_unit (.of_le hM (by omega) (by omega) big.le) gcd hN
        · have := run_gcd periodThree (Inversion.start m X) hM (51 * j)
          rw [show (run periodThree (Inversion.start m X) (51 * j)).g = 0 by rcases state_eq (X := X) hM j with e | e <;> simpa [e, flip] using fin, Int.gcd_zero_right] at this
          replace this := this.trans gcd
          omega
      rw [last]
      rcases state_eq (X := X) hM j with e | e <;> simp only [e, flip] <;> omega
    rw [← k A unit la] at y2
    have ss : A * A = 1 := by rcases unit with rfl | rfl <;> rfl
    have := cast (odd_dvd_of_dvd_pow_mul (M := m) (a := Z * X - s) hM 6 (by
      convert ((y2.mul_left X).add (td.mul_left A)).sub c' using 1
      linear_combination c₀ * ss))
    have nz : (X : ZMod m) ≠ 0 := fun h => by
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h); omega
    push_cast at this
    rw [eq_div_iff nz]; exact sub_eq_zero.1 this

theorem tail_spec (I : Fixed F) [_root_.Fact m.Prime] {s N} (ok : numbersOk m s N) {rd} (hr : ∀ x, F.fn rd x = (reduceRef (wordsOf m)).eval F x) {X : ℕ} (hx : X < m) {j y}
    (hj : j + 1 ≤ N) (h : At F m (64 * s % m : ℕ) X (j + 1) y) (fin : j = N - 1 ∨ (after m X j).g = 0) : number ((tail m rd).eval F y) = ((s : ZMod m) / X).val :=
  tail_of I ok (by push_cast; exact Int.dvd_self_sub_emod) hr hx hj h.ends fin

end NistP.Small.X86.Inv52
