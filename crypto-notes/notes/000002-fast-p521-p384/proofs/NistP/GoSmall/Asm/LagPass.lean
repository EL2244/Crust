import NistP.GoSmall.Asm.LagParts
import NistP.GoSmall.Asm.LagSpec
import NistP.Inversion.InverseLag
/-! # A group of divideNEON keeps the invariant -/
namespace NistP.GoSmall.Asm.Lag
open Isa NistP.Inversion NistP.Word Isa.Word
open NistP.Cert.Inv (num num_congr num_two num_bounds)
open NistP.Cert.Inv.Neon hiding num step group Rep
set_option exponentiation.threshold 700
variable {F : Calls}

theorem pad_self {n} {x : List W} (h : x.length = n) : pad n x = x := List.ext_getElem (by simp [pad, h]) fun i _ k => by simp [pad, k]

theorem halves_getD (x : List W) (k : Nat) : (halves x).getD k 0 = half (x.getD (k / 2) 0) (k % 2) := by
  induction x generalizing k with
  | nil => simp [halves, half, c1]
  | cons w r ih =>
    match k with
    | 0 | 1 => rfl
    | k + 2 => rw [show (k + 2) / 2 = k / 2 + 1 by omega, show (k + 2) % 2 = k % 2 by omega]; exact ih k
theorem limb_halves (x : List W) {j : Nat} (_ : j < 4) (i : Nat) : limbAt (halves x) j i = (half (veiled (x.getD (2 * i + 2 + j / 2) 0)) (j % 2)).sval 32 := by
  rw [limbAt, halves_getD, half_veiled _ (by omega), show (4 * (i + 1) + j) / 2 = 2 * i + 2 + j / 2 by omega, show (4 * (i + 1) + j) % 2 = j % 2 by omega]

def bareAt (F : Calls) (x : List W) (i h : Nat) : W := half ((F.fn 7 [x.getD (2 + i) 0]).getD 0 0) h
def args (F : Calls) (x : List W) (j : Nat) : List W :=
  let (u, v) := (x.getD (38 + 2 * (j % 2)) 0, x.getD (39 + 2 * (j % 2)) 0)
  u :: v :: (if j < 2 then 0 else (F.fn 4 [u, v, bareAt F x 1 0, bareAt F x 1 1, x.getD 54 0]).getD 0 0) ::
    (List.range 18).flatMap fun k => [bareAt F x (2 * k + j / 2) 0, bareAt F x (2 * k + j / 2) 1, half (x.getD (44 + k / 2) 0) (k % 2)]
def paired (F : Calls) (x : List W) (i : Nat) : W :=
  (F.fn 8 [(F.fn 6 (args F x (i % 2 * 2))).getD (i / 2) 0, (F.fn 6 (args F x (i % 2 * 2 + 1))).getD (i / 2) 0]).getD 0 0

theorem pass_eval (x : List W) : pass.eval F x =
    let l := F.fn 2 ((List.range' 38 4 ++ [2, 4]).map (x.getD · 0))
    (List.range 38).map (fun i => (F.fn 7 [paired F x i]).getD 0 0) ++ pad 5 (F.fn 3 [l.getD 0 0, l.getD 1 0, x.getD 42 0]) ++
      [(List.range 18).foldl (fun a k => paired F x (2 * k + 2) ||| a) (paired F x 0)] := by kernel_rfl

theorem num_row (u v t : Int) (a b m : Nat → Int) : ∀ n, num 30 (fun k => u * a k + v * b k + t * m k) 0 n = u * num 30 a 0 n + v * num 30 b 0 n + t * num 30 m 0 n
  | 0 => by simp [num]
  | n + 1 => by simp only [num, num_row u v t a b m n]; ring

/-- The constants: the words of m and −1/m. -/
def Consts (m : Nat) (z : List W) : Prop := z.length = 11 ∧ Modulus m (halves z) (z.getD 10 0)

/-- The update, lane by lane. -/
theorem updated (G : Gives F) {m : Nat} {x z : List W} {T : Mat} {t w : W} (lx : x.length = 38) (hz : Consts m z) (rows : T.RowsLe (2 ^ 30)) (ls : Loose (halves x)) :
    let y := pass.eval F (x ++ words T ++ [t, w] ++ z)
    ∀ j < 4, Tight (halves (y.take 38)) j 17 ∧ (j = 1 → half (y.getD 43 0) 1 = 0 → val (halves (y.take 38)) j = 0) ∧ ∃ lo k : Int, (0 ≤ lo ∧ lo < 2 ^ 30) ∧ (0 ≤ k ∧ k < 2 ^ 30) ∧ (if j < 2 then k = 0 else lo = 0) ∧
      lo + 2 ^ 30 * val (halves (y.take 38)) j = (if j % 2 = 0 then T.u else T.q) * val (halves x) (j / 2 * 2) + (if j % 2 = 0 then T.v else T.r) * val (halves x) (j / 2 * 2 + 1) + k * m := by
  intro y j hj
  obtain ⟨lz, odd, -, mb, mv, mi⟩ := hz
  obtain ⟨X, hX⟩ : ∃ X, x ++ words T ++ [t, w] ++ z = X := ⟨_, rfl⟩
  have hy : y = pass.eval F X := hX ▸ rfl
  clear_value y
  have x0 (i) (h : i < 38) : X.getD i 0 = x.getD i 0 := by rw [← hX, List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ (by omega)]
  have x1 (i) : X.getD (38 + i) 0 = (words T ++ ([t, w] ++ z)).getD i 0 := by
    rw [← hX, List.append_assoc, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), lx, Nat.add_sub_cancel_left]
  have v7 (a : W) : (F.fn 7 [a]).getD 0 0 = veiled a := by rw [G 7 veil rfl]; rfl
  have p8 (a b : W) : (F.fn 8 [a, b]).getD 0 0 = c2 a 0 32 b 0 32 := by rw [G 8 pair rfl]; kernel_rfl
  have old (k h) (hk : k < 18) (hh : h < 2) {j} (hj : j < 4) : (bareAt F X (2 * k + j / 2) h).sval 32 = limbAt (halves x) (j / 2 * 2 + h) k := by
    rw [bareAt, v7, x0 _ (by omega), limb_halves _ (by omega)]; congr 3 <;> [congr 1; skip] <;> omega
  have new (k) (hk : k < 19) : half (paired F X (2 * k + j / 2)) (j % 2) = t32W ((F.fn 6 (args F X j)).getD k 0) := by
    rw [paired, p8, show (2 * k + j / 2) / 2 = k by omega]
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [h]
    · rw [(half_pair ..).1, show (2 * k + j / 2) % 2 * 2 = j by omega]
    · rw [(half_pair ..).2, show (2 * k + j / 2) % 2 * 2 + 1 = j by omega]
  have lim (i) (hi : i < 18) : limbAt (halves (y.take 38)) j i = (t32W ((F.fn 6 (args F X j)).getD (1 + i) 0)).sval 32 := by
    rw [limb_halves _ hj, ← new _ (by omega)]
    simp only [hy, pass_eval, List.append_assoc]
    rw [List.take_left' (by simp), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, v7, veiled, veiled, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [show 2 * i + 2 + j / 2 = 2 * (1 + i) + j / 2 by omega]
  obtain ⟨U, V, hU, hV, eU, eV, uv⟩ : ∃ U V : Int, U = (if j % 2 = 0 then T.u else T.q) ∧ V = (if j % 2 = 0 then T.v else T.r) ∧
      X.getD (38 + 2 * (j % 2)) 0 = word U ∧ X.getD (39 + 2 * (j % 2)) 0 = word V ∧ |U| + |V| ≤ 2 ^ 30 := by
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [h]
    exacts [⟨_, _, rfl, rfl, x1 0, x1 1, rows.1⟩, ⟨_, _, rfl, rfl, x1 2, x1 3, rows.2⟩]
  have := abs_nonneg U; have := abs_nonneg V
  have ml (k) : half (X.getD (44 + k / 2) 0) (k % 2) = (halves z).getD k 0 := by rw [halves_getD, show 44 + k / 2 = 38 + (6 + k / 2) by omega, x1, Nat.add_comm]; rfl
  obtain ⟨k, hk, ek, k0⟩ : ∃ k : Int, (0 ≤ k ∧ k < 2 ^ 30) ∧ (args F X j).getD 2 0 = word k ∧ if j < 2 then k = 0 else
      (2 : Int) ^ 30 ∣ k - (U * limbAt (halves x) 2 0 + V * limbAt (halves x) 3 0) * (z.getD 10 0).toNat := by
    simp only [args, eU, eV, List.getD_cons_succ, List.getD_cons_zero]
    split
    · exact ⟨0, by omega, rfl, rfl⟩
    · obtain ⟨k, a, b, c⟩ := multiple_eval (F := F) (word U) (word V) (bareAt F X 1 0) (bareAt F X 1 1) (X.getD 54 0)
      rw [sval_word (by omega), sval_word (by omega), old 0 0 (j := 2) (by omega) (by omega) (by omega), old 0 1 (j := 2) (by omega) (by omega) (by omega), x1 16] at c
      exact ⟨k, a, by rw [G 4 multiple rfl, b]; rfl, c⟩
  have la := ls (j / 2 * 2) (by omega); have lb := ls (j / 2 * 2 + 1) (by omega)
  have km (i) (hi : i < 18) : |k * ((halves z).getD i 0).toNat| ≤ 2 ^ 30 * 2 ^ 30 := by
    have := mb i hi; rw [abs_mul]; exact mul_le_mul (by rw [abs_le]; omega) (by rw [abs_le]; omega) (abs_nonneg _) (by norm_num)
  obtain ⟨r1, r2, r3⟩ := lane_eval G (args F X j) (fun i => U * limbAt (halves x) (j / 2 * 2) i + V * limbAt (halves x) (j / 2 * 2 + 1) i + k * ((halves z).getD i 0).toNat)
    (fun i hi => by
      have a : ∀ r < 3, (args F X j).getD (3 + r + 3 * i) 0 = [bareAt F X (2 * i + j / 2) 0, bareAt F X (2 * i + j / 2) 1, half (X.getD (44 + i / 2) 0) (i % 2)].getD r 0 := fun r hr => by
        interval_cases i <;> interval_cases r <;> rfl
      have := mb i hi
      rw [ek, show (args F X j).getD 0 0 = _ from eU, show (args F X j).getD 1 0 = _ from eV, a 0 (by omega), a 1 (by omega), a 2 (by omega)]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [sval_word (by omega), sval_word (by omega), sval_word (by rw [abs_lt]; omega), old i 0 hi (by omega) hj, old i 1 hi (by omega) hj, ml, sval_md (md_self _ _) (by rw [abs_lt]; omega)]; rfl)
    (fun i hi => by
      have b {c} (h : (∀ i < 17, -2 ^ 30 ≤ limbAt (halves x) c i ∧ limbAt (halves x) c i < 2 ^ 31) ∧ |limbAt (halves x) c 17| ≤ 2 ^ 20) : |limbAt (halves x) c i| ≤ 2 ^ 31 := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
        · have := h.1 i c; rw [abs_le]; omega
        · exact h.2.trans (by norm_num)
      have := abs_row_le uv (b la) (b lb); have := km i hi
      exact (abs_add_le _ _).trans (by omega))
    (by have := abs_row_le uv la.2 lb.2; have := km 17 (by omega); exact (abs_add_le _ _).trans (by omega))
  rw [num_row, mv] at r3
  have vv : val (halves (y.take 38)) j = num 30 (fun k => (t32W ((F.fn 6 (args F X j)).getD k 0)).sval 32) 1 18 := num_congr fun i hi => by rw [Nat.zero_add, lim i hi]
  refine ⟨fun i hi => by rw [lim i (by omega)]; exact r1 _ (by omega), fun e h => ?_, _, k, r1 0 (by omega), hk, ?_, by rw [vv, ← hU, ← hV]; exact r3.symm⟩
  · subst e
    have h : half ((List.range 18).foldl (fun a k => paired F X (2 * k + 2) ||| a) (paired F X 0)) 1 = 0 := by
      simp only [hy, pass_eval] at h; rwa [List.getD_append_right _ _ _ _ (by simp [pad])] at h
    have or (a b : W) : half (a ||| b) 1 = 0 ↔ half a 1 = 0 ∧ half b 1 = 0 := by
      simp only [half, ← BitVec.toNat_inj, c1_toNat _ _ (show 32 ≤ 64 by omega), BitVec.toNat_or, Nat.or_div_two_pow, Nat.or_mod_two_pow]; exact Nat.or_eq_zero_iff
    simp only [List.range, List.range.loop, List.foldl, or] at h
    rw [vv, num_congr (v' := fun _ => 0) (s' := 0) fun i hi => ?_]
    · rfl
    · rw [← new _ (by omega), show half (paired F X (2 * (1 + i) + 1 / 2)) (1 % 2) = 0 by interval_cases i <;> simp only [h, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod]]; rfl
  · split
    · rwa [if_pos ‹_›] at k0
    · rw [if_neg ‹_›] at k0
      obtain ⟨r, e⟩ := num_two (b := 30) (s := 0) (n := 16) (v := fun i => (((halves z).getD i 0).toNat : Int))
      rw [mv] at e
      rw [r2, show j / 2 * 2 = 2 by omega]
      refine Int.emod_eq_zero_of_dvd ?_
      generalize U * limbAt (halves x) 2 0 + V * limbAt (halves x) 3 0 = S at k0 ⊢
      have := ((k0.mul_right m).add (mi.mul_left S)).sub (Dvd.intro (k * (((halves z).getD (0 + 1) 0).toNat + 2 ^ 30 * r)) rfl)
      convert this using 1; rw [e]; ring

abbrev state (m : Nat) (X : Int) (i : Nat) : State := run halfDelta (Inversion.start m X) (30 * i)

/-- Before group i: the matrix T waits, and leads to the state after 30·i steps; from i = 1 on the long numbers are those after 30·(i − 1) steps. -/
def Before (m : Nat) (c X : Int) (i : Nat) (y : List W) : Prop :=
  ∃ (x : List W) (T : Mat) (w : W), y = x ++ words T ++ [word (-((state m X i).y + 1)), w] ∧ x.length = 38 ∧ let l := halves x
    Loose l ∧ Tight l 0 2 ∧ Tight l 1 2 ∧ T.RowsLe (2 ^ 30) ∧
    2 ^ 30 * -(state m X i).f = T.u * val l 0 + T.v * val l 1 ∧ 2 ^ 30 * (state m X i).g = T.q * val l 0 + T.r * val l 1 ∧
    Tracks m X c (val l 0) (val l 2) ∧ Tracks m X c (val l 1) (val l 3) ∧ |val l 2| ≤ (i + 2) * m ∧ |val l 3| ≤ (i + 2) * m ∧
    (X = 0 → (m : Int) ∣ val l 2 ∧ T.v = 0) ∧ ∀ j, i = j + 1 → Tight l 0 17 ∧ Tight l 2 17 ∧ val l 0 = -(state m X j).f ∧ (half w 1 = 0 → (state m X j).g = 0)

theorem top {l : List W} {j} (t : Tight l j 17) (h : |val l j| ≤ 2 ^ 529) : |limbAt l j 17| ≤ 2 ^ 20 := by
  obtain ⟨a, b⟩ := num_bounds (b := 30) (s := 0) (n := 17) (v := limbAt l j) fun i hi => by simpa using t i hi
  simp only [val, num.eq_2 30 _ 0 17, Nat.zero_add] at h
  rw [abs_le] at h ⊢
  norm_num at *; omega

def cut (z : List W) : List W := pad 9 z ++ [c1 (z.getD 9 0) 0 32, z.getD 10 0]
theorem Consts.cut {m z} (h : Consts m z) : Consts m (cut z) := by
  obtain ⟨-, a, b, c, d, f⟩ := h
  have e (i) (hi : i < 18) : (halves z).getD i 0 = (halves (Lag.cut z)).getD i 0 := by rw [halves_getD z]; interval_cases i <;> rfl
  exact ⟨rfl, a, b, fun i hi => e i hi ▸ c i hi, d ▸ num_congr fun i hi => by rw [Nat.zero_add, e i hi], f⟩

theorem outer_eval (G : Gives F) (x z u : List W) (t w : W) : F.fn 14 (pad 38 x ++ pad 4 u ++ [t, w] ++ pad 11 z) = pass.eval F (pad 38 x ++ pad 4 u ++ [t, 0] ++ cut z) := by
  have a : outer.eval F (pad 38 x ++ pad 4 u ++ [t, w] ++ pad 11 z) = pad 44 (F.fn 13 (pad 38 x ++ pad 4 u ++ [t] ++ cut z)) := by kernel_rfl
  have b : core.eval F (pad 38 x ++ pad 4 u ++ [t] ++ cut z) = pad 44 (F.fn 9 (pad 38 x ++ pad 4 u ++ [t, 0] ++ cut z)) := by kernel_rfl
  have l (y) : (F.fn 9 y).length = 44 := by rw [G 9 pass rfl]; exact (List.length_map ..).trans (by decide +kernel)
  rw [G 14 outer rfl, a, G 13 core rfl, b, pad_self (l _), pad_self (l _)]; exact G 9 pass rfl _

theorem pass_keeps (G : Gives F) {m : Nat} {z : List W} (hz : Consts m z) {X k : Int} (h0 : 0 ≤ X) (hX : X ≤ m) {i : Nat} (hi : i < 60) {y : List W}
    (h : Before m k X i y) : Before m k X (i + 1) (F.fn 14 (y ++ z)) := by
  have hM : (m : Int) % 2 = 1 := by have := hz.2.1; omega
  have big : (m : Int) ≤ 2 ^ 521 := by exact_mod_cast hz.2.2.1
  obtain ⟨x, T, w', rfl, lx, ls, p0, p1, rows, e1, e2, td, te, sd, se, z0, -⟩ := h
  obtain ⟨w, z, hz, via⟩ : ∃ w z', Consts m z' ∧ ∀ t, F.fn 14 (x ++ words T ++ [t, w'] ++ z) = pass.eval F (x ++ words T ++ [t, w] ++ z') := ⟨0, _, hz.cut, fun t => by
    have := outer_eval G x z (words T) t w'; rwa [pad_self lx, pad_self hz.1, pad_self (n := 4) rfl] at this⟩
  have ho := run_odd halfDelta (Inversion.start m X) hM (30 * i)
  have hy := run_y_abs_le halfDelta (Inversion.start m X) (30 * i)
  have hb := run_abs_le halfDelta (Inversion.start m X) hM (B := m) (by simp only [Inversion.start]; rw [abs_le]; omega) (by simp only [Inversion.start]; rw [abs_le]; omega) (30 * i)
  have hg : X = 0 → (state m X i).g = 0 := fun h => (run_of_g_zero halfDelta (Inversion.start m X) (Nat.zero_le _) h).1
  have es : state m X (i + 1) = run halfDelta (state m X i) 30 := by rw [state, show 30 * (i + 1) = 30 * i + 30 by ring, run_add, halfDelta_drop]
  simp only [Inversion.start, abs_zero, zero_add] at hy
  change |(state m X i).y| ≤ _ at hy
  change (state m X i).f % 2 = 1 at ho
  change |(state m X i).f| ≤ _ ∧ |(state m X i).g| ≤ _ at hb
  have back : ∀ j, i + 1 = j + 1 → state m X j = state m X i := fun j e => by rw [show j = i by omega]
  unfold Before
  rw [es]
  generalize state m X i = s at *
  have U := updated G (t := word (-(s.y + 1))) (w := w) lx hz rows ls
  have lo (j) (hj : j < 2) : (2 : Int) ^ 60 ∣ (half (veiled (x.getD 2 0)) j).sval 32 + 2 ^ 30 * (half (veiled (x.getD 4 0)) j).sval 32 - val (halves x) j := by
    obtain ⟨r, e⟩ := num_two (b := 30) (s := 0) (n := 16) (v := limbAt (halves x) j)
    rw [val, e, limb_halves _ (by omega), limb_halves _ (by omega), show j / 2 = 0 by omega, Nat.mod_eq_of_lt hj]; exact ⟨-r, by ring⟩
  have L := low_eval (F := F) (T := T) (fun j hj a ha => by
    have t : Tight (halves x) j 2 := by interval_cases j <;> assumption
    have a0 := t 0 (by omega); have a1 := t 1 (by omega)
    rw [limb_halves _ (by omega), show j / 2 = 0 by omega, Nat.mod_eq_of_lt hj] at a0 a1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> assumption) (lo 0 (by omega)) (lo 1 (by omega)) e1 e2
  rw [via]
  have form : pass.eval F (x ++ words T ++ [word (-(s.y + 1)), w] ++ z) = (pass.eval F (x ++ words T ++ [word (-(s.y + 1)), w] ++ z)).take 38 ++
      words (mat halfDelta s 30).conj ++ [word (-((run halfDelta s 30).y + 1)), (pass.eval F (x ++ words T ++ [word (-(s.y + 1)), w] ++ z)).getD 43 0] := by
    have a (i) : (x ++ words T ++ [word (-(s.y + 1)), w] ++ z).getD i 0 = if i < 38 then x.getD i 0 else (words T ++ ([word (-(s.y + 1)), w] ++ z)).getD (i - 38) 0 := by
      rw [List.append_assoc, List.append_assoc]; split; exacts [List.getD_append _ _ _ _ (by omega), lx ▸ List.getD_append_right _ _ _ _ (by omega)]
    generalize x ++ words T ++ [word (-(s.y + 1)), w] ++ z = Y at a
    have b : (List.range' 38 4 ++ [2, 4]).map (Y.getD · 0) = words T ++ [x.getD 2 0, x.getD 4 0] := by simp only [List.range', List.cons_append, List.nil_append, List.map, a]; rfl
    rw [pass_eval]; simp only [b, G 2 low rfl, L, a 42]
    erw [group_eval G s ho (by omega)]; rfl
  have len : ((pass.eval F (x ++ words T ++ [word (-(s.y + 1)), w] ++ z)).take 38).length = 38 := by rw [pass_eval]; simp [pad]
  refine ⟨_, _, _, form, len, ?_⟩
  simp only at U
  generalize (pass.eval F (x ++ words T ++ [word (-(s.y + 1)), w] ++ z)) = Y at U ⊢
  obtain ⟨t0, -, a, _, ha, -, rfl, r0⟩ := U 0 (by omega)
  obtain ⟨t1, test, b, _, hb', -, rfl, r1⟩ := U 1 (by omega)
  obtain ⟨t2, -, _, j, -, hj, rfl, r2⟩ := U 2 (by omega)
  obtain ⟨t3, -, _, k', -, hk, rfl, r3⟩ := U 3 (by omega)
  simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, reduceIte, Nat.reduceEqDiff, zero_mul, add_zero, zero_add] at r0 r1 r2 r3
  generalize halves (Y.take 38) = l at *
  have v0 := (eq_of_quotient e1 ((add_comm ..).trans r0) ha.1 ha.2).1
  have v1 := (eq_of_quotient e2 ((add_comm ..).trans r1) hb'.1 hb'.2).1
  have s2 := update_size (j := 0) (N := 30) (by omega) rows.1 sd se (by rw [abs_le]; omega) r2
  have s3 := update_size (j := 0) (N := 30) (by omega) rows.2 sd se (by rw [abs_le]; omega) r3
  have room : ((i : Int) + 3) * m ≤ 64 * 2 ^ 521 := mul_le_mul (by omega) big (by omega) (by omega)
  obtain ⟨m1, m2⟩ := mat_spec halfDelta s ho 30
  have loose {j} (t : Tight l j 17) (b : |val l j| ≤ 2 ^ 529) : (∀ i < 17, -2 ^ 30 ≤ limbAt l j i ∧ limbAt l j i < 2 ^ 31) ∧ |limbAt l j 17| ≤ 2 ^ 20 :=
    ⟨fun i hi => by have := t i hi; omega, top t b⟩
  refine ⟨fun j hj => ?_, fun i hi => t0 i (by omega), fun i hi => t1 i (by omega), (mat_rowsLe _ _ _).conj, ?_⟩
  · interval_cases j
    exacts [loose t0 (by rw [v0, abs_neg]; linarith [hb.1]), loose t1 (by rw [v1]; linarith [hb.2]), loose t2 (by linarith), loose t3 (by linarith)]
  rw [v0, v1]
  refine ⟨by simp only [Mat.conj]; linear_combination -m1, by simp only [Mat.conj]; linear_combination m2,
    td.update (a := 1) (N := 30) (k := 30) hM te e1 (by rw [r2]; simp) (by simp), td.update (a := 1) (N := 30) (k := 30) hM te e2 (by rw [r3]; simp) (by simp),
    by push_cast; linarith, by push_cast; linarith, fun h => ⟨odd_dvd_of_dvd_pow_mul hM 30 ?_, ?_⟩, fun j e => ?_⟩
  · rw [r2, (z0 h).2, zero_mul, add_zero]; exact ((z0 h).1.mul_left _).add (Dvd.intro_left _ rfl)
  · rw [mat_of_g_zero _ _ (hg h)]; simp [Mat.conj]
  · rw [back j e]; exact ⟨t0, t2, rfl, fun t => v1 ▸ test rfl t⟩

end NistP.GoSmall.Asm.Lag
