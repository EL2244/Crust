import Refine.RimeEarned.Proof.Pack.Sizes
/-! # EncA and its decoder -/
noncomputable section
namespace Refine.RimeEarned.Packing
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204
set_option linter.unusedSectionVars false

/-- Values of four bits, two in a byte. -/
def nib (v : List ℕ) : Bytes := bitsToBytes (v.flatMap (integerToBits · 4))
def pairs (v : List ℕ) (k : ℕ) : Bytes := (List.range k).map fun p => Fin.ofNat 256 (v[2 * p]! + 16 * v[2 * p + 1]!)
theorem nib_cons (a b : ℕ) (v : List ℕ) (ha : a < 16) (_ : b < 16) : nib (a :: b :: v) = Fin.ofNat 256 (a + 16 * b) :: nib v := by
  unfold nib
  rw [btb_eq, btb_eq, List.flatMap_cons, List.flatMap_cons, bti_append, bti_append, bti_itb, bti_itb, List.length_append,
    List.length_append, itb_length, itb_length]
  generalize (v.flatMap (integerToBits · 4)).length = l
  generalize bitsToInteger (v.flatMap (integerToBits · 4)) = X
  rw [show (4 + (4 + l) + 7) / 8 = (l + 7) / 8 + 1 by omega, le_succ]
  congr 1
  · exact Fin.ext (by simp only [Fin.ofNat]; omega)
  · congr 1; omega
theorem nib_eq (k : ℕ) (v : List ℕ) (hl : v.length = 2 * k) (hv : ∀ x ∈ v, x < 16) : nib v = pairs v k := by
  induction k generalizing v with
  | zero => obtain rfl := List.eq_nil_of_length_eq_zero hl; rw [nib, btb_eq]; rfl
  | succ k ih =>
    match v, hl, hv with
    | a :: b :: v, hl, hv =>
      rw [nib_cons a b v (hv a (by simp)) (hv b (by simp)), ih v (by simp at hl; omega) fun x hx => hv x (by simp [hx]), pairs, pairs,
        List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
    | [], hl, _ => simp at hl
    | [_], hl, _ => simp only [List.length_cons, List.length_nil] at hl; omega
theorem pairs_length (v : List ℕ) (k : ℕ) : (pairs v k).length = k := by simp [pairs]
/-- Value p of four bits in a string. -/
def top (b : Bytes) (p : ℕ) : ℕ := (b[p / 2]!).val / 2 ^ (4 * (p % 2)) % 16
theorem top_pairs {v : List ℕ} {k p : ℕ} (rest : Bytes) (hv : ∀ i : ℕ, v[i]! < 16) (hp : p < 2 * k) : top (pairs v k ++ rest) p = v[p]! := by
  have hk : p / 2 < k := by omega
  have e : (pairs v k ++ rest)[p / 2]! = Fin.ofNat 256 (v[2 * (p / 2)]! + 16 * v[2 * (p / 2) + 1]!) := by
    rw [getElem!_pos _ _ (by simp [pairs]; omega), List.getElem_append_left (by simpa [pairs])]; simp [pairs]
  have h1 := hv (2 * (p / 2))
  have h2 := hv (2 * (p / 2) + 1)
  unfold top
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · rw [h, show v[p]! = v[2 * (p / 2)]! by congr 1; omega]; simp only [Fin.ofNat]; omega
  · rw [h, show v[p]! = v[2 * (p / 2) + 1]! by congr 1; omega]; simp only [Fin.ofNat]; omega
theorem pairs_top {b : Bytes} {v : List ℕ} {k : ℕ} (hb : k ≤ b.length) (hv : ∀ p < 2 * k, v[p]! = top b p) : pairs v k = b.take k := by
  refine List.ext_getElem (by simp [pairs, hb]) fun p h1 h2 => ?_
  have hp : p < k := by simpa [pairs] using h1
  have := (b[p]'(by omega)).isLt
  simp only [pairs, List.getElem_map, List.getElem_range, List.getElem_take]
  rw [hv _ (by omega), hv _ (by omega), top, top, show 2 * p / 2 = p by omega, show (2 * p + 1) / 2 = p by omega,
    show 2 * p % 2 = 0 by omega, show (2 * p + 1) % 2 = 1 by omega, getElem!_pos b p (by omega)]
  exact Fin.ext (by simp only [Fin.ofNat]; omega)
theorem range_get {n p : ℕ} (f : ℕ → ℕ) (hp : p < n) : ((List.range n).map f)[p]! = f p := by
  rw [getElem!_pos _ _ (by simpa)]; simp
theorem enc_inj {M : ℕ} (hg : 0 < group M) {u v : List ℕ} (hl : u.length = v.length) (hu : ∀ x ∈ u, x < M) (hv : ∀ x ∈ v, x < M)
    (e : enc M u = enc M v) : u = v := by
  have e1 := (dec_enc hg hu).2
  rw [e, hl, (dec_enc hg hv).2] at e1
  exact e1.symm
theorem rows_zero : ∀ ρ ∈ rows, Fit ρ.L0 := by unfold Fit; decide +kernel
variable {ρ : Row} {u v : List ℕ}
/-- The quotients and the residues by the number of steps at each place. -/
def his (ρ : Row) (v : List ℕ) : List ℕ := (List.range ρ.nP).map fun p => v[p]! / ρ.steps p
def los (ρ : Row) (v : List ℕ) : List ℕ := (List.range ρ.nP).map fun p => v[p]! % ρ.steps p
theorem coarse_iff : Coarse ρ ρ.nP v ↔ v.length = ρ.nP ∧ ∀ p < ρ.nP, v[p]! < 16 * ρ.steps p :=
  and_congr_right fun _ => forall₂_congr fun p hp => by rw [Nat.mod_eq_of_lt hp]
theorem nP_even (ρ : Row) : 2 * (ρ.nP / 2) = ρ.nP := by unfold Row.nP; omega
theorem nP_large (h : ρ ∈ rows) : 256 ≤ ρ.nP := by have := (rows_sizes ρ h).nP; omega
theorem steps_pos (h : ρ ∈ rows) (p : ℕ) : 0 < ρ.steps p := by have := (rows_sizes ρ h).grid p; omega
theorem his_lt (h : ρ ∈ rows) (hv : Coarse ρ ρ.nP v) (i : ℕ) : (his ρ v)[i]! < 16 := by
  by_cases hi : i < ρ.nP
  · rw [his, range_get _ hi]; exact (Nat.div_lt_iff_lt_mul (steps_pos h i)).2 ((coarse_iff.1 hv).2 i hi)
  · rw [getElem!_neg _ _ (by simpa [his] using hi)]; decide
theorem los_length : (los ρ v).length = ρ.nP := by simp [los]
theorem los_zero (hl : v.length = ρ.nP) : (v.take 256).map (· % ρ.L0) = (los ρ v).take 256 := by
  refine List.ext_getElem (by simp [los, hl]) fun p h1 h2 => ?_
  have hp : p < 256 ∧ p < ρ.nP := by simpa [los] using h2
  simp only [los, List.getElem_map, List.getElem_take, List.getElem_range]
  rw [getElem!_pos v p (by omega), Row.steps_eq, if_pos hp.1]
theorem los_rest (hl : v.length = ρ.nP) : (v.drop 256).map (· % ρ.L) = (los ρ v).drop 256 := by
  refine List.ext_getElem (by simp [los, hl]) fun p h1 h2 => ?_
  have hp : p < ρ.nP - 256 := by simpa [los] using h2
  simp only [los, List.getElem_map, List.getElem_drop, List.getElem_range]
  rw [getElem!_pos v (256 + p) (by omega), Row.steps_eq, if_neg (by omega)]
theorem zero_lt (h : ρ ∈ rows) (hl : v.length = ρ.nP) : ∀ x ∈ (los ρ v).take 256, x < ρ.L0 := fun x hx => by
  rw [← los_zero hl] at hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact Nat.mod_lt _ (by have := (rows_sizes ρ h).L0; omega)
theorem rest_lt (h : ρ ∈ rows) (hl : v.length = ρ.nP) : ∀ x ∈ (los ρ v).drop 256, x < ρ.L := fun x hx => by
  rw [← los_rest hl] at hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact Nat.mod_lt _ (by have := (rows_sizes ρ h).L; omega)
theorem encA_nib (hl : v.length = ρ.nP) :
    ρ.encA v = nib (his ρ v) ++ enc ρ.L0 ((los ρ v).take 256) ++ enc ρ.L ((los ρ v).drop 256) := by
  have : his ρ v = v.zipIdx.map fun y => y.1 / ρ.steps y.2 := by
    refine List.ext_getElem (by simp [his, hl]) fun p h1 h2 => ?_
    have hp : p < v.length := by simpa using h2
    simp [his, List.getElem?_eq_getElem hp]
  rw [this, nib, List.flatMap_map, ← los_zero hl, ← los_rest hl]; rfl
theorem encA_eq (h : ρ ∈ rows) (hv : Coarse ρ ρ.nP v) :
    ρ.encA v = pairs (his ρ v) (ρ.nP / 2) ++ enc ρ.L0 ((los ρ v).take 256) ++ enc ρ.L ((los ρ v).drop 256) := by
  have all {l : List ℕ} (h : ∀ i : ℕ, l[i]! < 16) : ∀ x ∈ l, x < 16 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := h i
    rwa [getElem!_pos l i hi] at this
  rw [encA_nib hv.1, nib_eq (ρ.nP / 2) _ (by simp [his, nP_even]) (all (his_lt h hv))]
theorem zero_length (h : ρ ∈ rows) : (enc ρ.L0 ((los ρ v).take 256)).length = encLen ρ.L0 256 := by
  rw [enc_length (rows_zero ρ h).2.2.1, List.length_take, los_length, min_eq_left (nP_large h)]
/-- The second and the third part of an encoding. -/
theorem encA_parts (h : ρ ∈ rows) (hv : Coarse ρ ρ.nP v) :
    part (ρ.encA v) (ρ.nP / 2) (encLen ρ.L0 256) = enc ρ.L0 ((los ρ v).take 256) ∧
      (ρ.encA v).drop (ρ.nP / 2 + encLen ρ.L0 256) = enc ρ.L ((los ρ v).drop 256) := by
  rw [encA_eq h hv]
  refine ⟨?_, List.drop_left' (by rw [List.length_append, pairs_length, zero_length h])⟩
  rw [part, List.append_assoc, List.drop_left' (pairs_length _ _), List.take_left' (zero_length h)]
theorem encA_inj (h : ρ ∈ rows) (hu : Coarse ρ ρ.nP u) (hv : Coarse ρ ρ.nP v) (e : ρ.encA u = ρ.encA v) : u = v := by
  have a := encA_parts h hu
  have b := encA_parts h hv
  rw [e] at a
  have e0 := enc_inj (rows_zero ρ h).2.2.1 (by simp [los_length]) (zero_lt h hu.1) (zero_lt h hv.1) (a.1.symm.trans b.1)
  have e1 := enc_inj (rows_fit ρ h).1.2.2.1 (by rw [List.length_drop, List.length_drop, los_length, los_length]) (rest_lt h hu.1) (rest_lt h hv.1) (a.2.symm.trans b.2)
  have el : los ρ u = los ρ v := by rw [← List.take_append_drop 256 (los ρ u), e0, e1, List.take_append_drop]
  refine List.ext_getElem (by rw [hu.1, hv.1]) fun p h1 h2 => ?_
  have hp : p < ρ.nP := hu.1 ▸ h1
  have ev := nP_even ρ
  have t1 := top_pairs (k := ρ.nP / 2) (p := p) (enc ρ.L0 ((los ρ u).take 256) ++ enc ρ.L ((los ρ u).drop 256)) (his_lt h hu) (by omega)
  have t2 := top_pairs (k := ρ.nP / 2) (p := p) (enc ρ.L0 ((los ρ v).take 256) ++ enc ρ.L ((los ρ v).drop 256)) (his_lt h hv) (by omega)
  rw [← List.append_assoc, ← encA_eq h hu, e] at t1
  rw [← List.append_assoc, ← encA_eq h hv, t1, his, his, range_get _ hp, range_get _ hp] at t2
  have m := congrArg (·[p]!) el
  simp only [los, range_get _ hp] at m
  rw [getElem!_pos u p h1, getElem!_pos v p h2] at t2 m
  rw [← Nat.div_add_mod u[p] (ρ.steps p), ← Nat.div_add_mod v[p] (ρ.steps p), t2, m]
theorem joined_lt {z r : List ℕ} (hz : z.length = 256 ∧ ∀ x ∈ z, x < ρ.L0) (hr : r.length = ρ.nP - 256 ∧ ∀ x ∈ r, x < ρ.L) {p : ℕ}
    (hp : p < ρ.nP) : (z ++ r)[p]! < ρ.steps p := by
  rw [getElem!_pos _ p (by rw [List.length_append]; omega), Row.steps_eq, List.getElem_append]
  split
  · next c => rw [if_pos (by omega)]; exact hz.2 _ (List.getElem_mem _)
  · next c => rw [if_neg (by omega)]; exact hr.2 _ (List.getElem_mem _)
/-- EncA decodes just if its second and third parts do. -/
theorem decA_eq (h : ρ ∈ rows) {b : Bytes} (hb : ρ.nP / 2 ≤ b.length) : ρ.decA b =
    (decode (fun v => v.length = 256 ∧ ∀ x ∈ v, x < ρ.L0) (enc ρ.L0) (part b (ρ.nP / 2) (encLen ρ.L0 256))).bind fun z =>
      (decode (fun v => v.length = ρ.nP - 256 ∧ ∀ x ∈ v, x < ρ.L) (enc ρ.L) (b.drop (ρ.nP / 2 + encLen ρ.L0 256))).map fun r =>
        (List.range ρ.nP).map fun p => (z ++ r)[p]! + ρ.steps p * top b p := by
  cases hz : decode (fun v => v.length = 256 ∧ ∀ x ∈ v, x < ρ.L0) (enc ρ.L0) (part b (ρ.nP / 2) (encLen ρ.L0 256)) with
  | none =>
    refine decode_none ?_
    rintro u hu rfl
    have hu := coarse_iff.2 hu
    unfold decode at hz
    rw [dif_pos ⟨_, ⟨by simp [los_length, nP_large h], zero_lt h hu.1⟩, (encA_parts h hu).1.symm⟩] at hz
    cases hz
  | some z =>
  cases hr : decode (fun v => v.length = ρ.nP - 256 ∧ ∀ x ∈ v, x < ρ.L) (enc ρ.L) (b.drop (ρ.nP / 2 + encLen ρ.L0 256)) with
  | none =>
    refine decode_none ?_
    rintro u hu rfl
    have hu := coarse_iff.2 hu
    unfold decode at hr
    rw [dif_pos ⟨_, ⟨by simp [los_length], rest_lt h hu.1⟩, (encA_parts h hu).2.symm⟩] at hr
    cases hr
  | some r =>
    obtain ⟨z1, z2⟩ := of_decode hz
    obtain ⟨r1, r2⟩ := of_decode hr
    have tl (p : ℕ) : top b p < 16 := Nat.mod_lt _ (by norm_num)
    rw [Option.bind_some, Option.map_some]
    generalize hw : ((List.range ρ.nP).map fun p => (z ++ r)[p]! + ρ.steps p * top b p) = w
    have get (p : ℕ) (hp : p < ρ.nP) : w[p]! = (z ++ r)[p]! + ρ.steps p * top b p := by rw [← hw, range_get _ hp]
    have ok : w.length = ρ.nP ∧ ∀ p < ρ.nP, w[p]! < 16 * ρ.steps p := by
      refine ⟨by simp [← hw], fun p hp => ?_⟩
      have := joined_lt z1 r1 hp
      have := Nat.mul_le_mul_left (ρ.steps p) (Nat.le_of_lt_succ (tl p))
      rw [get p hp]; omega
    have lo : los ρ w = z ++ r := by
      refine List.ext_getElem (by rw [los_length, List.length_append, z1.1, r1.1]; have := nP_large h; omega) fun p h1 h2 => ?_
      have hp : p < ρ.nP := los_length ▸ h1
      simp only [los, List.getElem_map, List.getElem_range]
      rw [get p hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (joined_lt z1 r1 hp), getElem!_pos _ p h2]
    have e : ρ.encA w = b := by
      rw [encA_eq h (coarse_iff.2 ok), lo, List.take_left' z1.1, List.drop_left' z1.1, z2, r2, pairs_top hb, part, List.append_assoc,
        ← List.drop_drop, List.take_append_drop, List.take_append_drop]
      intro p hp
      rw [nP_even] at hp
      rw [his, range_get _ hp, get p hp, Nat.add_mul_div_left _ _ (steps_pos h p), Nat.div_eq_of_lt (joined_lt z1 r1 hp), zero_add]
    exact decode_some ok e fun u hu eu => encA_inj h (coarse_iff.2 hu) (coarse_iff.2 ok) (eu.trans e.symm)
end Refine.RimeEarned.Packing
