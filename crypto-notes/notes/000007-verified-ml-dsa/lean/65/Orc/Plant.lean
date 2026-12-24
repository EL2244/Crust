import Orc.PlantA
/-! Planting values in a stream of RejNTTPoly keeps it uniform. -/
namespace MlDsa.Orc
open Skel Skel.Dist
open Problems (unifNat)
open Fips (coeffs)
attribute [local irreducible] unifNat

theorem plant_nil (s : Bytes) : plant s [] = s := by
  unfold plant; split
  · next h => cases h
  · rfl
theorem plant_short {s : Bytes} (h : s.length < 3) (vs : List Nat) : plant s vs = s := by
  unfold plant; split
  · simp only [List.length_cons] at h; omega
  · rfl
theorem plant_cons (a b c : Nat) (s : Bytes) (v : Nat) (vs : List Nat) : plant (a :: b :: c :: s) (v :: vs) =
    if 65536 * (c % 128) + 256 * b + a < 8380417 then v % 256 :: v / 256 % 256 :: (v / 65536 + 128 * (c / 128)) :: plant s vs
    else a :: b :: c :: plant s (v :: vs) := by rw [plant]
theorem coeffs_cons {a b : Nat} (ha : a < 256) (hb : b < 256) (c : Nat) (s : Bytes) : coeffs (a :: b :: c :: s) =
    if 65536 * (c % 128) + 256 * b + a < 8380417 then (65536 * (c % 128) + 256 * b + a) :: coeffs s else coeffs s :=
  OnLists.coeffs_cons ha hb s
theorem coeffs_short {s : Bytes} (h : s.length < 3) : coeffs s = [] := by
  unfold coeffs; split
  · simp only [List.length_cons] at h; omega
  · rfl
theorem three_ind {P : Bytes → Prop} (h0 : ∀ s, s.length < 3 → P s) (h3 : ∀ a b c s, P s → P (a :: b :: c :: s)) : ∀ s, P s
  | a :: b :: c :: s => h3 a b c s (three_ind h0 h3 s)
  | [] => h0 _ (by decide)
  | [_] => h0 _ (by simp)
  | [_, _] => h0 _ (by simp)

theorem length_plant (s : Bytes) (vs : List Nat) : (plant s vs).length = s.length := by
  induction s using three_ind generalizing vs with
  | h0 s h => rw [plant_short h]
  | h3 a b c s ih =>
    cases vs with
    | nil => rw [plant_nil]
    | cons v vs => rw [plant_cons]; split <;> simp only [List.length_cons, ih]
theorem plant_lt {s : Bytes} {vs : List Nat} (hs : ∀ x ∈ s, x < 256) (hv : ∀ v ∈ vs, v < 8380417) : ∀ x ∈ plant s vs, x < 256 := by
  induction s using three_ind generalizing vs with
  | h0 s h => rw [plant_short h]; exact hs
  | h3 a b c s ih =>
    cases vs with
    | nil => rw [plant_nil]; exact hs
    | cons v vs =>
      have hs' : ∀ x ∈ s, x < 256 := fun x hx => hs x (by simp [hx])
      have ha := hs a (by simp)
      have hb := hs b (by simp)
      have hc := hs c (by simp)
      have h1 := hv v (by simp)
      rw [plant_cons]
      split
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · omega
        · omega
        · omega
        · exact ih hs' (fun w hw => hv w (by simp [hw])) x hx
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact ha
        · exact hb
        · exact hc
        · exact ih hs' hv x hx
theorem plant_take (s : Bytes) (vs : List Nat) (k : Nat) : (plant s vs).take (3 * k) = plant (s.take (3 * k)) vs := by
  induction s using three_ind generalizing vs k with
  | h0 s h => rw [plant_short h, plant_short (by rw [List.length_take]; omega)]
  | h3 a b c s ih =>
    cases vs with
    | nil => rw [plant_nil, plant_nil]
    | cons v vs =>
      cases k with
      | zero => rw [Nat.mul_zero, List.take_zero, List.take_zero, plant_short (by decide)]
      | succ k =>
        rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega]
        simp only [List.take_succ_cons, plant_cons]
        split <;> simp only [List.take_succ_cons, ih]
theorem coeffs_plant {s : Bytes} {vs : List Nat} (hb : ∀ x ∈ s, x < 256) (hv : ∀ v ∈ vs, v < 8380417) (h : vs.length ≤ (coeffs s).length) :
    (coeffs (plant s vs)).take vs.length = vs := by
  induction s using three_ind generalizing vs with
  | h0 s hs =>
    rw [coeffs_short hs] at h
    cases vs with
    | nil => rfl
    | cons v vs => simp at h
  | h3 a b c s ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      have h1 := hv v (by simp)
      have hb' := hb b (by simp)
      have hs' : ∀ x ∈ s, x < 256 := fun x hx => hb x (by simp [hx])
      rw [coeffs_cons (hb a (by simp)) hb'] at h
      rw [plant_cons]
      split
      · next hc =>
        rw [if_pos hc] at h
        have e := (low_bits (z := v) (t := c / 128) (by omega)).1
        rw [coeffs_cons (by omega) (by omega), e, if_pos h1, List.length_cons, List.take_succ_cons,
          ih hs' (fun w hw => hv w (by simp [hw])) (by simpa using h)]
      · next hc =>
        rw [if_neg hc] at h
        rw [coeffs_cons (hb a (by simp)) hb', if_neg hc]
        exact ih hs' hv h

theorem plant_law (n m : Nat) (G : Bytes → Rat) :
    (octets n).E G = (iid (unifNat 8380417) m).E fun vs => (octets n).E fun s => G (plant s vs) := by
  have mq : ∀ m, (iid (unifNat 8380417) m).mass = 1 := iid_mass (Problems.PF.unifNat_mass (by decide))
  induction n using Nat.strongRecOn generalizing m G with
  | ind n ih =>
    by_cases hn : n < 3
    · rw [E_congr _ fun vs => E_congr_supp (g := G) fun s hs => by rw [plant_short (by rw [(octets_supp hs).1]; exact hn)],
        Problems.PF.E_one (mq m)]
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    cases m with
    | zero => simp only [iid, E_pure, plant_nil]
    | succ m =>
      rw [octets_three, ← triple_redraw fun a b c => (octets n).E fun s => G (a :: b :: c :: s)]
      simp only [octets_three]
      rw [E_comm (iid _ _)]
      refine E_congr _ fun a => ?_
      rw [E_comm (iid _ _)]
      refine E_congr _ fun b => ?_
      rw [E_comm (iid _ _)]
      refine E_congr _ fun c => ?_
      split
      · next h =>
        simp only [iid, E_bind, E_map, plant_cons, if_pos h]
        exact E_congr _ fun v => ih n (by omega) m _
      · next h =>
        rw [ih n (by omega) (m + 1)]
        simp only [iid, E_bind, E_map, plant_cons, if_neg h]

theorem weight_eq (k : Nat) : (octets (3 * k)).E (fun s => (1 / 256 : Rat) ^ (coeffs s).length) =
    (((8380417 + 8191 : Nat) : Rat)⁻¹ * ((8380417 : Nat) * (1 / 256) + (8191 : Nat) * 1)) ^ k := by
  induction k with
  | zero => simp only [Nat.mul_zero, octets, iid, E_pure, coeffs, List.length_nil, Rat.pow_zero]
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 * k + 3 by omega, octets_three, Rat.pow_succ, ← ih, ← triple_two, ← E_mul_left]
    refine E_congr_supp fun a ha => ?_
    rw [← E_mul_left]
    refine E_congr_supp fun b hb => ?_
    rw [← E_mul_left]
    refine E_congr _ fun c => ?_
    rw [← E_mul_right]
    refine E_congr _ fun s => ?_
    rw [coeffs_cons (Problems.PF.unifNat_supp ha) (Problems.PF.unifNat_supp hb)]
    split
    · rw [List.length_cons, Rat.pow_succ]
    · rw [Rat.mul_one]

/-- A stream of 1,008 bytes rarely runs out. -/
theorem short_le : (octets 1008).Pr (fun s => decide ((coeffs s).length < 256)) ≤ 1 / 2 ^ 540 := by
  have h : (octets (3 * 336)).E (fun s => ind (decide ((coeffs s).length < 256))) ≤
      (octets (3 * 336)).E fun s => 256 ^ 255 * (1 / 256 : Rat) ^ (coeffs s).length := E_mono _ fun s => by
    have p0 : (0 : Rat) ≤ (1 / 256 : Rat) ^ (coeffs s).length := Rat.pow_nonneg (by decide +kernel)
    by_cases c : (coeffs s).length < 256
    · generalize (coeffs s).length = l at *
      obtain ⟨d, hd⟩ : ∃ d, 255 = d + l := ⟨255 - l, by omega⟩
      rw [hd, pow_add', Rat.mul_assoc, ← mul_pow', show (256 : Rat) * (1 / 256) = 1 by decide +kernel, one_pow', Rat.mul_one]
      simp only [c, decide_true, ind_true]
      exact one_le_pow (by decide +kernel) d
    · simp only [c, decide_false, ind_false]
      exact Rat.mul_nonneg (Rat.pow_nonneg (by decide +kernel)) p0
  rw [E_mul_left, weight_eq] at h
  exact Rat.le_trans h (by decide +kernel)

theorem padLaw_mass : padLaw.mass = 1 := prodF_mass _ (fun _ => iid_mass (octets_mass _) _) _
theorem padLaw_supp {pad : Pad} (h : padLaw.Supp pad) (ρ : Problems.Rho) {n : Nat} (hn : n < 30) :
    ((pad ρ).getD n []).length = 1024 ∧ ∀ x ∈ (pad ρ).getD n [], x < 256 := by
  have a := iid_supp (prodF_supp h ρ (FinSum.mem_univ ρ))
  have l : n < (pad ρ).length := by rw [a.1]; exact hn
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l, Option.getD_some]
  exact octets_supp (a.2 _ (List.getElem_mem l))
theorem restrict_supp {α : Type} {d : Dist α} {p : α → Bool} {a : α} (h : (d.restrict p).Supp a) : d.Supp a ∧ p a = true := by
  obtain ⟨x, hx, h⟩ := supp_bind h
  split at h
  · next c => rw [supp_pure h]; exact ⟨hx, c⟩
  · obtain ⟨w, hw, _⟩ := h
    cases hw
theorem goodPads_supp {pad : Pad} (h : goodPads.Supp pad) : padLaw.Supp pad ∧ pad.Good := by
  unfold goodPads at h
  generalize padLaw = d at h ⊢
  exact ⟨(restrict_supp h).1, @of_decide_eq_true _ (Classical.propDecidable _) (restrict_supp h).2⟩

theorem one_bad (ρ : Problems.Rho) {n : Nat} (hn : n < 30) :
    padLaw.E (fun pad => ind (decide ((coeffs (((pad ρ).getD n []).take 1008)).length < 256))) ≤ 1 / 2 ^ 540 := by
  have m1 : (iid (octets 1024) 30).mass = 1 := iid_mass (octets_mass _) _
  have m2 : (prodF (setAt (fun _ : Problems.Rho => iid (octets 1024) 30) ρ (Dist.pure [])) (fun _ => []) (FinSum.univ Problems.Rho)).mass = 1 :=
    prodF_mass _ (fun j => by
      unfold setAt; split
      · simp [mass]
      · exact m1) _
  unfold padLaw
  rw [prodF_extract _ _ FinSum.nodup_univ (FinSum.mem_univ ρ) []]
  simp only [setAt_self, Problems.PF.E_one m2]
  rw [iid_resample (octets_mass 1024) 30 n hn]
  have e : ∀ x : Bytes, (iid (octets 1024) 30).E
      (fun l => ind (decide ((coeffs (((l.set n x).getD n []).take 1008)).length < 256))) =
      ind (decide ((coeffs (x.take 1008)).length < 256)) := fun x => by
    rw [← Problems.PF.E_one m1 (ind (decide ((coeffs (x.take 1008)).length < 256)))]
    refine E_congr_supp fun l hl => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [(iid_supp hl).1]; exact hn), Option.getD_some]
  simp only [e]
  have t := iid_take (Problems.PF.unifNat_mass (n := 256) (by decide)) (m := 1024) (n := 1008) (by decide)
    fun s => ind (decide ((coeffs s).length < 256))
  exact Rat.le_trans (le_of_eq' t) short_le

open Classical in
theorem pad_bad : padLaw.Pr (fun pad => decide (¬ pad.Good)) ≤ 1 / 2 ^ 279 := by
  have a : padLaw.E (fun pad => ind (decide (¬ pad.Good))) ≤ lsum (FinSum.univ Problems.Rho) fun ρ => padLaw.E fun pad =>
      lsum (List.range 30) fun n => ind (decide ((coeffs (((pad ρ).getD n []).take 1008)).length < 256)) :=
    E_le_lsum_of_cover _ _ fun pad _ => by
      have nn : ∀ ρ, 0 ≤ lsum (List.range 30) fun n => ind (decide ((coeffs (((pad ρ).getD n []).take 1008)).length < 256)) :=
        fun ρ => lsum_nonneg fun _ _ => ind_nonneg _
      by_cases g : pad.Good
      · simp only [g, not_true, decide_false, ind_false]
        exact lsum_nonneg fun ρ _ => nn ρ
      · simp only [g, not_false_iff, decide_true, ind_true]
        obtain ⟨ρ, g⟩ := Classical.not_forall.1 g
        obtain ⟨n, g⟩ := Classical.not_forall.1 g
        obtain ⟨hn, g⟩ := Classical.not_imp.1 g
        refine Rat.le_trans ?_ (le_lsum_of_mem (fun ρ _ => nn ρ) (FinSum.mem_univ ρ))
        have := le_lsum_of_mem (f := fun n => ind (decide ((coeffs (((pad ρ).getD n []).take 1008)).length < 256)))
          (fun _ _ => ind_nonneg _) (List.mem_range.2 hn)
        rwa [decide_eq_true (Nat.lt_of_not_le g), ind_true] at this
  have b : ∀ ρ : Problems.Rho, padLaw.E (fun pad => lsum (List.range 30) fun n =>
      ind (decide ((coeffs (((pad ρ).getD n []).take 1008)).length < 256))) ≤ (30 : Nat) * (1 / 2 ^ 540) := fun ρ => by
    rw [E_lsum]
    refine Rat.le_trans (lsum_le fun n hn => one_bad ρ (List.mem_range.1 hn)) ?_
    rw [lsum_const, List.length_range]
    exact Rat.le_refl
  refine Rat.le_trans a (Rat.le_trans (lsum_le fun ρ _ => b ρ) ?_)
  have c : (FinSum.univ Problems.Rho).length = 2 ^ 256 := List.length_finRange
  rw [lsum_const, c]
  decide +kernel
end MlDsa.Orc
