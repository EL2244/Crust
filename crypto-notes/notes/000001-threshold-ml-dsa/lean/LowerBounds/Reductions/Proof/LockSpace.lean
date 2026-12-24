import LowerBounds.Reductions.Proof.LockLine
/-! # From one line to the whole space, and the range test of ML-DSA-65 -/
set_option linter.unusedSectionVars false
noncomputable section
namespace LowerBounds.Reductions
open Common Finset Classical
variable {F : Type} [Field F] [Fintype F] {n : ℕ}

/-- The points of a random line are pairwise independent. -/
theorem second_moment (h : (Fin n → F) → ℝ) (h0 : ∑ x, h x = 0) :
    ∑ a : Fin n → F, ∑ v : Fin n → F, (∑ t : F, h (a + t • v)) ^ 2 =
      Fintype.card F * (Fintype.card (Fin n → F) * ∑ x, h x ^ 2) := by
  have pair : ∀ t t' : F, ∑ a : Fin n → F, ∑ v : Fin n → F, h (a + t • v) * h (a + t' • v) =
      if t = t' then Fintype.card (Fin n → F) * ∑ x, h x ^ 2 else 0 := fun t t' => by
    rw [sum_comm]
    have : ∀ v : Fin n → F, ∑ a, h (a + t • v) * h (a + t' • v) = ∑ a, h a * h (a + (t' - t) • v) := fun v =>
      Fintype.sum_equiv (Equiv.addRight (t • v)) _ _ fun a => by
        simp only [Equiv.coe_addRight, sub_smul]; congr 2; abel
    simp only [this]
    split_ifs with e
    · simp [e, sq]
    · rw [sum_comm]
      have z : ∀ a : Fin n → F, ∑ v : Fin n → F, h (a + (t' - t) • v) = 0 := fun a => by
        rw [← h0]
        exact Fintype.sum_equiv (((LinearEquiv.smulOfNeZero F _ (t' - t) (sub_ne_zero.2 (Ne.symm e))).toEquiv).trans
          (Equiv.addLeft a)) _ _ fun v => rfl
      simp only [← mul_sum, z, mul_zero, sum_const_zero]
  simp only [sq (∑ t : F, _), sum_mul_sum]
  calc _ = ∑ t : F, ∑ t' : F, ∑ a : Fin n → F, ∑ v : Fin n → F, h (a + t • v) * h (a + t' • v) := by
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1), fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1),
          fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
    _ = _ := by simp [pair]

theorem spread (S : Finset (Fin n → F)) :
    ∑ a : Fin n → F, ∑ v : Fin n → F, ((#{t : F | a + t • v ∈ S} : ℝ) - Fintype.card F * share S) ^ 2 ≤
      Fintype.card F / 4 * (Fintype.card (Fin n → F) * Fintype.card (Fin n → F)) := by
  let h : (Fin n → F) → ℝ := fun x => (if x ∈ S then 1 else 0) - share S
  have c : (Fintype.card (Fin n → F) : ℝ) = Fintype.card F ^ n := by simp
  have p : (0 : ℝ) < Fintype.card F ^ n := by positivity
  have h0 : ∑ x, h x = 0 := by
    simp only [h, sum_sub_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul, c, share]
    rw [filter_mem_eq_inter, univ_inter]; field_simp; ring
  have h2 : ∑ x, h x ^ 2 ≤ Fintype.card (Fin n → F) / 4 := by
    have : ∀ x, h x ^ 2 = (1 - 2 * share S) * h x + (share S - share S ^ 2) := fun x => by
      simp only [h]; split_ifs <;> ring
    simp only [this, sum_add_distrib, ← mul_sum, h0, sum_const, card_univ, nsmul_eq_mul, c]
    nlinarith [sq_nonneg (share S - 1 / 2)]
  have e : ∀ a v : Fin n → F, (#{t : F | a + t • v ∈ S} : ℝ) - Fintype.card F * share S = ∑ t : F, h (a + t • v) :=
    fun a v => by simp [h, sum_sub_distrib]
  simp only [e, second_moment h h0]
  have : (0 : ℝ) ≤ Fintype.card F * Fintype.card (Fin n → F) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 this]

theorem exists_line (G B : Finset (Fin n → F)) : ∃ a v : Fin n → F, Fintype.card F * min (share G) (share B) -
    √(Fintype.card F / 2) ≤ min (#{t : F | a + t • v ∈ G} : ℝ) #{t : F | a + t • v ∈ B} := by
  obtain ⟨⟨a, v⟩, -, h⟩ := exists_le_of_sum_le (s := (univ : Finset ((Fin n → F) × (Fin n → F)))) univ_nonempty
    (f := fun x => ((#{t : F | x.1 + t • x.2 ∈ G} : ℝ) - Fintype.card F * share G) ^ 2 +
      ((#{t : F | x.1 + t • x.2 ∈ B} : ℝ) - Fintype.card F * share B) ^ 2) (g := fun _ => (Fintype.card F : ℝ) / 2) (by
    rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_prod,
      nsmul_eq_mul, Nat.cast_mul]
    linarith [spread G, spread B])
  have q0 : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  have a1 := (abs_le.1 (Real.abs_le_sqrt (le_trans (le_add_of_nonneg_right (sq_nonneg _)) h))).1
  have a2 := (abs_le.1 (Real.abs_le_sqrt (le_trans (le_add_of_nonneg_left (sq_nonneg _)) h))).1
  have m1 := mul_le_mul_of_nonneg_left (min_le_left (share G) (share B)) q0
  have m2 := mul_le_mul_of_nonneg_left (min_le_right (share G) (share B)) q0
  exact ⟨a, v, le_min (by linarith) (by linarith)⟩

theorem lockOnSpace : LockOnSpace := fun F _ _ n I J K _ _ _ L D g b G B hD hG hB => by
  obtain ⟨a, v, h⟩ := exists_line G B
  have l := lockOnLine F n I J K L D g b a v {t | a + t • v ∈ G} {t | a + t • v ∈ B} hD
    (fun t ht => hG _ (mem_filter.1 ht).2) fun t ht => hB _ (mem_filter.1 ht).2
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (by exact_mod_cast l)

theorem sum_line (S : Finset (Fin n → F)) : ∑ x : (Fin n → F) × (Fin n → F), (#{t : F | x.1 + t • x.2 ∈ S} : ℝ) =
    Fintype.card ((Fin n → F) × (Fin n → F)) * (Fintype.card F * share S) := by
  have p : (0 : ℝ) < Fintype.card F ^ n := by positivity
  have : ∀ (t : F) (v : Fin n → F), ∑ a : Fin n → F, (if a + t • v ∈ S then (1 : ℝ) else 0) = #S := fun t v => by
    exact (Fintype.sum_equiv (Equiv.addRight (t • v)) _ (fun a => if a ∈ S then (1 : ℝ) else 0) fun _ => rfl).trans (by simp)
  simp only [← sum_boole]
  rw [Fintype.sum_prod_type_right]
  simp only [sum_comm (s := (univ : Finset (Fin n → F))) (t := (univ : Finset F)), this]
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, share]
  push_cast; field_simp

theorem exists_line_uneven {G B : Finset (Fin n → F)} (hlt : share G < share B) : ∃ a v : Fin n → F,
    Fintype.card F * share G - 1 / (4 * (share B - share G)) ≤
      min (#{t : F | a + t • v ∈ G} : ℝ) #{t : F | a + t • v ∈ B} := by
  set Δ := share B - share G with hΔ
  have Δ0 : 0 < Δ := sub_pos.2 hlt
  have q0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  let h : (Fin n → F) → ℝ := fun x => (if x ∈ B then 1 else 0) - (if x ∈ G then 1 else 0) - Δ
  have c : (Fintype.card (Fin n → F) : ℝ) = Fintype.card F ^ n := by simp
  have p : (0 : ℝ) < Fintype.card F ^ n := by positivity
  have h0 : ∑ x, h x = 0 := by
    simp only [h, sum_sub_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul, c, hΔ, share, filter_mem_eq_inter,
      univ_inter]
    field_simp; ring
  have h2 : ∑ x, h x ^ 2 ≤ Fintype.card (Fin n → F) := by
    have : ∀ x, h x ^ 2 ≤ 1 - 2 * Δ * h x := fun x => by
      simp only [h]; split_ifs <;> nlinarith [sq_nonneg Δ]
    refine (sum_le_sum fun x _ => this x).trans_eq ?_
    rw [sum_sub_distrib, ← mul_sum, h0]; simp
  let X : Finset (Fin n → F) → (Fin n → F) × (Fin n → F) → ℝ := fun S x => #{t : F | x.1 + t • x.2 ∈ S}
  have e : ∀ x, X B x - X G x - Fintype.card F * Δ = ∑ t : F, h (x.1 + t • x.2) := fun x => by
    simp [h, X, sum_sub_distrib]
  have v : ∑ x, (X B x - X G x - Fintype.card F * Δ) ^ 2 ≤
      Fintype.card ((Fin n → F) × (Fin n → F)) * Fintype.card F := by
    simp only [e]
    rw [Fintype.sum_prod_type, second_moment h h0, Fintype.card_prod, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_pos q0 (c ▸ p)).le]
  obtain ⟨x, -, hx⟩ := exists_le_of_sum_le (s := univ) univ_nonempty
    (f := fun _ => Fintype.card F * share G - 1 / (4 * Δ))
    (g := fun x => X G x - (X B x - X G x - Fintype.card F * Δ) ^ 2 / (4 * (Fintype.card F * Δ))) (by
    rw [sum_const, sum_sub_distrib, sum_line G, ← sum_div, card_univ, nsmul_eq_mul, mul_sub]
    refine sub_le_sub_left ((div_le_div_of_nonneg_right v (mul_pos four_pos (mul_pos q0 Δ0)).le).trans_eq ?_) _
    field_simp)
  refine ⟨x.1, x.2, hx.trans (le_min (sub_le_self _ (by positivity)) ?_)⟩
  change X G x - _ ≤ X B x
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (X B x - X G x + Fintype.card F * Δ)]

theorem lockUneven : LockUneven := fun F _ _ n I J K _ _ _ L D g b G B hD hG hB hlt => by
  obtain ⟨a, v, h⟩ := exists_line_uneven hlt
  have l := lockOnLine F n I J K L D g b a v {t | a + t • v ∈ G} {t | a + t • v ∈ B} hD
    (fun t ht => hG _ (mem_filter.1 ht).2) fun t ht => hB _ (mem_filter.1 ht).2
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (by exact_mod_cast l)

theorem card_window (lo hi : ℕ) (h : hi ≤ q) : #{x : Fq | lo ≤ x.val ∧ x.val < hi} = hi - lo := by
  rw [← Nat.card_Ico]
  refine card_nbij' (fun x => x.val) (fun k => (k : Fq)) (fun x hx => by simpa using hx) (fun k hk => ?_)
    (fun x _ => ZMod.natCast_zmod_val x) fun k hk => ?_
  · simp only [coe_Ico, Set.mem_Ico] at hk
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, ZMod.val_cast_of_lt (hk.2.trans_le h), hk, and_self]
  · simp only [coe_Ico, Set.mem_Ico] at hk
    exact ZMod.val_cast_of_lt (hk.2.trans_le h)

theorem val_shift (t : Fq) (s : ℕ) : ((t - s).val : ℤ) = (t.val - s) % 8380417 := by
  have := ZMod.val_intCast (n := q) (t.val - s)
  simpa [q] using this

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {L : Lock Fq 1280 I J K} {k : ℕ} {x : Fin 1280 → Fq}
theorem gap_of_pass (h : ¬ L.Errs k x) (p : Passes x) : L.gap x ≤ 0 := by
  rw [Lock.Errs, if_pos p] at h; omega
theorem gap_of_fail (h : ¬ L.Errs k x) (p : ¬ Passes x) : k ≤ L.gap x := by
  rw [Lock.Errs, if_neg p] at h; omega

theorem perfectRangeLock : PerfectRangeLock := fun I J K _ _ _ L k hD hE => by
  let a : Fin 1280 → Fq := fun l => -((3136 * l + 1568 : ℕ) : Fq)
  have pt : ∀ (t : Fq) (l : Fin 1280), (((a + t • (1 : Fin 1280 → Fq)) l).val : ℤ) =
      (t.val - (3136 * l + 1568 : ℕ)) % 8380417 := fun t l => by
    rw [← val_shift]
    simp only [a, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, neg_add_eq_sub]
  have := lockOnLine Fq 1280 I J K L 1 0 k a 1 {t | 4014080 ≤ t.val ∧ t.val < q} {t | 0 ≤ t.val ∧ t.val < 4014080} hD
    (fun t ht => gap_of_pass (hE _) fun l => by
      have e := pt t l; have := (mem_filter.1 ht).2; have := l.2; simp only [q] at *
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at e; omega)
    (fun t ht => gap_of_fail (hE _) fun p => by
      have h := (mem_filter.1 ht).2
      obtain ⟨l, hl⟩ : ∃ l : Fin 1280, l.val = t.val / 3136 := ⟨⟨t.val / 3136, by omega⟩, rfl⟩
      have := pt t l; have := p l; simp only [q] at *; omega)
  rw [card_window _ _ le_rfl, card_window _ _ (by norm_num [q])] at this
  simpa [q] using this

theorem share_passes : share ({x | Passes x} : Finset (Fin 1280 → Fq)) = (8377281 : ℝ) ^ 1280 / 8380417 ^ 1280 := by
  have : ({x | Passes x} : Finset (Fin 1280 → Fq)) =
      Fintype.piFinset fun _ => {y : Fq | 1568 ≤ y.val ∧ y.val < q - 1568} := by
    ext x; rw [mem_filter, Fintype.mem_piFinset]; simp only [mem_univ, true_and, mem_filter, Passes]
  rw [share, this, Fintype.card_piFinset, prod_const, card_window _ _ (Nat.sub_le _ _), ZMod.card, card_univ,
    Fintype.card_fin, Nat.cast_pow]
  norm_num [q]

theorem share_bounds : (1 : ℝ) / 2 ≤ (8377281 : ℝ) ^ 1280 / 8380417 ^ 1280 ∧
    (8377281 : ℝ) ^ 1280 / 8380417 ^ 1280 ≤ 61937 / 100000 := by
  have h1 : 1 * 8380417 ^ 1280 ≤ 8377281 ^ 1280 * 2 := by decide +kernel
  have h2 : 8377281 ^ 1280 * 100000 ≤ 61937 * 8380417 ^ 1280 := by decide +kernel
  constructor <;> rw [div_le_div_iff₀ (by positivity) (by positivity)]
  · exact_mod_cast h1
  · exact_mod_cast h2

theorem share_le_add {S T U : Finset (Fin n → F)} (h : ∀ x ∈ S, x ∈ T ∨ x ∈ U) : share S ≤ share T + share U := by
  rw [share, share, share, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (card_le_card fun x hx => mem_union.2 (h x hx)).trans (card_union_le T U)
theorem share_univ : share (univ : Finset (Fin n → F)) = 1 := by
  simp [share]

theorem exists_set (p : (Fin n → F) → Prop) : ∃ S : Finset (Fin n → F), ∀ x, x ∈ S ↔ p x :=
  ⟨univ.filter p, fun x => by simp⟩
theorem mem_set (p : (Fin n → F) → Prop) [DecidablePred p] (x : Fin n → F) : x ∈ univ.filter p ↔ p x := by simp

theorem rangeLock : RangeLock := fun I J K _ _ _ L hD hE => by
  obtain ⟨G, hG⟩ := exists_set fun x => Passes x ∧ ¬ L.Errs 9 x
  obtain ⟨B, hB⟩ := exists_set fun x => ¬ Passes x ∧ ¬ L.Errs 9 x
  obtain ⟨N, hN⟩ := exists_set fun x => ¬ Passes x
  have h := lockOnSpace Fq 1280 I J K L 1 0 9 G B hD (fun x hx => gap_of_pass ((hG x).1 hx).2 ((hG x).1 hx).1)
    fun x hx => gap_of_fail ((hB x).1 hx).2 ((hB x).1 hx).1
  have h4 := share_bounds
  rw [← share_passes] at h4
  have mE : ∀ x, x ∈ ({x | L.Errs 9 x} : Finset _) ↔ L.Errs 9 x := mem_set _
  have mP : ∀ x, x ∈ ({x | Passes x} : Finset _) ↔ Passes x := mem_set _
  generalize ({x | L.Errs 9 x} : Finset _) = E at *
  generalize ({x | Passes x} : Finset _) = P at *
  have h1 := share_le_add (S := P) (T := G) (U := E) fun x hx =>
    (Classical.em (L.Errs 9 x)).symm.imp (fun e => (hG x).2 ⟨(mP x).1 hx, e⟩) (mE x).2
  have h2 := share_le_add (S := univ) (T := P) (U := N) fun x _ => (Classical.em (Passes x)).imp (mP x).2 (hN x).2
  have h3 := share_le_add (S := N) (T := B) (U := E) fun x hx =>
    (Classical.em (L.Errs 9 x)).symm.imp (fun e => (hB x).2 ⟨(hN x).1 hx, e⟩) (mE x).2
  rw [share_univ] at h2
  have h5 : √((8380417 : ℝ) / 2) ≤ 2048 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h6 : (38053 : ℝ) / 100000 ≤ min (share G) (share B) := le_min (by linarith [h4.1]) (by linarith [h4.2])
  rw [ZMod.card] at h
  simp only [q, Nat.cast_ofNat, Nat.sub_zero, Nat.cast_one, one_mul] at h ⊢
  linarith

end LowerBounds.Reductions
