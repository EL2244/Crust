import LargeTables.Proof.Join.Bad.Forms

/-! # Lucky weights and false sums -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares KeyTest)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key}

/-- A part of a uniform value may be drawn again. -/
theorem mean_resample {Ω B : Type} [Fintype Ω] [Nonempty Ω] [Fintype B] [Nonempty B] (put : Ω → B → Ω) (get : Ω → B)
    (h₁ : ∀ ω v, put (put ω v) (get ω) = ω) (h₂ : ∀ ω v, get (put ω v) = v) (g : Ω → ℝ≥0∞) :
    mean (unif Ω) g = mean (unif Ω) fun ω => mean (unif B) fun v => g (put ω v) := by
  let e : Ω × B ≃ Ω × B := ⟨fun x => (put x.1 x.2, get x.1), fun x => (put x.1 x.2, get x.1), fun x => by simp [h₁, h₂], fun x => by simp [h₁, h₂]⟩
  have := mean_unif_equiv e fun x => g x.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simpa only [mean_const, e, Equiv.coe_fn_mk] using this.symm

theorem two_values {ι K : Type} [Fintype ι] [Field K] [Fintype K] {n : ℕ} [Fintype (Fin n → ι → K)] {ζ : ι → K} (h : ζ ≠ 0) (α β : Fin n → K) :
    mean (unif (Fin n → ι → K)) (fun c => ind (∀ k, ∑ e, c k e * ζ e = α k ∨ ∑ e, c k e * ζ e = β k)) ≤ (2 / Fintype.card K) ^ n := by
  obtain ⟨e₀, he⟩ := Function.ne_iff.1 h
  replace he : ζ e₀ ≠ 0 := he
  rw [mean_resample (B := Fin n → K) (fun c v k => update (c k) e₀ (v k)) (fun c k => c k e₀) (fun c v => by funext k; simp) fun c v => by funext k; simp]
  refine mean_le _ fun c _ => ?_
  let rest (k : Fin n) : K := ∑ e ∈ univ.erase e₀, c k e * ζ e
  let S : Finset (Fin n → K) := Fintype.piFinset fun k => {(α k - rest k) / ζ e₀, (β k - rest k) / ζ e₀}
  have hS : #S ≤ 2 ^ n := by
    rw [Fintype.card_piFinset]
    exact (prod_le_pow_card _ _ 2 fun k _ => card_le_two).trans_eq (by simp)
  refine le_trans (mean_ind_mono _ (E' := fun v => v ∈ (S : Set (Fin n → K))) fun v _ l => ?_) ((mean_unif_set (S : Set (Fin n → K)) (2 ^ n)
    (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hS)).trans_eq ?_)
  · simp only [S, mem_coe, Fintype.mem_piFinset, mem_insert, mem_singleton]
    intro k
    have e : ∑ e, update (c k) e₀ (v k) e * ζ e = v k * ζ e₀ + rest k := by
      rw [← add_sum_erase _ _ (mem_univ e₀), update_self]
      exact congrArg _ (sum_congr rfl fun e he => by rw [update_of_ne (ne_of_mem_erase he)])
    have := l k
    rw [e] at this
    refine this.imp (fun t => ?_) fun t => ?_ <;> rw [eq_div_iff he, ← t] <;> ring
  · rw [Fintype.card_fun, Fintype.card_fin, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_pow, ← ENNReal.inv_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]

theorem lucky_mass' (f : F.setting.Func) (g : F.Dg) : mean (unif Frame.Weights) (fun c => ind (Lucky key f g c)) ≤ (2 / Common.q) ^ 12 := by
  by_cases h : gapOf key f g = 0
  · exact mean_le _ fun c _ => (ind_neg fun l => l.1 h).le.trans zero_le
  haveI : Fact (Nat.Prime Common.q) := ⟨by norm_num [Common.q]⟩
  have := two_values (K := ZMod Common.q) h (fun k => maskLong f g k - maskRes f g k) fun k => maskLong f g k - 2 ^ 64 - maskRes f g k
  rw [ZMod.card] at this
  exact (mean_ind_mono _ fun c _ l => l.2).trans this

set_option exponentiation.threshold 400 in
theorem sizes' : ((2 : ℝ≥0∞) / Common.q) ^ 12 + 1 / 2 ^ 297 ≤ .ofReal (MoulinCores.bits 263) := by
  have e : ((2 : ℝ≥0∞) / Common.q) ^ 12 + 1 / 2 ^ 297 = .ofReal ((2 / 8380417) ^ 12 + 1 / 2 ^ 297) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simp [Common.q]
  rw [e]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [MoulinCores.bits, Real.rpow_neg two_pos.le, show (263 : ℝ) = (263 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

/-- The values that calls at distinct points give. -/
theorem law_each {n : ℕ} (l : F.Label) (j : p.Party) (a : Fin n → p.Party) (ha : Injective a) (y : Fin n → F.Entries) (use : Fin n → Prop) [DecidablePred use] (T : Tb F) :
    (lawWith (ro law) (each n fun i => if use i then onKeys (.mac l (a i) j (y i)) else (pure 0 : O F F.Mac)) T).map Prod.fst =
      each n fun i => if use i then (macAt T l (a i) j (y i)).elim (unif F.Mac) .pure else pure 0 := by
  induction n generalizing T with
  | zero => exact PMF.pure_map _ _
  | succ n ih =>
    have rest (T' : Tb F) (h : ∀ i : Fin n, macAt T' l (a i.succ) j (y i.succ) = macAt T l (a i.succ) j (y i.succ)) (v : F.Mac) :
        (lawWith (ro law) (each n (fun i => if use i.succ then onKeys (.mac l (a i.succ) j (y i.succ)) else (pure 0 : O F F.Mac)) >>= fun w =>
          pure (Fin.cons v w : Fin (n + 1) → F.Mac)) T').map Prod.fst =
        (each n fun i => if use i.succ then (macAt T l (a i.succ) j (y i.succ)).elim (unif F.Mac) .pure else pure 0) >>= fun w => pure (Fin.cons v w) := by
      have := ih (fun i => a i.succ) (ha.comp (Fin.succ_injective n)) (fun i => y i.succ) (fun i => use i.succ) T'
      simp only [h] at this
      rw [← this, lawWith_seq, PMF.map_bind]
      show _ = PMF.bind _ _
      rw [PMF.bind_map]
      exact congrArg _ (funext fun r => PMF.pure_map _ _)
    rw [each_succ, each_succ, lawWith_seq, PMF.map_bind]
    by_cases u : use 0
    · simp only [if_pos u, onKeys, lawWith_call]
      rcases h : macAt T l (a 0) j (y 0) with _ | v
      · rw [ro_none law h, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun v => ?_)
        simp only [Function.comp]
        refine rest _ (fun i => ?_) v
        unfold macAt
        refine @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ (fun e => ?_) _ T
        simp only [keyed, Sum.inl.injEq, Sum.inr.injEq, Frame.Table.mac.injEq] at e
        exact Fin.succ_ne_zero i (ha e.2.1)
      · rw [ro_some law h, PMF.pure_bind]
        exact (rest T (fun _ => rfl) v).trans (PMF.pure_bind v fun a => _ >>= fun w => pure (Fin.cons a w : Fin (n + 1) → F.Mac)).symm
    · simp only [if_neg u, lawWith_pure, PMF.pure_bind]
      rw [pure_bind]; exact rest T (fun _ => rfl) 0

theorem tags_mass' {T : Tb F} {l : F.Label} {j i : p.Party} {y : p.Party → F.Entries} (hi : i ∈ Cᶜ.erase j) (fresh : macAt T l i j (y i) = none) (sum : F.Mac) :
    mean (lawWith (ro law) (tagsO C l j y) T) (fun r => ind (sum = ∑ i, r.1 i)) ≤ 1 / Fintype.card F.Mac := by
  have := law_each l j (fun i => i) injective_id y (· ∈ Cᶜ.erase j) T
  rw [← mean_map _ Prod.fst fun m : p.Party → F.Mac => ind (sum = ∑ i, m i), tagsO]
  rw [this, mean_each_update _ i, mean_comm]
  refine mean_le _ fun m _ => ?_
  simp only [if_pos hi, fresh, Option.elim]
  refine le_trans (mean_ind_mono _ (E' := fun a => a = sum - ∑ k ∈ univ.erase i, m k) fun a _ e => ?_) ?_
  · have s : ∑ k ∈ univ.erase i, update m i a k = ∑ k ∈ univ.erase i, m k := sum_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)]
    rw [e, ← add_sum_erase _ _ (mem_univ i), update_self, s]; abel
  · rw [mean_ind_eq, unif_apply, one_div]

end LargeTables.Run.Over.Bad
