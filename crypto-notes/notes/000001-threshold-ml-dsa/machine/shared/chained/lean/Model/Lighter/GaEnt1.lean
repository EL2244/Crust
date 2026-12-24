import Model.Lighter.GaDef
/-! Counting for the entropy of the points. -/
namespace Lighter.Layer
open Skel Sig E2E Classical
open Sig.Assemble (coef toq)
open Skel.Dist Skel.Prog
variable {K : Layer} {A : Mat}
namespace Ent
theorem unif_point {n : Nat} (y : Nat) : (unifNat n).E (fun v => if v = y then 1 else 0) ≤ (n : Rat)⁻¹ := by
  unfold unifNat
  rw [E_unif, List.length_range]
  have h0 : (0 : Rat) ≤ (n : Rat)⁻¹ := inv_nonneg' Rat.natCast_nonneg
  have h : Skel.lsum (List.range n) (fun v => if v = y then (1 : Rat) else 0) ≤ 1 := by
    by_cases hy : y ∈ List.range n
    · have := lsum_ite_eq (List.nodup_range (n := n)) hy (fun _ => (1 : Rat))
      rw [lsum_congr (g := fun x => if y = x then (1 : Rat) else 0) (fun x _ => by
        by_cases e : x = y
        · simp [e]
        · have e' : ¬ y = x := fun z => e z.symm
          simp [e, e']), this]
      exact Rat.le_refl
    · rw [lsum_congr (g := fun _ => (0 : Rat)) (fun x hx => by
        have : ¬ x = y := fun e => hy (e ▸ hx)
        simp [this]), lsum_zero]
      decide
  have := Rat.mul_le_mul_of_nonneg_left h h0
  rw [Rat.mul_one] at this
  exact this
theorem cover {n W : Nat} (p : Nat → Prop) [DecidablePred p] (ψ : Nat → Nat) (h : ∀ v, v < n → p v → ∃ w, w < W ∧ v = ψ w) :
    (unifNat n).Pr (fun v => decide (p v)) ≤ (W : Rat) * (n : Rat)⁻¹ := by
  unfold Pr
  refine Rat.le_trans (E_le_lsum_of_cover _ (List.range W) (h := fun w v => if v = ψ w then 1 else 0) (fun v hv => ?_)) ?_
  · by_cases hp : p v
    · obtain ⟨w, hw, e⟩ := h v (PF.unifNat_supp hv) hp
      have := le_lsum_of_mem (u := List.range W) (f := fun w => if v = ψ w then (1 : Rat) else 0)
        (fun x _ => by split <;> decide) (List.mem_range.2 hw)
      simp only [← e, if_true] at this
      simpa [hp] using this
    · simp only [hp, decide_false, ind_false]
      exact lsum_nonneg fun x _ => by split <;> decide
  · refine Rat.le_trans (lsum_le (g := fun _ => (n : Rat)⁻¹) fun w _ => unif_point _) ?_
    rw [lsum_const, List.length_range]; exact Rat.le_refl
theorem mod_two {x M : Nat} (h : x < 2 * M) : (x < M ∧ x % M = x) ∨ (M ≤ x ∧ x % M = x - M) := by
  by_cases g : x < M
  · exact Or.inl ⟨g, Nat.mod_eq_of_lt g⟩
  · exact Or.inr ⟨by omega, by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]⟩
theorem mod_win {X q W : Nat} (k : Nat) (h1 : k * q ≤ X) (h2 : X < k * q + W) (h3 : W ≤ q) : X % q < W := by
  rw [show X = (X - k * q) + k * q by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega
theorem three_cases {M r o c : Nat} (h1 : r ≤ M) (h2 : o < M) (h : (r + o) % M / 1024 = c) :
    ((1024 * c + M - o) % M ≤ r ∧ r < (1024 * c + M - o) % M + 1024) ∨
    ((1024 * c + M - o) % M ≤ r + M ∧ r + M < (1024 * c + M - o) % M + 1024) ∨ (r = M ∧ (1024 * c + M - o) % M = 0) := by
  have h3 := Nat.mod_lt (r + o) (show 0 < M by omega)
  have a := mod_two (x := r + o) (M := M) (by omega)
  generalize (r + o) % M = t at *
  have h4 : 1024 * c ≤ t ∧ t < 1024 * c + 1024 := by omega
  clear h
  have b := mod_two (x := 1024 * c + M - o) (M := M) (by omega)
  generalize (1024 * c + M - o) % M = r0 at *
  omega
theorem ind_dec {p : Prop} [Decidable p] (h : p) : 1 ≤ ind (decide p) := by rw [decide_eq_true h]; exact Rat.le_refl
theorem Pr_dec {α : Type} (d : Dist α) (p : α → Prop) (i i' : ∀ a, Decidable (p a)) :
    d.Pr (fun a => @decide (p a) (i a)) = d.Pr (fun a => @decide (p a) (i' a)) := by
  rw [show i = i' from funext fun _ => Subsingleton.elim _ _]
theorem win16 (u o c : Nat) (hu : u < 8380417) (h : ((2 * 1024 * 16 * u + 8380417) / (2 * 8380417) + o + 512) % (1024 * 16) / 1024 = c) :
    (u + 16761134 - 8380417 * ((1024 * c + 16384 - (o + 512) % 16384) % 16384) / 16384) % 8380417 < 524400 := by
  have h2 := Nat.div_add_mod (2 * 1024 * 16 * u + 8380417) (2 * 8380417)
  have h3 := Nat.mod_lt (2 * 1024 * 16 * u + 8380417) (show 0 < 2 * 8380417 by decide)
  generalize (2 * 1024 * 16 * u + 8380417) / (2 * 8380417) = r at *
  generalize (2 * 1024 * 16 * u + 8380417) % (2 * 8380417) = e at *
  have h1 : r ≤ 16384 := by omega
  have h5 := Nat.mod_lt (o + 512) (show 0 < 16384 by decide)
  rw [show 1024 * 16 = 16384 by rfl, Nat.add_assoc, ← Nat.add_mod_mod] at h
  generalize (o + 512) % 16384 = o' at *
  have h6 := three_cases (M := 16384) h1 h5 h
  have h7 := Nat.mod_lt (1024 * c + 16384 - o') (show 0 < 16384 by decide)
  generalize (1024 * c + 16384 - o') % 16384 = r0 at *
  clear h h5
  have h8 := Nat.div_add_mod (8380417 * r0) 16384
  have h9 := Nat.mod_lt (8380417 * r0) (show 0 < 16384 by decide)
  generalize 8380417 * r0 / 16384 = b at *
  generalize 8380417 * r0 % 16384 = e' at *
  rcases h6 with g | g | g
  · exact mod_win 2 (by omega) (by omega) (by decide)
  · exact mod_win 1 (by omega) (by omega) (by decide)
  · exact mod_win 3 (by omega) (by omega) (by decide)
theorem win44 (u o c : Nat) (hu : u < 8380417) (h : ((2 * 1024 * 44 * u + 8380417) / (2 * 8380417) + o + 512) % (1024 * 44) / 1024 = c) :
    (u + 16761134 - 8380417 * ((1024 * c + 45056 - (o + 512) % 45056) % 45056) / 45056) % 8380417 < 191100 := by
  have h2 := Nat.div_add_mod (2 * 1024 * 44 * u + 8380417) (2 * 8380417)
  have h3 := Nat.mod_lt (2 * 1024 * 44 * u + 8380417) (show 0 < 2 * 8380417 by decide)
  generalize (2 * 1024 * 44 * u + 8380417) / (2 * 8380417) = r at *
  generalize (2 * 1024 * 44 * u + 8380417) % (2 * 8380417) = e at *
  have h1 : r ≤ 45056 := by omega
  have h5 := Nat.mod_lt (o + 512) (show 0 < 45056 by decide)
  rw [show 1024 * 44 = 45056 by rfl, Nat.add_assoc, ← Nat.add_mod_mod] at h
  generalize (o + 512) % 45056 = o' at *
  have h6 := three_cases (M := 45056) h1 h5 h
  have h7 := Nat.mod_lt (1024 * c + 45056 - o') (show 0 < 45056 by decide)
  generalize (1024 * c + 45056 - o') % 45056 = r0 at *
  clear h h5
  have h8 := Nat.div_add_mod (8380417 * r0) 45056
  have h9 := Nat.mod_lt (8380417 * r0) (show 0 < 45056 by decide)
  generalize 8380417 * r0 / 45056 = b at *
  generalize 8380417 * r0 % 45056 = e' at *
  rcases h6 with g | g | g
  · exact mod_win 2 (by omega) (by omega) (by decide)
  · exact mod_win 1 (by omega) (by omega) (by decide)
  · exact mod_win 3 (by omega) (by omega) (by decide)
theorem back (v a b : Nat) (hv : v < 8380417) (ha : a < 8380417) (hb : b < 8380417) :
    v = (((v + a) % 8380417 + 16761134 - b) % 8380417 + (b + 16760534 - a)) % 8380417 := by omega
def cf (m o a v : Nat) : Nat := ((2 * 1024 * m * ((v + a) % 8380417) + 8380417) / (2 * 8380417) + o + 512) % (1024 * m) / 1024
theorem coord16 (a o c : Nat) (ha : a < 8380417) : (unifNat 8380417).Pr (fun v => decide (cf 16 o a v = c)) ≤ 1 / 15 := by
  have hb : 8380417 * ((1024 * c + 16384 - (o + 512) % 16384) % 16384) / 16384 < 8380417 := by omega
  refine Rat.le_trans (cover (W := 524400) (fun v => cf 16 o a v = c)
    (fun w => (w + (8380417 * ((1024 * c + 16384 - (o + 512) % 16384) % 16384) / 16384 + 16760534 - a)) % 8380417)
    fun v hv h => ⟨_, win16 _ o c (Nat.mod_lt _ (by decide)) (by unfold cf at h; exact h), back v a _ hv ha hb⟩) (by decide +kernel)
theorem coord44 (a o c : Nat) (ha : a < 8380417) : (unifNat 8380417).Pr (fun v => decide (cf 44 o a v = c)) ≤ 1 / 43 := by
  have hb : 8380417 * ((1024 * c + 45056 - (o + 512) % 45056) % 45056) / 45056 < 8380417 := by omega
  refine Rat.le_trans (cover (W := 191100) (fun v => cf 44 o a v = c)
    (fun w => (w + (8380417 * ((1024 * c + 45056 - (o + 512) % 45056) % 45056) / 45056 + 16760534 - a)) % 8380417)
    fun v hv h => ⟨_, win44 _ o c (Nat.mod_lt _ (by decide)) (by unfold cf at h; exact h), back v a _ hv ha hb⟩) (by decide +kernel)
attribute [local irreducible] cf
theorem all_le {n : Nat} (d : Dist Nat) (p : Nat → Nat → Prop) (i : ∀ j v, Decidable (p j v)) (i' : ∀ e : Nat → Nat, Decidable (∀ j ∈ List.range n, p j (e j)))
    {ρ : Rat} (hρ : 0 ≤ ρ) (h : ∀ j, d.Pr (fun v => @decide (p j v) (i j v)) ≤ ρ) :
    (draws d 0 n).E (fun e => ind (@decide (∀ j ∈ List.range n, p j (e j)) (i' e))) ≤ ρ ^ n := by
  have := PF.prodF_all_le (fun _ => d) (fun _ => 0) p hρ (List.nodup_range (n := n)) fun j _ =>
    Rat.le_trans (le_of_eq' (Pr_dec d (p j) _ _)) (h j)
  rw [List.length_range] at this
  exact Rat.le_trans (le_of_eq' (Pr_dec (draws d 0 n) (fun e => ∀ j ∈ List.range n, p j (e j)) _ _)) this
theorem ind_no {p : Prop} [Decidable p] (h : ¬ p) : ind (decide p) ≤ 0 := by rw [decide_eq_false h]; exact Rat.le_refl
theorem eq_of_digits : ∀ (L N N' : Nat), N < 256 ^ L → N' < 256 ^ L → (∀ i, i < L → N / 256 ^ i % 256 = N' / 256 ^ i % 256) → N = N'
  | 0, N, N', h, h', _ => by simp at h h'; omega
  | L + 1, N, N', h, h', e => by
    have e0 := e 0 (by omega)
    have := eq_of_digits L (N / 256) (N' / 256) (by rw [Nat.pow_succ] at h; omega) (by rw [Nat.pow_succ] at h'; omega) fun i hi => by
      have := e (i + 1) (by omega)
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
      exact this
    simp only [Nat.pow_zero, Nat.div_one] at e0
    omega
theorem sum_lt (b : Nat) (w : Nat → Nat) (hw : ∀ n, w n < 2 ^ b) : ∀ d, sumTo d (fun n => w n * 2 ^ (b * n)) < 2 ^ (b * d)
  | 0 => by show 0 < _; exact Nat.two_pow_pos _
  | d + 1 => by
    show sumTo d _ + w d * 2 ^ (b * d) < _
    have h1 := sum_lt b w hw d
    have h2 : (w d + 1) * 2 ^ (b * d) ≤ 2 ^ b * 2 ^ (b * d) := Nat.mul_le_mul_right _ (hw d)
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (b * d))]
    rw [Nat.add_mul] at h2
    omega
theorem sum_inj (b : Nat) (w w' : Nat → Nat) (hw : ∀ n, w n < 2 ^ b) (hw' : ∀ n, w' n < 2 ^ b) :
    ∀ d, sumTo d (fun n => w n * 2 ^ (b * n)) = sumTo d (fun n => w' n * 2 ^ (b * n)) → ∀ n, n < d → w n = w' n
  | 0, _, n, hn => by omega
  | d + 1, h, n, hn => by
    have h : sumTo d (fun n => w n * 2 ^ (b * n)) + w d * 2 ^ (b * d) = sumTo d (fun n => w' n * 2 ^ (b * n)) + w' d * 2 ^ (b * d) := h
    have h1 := sum_lt b w hw d
    have h2 := sum_lt b w' hw' d
    have hp := Nat.two_pow_pos (b * d)
    have e : w d = w' d := by
      have := congrArg (· / 2 ^ (b * d)) h
      simp only [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, Nat.zero_add] at this
      exact this
    by_cases g : n = d
    · rw [g]; exact e
    · rw [e] at h
      exact sum_inj b w w' hw hw' d (by omega) n (by omega)
theorem enc_inj (Λ : Level) {b : Nat} (hb : bitlength (Λ.m - 1) = b) {w w' : Nat → Nat} (hw : ∀ n, w n < 2 ^ b) (hw' : ∀ n, w' n < 2 ^ b)
    (h : Λ.enc w = Λ.enc w') : ∀ n, n < Λ.d2 → w n = w' n := by
  unfold Level.enc tab at h
  simp only [hb] at h
  have e : 2 ^ (b * Λ.d2) = 256 ^ (Λ.d2 * b / 8) := by
    have : Λ.d2 * b / 8 * 8 = b * Λ.d2 := by
      unfold Level.d2
      rw [Nat.mul_comm b, Nat.mul_assoc]; omega
    rw [← this, Nat.mul_comm, Nat.pow_mul]
  refine sum_inj b w w' hw hw' _ (eq_of_digits (Λ.d2 * b / 8) _ _ (e ▸ sum_lt b w hw _) (e ▸ sum_lt b w' hw' _) fun i hi => ?_)
  exact (List.map_inj_left.1 h) i (List.mem_range.2 hi)
theorem cand_lt (hm : 0 < K.m) (w : Vq) (ν n : Nat) : K.cand A w ν n < K.m := by
  unfold cand
  exact Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))
theorem pow_anti {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) (m : Nat) : ∀ n, x ^ (m + n) ≤ x ^ m
  | 0 => Rat.le_refl
  | n + 1 => by
    rw [← Nat.add_assoc, Rat.pow_succ]
    have h2 : 0 ≤ x ^ (m + n) := Rat.pow_nonneg h0
    have := Rat.mul_le_mul_of_nonneg_left h1 h2
    rw [Rat.mul_one] at this
    exact Rat.le_trans this (pow_anti h0 h1 m n)
theorem cand_cf (v : Nat → Nat) (wa : Vq) (ν : Nat) {n : Nat} (hn : n < K.d2) :
    K.cand A (fun i => (if i < K.k then Assemble.ofInts fun j => ((v (256 * i + j) : Nat) : Int) else 0) + wa i) ν n
      = cf K.m (K.off A ν n) (coef (wa (n / 256)) (n % 256)).toNat (v n) := by
  have hk : n / 256 < K.k := by unfold Level.d2 at hn; omega
  have : (coef ((if n / 256 < K.k then Assemble.ofInts fun j => ((v (256 * (n / 256) + j) : Nat) : Int) else 0) + wa (n / 256)) (n % 256)).toNat
      = (v n + (coef (wa (n / 256)) (n % 256)).toNat) % 8380417 := by
    rw [if_pos hk, Assemble.coef_add, Assemble.coef_ofInts _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
    have := Assemble.coef_range (wa (n / 256)) (n % 256)
    omega
  unfold cand cf
  simp only [this]
theorem general (hK : K.Fit) {b : Nat} {β : Rat} (hβ : 0 ≤ β) (hb : bitlength (K.m - 1) = b) (hm : 0 < K.m ∧ K.m ≤ 2 ^ b)
    (hc : ∀ a o c, a < 8380417 → (unifNat 8380417).Pr (fun v => decide (cf K.m o a v = c)) ≤ β)
    (μ : Y) (wa : Vq) (x : Bytes) :
    K.flat.Pr (fun w => decide (x ∈ K.points A μ fun i => w i + wa i)) ≤ 2 ^ 15 * β ^ K.d2 := by
  have hpos : 0 ≤ β ^ K.d2 := Rat.pow_nonneg hβ
  by_cases hx : ∃ c : Nat → Nat, (∀ n, c n < K.m) ∧ x = bytesOf μ ++ K.enc c
  · obtain ⟨c, hc1, hc2⟩ := hx
    unfold Level.flat Pr
    rw [E_map]
    refine Rat.le_trans (E_le_lsum_of_cover _ (List.range (2 ^ 15)) (h := fun ν v => ind (decide (∀ n ∈ List.range K.d2,
      cf K.m (K.off A ν n) (coef (wa (n / 256)) (n % 256)).toNat (v n) = c n))) fun v _ => ?_) ?_
    · by_cases hp : x ∈ K.points A μ fun i => (if i < K.k then Assemble.ofInts fun j => ((v (256 * i + j) : Nat) : Int) else 0) + wa i
      · obtain ⟨ν, hν, e⟩ := List.mem_map.1 hp
        refine Rat.le_trans (ind_le_one _) (Rat.le_trans ?_ (le_lsum_of_mem (fun _ _ => ind_nonneg _) (List.mem_range.2 ((hK.2 A _).2 ν hν))))
        rw [hc2] at e
        have e' := enc_inj K.toLevel hb (fun n => Nat.lt_of_lt_of_le (cand_lt hm.1 _ ν n) hm.2) (fun n => Nat.lt_of_lt_of_le (hc1 n) hm.2)
          (List.append_cancel_left e)
        apply ind_dec
        intro n hn
        have hn := List.mem_range.1 hn
        rw [← e' n hn, cand_cf v wa ν hn]
      · refine Rat.le_trans ?_ (lsum_nonneg fun _ _ => ind_nonneg _)
        apply ind_no
        exact hp
    · refine Rat.le_trans (lsum_le (g := fun _ => β ^ K.d2) fun ν _ => ?_) ?_
      · refine all_le (unifNat 8380417) (fun n v => cf K.m (K.off A ν n) (coef (wa (n / 256)) (n % 256)).toNat v = c n) (fun _ _ => inferInstance) _ hβ fun n => ?_
        have := Assemble.coef_range (wa (n / 256)) (n % 256)
        exact hc _ (K.off A ν n) (c n) (show (coef (wa (n / 256)) (n % 256)).toNat < 8380417 by omega)
      · rw [lsum_const, List.length_range]
        exact le_of_eq' (by congr 1)
  · refine E_le_const _ (Rat.mul_nonneg (by decide) hpos) fun w _ => ?_
    have : ¬ x ∈ K.points A μ fun i => w i + wa i := fun hp => by
      obtain ⟨ν, _, e⟩ := List.mem_map.1 hp
      exact hx ⟨_, cand_lt hm.1 _ ν, e.symm⟩
    simp only [this, decide_false, ind_false]
    exact Rat.mul_nonneg (by decide) hpos
theorem num16 : (2 : Rat) ^ 15 * (1 / 15) ^ 1536 ≤ 1 / 2 ^ 5300 := by decide +kernel
theorem num44 : (2 : Rat) ^ 15 * (1 / 43) ^ 1024 ≤ 1 / 2 ^ 5300 := by decide +kernel
end Ent
end Lighter.Layer
