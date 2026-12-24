import Model.Lighter.Sm2E
/-! A short vector in the kernel, for any k and l: its chance, the zeros of its first part, and how few coefficients fix its second part. -/
set_option exponentiation.threshold 3000
namespace Lighter.StU
open Lean.Grind Sig Sig.Exp Sm Sm.MeanAux Skel Classical Lighter.Sm2
open Sig.Real (ofRat)
open Sig.Assemble (Rq coef ofInts)
theorem cast_pow (a b n m : Nat) (h : (a : Int) ^ b ≤ 2 * (n : Int) ^ m) : a ^ b ≤ 2 * n ^ m := by exact_mod_cast h
section
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo Noise.avgVec Sm.ones

theorem kernel_le (Λ : Level) (hl : 0 < Λ.l) (y : Nat → Int) :
    ((8380417 ^ (Λ.k * 256) : Nat) : Rat) * Λ.matLaw.Pr (fun A => decide (phiG Λ.k Λ.l A y = fun _ => 0)) ≤
      ((8380417 ^ (Λ.k * Sm.ones 256 (zs Λ.l y)) : Nat) : Rat) := by
  apply Real.ofRat_le.1
  have e : ofRat (Λ.matLaw.Pr fun A => decide (phiG Λ.k Λ.l A y = fun _ => 0))
      = Noise.avgVec 8380417 (Λ.k * (Λ.l * 256)) (fun v => (iv (phiG Λ.k Λ.l (matG Λ.l v) y = fun _ => 0) : ℝ)) := by
    unfold Level.matLaw Dist.Pr E2E.draws E2E.unifNat
    rw [Dist.E_map, E_prodF_unif (by decide), Nat.mul_assoc]
    refine Noise.avgVec_congr _ (fun v _ => ?_)
    dsimp only
    rw [phiG_cut]
    exact dl_ind_iv _ _ _
  rw [Real.ofRat_mul, e, Real.ofRat_natCast, Real.ofRat_natCast, Semiring.natCast_pow, Semiring.natCast_pow]
  have h := share_kernelG (k := Λ.k) hl y
  refine Std.le_trans (Std.le_of_eq h) ?_
  rw [Nat.mul_comm Λ.k (Sm.ones _ _), Noise.pow_mul', ← Sm.prodTo_const Λ.k]
  have q0 : (0 : ℝ) ≤ ((8380417 : Nat) : ℝ) ^ Sm.ones 256 (zs Λ.l y) := pow_nonneg' (Noise.cast_nonneg _) _
  refine prodTo_le (fun i _ => ?_) (fun i _ => ?_)
  · unfold iv; split <;> grind
  · unfold iv; split <;> grind

theorem kernel_in {k l : Nat} {A : Nat → Nat → Rq} {y : Nat → Int} (h : phiG k l A y = fun _ => 0) {i : Nat} (hi : i < k) :
    InI (zs l y) (blk 256 (l + i) y) := fun a hk hz => by
  have r := (phiG_zero_iff A y).1 h i hi
  have z := (zs_iff y hk).1 hz
  have H := NP.isHom_slot Stock.ζ_pow_256 a
  have s := congrArg (NP.slot Stock.ζ a) r
  unfold mv at s
  rw [H.map_add, H.map_sumTo, H.map_zero,
    sumTo_congr (g := fun _ => 0) (fun l hl => by rw [H.map_mul, z l hl, Semiring.mul_zero]), sumTo_zero_fun] at s
  rw [ev_blk]; grind

/-- Two short elements of the ideal that agree from place Sm.ones 256 T on are equal. -/
theorem ideal_unique {T : Nat → Nat} (hT : IsSub T) {a b : Nat → Int} (ha : InI T a) (hb : InI T b)
    (hs : ∀ j, j < 256 → -1049598 ≤ a j - b j ∧ a j - b j ≤ 1049598) (he : ∀ j, Sm.ones 256 T ≤ j → j < 256 → a j = b j)
    {j : Nat} (hj : j < 256) : a j = b j := by
  have v := vandermonde hT (y := cut 256 fun j => a j - b j) (fun i hi => by
      unfold cut; split
      · next h => have := he i hi h; show a i - b i = 0; omega
      · rfl)
    (fun k hk hz => by
      rw [ev_congr k (z := fun j => a j - b j) (fun i hi => cut_lt _ hi), ev_sub, ha k hk hz, hb k hk hz]; grind) j
  rw [cut_lt _ hj] at v
  have := hs j hj
  omega

theorem few_zeros {y : Nat → Int} {L l j : Nat} (hl : l < L) (hj : j < 256) (hne : y (256 * l + j) ≠ 0)
    (hs : ∀ j, j < 256 → -1 ≤ y (256 * l + j) ∧ y (256 * l + j) ≤ 1) : Sm.ones 256 (zs L y) ≤ 44 := by
  have hx : diffP (blk 256 l y) (fun _ => 0) ≠ 0 := fun e => hne (by rw [← blk_lt l y hj]; exact diffP_zero e j hj)
  have hI : InI (zs L y) (diffP (blk 256 l y) fun _ => 0).coeff := fun k hk hz => by
    rw [ev_congr k (z := blk 256 l y) (fun i hi => by rw [diffP_coeff _ _ hi]; omega), ev_blk]
    exact (zs_iff y hk).1 hz l hl
  have s := short_lower (zs_sub y) _ hx hI
  have ip := diffP_ip (y := blk 256 l y) (z := fun _ => 0) (B := 1) fun i hi => by
    have := hs i hi; rw [blk_lt l y hi]; omega
  have ip0 := ip_pos _ hx
  generalize NP.ip (diffP (blk 256 l y) fun _ => 0) (diffP (blk 256 l y) fun _ => 0) = w at s ip ip0
  generalize Sm.ones 256 (zs L y) = κ at s
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ w by omega)
  have n1 : n ^ 256 ≤ 256 ^ 256 := Nat.pow_le_pow_left (by omega) _
  have s' : 8380417 ^ (2 * κ) ≤ 2 * n ^ 256 := cast_pow 8380417 _ n 256 s
  apply Nat.le_of_not_lt; intro c
  have m : 8380417 ^ 90 ≤ 8380417 ^ (2 * κ) := Nat.pow_le_pow_right (by decide) (by omega)
  have f : 2 * 256 ^ 256 < 8380417 ^ 90 := by decide +kernel
  omega

/-- All vectors with entries in the lists V on the first n places and 0 after. -/
def boxes (V : Nat → List Int) : Nat → List (Nat → Int)
  | 0 => [fun _ => 0]
  | n + 1 => (V n).flatMap fun x => (boxes V n).map fun f => Sm.upd f n x
theorem mem_boxes {V : Nat → List Int} {n : Nat} {f : Nat → Int} (hs : Supp n f) (h : ∀ i, i < n → f i ∈ V i) : f ∈ boxes V n := by
  induction n generalizing f with
  | zero => exact List.mem_singleton.2 (funext fun i => hs i (Nat.zero_le _))
  | succ n ih =>
    refine List.mem_flatMap.2 ⟨f n, h n (by omega), List.mem_map.2 ⟨Sm.upd f n 0, ih (fun i hi => ?_) (fun i hi => ?_), ?_⟩⟩
    · unfold Sm.upd; split
      · rfl
      · exact hs i (by omega)
    · rw [upd_ne _ _ (by omega)]; exact h i (by omega)
    · funext i; unfold Sm.upd; split
      · next e => rw [e]
      · rfl
def cnt (c : Nat → Bool) : Nat → Nat | 0 => 0 | n + 1 => cnt c n + if c n then 1 else 0
theorem length_boxes {V : Nat → List Int} {N : Nat} {c : Nat → Bool} (h : ∀ i, (V i).length = if c i then N else 1) (n : Nat) :
    (boxes V n).length = N ^ cnt c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [boxes, cnt, List.length_flatMap, List.length_map, ih, List.map_const', List.sum_replicate_nat, h n]
    split
    · rw [Nat.pow_succ, Nat.mul_comm]
    · simp
end

theorem union {α ι : Type} (d : Dist α) (u : List ι) {P : α → Prop} (Q : ι → α → Prop) {c : Rat}
    (h : ∀ x, P x → ∃ i ∈ u, Q i x) (hq : ∀ i ∈ u, d.Pr (fun x => decide (Q i x)) ≤ c) :
    d.Pr (fun x => decide (P x)) ≤ (u.length : Rat) * c := by
  refine Rat.le_trans (Dist.E_le_lsum_of_cover d u (h := fun i x => ind (decide (Q i x))) fun x _ => ?_) ?_
  · by_cases p : P x
    · obtain ⟨i, hi, q⟩ := h x p
      have := le_lsum_of_mem (u := u) (f := fun i => ind (decide (Q i x))) (fun _ _ => ind_nonneg _) hi
      simp only [q, p, decide_true] at this ⊢; exact this
    · simp only [p, decide_false, ind_false]; exact Skel.lsum_nonneg fun _ _ => ind_nonneg _
  · rw [← Skel.lsum_const]; exact Skel.lsum_le hq

attribute [local irreducible] Sm.ones Level.matLaw
def join (l : Nat) (g e : Nat → Int) (n : Nat) : Int := if n < l * 256 then g n else e (n - l * 256)
def Small (k T : Nat) (e : Nat → Int) : Prop := Supp (k * 256) e ∧ ∀ m, -(T : Int) ≤ e m ∧ e m ≤ T
def Near (k l T : Nat) (g : Nat → Int) (A : Nat → Nat → Rq) : Prop := ∃ e, Small k T e ∧ phiG k l A (join l g e) = fun _ => 0
def span (T : Nat) : List Int := (List.range (2 * T + 1)).map fun n : Nat => (n : Int) - T
def top (κ : Nat) (e : Nat → Int) (m : Nat) : Int := if m % 256 < κ then 0 else e m
variable {k l T : Nat}
theorem zero_join (g e : Nat → Int) : zs l (join l g e) = zs l g := by
  rw [← zs_cut, ← zs_cut g]
  congr 1; funext n; unfold cut join; split <;> rfl
theorem blk_join (g e : Nat → Int) (i : Nat) {j : Nat} (hj : j < 256) : blk 256 (l + i) (join l g e) j = e (256 * i + j) := by
  rw [blk_lt _ _ hj]; unfold join; rw [if_neg (by omega), show 256 * (l + i) + j - l * 256 = 256 * i + j by omega]
theorem mem_span {x : Int} (h : -(T : Int) ≤ x ∧ x ≤ T) : x ∈ span T :=
  List.mem_map.2 ⟨(x + T).toNat, List.mem_range.2 (by omega), by show (((x + T).toNat : Nat) : Int) - T = x; omega⟩
theorem span_length : (span T).length = 2 * T + 1 := by unfold span; rw [List.length_map, List.length_range]
attribute [local irreducible] span
theorem cnt_shift (c : Nat → Bool) (n : Nat) (h : ∀ i, c (n + i) = c i) : ∀ m, cnt c (n + m) = cnt c n + cnt c m
  | 0 => rfl
  | m + 1 => by rw [← Nat.add_assoc, cnt, cnt, cnt_shift c n h m, h m, Nat.add_assoc]
theorem tops1 : ∀ κ, κ < 45 → cnt (fun m => !decide (m % 256 < κ)) 256 = 256 - κ := by decide +kernel
theorem tops {κ : Nat} (h : κ < 45) : ∀ k, cnt (fun m => !decide (m % 256 < κ)) (k * 256) = k * (256 - κ)
  | 0 => by rw [Nat.zero_mul, Nat.zero_mul]; rfl
  | k + 1 => by
    rw [Nat.succ_mul, cnt_shift _ _ (fun i => by rw [show (k * 256 + i) % 256 = i % 256 by omega]), tops h k, tops1 κ h, Nat.succ_mul]

theorem same_top (hT : T ≤ 524799) {g e e' : Nat → Int} {A A' : Nat → Nat → Rq} (h : Small k T e) (h' : Small k T e')
    (z : phiG k l A (join l g e) = fun _ => 0) (z' : phiG k l A' (join l g e') = fun _ => 0)
    (t : top (Sm.ones 256 (zs l g)) e = top (Sm.ones 256 (zs l g)) e') : e = e' := by
  refine h.1.ext h'.1 fun m hm => ?_
  have a := kernel_in z (i := m / 256) (by omega)
  have b := kernel_in z' (i := m / 256) (by omega)
  rw [zero_join] at a b
  have := ideal_unique (zs_sub g) a b (fun j hj => by
      rw [blk_join _ _ _ hj, blk_join _ _ _ hj]
      have := h.2 (256 * (m / 256) + j); have := h'.2 (256 * (m / 256) + j); omega)
    (fun j c hj => by
      rw [blk_join _ _ _ hj, blk_join _ _ _ hj]
      have := congrFun t (256 * (m / 256) + j)
      unfold top at this
      rwa [if_neg (by omega), if_neg (by omega)] at this) (j := m % 256) (by omega)
  rwa [blk_join _ _ _ (by omega), blk_join _ _ _ (by omega), show 256 * (m / 256) + m % 256 = m by omega] at this

theorem ar_div {Q p a : Rat} (hQ : 0 < Q) (h : Q * p ≤ a) : p ≤ a / Q := by
  have i := Skel.inv_nonneg' (Rat.le_of_lt hQ)
  have := Rat.mul_le_mul_of_nonneg_right h i
  have e : Q * Q⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have z : Q * p * Q⁻¹ = p := by rw [Rat.mul_comm Q p, Rat.mul_assoc, e, Rat.mul_one]
  rw [Rat.div_def]; rwa [z] at this
theorem ar_fig {N a c Q : Rat} (hQ : 0 < Q) (hc : 0 < c) (h : N * a * c ≤ Q) : N * (a / Q) ≤ 1 / c := by
  have i := Rat.mul_nonneg (Skel.inv_nonneg' (Rat.le_of_lt hQ)) (Skel.inv_nonneg' (Rat.le_of_lt hc))
  have := Rat.mul_le_mul_of_nonneg_right h i
  have e : Q * Q⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have e' : c * c⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have z : ∀ q d : Rat, N * a * c * (q * d) = N * (a * q) * (c * d) := fun q d => by grind
  rw [z, ← Rat.mul_assoc Q, e, e', Rat.mul_one] at this
  rw [Rat.div_def, Rat.div_def]; exact this

theorem near_le (Λ : Level) (hl : 0 < Λ.l) (hT : T ≤ 524799) {C : Nat} (hC : 0 < C)
    (fig : ∀ κ, κ < 45 → (2 * T + 1) ^ (Λ.k * (256 - κ)) * 8380417 ^ (Λ.k * κ) * C ≤ 8380417 ^ (Λ.k * 256))
    {g : Nat → Int} (hg : Sm.ones 256 (zs Λ.l g) ≤ 44) :
    Λ.matLaw.Pr (fun A => decide (Near Λ.k Λ.l T g A)) ≤ 1 / (C : Rat) := by
  have k := fun e => kernel_le Λ hl (join Λ.l g e)
  simp only [zero_join] at k
  have st := fun {e e' A A'} => @same_top Λ.k Λ.l T hT g e e' A A'
  generalize Sm.ones 256 (zs Λ.l g) = κ at hg k st
  have f := fig κ (by omega)
  have Q0 : (0 : Rat) < ((8380417 ^ (Λ.k * 256) : Nat) : Rat) := Rat.natCast_pos.2 (Nat.pow_pos (by decide))
  have c0 : (0 : Rat) < (C : Rat) := Rat.natCast_pos.2 hC
  have f' := Rat.natCast_le_natCast.2 f
  rw [Rat.natCast_mul, Rat.natCast_mul] at f'
  generalize ((8380417 ^ (Λ.k * 256) : Nat) : Rat) = Q at k Q0 f'
  refine Rat.le_trans (union Λ.matLaw (boxes (fun m => if m % 256 < κ then [0] else span T) (Λ.k * 256))
    (fun t A => ∃ e, Small Λ.k T e ∧ top κ e = t ∧ phiG Λ.k Λ.l A (join Λ.l g e) = fun _ => 0) (c := ((8380417 ^ (Λ.k * κ) : Nat) : Rat) / Q)
    (fun A ⟨e, he, hk⟩ => ⟨top κ e, mem_boxes (fun i hi => ?_) (fun i _ => ?_), e, he, rfl, hk⟩) fun t _ => ?_) ?_
  · unfold top; split
    · rfl
    · exact he.1 i hi
  · unfold top; split
    · exact List.mem_singleton.2 rfl
    · exact mem_span (he.2 i)
  · by_cases x : ∃ A e, Small Λ.k T e ∧ top κ e = t ∧ phiG Λ.k Λ.l A (join Λ.l g e) = fun _ => 0
    · obtain ⟨A₀, e₀, s₀, t₀, k₀⟩ := x
      refine Rat.le_trans (Dist.E_mono _ fun A => ?_) (ar_div Q0 (k e₀))
      dsimp only
      by_cases y : ∃ e, Small Λ.k T e ∧ top κ e = t ∧ phiG Λ.k Λ.l A (join Λ.l g e) = fun _ => 0
      · obtain ⟨e, s, t', k'⟩ := y
        have : phiG Λ.k Λ.l A (join Λ.l g e₀) = fun _ => 0 := st s s₀ k' k₀ (t'.trans t₀.symm) ▸ k'
        rw [decide_eq_true this]; exact ind_le_one _
      · rw [decide_eq_false y]; exact ind_nonneg _
    · refine Rat.le_trans (Dist.E_mono _ (g := fun _ => 0) fun A => ?_) ?_
      · dsimp only; rw [decide_eq_false fun y => x ⟨A, y⟩]; exact Rat.le_refl
      · refine Rat.le_trans (le_of_eq' (Dist.E_zero _)) ?_; exact Skel.div_nonneg' Rat.natCast_nonneg (Rat.le_of_lt Q0)
  · rw [length_boxes (N := 2 * T + 1) (c := fun m => !decide (m % 256 < κ)) (fun i => by
      by_cases h : i % 256 < κ
      · simp [h]
      · simp only [h, if_false, decide_false, Bool.not_false, if_true]; exact span_length), tops (by omega)]
    exact ar_fig Q0 c0 f'
theorem fig16 : ∀ k, k < 9 → 6 ≤ k → ∀ κ, κ < 45 →
    (2 * 524799 + 1) ^ (k * (256 - κ)) * 8380417 ^ (k * κ) * (2 ^ 30 * 3 ^ 512 * 2 ^ 2800) ≤ 8380417 ^ (k * 256) := by decide +kernel
theorem fig44 : ∀ k, k < 9 → 4 ≤ k → ∀ κ, κ < 45 →
    (2 * 190836 + 1) ^ (k * (256 - κ)) * 8380417 ^ (k * κ) * (2 ^ 30 * 3 ^ 512 * 2 ^ 2800) ≤ 8380417 ^ (k * 256) := by decide +kernel
end Lighter.StU
