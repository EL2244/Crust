import Pingo.Robust.Proof.Responses.Points
import Pingo.Robust.Proof.Responses.Masked
import Pingo.Robust.Proof.Responses.Norms
import Pingo.Robust.Proof.Responses.Kept
import Pingo.Masks.Witness.Piece
import Common.Tools.RingSlots
import Mathlib.NumberTheory.SumFourSquares
/-! # Robust Pingo, rows and responses: the premises can be met, and controls

At 25 parties a hidden piece moves the sum of the honest points, and one point too few misses the sum of the pieces. The game on responses can be played, and a signer that answers twice
shows a difference. Entries at the bounds meet the premises on norms and prices on each row. The lengths of roots and the larger step of the masks are needed. -/
noncomputable section
namespace Pingo.Robust.Witness.Responses
open Finset Function Classical Common Seeds Robust.Proof Robust.Proof.Responses

/-! ## Rows -/

/-- The party numbers 1 to 25, modulo `q`. -/
def numbers : Places 25 Fq where
  x j := (j.val + 1 : ℕ)
  inj a b e := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rw [Nat.mod_eq_of_lt (by unfold q; omega), Nat.mod_eq_of_lt (by unfold q; omega)] at this
    exact Fin.ext (by omega)
  ne j e := absurd (Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ _).1 e)) (by unfold q; omega)

/-- **At 17 of 25 a hidden piece moves the honest sum.** With eight corrupt signers among 17, some piece is hidden, and the weighted points of the nine honest signers move by each amount that is
added to it. -/
theorem hidden_moves : ∃ S C : Finset (Fin 25), #S = 16 + 1 ∧ C ⊆ S ∧ #C = 8 ∧ ∃ U : Sets 25 16, Hidden C U ∧ ∀ (p : Sets 25 16 → Fq) (a : Fq),
    ∑ i ∈ S \ C, weight numbers S i * numbers.point (update p U (p U + a)) i = ∑ i ∈ S \ C, weight numbers S i * numbers.point p i + a := by
  let U : Sets 25 16 := ⟨Iio 16, Fin.card_Iio _⟩
  have hid : Hidden (Iio 8) U := Iio_subset_Iio (by decide)
  refine ⟨Iio 17, Iio 8, Fin.card_Iio _, Iio_subset_Iio (by decide), Fin.card_Iio _, U, hid, fun p a => ?_⟩
  rw [(points 25 16 Fq numbers _).2.2 _ _ (Fin.card_Iio _), (points 25 16 Fq numbers p).2.2 _ _ (Fin.card_Iio _)]
  have same : (fun W => if Hidden (Iio 8) W then 0 else update p U (p U + a) W) = fun W => if Hidden (Iio 8) W then 0 else p W := funext fun W => by
    split_ifs with h
    · rfl
    · exact update_of_ne (by rintro rfl; exact h hid) ..
  have : value (update p U (p U + a)) = value p + a := by
    rw [value, sum_update_of_mem (mem_univ U), value, ← add_sum_erase _ _ (mem_univ U), sdiff_singleton_eq_erase]; ring
  rw [same, this]; ring

/-- **Control: `d` points do not give the sum.** For each set `S` of `d` parties, the pieces that are 1 at `S` and 0 elsewhere sum to 1, and the weighted points of `S` sum to 0. -/
theorem count_needed (N d : ℕ) (F : Type) [Field F] (π : Places N F) (S : Sets N d) :
    value (Pi.single S (1 : F) : Sets N d → F) = 1 ∧ ∑ i ∈ S.1, weight π S.1 i * π.point (Pi.single S (1 : F) : Sets N d → F) i = 0 := by
  refine ⟨by simp [value], sum_eq_zero fun i hi => ?_⟩
  rw [Seeds.Proof.point_congr π (p' := 0) fun U hU => Pi.single_eq_of_ne (by rintro rfl; exact hU hi) _, Seeds.Proof.point_zero, mul_zero]

/-! ## Responses -/
section Masks
variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ]

/-- Among three signers the first cheats. Signer 1 is asked twice, and then signer 2. -/
def asks (mask : Fin 3 → Fin 3 → Γ) (y y' y'' : Γ) : Prog (Masked.Call Unit 3 Γ) (fun _ => Option Γ) (Option Γ × Option Γ × Option Γ) :=
  .ask (.name () {0} mask) fun _ => .ask (.respond () 1 y) fun z => .ask (.respond () 1 y') fun z' => .ask (.respond () 2 y'') fun z'' => .ret (z, z', z'')

/-- **The game can be played.** The first response is uniform, the second call on this signer is refused, and the last response shows the sum of the two values less the masks that the cheater knows. -/
theorem played (mask : Fin 3 → Fin 3 → Γ) (y y' y'' : Γ) : (Masked.real Unit 3 Γ).law (asks mask y y' y'') =
    (unif Γ).map fun z => (some z, none, some (y + y'' - mask 0 1 - mask 0 2 - z)) := by
  have c : ({0}ᶜ : Finset (Fin 3)) = {1, 2} := by decide
  rw [masked]
  refine (PMF.pure_bind _ _).trans ?_
  simp [asks, Masked.simulated, Masked.host, lawWith, pure, c, pads, Fin.forall_fin_succ, Fin.sum_univ_three, Function.comp_def, PMF.map]
  exact congrArg _ (funext fun z => by congr 4; abel)

/-- The protocol with signers that forget that they have answered. -/
def forgets (V : Type) (T : ℕ) (Γ : Type) [Fintype V] [AddCommGroup Γ] [Fintype Γ] : Env (Masked.Call V T Γ) fun _ => Option Γ :=
  { Masked.real V T Γ with answer
      | .respond v i y, (t, b) => (Masked.real V T Γ).answer (.respond v i y) (t, update b v ((b v).map fun c => (c.1, c.2.1, update c.2.2 i none)))
      | x, u => (Masked.real V T Γ).answer x u }

/-- **Control: single use is needed.** If a signer answers twice under one label, its two responses show the difference of its values, before the last honest signer has answered. -/
theorem single_use_needed (mask : Fin 3 → Fin 3 → Γ) (y y' y'' : Γ) :
    ∀ r ∈ ((forgets Unit 3 Γ).law (asks mask y y' y'')).support, ∃ z z', r.1 = some z ∧ r.2.1 = some z' ∧ z' - z = y' - y := by
  intro r hr
  obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  simp [asks, forgets, Masked.real, Masked.host, lawWith, pure, PMF.pure_map] at hr
  exact ⟨_, _, by rw [hr], by rw [hr], add_sub_add_right_eq_sub ..⟩
end Masks

/-! ## Entries at the bounds -/

/-- One coefficient of each half at the bound `N_y`, and one coefficient of `e` at the bound `N_e`. -/
def edgeY (L : Limits) : Vec 5 ℤ := fun t => if t.val % 128 = 0 then L.y else 0
def edgeE (L : Limits) : Vec 6 ℤ := Pi.single 0 L.e

theorem squares_edge (L : Limits) (h : Fin 11) : squares (edgeY L) (edgeE L) h = (L.at h : ℤ) ^ 2 := by
  unfold squares Limits.at
  split_ifs with c
  · rw [sum_eq_single_of_mem (⟨128 * h.val, by omega⟩ : Fin (5 * 256)) (by simp) fun t ht ne => ?_]
    · simp [edgeY]
    · rw [edgeY, if_neg fun z => ne (Fin.ext (by have := (mem_filter.1 ht).2; simp only; omega))]; rfl
  · rw [sum_eq_single_of_mem 0 (mem_univ _) fun t _ ne => by rw [edgeE, Pi.single_eq_of_ne ne]; rfl, edgeE, Pi.single_eq_same]

theorem square_nonneg (x : Masks.Entry) : 0 ≤ x.square := by unfold Masks.Entry.square; split_ifs <;> positivity

theorem le_sum_edge (L : Limits) : (10 * (L.y : ℝ) ^ 2 / 4 ^ (L.size + 3) + (L.e : ℝ) ^ 2 / 4 ^ 16) / 4 ^ 43 ≤
    ∑ t, (L.entry (edgeY L) (edgeE L) false t).square := by
  have ry : ∑ t, (edgeY L t : ℝ) ^ 2 = 10 * (L.y : ℝ) ^ 2 := by
    have := sum_halves (edgeY L) (edgeE L)
    simp only [squares_edge, at_low, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact_mod_cast this
  have re : ∑ t, (edgeE L t : ℝ) ^ 2 = (L.e : ℝ) ^ 2 := by exact_mod_cast squares_edge L (Fin.last 10)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
  refine le_add_of_le_of_nonneg (le_of_eq ?_) (sum_nonneg fun _ _ => square_nonneg _)
  simp only [Limits.entry, Masks.Entry.square, Bool.false_eq_true, if_false, ← sum_div, ry, re, pow_add]
  ring

/-- **The premise of the price is met, and the sums are nearly reached.** On each row some entries meet all eleven bounds with equality, and their squares sum to more than 103, 129 or 102. -/
theorem priced_met : ∀ x ∈ limits, (∀ h, squares (edgeY x.2) (edgeE x.2) h = (x.2.at h : ℤ) ^ 2) ∧
    (x.2.sum - 1 : ℝ) / 4 ^ 43 < ∑ t, (x.2.entry (edgeY x.2) (edgeE x.2) false t).square := by
  refine fun x hx => ⟨squares_edge _, lt_of_lt_of_le ?_ (le_sum_edge _)⟩
  rcases mem_limits hx with e | e | e <;> rw [e] <;> norm_num

theorem holds_cast {L : Limits} {y : Vec 5 ℤ} {e : Vec 6 ℤ} {root : Fin 11 → Fin 4 → ℤ} (h : L.Holds y e root) :
    L.Holds (R := ZMod prime) (fun t => y t) (fun t => e t) fun h j => root h j := fun b => by
  have := congrArg (Int.cast : ℤ → ZMod prime) (h b)
  push_cast at this
  rwa [cast_squares]

/-- **The premises on norms are met.** On each row all entries within the bounds, with the roots of Four, have the lengths and meet the equations modulo `P`. -/
theorem norms_met : ∀ x ∈ limits, ∀ (y : Vec 5 ℤ) (e : Vec 6 ℤ), (∀ h, squares y e h ≤ (x.2.at h : ℤ) ^ 2) → ∃ root : Fin 11 → Fin 4 → ℤ,
    (∀ t, |y t| ≤ 2 ^ (x.2.size + 64)) ∧ (∀ t, |e t| ≤ 2 ^ (13 + 64)) ∧ (∀ h j, |root h j| ≤ 2 ^ ((if j = 0 then 21 else 11) + 64)) ∧
    x.2.Holds (R := ZMod prime) (fun t => y t) (fun t => e t) fun h j => root h j := by
  intro x hx y e b
  obtain ⟨holds, range⟩ := priced x hx y e b
  have r := (range false).1
  exact ⟨_, fun t => (r (.inl t)).trans (pow_le_pow_right₀ one_le_two (by simp [Limits.entry])),
    fun t => (r (.inr (.inl t))).trans (pow_le_pow_right₀ one_le_two (by simp [Limits.entry])),
    fun h j => (r (.inr (.inr (h, j)))).trans (pow_le_pow_right₀ one_le_two (by simp [Limits.entry])), holds_cast holds⟩

/-- With roots of any size, all `y` and `e` meet all equations modulo `P`. -/
theorem any_roots (L : Limits) (y : Vec 5 ℤ) (e : Vec 6 ℤ) : ∃ root : Fin 11 → Fin 4 → ℤ,
    L.Holds (R := ZMod prime) (fun t => y t) (fun t => e t) fun h j => root h j := by
  have (h : Fin 11) : ∃ r : Fin 4 → ℤ, ∑ j, (r j : ZMod prime) ^ 2 = 4 * (L.at h : ZMod prime) ^ 2 + 1 - 4 * squares (fun t => (y t : ZMod prime)) (fun t => e t) h := by
    generalize 4 * (L.at h : ZMod prime) ^ 2 + 1 - 4 * squares (fun t => (y t : ZMod prime)) (fun t => e t) h = n
    obtain ⟨a, b, c, d, s⟩ := Nat.sum_four_squares n.val
    refine ⟨![a, b, c, d], ?_⟩
    rw [← ZMod.natCast_zmod_val n, ← s]
    simp [Fin.sum_univ_four]
  choose root h using this
  exact ⟨root, fun b => by rw [h b]; ring⟩

/-- **Control: the lengths of roots are needed.** On each row some `y` and `e` have their lengths, meet all equations modulo `P` with long roots, and miss the bound on `e`. -/
theorem lengths_needed : ∀ x ∈ limits, ∃ (y : Vec 5 ℤ) (e : Vec 6 ℤ) (root : Fin 11 → Fin 4 → ℤ), (∀ t, |y t| ≤ 2 ^ (x.2.size + 64)) ∧ (∀ t, |e t| ≤ 2 ^ (13 + 64)) ∧
    x.2.Holds (R := ZMod prime) (fun t => y t) (fun t => e t) (fun h j => root h j) ∧ (x.2.e : ℤ) ^ 2 < squares y e (Fin.last 10) := by
  intro x hx
  have small : (x.2.e : ℤ) ≤ 2 ^ 20 := by exact_mod_cast (total_le hx).2.1
  obtain ⟨root, h⟩ := any_roots x.2 0 fun _ => 2 ^ 21
  refine ⟨0, fun _ => 2 ^ 21, root, fun _ => by simp, fun _ => by norm_num, h, (pow_le_pow_left₀ (by positivity) small 2).trans_lt ?_⟩
  rw [squares, if_neg (by decide), sum_const, card_univ, Fintype.card_fin]; norm_num

/-! ## Kept pieces -/

/-- Masks the entries of a list in turn, and returns whether the masked values have an even sum. -/
def sends {X : Type} : List X → ℤ → Masks.Masking Empty (fun _ => Unit) X Prop
  | [], s => .ret (Even s)
  | c :: l, s => .ask (.inr c) fun v => sends l (s + v)

theorem sends_keeps {X : Type} (entry : X → Masks.Entry) (range : ∀ c, |(entry c).D| ≤ 2 ^ ((entry c).m + 4)) : ∀ (l : List X) (s : ℤ) (t : ℝ),
    (l.map fun c => (entry c).square).sum ≤ t → Masks.Keeps entry Env.closed.answer (sends l s) () (l.map fun c => (entry c).pieces).sum t
  | [], _, _, h => by simpa [sends, Masks.Keeps] using h
  | c :: l, s, t, h => by
    rw [List.map_cons, List.sum_cons] at h ⊢
    refine ⟨range c, Nat.le_add_right .., fun v => ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact sends_keeps entry range l _ _ (by linarith)

/-- **The premises of Game 5 of proofs/pingo-robust.md are met at the caps.** A program that masks all 2,860 entries of a response `n ≤ 17 · 2⁶⁴` times, on one
kept piece or on two, keeps at most `2⁸¹` pieces, at `n` times the price of one response. -/
theorem kept_met : ∀ x ∈ limits, ∀ (y : Vec 5 ℤ) (e : Vec 6 ℤ), (∀ h, squares y e h ≤ (x.2.at h : ℤ) ^ 2) → ∀ (two : Bool) (n : ℕ), n ≤ 17 * 2 ^ 64 →
    let N := n * (2860 * if two then 2 else 1)
    N ≤ 2 ^ 81 ∧ Masks.Keeps (x.2.entry y e two) Env.closed.answer (sends (List.replicate n univ.toList).flatten 0) () N
      (n * ((if two then x.2.sum / 2 else x.2.sum : ℝ) / 4 ^ 43)) := by
  intro x hx y e b two n hn N
  obtain ⟨range, total⟩ := (priced x hx y e b).2 two
  refine ⟨by simp only [N]; split_ifs <;> omega, ?_⟩
  have all {M : Type} [AddCommMonoid M] (g : Fin (5 * 256) ⊕ Fin (6 * 256) ⊕ Fin 11 × Fin 4 → M) :
      ((List.replicate n univ.toList).flatten.map g).sum = n • ∑ t, g t := by
    rw [List.map_flatten, List.map_replicate, List.sum_flatten, List.map_replicate, List.sum_replicate, sum_map_toList]
  have pieces (t) : (x.2.entry y e two t).pieces = if two then 2 else 1 := by rcases t with t | t | t <;> rfl
  have := sends_keeps _ range (List.replicate n univ.toList).flatten 0 _
    (((all _).trans (nsmul_eq_mul ..)).trans_le (mul_le_mul_of_nonneg_left total n.cast_nonneg))
  simp only [all, pieces, sum_const, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at this
  exact this

/-- Masks one entry and tests whether the masked value is `s`. -/
def hits (c : Masks.Entry) (s : ℤ) : Masks.Masking Empty (fun _ => Unit) Masks.Entry Prop := .ask (.inr c) fun v => .ret (v = s)

theorem pr_hits (law : Masks.Entry → PMF ℤ) (c : Masks.Entry) (s : ℤ) : (Masks.masked Env.closed law).Pr (hits c s) = (law c s).toReal := by
  have : (Masks.masked Env.closed law).law (hits c s) = (law c).map (· = s) := by
    refine (PMF.pure_bind _ _).trans ?_
    simp [hits, Masks.masked, Masks.host, lawWith, PMF.monad_map_eq_map, Function.comp_def, PMF.map]
  rw [Env.Pr, this, ← mean_ind_true, mean_map, mean_ind_eq]

/-- **Control: the step of the masks must grow.** At the step of proofs/pingo.md, an entry of `e` at its bound lies outside the range of its Lemma 3 on each
row. A program that masks this one entry then breaks the bound of Game 5 there
at each factor and each order: its event has a positive chance with the shifted piece and none with the majorant. -/
theorem step_needed : ∀ x ∈ limits, let c : Masks.Entry := ⟨13, edgeE x.2 0, false⟩
    2 ^ (c.m + 4) < c.D ∧ ∃ s, ∀ K a : ℝ, 1 < a →
      K * (Masks.masked Env.closed Masks.Entry.ideal).Pr (hits c s) ^ (1 - 1 / a) < (Masks.masked Env.closed Masks.Entry.real).Pr (hits c s) := by
  intro x hx c
  have far : 2 ^ 17 < c.D := by rcases mem_limits hx with e | e | e <;> simp [c, e, edgeE]
  refine ⟨far, 17 * 2 ^ 56 - 1 + c.D, fun K a ha => ?_⟩
  have hd : 2 ^ 56 = 2 ^ 39 * 2 ^ 17 := by norm_num
  have ideal : c.ideal (17 * 2 ^ 56 - 1 + c.D) = 0 := by
    change Masks.bar 56 _ = 0
    rw [Masks.Proof.bar_apply hd, Masks.weight, if_neg fun i => by have := (abs_lt.1 (Masks.Proof.inside_lt i)).2; omega, ENNReal.div_eq_zero_iff,
      ENNReal.iSup_eq_zero]
    refine .inl fun D => Masks.Proof.piece_out (le_trans ?_ (le_abs_self _))
    have := (abs_le.1 ((Masks.Proof.near_iff hd).1 D.2)).2
    omega
  rw [pr_hits, pr_hits, ideal, ENNReal.toReal_zero, Real.zero_rpow (by rw [sub_ne_zero, ne_comm, one_div]; exact (inv_lt_one_of_one_lt₀ ha).ne), mul_zero]
  change 0 < (Masks.shift c.D (Masks.piece 56) _).toReal
  rw [Masks.Proof.shift_apply, add_sub_cancel_right]
  exact Masks.Proof.pr_pos (by norm_num)

/-- **Control: the price at the step of proofs/pingo.md.** With sizes three less, the squares of the entries at the bounds sum to more than 6,500, against 305 for a whole proof. -/
theorem base_step_price : ∀ x ∈ limits, let entry := x.2.entry (edgeY x.2) (edgeE x.2) false
    (6500 : ℝ) / 4 ^ 43 < ∑ t, Masks.Entry.square { entry t with m := (entry t).m - 3 } := by
  intro x hx entry
  have scale (t) : Masks.Entry.square { entry t with m := (entry t).m - 3 } = 64 * (entry t).square := by
    rcases t with t | t | t <;> simp only [entry, Limits.entry, Masks.Entry.square, Nat.add_sub_cancel, pow_add] <;> ring
  have := (priced_met x hx).2
  have low : (103 : ℝ) ≤ x.2.sum := by rcases mem_limits hx with e | e | e <;> rw [e] <;> norm_num
  simp only [scale, ← mul_sum]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left this (by norm_num))
  rw [← mul_div_assoc]
  gcongr
  linarith

end Pingo.Robust.Witness.Responses
