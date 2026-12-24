import Aggregate.Flat.Proof.Link
import Aggregate.Flat.Statement.DigestRounds
open Aggregate.Iop Aggregate.Iop.Fields

/-! # The link of the flat form with a digest is sound, and takes its steps -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Flat.Link
open Classical Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.StreamProof
open Aggregate.Circuit.Compact (W)
open Aggregate.Iop.Fields (K E2 E4 lam)
open Aggregate.Reader (e2 e4)

variable {S : Digested}

theorem digest_pub (h : S.Ok) : S.toPub.Ok := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 ⊢; tauto, h2, ?_⟩
  exact le_trans (Nat.le_add_right _ _) h3

/-! ## The tail: the two tables of leaves -/

/-- The tail of the bottom in the form with a digest. -/
def digestTail (w : ℕ) (H₁ H₂ : ℕ → E4) (h : Fin 4 → E4) (q : ℕ → E2) (k : Prot OnBits) : Prot OnBits :=
  draw ((Fin 2 → E2) × E2) fun y =>
    (overCoords (eqRound 2) (List.range (w + 6)) (lam y.2 (join 2 (point h) (point y.1)), cat 2 (point y.1) q)).bind
      fun s => check (lam y.2 (join (w + 6) H₁ s.2 * join (w + 6) H₂ s.2) = s.1) k

theorem digestTail_keeps {w : ℕ} {κ : ℚ} (hκ : 0 ≤ κ) {H₁ H₂ : ℕ → E4} {R : OnBits → Prop} (h : Fin 4 → E4) (q : ℕ → E2)
    {k : Prot OnBits} (hk : Doomed (ENNReal.ofReal κ) R k) : Doomed (ENNReal.ofReal κ) R (digestTail w H₁ H₂ h q k) :=
  doomed_draw_of ∅ (by rwa [chance_empty]) fun _ _ => all_bind _ fun _ => doomed_check.2 fun _ => hk

theorem digestTail_dooms {w : ℕ} {κ : ℚ} (hκ : 4 / (Fintype.card E2 : ℚ) ≤ κ) (H₁ H₂ : ℕ → E4) {R : OnBits → Prop}
    (h : Fin 4 → E4) (q : ℕ → E2) (k : Prot OnBits)
    (hne : ∃ j < 2 ^ 2, point h j ≠ ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) (emb q) x * (H₁ (4 * x + j) * H₂ (4 * x + j))) :
    Doomed (ENNReal.ofReal κ) R (digestTail w H₁ H₂ h q k) := by
  obtain ⟨j, hj, hne⟩ := hne
  let Q (p : ℕ → E4) : E4 := (∑ x ∈ range (2 ^ (w + 6)), eqv (w + 6) p x * H₁ x) * ∑ x ∈ range (2 ^ (w + 6)), eqv (w + 6) p x * H₂ x
  have hQ : MDeg 2 Q := (mdeg_of_aff (aff_ext1 (w + 6) H₁)).mul (mdeg_of_aff (aff_ext1 (w + 6) H₂))
  have hR : Reads (w + 6) Q := fun p p' e => by
    simp only [Q]
    rw [(aff_ext1 (w + 6) H₁).reads p p' e, (aff_ext1 (w + 6) H₂).reads p p' e]
  have bool : ∀ x < 2 ^ (w + 6), Q (bitsOf x) = H₁ x * H₂ x := fun x hx => by
    simp only [Q, sum_eqv_bits hx]
  refine doomed_draw_of _ ((chance_join_lam (t := fun j => ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) (emb q) x *
      (H₁ (4 * x + j) * H₂ (4 * x + j))) hj hne).trans (div_card_le (by norm_num) hκ)) fun y hy => ?_
  refine Doomed.bind (fun s hs => doomed_check.2 fun e => (hs ?_).elim) (over_sound (eq_sound 2) (mdeg_lam hQ y.2)
    (div_card_le (by norm_num) hκ) List.nodup_range _ fun e => hy ?_)
  · rw [← e]
    simp only [Q, join_eq]
  · rw [wSum_lam wtEq_emb, wSum_eq (List.Perm.refl _) hR] at e
    refine e.trans (congrArg _ ?_)
    rw [← join_leaves w (fun l => H₁ l * H₂ l) (point y.1) q, join_eq (w + 6)]
    exact sum_congr rfl fun x hx => by rw [bool x (mem_range.1 hx)]

/-! ## The roots and the sums -/

/-- The true sums. -/
def digestSums (S : Digested) (o : Sums F G) (z : ℕ → ℕ → W) (y t : ℕ) : ℕ :=
  ∑ j ∈ range (2 ^ S.wide), ∑ l ∈ range 64, if S.data z j y l then S.power six four o (64 * j + l) t else 0

theorem digest_root_eq (o : Sums F G) (z : ℕ → ℕ → W) (η : Fin 10 → E4) (y : ℕ) :
    top (S.wide + 4) (nibbles (S.data z) fun l => ∏ t : Fin 10, η t ^ S.power six four o l t) y 0 =
      ∏ t : Fin 10, η t ^ digestSums S o z y t :=
  Bottom.root_eq _ _ _ (fun l (t : Fin 10) => S.power six four o l t) η y

theorem coord_six (f : F) (t : ℕ) : six.coord f t < 2 ^ 23 :=
  lt_trans (ZMod.val_lt (n := 8380417) _ : coord f t < 8380417) (by norm_num)
theorem coord_four (f : G) (t : ℕ) : four.coord f t < 2 ^ 41 :=
  haveI : NeZero p := ⟨by norm_num⟩
  lt_trans (ZMod.val_lt (n := p) ((AdjoinRoot.modByMonicHom (monic_X_pow_sub_C 3 (by norm_num)) f).coeff t)) (by norm_num)

theorem digest_power_le (o : Sums F G) (l t : ℕ) : S.power six four o l t ≤ 2 ^ 47 := by
  unfold Digested.power
  dsimp only
  split_ifs with h1 h2
  · cases h : part (l % 4 + 4 * (l / 2 ^ S.wide)) with
    | none => exact Nat.zero_le _
    | some a =>
      calc a.2 * six.coord _ t ≤ 2 ^ 23 * 2 ^ 23 := Nat.mul_le_mul (part_le h) (coord_six _ t).le
        _ ≤ 2 ^ 47 := by norm_num
  · cases h : (List.range 108).find? fun i => planeAt i = l % 4 + 4 * (l / 2 ^ S.wide) with
    | none => exact Nat.zero_le _
    | some i =>
      have hi : i < 108 := List.mem_range.1 (List.mem_of_find?_eq_some h)
      calc 2 ^ (i % 7) * four.coord _ (t - six.d) ≤ 2 ^ 6 * 2 ^ 41 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) (coord_four _ _).le
        _ ≤ 2 ^ 47 := by norm_num
  · exact Nat.zero_le _

theorem digestSums_le (h : S.Ok) (o : Sums F G) (z : ℕ → ℕ → W) (y t : ℕ) : digestSums S o z y t ≤ 2 ^ 67 := by
  have hw : 2 ^ S.wide ≤ 2 ^ 14 := Nat.pow_le_pow_right two_pos (by have := sizes (digest_pub h); unfold Pub.wide; omega)
  refine (sum_le_card_nsmul _ _ (64 * 2 ^ 47) fun j _ => (sum_le_card_nsmul _ _ (2 ^ 47) fun l _ => ?_).trans_eq
    (by rw [card_range, smul_eq_mul])).trans ?_
  · split_ifs
    exacts [digest_power_le o _ _, Nat.zero_le _]
  · rw [card_range, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hw).trans_eq (by norm_num)

theorem prod_ten (d : Fin 10 → E4) (f : ℕ → ℕ) :
    (∏ t ∈ range 6, point d t ^ f t) * ∏ t ∈ range 4, point d (6 + t) ^ f (6 + t) = ∏ t : Fin 10, d t ^ f t := by
  rw [← prod_range_add (f := fun t => point d t ^ f t) 6 4, show 6 + 4 = 10 from rfl,
    ← Fin.prod_univ_eq_prod_range (fun t => point d t ^ f t) 10]
  exact prod_congr rfl fun t _ => by rw [point, dif_pos t.2]

/-! ## The claim -/

theorem digestLink_sound : DigestLinkSound := by
  intro S o z h hV hne
  have hp := digest_pub h
  obtain ⟨h4, h7, -, -⟩ := sizes hp
  obtain ⟨y, hy, t, ht, hyt⟩ : ∃ y < 2 ^ S.r, ∃ t < 10, o.V y t ≠ digestSums S o z y t := by
    by_contra hn
    push Not at hn
    exact hne hn
  let power (η : Fin 10 → E4) (f : ℕ → ℕ) : E4 := ∏ t : Fin 10, η t ^ f t
  have hη := (exponent_sound E4 10 (2 ^ 68)).2 (fun t => o.V y t) (fun t => digestSums S o z y t)
    (fun e => hyt (congrFun e ⟨t, ht⟩)) fun t => by
      have a := hV y t
      have b := digestSums_le h o z y t
      rw [abs_lt]
      constructor <;> push_cast <;> omega
  refine doomed_ground_of (by norm_num) _ (chance_fst_or_snd_le _ (fun η => {d : (Fin S.r → E2) × E2 |
      lam d.2 (join S.r (fun y => power η (o.V y)) (point d.1)) =
        lam d.2 (join S.r (fun y => power η (digestSums S o z y)) (point d.1))}) hη
      (y := 8 / Fintype.card E2) (by positivity) fun η hη => (chance_join_lam (v := fun y => power η (o.V y))
        (t := fun y => power η (digestSums S o z y)) hy hη).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ h7) (by positivity)))
    (by rw [card4, fintypeCard_E2]; norm_num [Iop.pass, eighths]) fun d hd => ?_
  refine doomed_grind (x := 4 / Fintype.card E2) (by norm_num)
    (by rw [fintypeCard_E2]; norm_num [Iop.pass, eighths]) ?_
  have k0 : (0 : ℚ) ≤ 4 / Fintype.card E2 := by positivity
  let H₁ (l : ℕ) : E4 := ∏ t ∈ range 6, point d.1 t ^ S.power six four o l t
  let H₂ (l : ℕ) : E4 := ∏ t ∈ range 4, point d.1 (6 + t) ^ S.power six four o l (6 + t)
  have hH : (fun l => H₁ l * H₂ l) = fun l => power d.1 (S.power six four o l) := funext fun l => prod_ten _ _
  have hlay := layersDown_sound (nr := S.r) (T := nibbles (S.data z) fun l => power d.1 (S.power six four o l)) (by omega)
    le_rfl (layers (S.wide + 4)) (fun _ => layers_mem) 0
    (join S.r (fun y => power d.1 (o.V y)) (point d.2.1), d.2.2, point d.2.1) fun e => hd (.inr (e.trans (congrArg _ ?_)))
  · rw [layers_sum, zero_add] at hlay
    refine Doomed.bind (fun c hc => (bottomWith_sound (by omega) (by unfold Pub.wide; omega) le_rfl (S.data z)
      (fun l => H₁ l * H₂ l) _ (fun h q k hk => digestTail_keeps k0 h q hk)
      (fun h q k hne => digestTail_dooms le_rfl H₁ H₂ h q k hne) c (by rwa [hH])).map
      fun b hb => bits_of_onBlock hp hb) hlay
  · refine Eq.trans (sum_congr rfl fun i _ => ?_) (join_eq _ _ _).symm
    rw [pow_zero, sum_range_one, show ∀ p : ℕ → E4, eqv 0 p 0 = 1 from fun _ => prod_range_zero _, mul_one]
    exact congrArg _ (digest_root_eq o z d.1 i)

/-! ## The steps -/

theorem follows_digestTail (w : ℕ) (H₁ H₂ : ℕ → E4) (h : Fin 4 → E4) (q : ℕ → E2) (o : OnBits) :
    Follows (digestTail w H₁ H₂ h q (ret o)) (.draw ((reads e2 2).pair (Decode.elem e2)) ::
      (List.range (w + 6)).flatMap fun _ => [.msg (reads e2 2), .draw (Decode.elem e2)]) :=
  follows_draw (pair_uniform (reads_uniform e2 2) (elem_uniform e2)) fun _ => follows_bind_nil
    (follows_over (reads_onto e2 2) _ _ _ List.length_range) fun _ => follows_check (follows_ret _)

theorem follows_digestLink (h : S.Ok) (o : Sums F G) : Follows (S.link o) S.linkSteps :=
  follows_ground (pair_uniform word_uniform (pair_uniform (pi_uniform 10 quad_uniform)
    (pair_uniform (reads_uniform e2 _) (elem_uniform e2)))) fun _ => follows_grind 16
      (follows_bind (fun _ => follows_bind_nil (follows_bottomWith _ _ _ _ (fun _ _ _ => follows_digestTail _ _ _ _ _ _) _)
        fun _ => follows_ret _) (follows_layers (by have := sizes (digest_pub h); omega) _ _ _))

end Aggregate.Flat.Link
