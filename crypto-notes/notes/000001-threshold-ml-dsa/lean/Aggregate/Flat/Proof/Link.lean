import Aggregate.Flat.Proof.Grind
import Aggregate.Flat.Proof.LinkBottom
import Aggregate.Inner.Proof.Verifier.Switch
open Aggregate.Iop Aggregate.Iop.Fields Aggregate.Iop.WordReading

/-! # The link from bits to integers is sound, and takes its steps -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Flat.Link
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.StreamProof
open Aggregate.Circuit.Compact (W)
open Aggregate.Iop.Fields (K E2 E4 lam)
open Aggregate.Reader (e2 e4)

variable {P : Pub}

theorem sizes (h : P.Ok) : 4 ≤ P.r ∧ P.r ≤ 7 ∧ P.n = P.r - 4 + P.high ∧ P.high ≤ 8 := by
  have := h.1
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
  unfold Pub.high
  omega

/-! ## The claim on the bits, by slots -/

theorem bits_of_onBlock (h : P.Ok) {z : ℕ → ℕ → W} {b : (ℕ → E2) × (ℕ → E2) × (ℕ → E2) × E2}
    (hb : OnBlock P.n ⟨cat (P.r - 4) (drop 4 b.1) b.2.1,
      fun bit i => eqv 10 (cat 4 b.1 (drop P.high b.2.1)) i * eqv 6 b.2.2.1 bit, b.2.2.2⟩ z) :
    Bits P.r P.wide (P.data z) b := by
  obtain ⟨h4, -, hn, -⟩ := sizes h
  have := regroup (P.r - 4) P.high b.1 b.2.1 fun j i =>
    ∑ l ∈ range 64, eqv 6 b.2.2.1 l * if (z j (7168 + i)).getLsbD l then 1 else 0
  rw [← hn, show 4 + (P.r - 4) = P.r by omega] at this
  refine Eq.trans ?_ (Eq.trans (this.symm.trans ?_) hb)
  · simp only [mul_sum, Pub.data, Pub.wide, mul_assoc, add_assoc]
  · simp only [mul_sum, mul_assoc]
    rfl

/-! ## The roots -/

/-- The true sums. -/
def sums (P : Pub) (o : Rows) (z : ℕ → ℕ → W) (y t : ℕ) : ℕ :=
  ∑ j ∈ range (2 ^ P.wide), ∑ l ∈ range 64, if P.data z j y l then P.power o (64 * j + l) t else 0

theorem root_eq (o : Rows) (z : ℕ → ℕ → W) (η : Fin 6 → E4) (y : ℕ) :
    top (P.wide + 4) (nibbles (P.data z) fun l => ∏ t : Fin 6, η t ^ P.power o l t) y 0 =
      ∏ t : Fin 6, η t ^ sums P o z y t := Bottom.root_eq _ _ _ (fun l (t : Fin 6) => P.power o l t) η y

theorem part_le {π : ℕ} {p : ℕ × ℕ} (h : part π = some p) : p.2 ≤ 2 ^ 23 := by
  have all : ∀ π < 252, ∀ p ∈ part π, p.2 ≤ 2 ^ 23 := by decide +kernel
  by_cases hπ : π < 252
  · exact all π hπ p h
  · rw [part, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h
    cases h

theorem power_le (o : Rows) (l t : ℕ) : P.power o l t ≤ 2 ^ 46 := by
  unfold Pub.power
  dsimp only
  split_ifs
  · cases h : part (l % 4 + 4 * (l / 2 ^ P.wide)) with
    | none => exact Nat.zero_le _
    | some p => exact (Nat.mul_le_mul (part_le h) ((ZMod.val_lt _).le.trans (by norm_num : 8380417 ≤ 2 ^ 23))).trans_eq (by norm_num)
  · exact Nat.zero_le _

theorem sums_le (h : P.Ok) (o : Rows) (z : ℕ → ℕ → W) (y t : ℕ) : sums P o z y t ≤ 2 ^ 66 := by
  have hw : 2 ^ P.wide ≤ 2 ^ 14 := Nat.pow_le_pow_right two_pos (by have := sizes h; unfold Pub.wide; omega)
  refine (sum_le_card_nsmul _ _ (64 * 2 ^ 46) fun j _ => (sum_le_card_nsmul _ _ (2 ^ 46) fun l _ => ?_).trans_eq
    (by rw [card_range, smul_eq_mul])).trans ?_
  · split_ifs
    exacts [power_le o _ _, Nat.zero_le _]
  · rw [card_range, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hw).trans_eq (by norm_num)

theorem card4 : Fintype.card E4 = 2 ^ 256 := by rw [← Nat.card_eq_fintype_card, card_E4]

theorem link_sound : LinkSound := by
  intro P o z h hV hne
  obtain ⟨h4, h7, -, -⟩ := sizes h
  obtain ⟨y, hy, t, ht, hyt⟩ : ∃ y < 2 ^ P.r, ∃ t < 6, o.V y t ≠ sums P o z y t := by
    by_contra hn
    push Not at hn
    exact hne hn
  let power (η : Fin 6 → E4) (f : ℕ → ℕ) : E4 := ∏ t : Fin 6, η t ^ f t
  have hη := (exponent_sound E4 6 (2 ^ 67)).2 (fun t => o.V y t) (fun t => sums P o z y t)
    (fun e => hyt (congrFun e ⟨t, ht⟩)) fun t => by
      have a := hV y t
      have b := sums_le h o z y t
      rw [abs_lt]
      constructor <;> push_cast <;> omega
  refine doomed_ground_of (by norm_num) _ (chance_fst_or_snd_le _ (fun η => {d : (Fin P.r → E2) × E2 |
      lam d.2 (join P.r (fun y => power η (o.V y)) (point d.1)) =
        lam d.2 (join P.r (fun y => power η (sums P o z y)) (point d.1))}) hη
      (y := 8 / Fintype.card E2) (by positivity) fun η hη => (chance_join_lam (v := fun y => power η (o.V y))
        (t := fun y => power η (sums P o z y)) hy hη).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ h7) (by positivity)))
    (by rw [card4, fintypeCard_E2]; norm_num [Iop.pass, eighths]) fun d hd => ?_
  refine doomed_grind (x := 4 / Fintype.card E2) (by norm_num)
    (by rw [fintypeCard_E2]; norm_num [Iop.pass, eighths]) ?_
  refine Doomed.bind (fun c hc => (bottom_sound (by omega) (by unfold Pub.wide; omega) le_rfl (P.data z) _ c hc).map
    fun b hb => bits_of_onBlock h hb) ?_
  have := layersDown_sound (nr := P.r) (T := nibbles (P.data z) fun l => power d.1 (P.power o l)) (by omega) le_rfl
    (layers (P.wide + 4)) (fun _ => layers_mem) 0
    (join P.r (fun y => power d.1 (o.V y)) (point d.2.1), d.2.2, point d.2.1) fun e => hd (.inr (e.trans (congrArg _ ?_)))
  · rwa [layers_sum, zero_add] at this
  · refine Eq.trans (sum_congr rfl fun i _ => ?_) (join_eq _ _ _).symm
    rw [pow_zero, sum_range_one, show ∀ p : ℕ → E4, eqv 0 p 0 = 1 from fun _ => prod_range_zero _, mul_one]
    exact congrArg _ (root_eq o z d.1 i)

/-! ## The steps -/

theorem map_uniform {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] {d : Decode A} (hd : d.Uniform)
    (e : A ≃ B) : (WordReading.map d e).Uniform :=
  (PMF.map_comp d.run _ e).symm.trans ((congrArg (PMF.map e) hd).trans (keeps_equiv e))
theorem quad_uniform : (WordReading.map quad e4).Uniform := map_uniform (pi_uniform 4 word_uniform) e4

theorem follows_over {M : Type} {d : Decode M} (hd : Function.Surjective d.run) (g : E2 → E2 → M → E2 → E2) :
    ∀ (ks : List ℕ) (st : E2 × (ℕ → E2)) {n : ℕ}, ks.length = n → Follows (overCoords (fun τ c => send M fun m => draw E2 fun y => ret (g τ c m y, y))
      ks st) ((List.range n).flatMap fun _ => [.msg d, .draw (Decode.elem e2)]) := Bottom.follows_over (elem_uniform e2) hd g

theorem follows_layers {nr : ℕ} (h3 : 3 ≤ nr) : ∀ (as : List ℕ) (np : ℕ) (st : E4 × E2 × (ℕ → E2)),
    Follows (layersDown nr as np st) (layerSteps nr as np)
  | [], _, _ => rfl
  | a :: as, np, st => by
    rw [layersDown, layerSteps, List.append_assoc]
    exact follows_bind (fun _ => follows_send (Keeps.surjective (pi_uniform _ quad_uniform)) fun _ =>
      follows_draw (pair_uniform (reads_uniform e2 a) (elem_uniform e2)) fun _ => follows_check (follows_layers h3 as _ _))
      (follows_over (reads_onto e2 _) _ _ _ ((layerCoords_perm h3 np).length_eq.trans List.length_range))

/-- The bottom takes its steps, with any tail that takes its own. -/
theorem follows_bottomWith (nr w : ℕ) (tail : (Fin 4 → E4) → (ℕ → E2) → Prot OnBits → Prot OnBits) (ts : List Step)
    (hT : ∀ h p o, Follows (tail h p (ret o)) ts) (st : E4 × E2 × (ℕ → E2)) :
    Follows (bottomWith nr w tail st) (bottomStepsWith nr w ts) := by
  have many {M : Type} {d : Decode M} (hd : Function.Surjective d.run) (g : E2 → E2 → M → E2 → E2) (n : ℕ) (st) :=
    follows_over hd g (List.range n) st List.length_range
  unfold bottomWith bottomStepsWith
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine follows_bind (fun o => follows_send (pair_onto (pair_onto (Keeps.surjective quad_uniform) (elem_onto e2))
    (two_onto e2)) fun d => follows_check (follows_draw (elem_uniform e2) fun y => ?_)) (many (two_onto e2) _ _ _)
  refine follows_bind (ss := (List.range (nr + w + 3)).flatMap fun _ => [.msg (two e2), .draw (Decode.elem e2)])
    (fun a => ?_) (follows_over (two_onto e2) _ (List.range' 1 (nr + w + 3)) _ List.length_range')
  refine follows_bind (ss := [.msg (two e2), .draw (Decode.elem e2)]) (fun e => ?_)
    (follows_send (two_onto e2) fun _ => follows_draw (elem_uniform e2) fun _ => follows_check (follows_ret _))
  refine follows_bind (fun c => follows_send (reads_onto e2 4) fun x => follows_check (follows_draw
    (pair_uniform (reads_uniform e2 2) (elem_uniform e2)) fun ν => follows_check ?_)) (many (two_onto e2) _ _ _)
  exact follows_bind (fun s => follows_send (Keeps.surjective (pi_uniform 4 quad_uniform)) fun _ => follows_check
    (hT _ _ _)) (many (reads_onto e2 4) _ _ _)

theorem follows_bottom (nr w : ℕ) (H : ℕ → E4) (st : E4 × E2 × (ℕ → E2)) : Follows (bottom nr w H st) (bottomSteps nr w) :=
  follows_bottomWith nr w _ _ (fun _ _ _ => follows_draw (reads_uniform e2 2) fun _ => follows_check (follows_ret _)) st

theorem follows_link (h : P.Ok) (o : Rows) : Follows (P.link o) P.linkSteps :=
  follows_ground (pair_uniform word_uniform (pair_uniform (pi_uniform 6 quad_uniform)
    (pair_uniform (reads_uniform e2 _) (elem_uniform e2)))) fun _ => follows_grind 16
      (follows_bind (fun _ => follows_bind_nil (follows_bottom _ _ _ _) fun _ => follows_ret _)
        (follows_layers (by have := sizes h; omega) _ _ _))

end Aggregate.Flat.Link
