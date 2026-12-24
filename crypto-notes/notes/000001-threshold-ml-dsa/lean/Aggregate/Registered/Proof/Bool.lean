import Aggregate.Built.Proof.Zero
import Aggregate.Flat.Proof.BoolParts
import Aggregate.Inner.Proof.BoolHalf.Lin
import Aggregate.Registered.Statement.Systems
open Aggregate.Iop.Fields

/-! # The registered form: the zerocheck is sound -/

noncomputable section
namespace Aggregate.Registered
export Aggregate.Flat.Boolean (onBlock_iff word_bits)
export Aggregate.Flat.Zero (follows_many')
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot.Each
open Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.StreamProof Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner Aggregate.Iop.Inner.Sum Aggregate.Iop.Inner.BoolProof
open Aggregate.Flat (cat)
open Aggregate.Flat.Boolean (word_pow)
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Iop.Fields (K)

variable {E : Type} [Field E] [Algebra K E] [Fintype E] [CharP E 2] (Y : E) (s : ℕ) (w : ℕ → W)

variable {Y} in
theorem bool8_ok (hY : LinearIndependent K ![1, Y]) : (bool8 Y s w).Ok Fields.β := by
  obtain ⟨h1, h2, -, -, h5⟩ := pinned_ok 0 0
  refine ⟨h1, h2, hY, fun z => ?_, h5⟩
  rw [β_apply]
  exact congrArg (· ^ (z : ℕ)) ((word_pow (b := 1) (by norm_num)).trans (pow_one _)).symm

theorem mv_eq {n : ℕ} (hs : s ≤ 2 ^ n) (zo zc : ℕ → E) :
    mv (bool8 Y s w) n zo zc = (∑ j ∈ range s, eqv n zo j) * msgAt w zc := by
  rw [mv, sum_mul, ← sum_subset (range_subset_range.2 hs) fun j _ hj => by
    simp only [bool8, if_neg (mt mem_range.2 hj), msgAt_zero, mul_zero]]
  exact sum_congr rfl fun j hj => by simp only [bool8, if_pos (mem_range.1 hj)]

theorem sampled_iff (n : ℕ) (q : ℕ → E) (v : E) (Z : ℕ → ℕ → W) :
    Sampled n q v Z ↔ mT n Z ((bool8 Y s w).sampleWeight (drop n q)) q = v := Flat.Boolean.sampled_any (B := bool8 Y s w) (by rw [bool8]) n q v Z

variable {Y s w} {n : ℕ} {Z : ℕ → ℕ → W} {κ : ℚ}
theorem tiny (hκ : 127 / (Fintype.card E : ℚ) ≤ κ) (d : ℕ) (hd : d ≤ 127) : (d : ℚ) / Fintype.card E ≤ κ :=
  (div_le_div_of_nonneg_right (by exact_mod_cast hd) (by positivity)).trans hκ

theorem closing_doomed (hY : LinearIndependent K ![1, Y]) (hκ : 127 / (Fintype.card E : ℚ) ≤ κ)
    (hZ : ∀ i j, 2 ^ 13 ≤ j → Z i j = 0) (hs : s ≤ 2 ^ n) (lo : ℕ) (l : Link E) (p₁ : ℕ → E) (z : E)
    (rt zo zt zy : ℕ → E) (f : Fin 4 → E) (cb : E) (moved : Fin 2 → E)
    (h : ¬ ((∀ k : Fin 4, f k = fT (bool8 Y s w) n Z ((bool8 Y s w).lag z) zo zt zy k.castSucc) ∧
      cb = cbT (bool8 Y s w) n Z ((bool8 Y s w).lag z) rt zo ∧ moved 0 = mT n Z (Bool8.linkWeight 10 l) zo ∧
      moved 1 = mT n Z ((bool8 Y s w).sampleWeight (drop n p₁)) zo)) :
    Doomed (ENNReal.ofReal κ) (Left n lo Z) (closing Y n s lo w l p₁ z rt zo zt zy f cb moved) := by
  have hB := bool8_ok s w hY
  have tiny := tiny hκ
  set B := (bool8 Y s w)
  let g : Fin 7 → E := ![f 0 + fT B n Z (B.lag z) zo zt zy 0, f 1 + fT B n Z (B.lag z) zo zt zy 1,
    f 2 + fT B n Z (B.lag z) zo zt zy 2, f 3 + fT B n Z (B.lag z) zo zt zy 3, cb + cbT B n Z (B.lag z) rt zo,
    moved 1 + mT n Z (B.sampleWeight (drop n p₁)) zo, moved 0 + mT n Z (Bool8.linkWeight 10 l) zo]
  have hg : ∃ i, g i ≠ 0 := by
    by_contra hc
    push Not at hc
    refine h ⟨fun k => ?_, CharTwo.add_eq_zero.1 (hc 4), CharTwo.add_eq_zero.1 (hc 6), CharTwo.add_eq_zero.1 (hc 5)⟩
    fin_cases k
    exacts [CharTwo.add_eq_zero.1 (hc 0), CharTwo.add_eq_zero.1 (hc 1), CharTwo.add_eq_zero.1 (hc 2),
      CharTwo.add_eq_zero.1 (hc 3)]
  refine doomed_draw_of _ ((chance_affine 0 g (Or.inr hg)).trans (by exact_mod_cast tiny 1 (by norm_num))) fun a ha => ?_
  let D : Drawn E := ⟨B.lag z, point a, rt, zt, zy⟩
  let kn : (ℕ → E) → E := fun p => a 6 * Bool8.linkWeight 10 l p + a 5 * B.sampleWeight (drop n p₁) p
  have hk : AffOn (Set.Iio 19) kn :=
    ((aff_link (by norm_num) l).const_mul _).add ((aff_sample B _).const_mul _)
  have tot := lin_total B n Z bool_row bool_lin hB.2.2.2.2 hB.1 hZ hs D zo (a 6) 0 (a 5)
    (Bool8.linkWeight 10 l) 0 (B.sampleWeight (drop n p₁))
  simp only [zero_mul, add_zero] at tot
  refine Flat.Zero.ending_doomed hk (fun q x => by rw [mv_eq Y s w hs, mul_add]; rfl) (by exact_mod_cast tiny 2 (by norm_num))
    chance_fst (fun _ _ e => e _ _ rfl rfl rfl) fun e => ha ?_
  · have e' := e.trans tot.symm
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_seven, g, zero_add]
    change a 0 * f 0 + a 1 * f 1 + a 2 * f 2 + a 3 * f 3 + a 4 * cb + a 5 * moved 1 + a 6 * moved 0 =
      a 0 * _ + a 1 * _ + a 2 * _ + a 3 * _ + a 4 * _ + a 5 * _ + a 6 * _ at e'
    show a 0 * (f 0 + _) + a 1 * (f 1 + _) + a 2 * (f 2 + _) + a 3 * (f 3 + _) + a 4 * (cb + _) +
      a 5 * (moved 1 + _) + a 6 * (moved 0 + _) = 0
    linear_combination CharTwo.add_eq_zero.2 e'

theorem booleanSound : BooleanSound := by
  intro E _ _ _ _ Y n s lo w l p₁ v₁ Z κ hY hn hs hκ hZ hbad
  have close := closing_doomed (w := w) hY hκ hZ hs lo l p₁
  have tiny := tiny hκ
  rw [onBlock_iff, sampled_iff Y s w] at hbad
  unfold boolean
  set B := bool8 Y s w
  by_cases hc : ∀ j < s, (B.inSlot j).check (Z j)
  · refine all_draw fun r gs => ?_
    let g : Fin 2 → E := ![l.val + mT n Z (Bool8.linkWeight 10 l) l.pl, v₁ + mT n Z (B.sampleWeight (drop n p₁)) p₁]
    have hg : ∃ i, g i ≠ 0 := by
      by_contra h
      push Not at h
      exact hbad ⟨(CharTwo.add_eq_zero.1 (h 0)).symm, (CharTwo.add_eq_zero.1 (h 1)).symm, hc⟩
    have h1 := chance_affine 0 g (Or.inr hg)
    refine doomed_draw_of _ ((chance_snd_le (fun _ : E => {η : Fin 2 → E | 0 + ∑ i, η i * g i = 0})
      ((chance_nonneg _).trans h1) fun _ => h1).trans (by exact_mod_cast tiny 1 (by norm_num))) fun zu hz => ?_
    refine Flat.Zero.middle_claims (by exact_mod_cast tiny 2 (by norm_num))
      (qh_ok n Z ![zu.2 0, zu.2 1, 0] l.pl p₁ 0 (Bool8.linkWeight 10 l) (B.sampleWeight (drop n p₁)) 0) (by
        rw [qh_total]
        intro e
        apply hz
        have := CharTwo.add_eq_zero.2 e
        show 0 + ∑ i, zu.2 i * g i = 0
        rw [Fin.sum_univ_two]
        change zu.2 0 * _ + zu.2 1 * _ + (zu.2 0 * _ + zu.2 1 * _ + 0 * _) = 0 at this
        show 0 + (zu.2 0 * (l.val + _) + zu.2 1 * (v₁ + _)) = 0
        linear_combination this) fun zo zt zy f cb m h1 => close _ _ _ _ _ _ _ _ fun h => h1 ?_
    show zu.2 0 * _ * m 0 + zu.2 1 * _ * m 1 = _
    rw [h.2.2.1, h.2.2.2]
    show _ = zu.2 0 * _ * _ + zu.2 1 * _ * _ + 0 * _ * _
    rw [zero_mul, zero_mul, add_zero]
  · obtain ⟨U, hU, hG⟩ := Flat.Zero.skip_chances (n := n) (Z := Z) (bool8_ok s w hY) hs hc
    exact doomed_draw_of U (hU.trans (tiny (n + 7) (by omega))) fun r hr gs =>
      doomed_draw_of {zu : E × (Fin 2 → E) | zu.1 ∈ _} ((chance_fst _).trans_le ((hG r hr gs).trans (tiny 126 (by norm_num))))
        fun zu hz => Flat.Zero.middle_circuit (by exact_mod_cast tiny 3 (by norm_num)) hz
          fun _ _ _ _ _ _ h => close _ _ _ _ _ _ _ _ fun c => h ⟨c.1, c.2.1⟩

theorem follows_boolean {el : Decode E} (hel : el.Uniform) {lst : ∀ n, Decode (Fin n → E)}
    (hl : ∀ n, Function.Surjective (lst n).run) (lo l p₁ v₁) :
    Follows (boolean Y n s lo w l p₁ v₁) (booleanSteps n el lst) := by
  have on := Keeps.surjective hel
  have two := pair_onto on on
  have els := fun k => pi_uniform k hel
  simp only [booleanSteps, List.range_one, List.flatMap_singleton, List.append_assoc, List.cons_append, List.nil_append]
  unfold boolean
  refine follows_draw (els _) fun r => follows_send (hl 63) fun gs =>
    follows_draw (pair_uniform hel (els 2)) fun zu => ?_
  refine follows_bind (fun s₁ => ?_) (follows_many' hel (pair_onto two two) _ _ _ (by simp))
  refine follows_send (pair_onto (pair_onto on (Keeps.surjective (els 2))) two) fun m => follows_check <|
    follows_draw hel fun x => follows_bind (fun s₂ => follows_bind (fun s₃ => ?_)
      (follows_many' hel (pair_onto on two) _ _ _ (by simp))) (follows_many' hel two _ _ _ (by simp))
  refine follows_send (Keeps.surjective (els 4)) fun f => follows_check <| follows_draw (els 7) fun a =>
    follows_bind (fun s => ?_) (follows_many' hel two _ _ _ (by simp))
  refine follows_send (pair_onto on two) fun v => follows_draw hel fun y => follows_bind (fun t => ?_)
    (follows_many' hel two _ _ _ (by simp))
  exact follows_send two fun m => follows_check <| follows_draw (pair_uniform hel hel) fun c => follows_check (follows_ret _)

end Aggregate.Registered
