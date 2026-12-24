import Aggregate.Built.Proof.Zero
import Aggregate.Flat.Proof.BoolParts
import Aggregate.Flat3.Proof.Link
import Aggregate.Inner.Proof.BoolHalf.Lin
open Aggregate.Iop.Fields

/-! # Category 3: the zerocheck of the circuit, for one table -/

noncomputable section
namespace Aggregate.Flat3
export Aggregate.Flat.Boolean (onBlock_iff word_bits gap onMu_iff chance_mu)
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot.Each
open Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.StreamProof Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner Aggregate.Iop.Inner.Sum Aggregate.Iop.Inner.BoolProof Aggregate.Flat
open Aggregate.Flat.Boolean (form_circuit remap_circuit word_pow chance_two)
open Aggregate.Flat.Link (card4)
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Iop.Fields (K E4)

variable (P : Pub)

theorem inSlot_eq {j : ℕ} (hj : j < P.s) : (bool8 P).inSlot j = circuit := Boolean.inSlot_any hj

theorem bool8_ok : (bool8 P).Ok Fields.β := by
  obtain ⟨h1, h2, h3, -⟩ := pinned_ok 0 0
  refine ⟨h1, h2, h3, fun z => ?_, form_circuit⟩
  rw [β_apply]
  exact congrArg (· ^ (z : ℕ)) ((word_pow (b := 1) (by norm_num)).trans (pow_one _)).symm

theorem sampled_iff (n : ℕ) (q : ℕ → E4) (v : E4) (Z : ℕ → ℕ → W) :
    Sampled n q v Z ↔ mT n Z ((bool8 P).sampleWeight (drop n q)) q = v := Boolean.sampled_any (B := bool8 P) (by rw [bool8]) n q v Z

variable (Z : ℕ → ℕ → W)

/-- The error for one table, which a list of 2^20 tables may pay. -/
abbrev κ₀ : ENNReal := ENNReal.ofReal (1 / 2 ^ 223 : ℚ)
theorem tiny (d : ℕ) (hd : d ≤ 2 ^ 33 := by norm_num) : (d : ℚ) / Fintype.card E4 ≤ 1 / 2 ^ 223 := by
  rw [card4, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (d : ℚ) ≤ 2 ^ 33 := by exact_mod_cast hd
  push_cast
  nlinarith

/-- The value is that of the bits, at the points from which the claim is made. -/
def True' (lo : ℕ) (c : PointClaim E4) : Prop :=
  ∀ zo q, c.pcol = drop lo zo → c.pbit = drop 13 q → c.prow = cat lo zo q → zh P.n Z zo q = c.val

theorem closing_doomed (hZ : ∀ i j, 2 ^ 13 ≤ j → Z i j = 0) (hs : P.s ≤ 2 ^ P.n) (lo : ℕ) (c : Carried) (z : E4)
    (rt zo zt zy : ℕ → E4) (f : Fin 4 → E4) (cb : E4) (moved : Fin 3 → E4)
    (h : ¬ ((∀ k : Fin 4, f k = fT (bool8 P) P.n Z ((bool8 P).lag z) zo zt zy k.castSucc) ∧
      cb = cbT (bool8 P) P.n Z ((bool8 P).lag z) rt zo ∧ moved 0 = mT P.n Z (Bool8.linkWeight 10 c.planes) zo ∧
      moved 1 = mT P.n Z (Bool8.linkWeight 10 c.mu) zo ∧
      moved 2 = mT P.n Z ((bool8 P).sampleWeight (drop P.n c.point)) zo)) :
    Doomed κ₀ (True' P Z lo) (closing P lo c z rt zo zt zy f cb moved) := by
  have hB := bool8_ok P
  set B := (bool8 P)
  set n := P.n
  let g : Fin 8 → E4 := ![f 0 + fT B n Z (B.lag z) zo zt zy 0, f 1 + fT B n Z (B.lag z) zo zt zy 1,
    f 2 + fT B n Z (B.lag z) zo zt zy 2, f 3 + fT B n Z (B.lag z) zo zt zy 3, cb + cbT B n Z (B.lag z) rt zo,
    moved 2 + mT n Z (B.sampleWeight (drop n c.point)) zo,
    moved 0 + mT n Z (Bool8.linkWeight 10 c.planes) zo, moved 1 + mT n Z (Bool8.linkWeight 10 c.mu) zo]
  have hg : ∃ i, g i ≠ 0 := by
    by_contra hc
    push Not at hc
    refine h ⟨fun k => ?_, CharTwo.add_eq_zero.1 (hc 4), CharTwo.add_eq_zero.1 (hc 6), CharTwo.add_eq_zero.1 (hc 7),
      CharTwo.add_eq_zero.1 (hc 5)⟩
    fin_cases k
    exacts [CharTwo.add_eq_zero.1 (hc 0), CharTwo.add_eq_zero.1 (hc 1), CharTwo.add_eq_zero.1 (hc 2),
      CharTwo.add_eq_zero.1 (hc 3)]
  refine doomed_draw_of _ ((chance_affine 0 g (Or.inr hg)).trans (by exact_mod_cast tiny 1)) fun a ha => ?_
  let D : Drawn E4 := ⟨B.lag z, point a, rt, zt, zy⟩
  let kn : (ℕ → E4) → E4 := fun p => a 6 * Bool8.linkWeight 10 c.planes p + a 7 * Bool8.linkWeight 10 c.mu p +
    a 5 * B.sampleWeight (drop n c.point) p
  have hk : AffOn (Set.Iio 19) kn :=
    (((aff_link (by norm_num) c.planes).const_mul _).add ((aff_link (by norm_num) c.mu).const_mul _)).add
      ((aff_sample B _).const_mul _)
  have tot := lin_total B n Z bool_row bool_lin hB.2.2.2.2 hB.1 hZ hs D zo (a 6) (a 7) (a 5)
    (Bool8.linkWeight 10 c.planes) (Bool8.linkWeight 10 c.mu) (B.sampleWeight (drop n c.point))
  refine Zero.ending_doomed hk (Zero.no_msg rfl _) (by exact_mod_cast tiny 2) chance_fst (fun _ _ e => e _ _ rfl rfl rfl)
    fun e => ha ?_
  · have e' := e.trans tot.symm
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_eight, g, zero_add]
    change a 0 * f 0 + a 1 * f 1 + a 2 * f 2 + a 3 * f 3 + a 4 * cb + a 5 * moved 2 + (a 6 * moved 0 + a 7 * moved 1) =
      a 0 * _ + a 1 * _ + a 2 * _ + a 3 * _ + a 4 * _ + a 5 * _ + (a 6 * _ + a 7 * _) at e'
    show a 0 * (f 0 + _) + a 1 * (f 1 + _) + a 2 * (f 2 + _) + a 3 * (f 3 + _) + a 4 * (cb + _) +
      a 5 * (moved 2 + _) + a 6 * (moved 0 + _) + a 7 * (moved 1 + _) = 0
    linear_combination CharTwo.add_eq_zero.2 e'

theorem second_doomed (hn : P.n ≤ 10) (hs : P.s ≤ 2 ^ P.n) (hZ : ∀ i j, 2 ^ 13 ≤ j → Z i j = 0) (lo : ℕ) (c : Carried)
    (hbad : ¬ (OnBlock P.n c.planes Z ∧ OnBlock P.n c.mu Z ∧ Sampled P.n c.point c.value Z ∧
      ∀ j < P.s, circuit.check (Z j))) : Doomed κ₀ (True' P Z lo) (second P lo c) := by
  have close := closing_doomed P Z hZ hs lo c
  rw [onBlock_iff, onBlock_iff, sampled_iff P] at hbad
  unfold second
  set B := bool8 P
  set n := P.n
  by_cases hc : ∀ j < P.s, circuit.check (Z j)
  · refine all_draw fun r gs => ?_
    let g : Fin 3 → E4 := ![c.planes.val + mT n Z (Bool8.linkWeight 10 c.planes) c.planes.pl,
      c.mu.val + mT n Z (Bool8.linkWeight 10 c.mu) c.mu.pl, c.value + mT n Z (B.sampleWeight (drop n c.point)) c.point]
    have hg : ∃ i, g i ≠ 0 := by
      by_contra h
      push Not at h
      exact hbad ⟨(CharTwo.add_eq_zero.1 (h 0)).symm, (CharTwo.add_eq_zero.1 (h 1)).symm,
        (CharTwo.add_eq_zero.1 (h 2)).symm, hc⟩
    have h1 := chance_affine 0 g (Or.inr hg)
    refine doomed_draw_of _ ((chance_snd_le (fun _ : E4 => {η : Fin 3 → E4 | 0 + ∑ i, η i * g i = 0})
      ((chance_nonneg _).trans h1) fun _ => h1).trans (by exact_mod_cast tiny 1)) fun zu hz => ?_
    refine Zero.middle_claims (by exact_mod_cast tiny 2) (qh_ok n Z zu.2 c.planes.pl c.mu.pl c.point
      (Bool8.linkWeight 10 c.planes) (Bool8.linkWeight 10 c.mu) (B.sampleWeight (drop n c.point))) (by
        rw [qh_total]
        intro e
        apply hz
        have := CharTwo.add_eq_zero.2 e
        show 0 + ∑ i, zu.2 i * g i = 0
        rw [Fin.sum_univ_three]
        change zu.2 0 * _ + zu.2 1 * _ + zu.2 2 * _ + (zu.2 0 * _ + zu.2 1 * _ + zu.2 2 * _) = 0 at this
        show 0 + (zu.2 0 * (c.planes.val + _) + zu.2 1 * (c.mu.val + _) + zu.2 2 * (c.value + _)) = 0
        linear_combination this) fun zo zt zy f cb m h1 => close _ _ _ _ _ _ _ _ fun h => h1 ?_
    show zu.2 0 * _ * m 0 + zu.2 1 * _ * m 1 + zu.2 2 * _ * m 2 = _
    rw [h.2.2.1, h.2.2.2.1, h.2.2.2.2]
    rfl
  · obtain ⟨U, hU, hG⟩ := Zero.skip_chances (n := n) (Z := Z) (bool8_ok P) hs fun h => hc fun j hj => inSlot_eq P hj ▸ h j hj
    exact doomed_draw_of U (hU.trans (tiny (n + 7) (by omega))) fun r hr gs =>
      doomed_draw_of {zu : E4 × (Fin 3 → E4) | zu.1 ∈ _} ((chance_fst _).trans_le ((hG r hr gs).trans (tiny 126)))
        fun zu hz => Zero.middle_circuit (by exact_mod_cast tiny 3) hz
          fun _ _ _ _ _ _ h => close _ _ _ _ _ _ _ _ fun c => h ⟨c.1, c.2.1⟩

theorem follows_many {M σ : Type} {d : Decode M} (hd : Function.Surjective d.run) (step : ℕ → σ → M → E4 → σ) :
    ∀ (ks : List ℕ) (st : σ × (ℕ → E4)) {c : ℕ}, ks.length = c → Follows (boolRounds step ks st) (many c d) :=
  Zero.follows_many' el_uniform hd step

theorem follows_second (lo : ℕ) (c : Carried) : Follows (second P lo c) (secondSteps P) := by
  have el := el_uniform
  have two := two4_onto
  have one {M : Type} (d : Decode M) : many 1 d = [.msg d, .draw Flat3.el] := rfl
  simp only [secondSteps, one, List.append_assoc, List.cons_append, List.nil_append]
  unfold second
  refine follows_draw (els_uniform _) fun r => follows_send (list4_onto 63) fun gs =>
    follows_draw (pair_uniform el (els_uniform 3)) fun zu => ?_
  refine follows_bind (fun s₁ => ?_) (follows_many (pair_onto two two) _ _ _ (by simp))
  refine follows_send (pair_onto (pair_onto el_onto (els_onto 3)) two) fun m => follows_check <|
    follows_draw el fun x => follows_bind (fun s₂ => follows_bind (fun s₃ => ?_)
      (follows_many three4_onto _ _ _ (by simp))) (follows_many two _ _ _ (by simp))
  refine follows_send (els_onto 4) fun f => follows_check <| follows_draw (els_uniform 8) fun a =>
    follows_bind (fun s => ?_) (follows_many two _ _ _ (by simp))
  refine follows_send three4_onto fun v => follows_draw el fun y => follows_bind (fun t => ?_)
    (follows_many two _ _ _ (by simp))
  exact follows_send two fun m => follows_check <| follows_draw (pair_uniform el el) fun c => follows_check (follows_ret _)

end Aggregate.Flat3
