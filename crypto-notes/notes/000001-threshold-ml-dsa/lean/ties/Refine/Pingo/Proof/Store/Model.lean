import Refine.Pingo.Proof.Store.Finish
import Refine.Pingo.Proof.Store.Sets
import Pingo.Ramp.Proof.Rests
/-! # Sums over held sets are the model's sums -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read Took AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Coin (Row)
open Finset
namespace Sto
open Rime.Lemmas.Sampler (bound)
variable {ρ : Row} (k : Keyed ρ)

def co (j i : ℕ) : Pair →+ ℤ where
  toFun x := if h : j < 11 ∧ i < 256 then Pieces.coeff x ⟨j, h.1⟩ ⟨i, h.2⟩ else 0
  map_zero' := by unfold Pieces.coeff; split_ifs <;> rfl
  map_add' x y := by unfold Pieces.coeff; split_ifs <;> rfl
theorem co_fin (x : Pair) (j : Fin 11) (i : Fin 256) : co j i x = Pieces.coeff x j i := dif_pos ⟨j.2, i.2⟩
theorem held_pair {ty} {v : List (Std.Array (IScalar ty) 256#usize)} {x} (h : HoldsPair v x) {j i : ℕ} (hj : j < 11) (hi : i < 256) : (cell v j i).val = co j i x := by
  have := congrArg (·[i]?) (h.2 ⟨j, hj⟩)
  simp only [ints, List.getElem?_map, List.getElem?_ofFn, dif_pos hi] at this
  rw [List.getElem?_eq_getElem (by simpa using hi), Option.map_some, Option.some.injEq] at this
  rw [cell, getElem!_pos _ i (by simpa using hi), this]; exact (co_fin x ⟨j, hj⟩ ⟨i, hi⟩).symm
theorem sum_lex {M : Type} [AddCommMonoid M] {n c e : ℕ} (i : Fin n) (f : Sets n e → Finset (Fin n)) (inj : Function.Injective f) (hf : ∀ U, #U = c ↔ ∃ V, f V = U) (F : ℕ → M) :
    (((lex (List.range n) c).filter (·.testBit i)).map F).sum = ∑ V with i ∈ f V, F (word (f V)) := by
  rw [← List.sum_toFinset _ ((lex_nodup n c).filter _), ← sum_image (g := fun V => word (f V)) fun _ _ _ _ q => inj (Sd.word_inj q)]
  congr 1; ext w
  simp only [List.mem_toFinset, List.mem_filter, mem_lex, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨⟨U, h1, h2⟩, h3⟩ => by obtain ⟨V, rfl⟩ := (hf U).1 h1; exact ⟨V, (Sd.testBit_word ..).1 (h2 ▸ h3), h2⟩,
    fun ⟨V, h1, h2⟩ => ⟨⟨_, (hf _).2 ⟨V, rfl⟩, h2⟩, h2 ▸ (Sd.testBit_word ..).2 h1⟩⟩
/-- The piece of the holders H. -/
def pc (H j i : ℕ) : ℤ := if h : ∃ V : Sets ρ.N (ρ.active - 1), word V.1ᶜ = H then co j i (k.draw.piece h.choose) else 0
theorem pc_word (V : Sets ρ.N (ρ.active - 1)) (j i) : pc k (word V.1ᶜ) j i = co j i (k.draw.piece V) := by
  have h : ∃ U : Sets ρ.N (ρ.active - 1), word U.1ᶜ = word V.1ᶜ := ⟨V, rfl⟩
  rw [pc, dif_pos h, show h.choose = V from Subtype.ext (compl_injective (Sd.word_inj h.choose_spec))]
theorem noise_eq (G) : k.draw.noise G = (k.noise G).getD 0 := by simp only [Ramp.Draw.noise, Keyed.draw, add_sub_cancel_right]

variable (h : ρ ∈ Coin.rows.take 10)
include h
theorem holders_iff (U : Finset (Fin ρ.N)) : #U = Ramp.holders ρ ↔ ∃ V : Sets ρ.N (ρ.active - 1), V.1ᶜ = U := by
  have := Rp.sizes_of ρ h
  unfold Ramp.holders
  exact ⟨fun c => ⟨⟨Uᶜ, by rw [card_compl, Fintype.card_fin]; omega⟩, compl_compl U⟩, fun ⟨V, e⟩ => by rw [← e, card_compl, Fintype.card_fin, V.2]; omega⟩
theorem sum_held {M : Type} [AddCommMonoid M] (F : ℕ → M) : (k.held.map F).sum = ∑ V : Sets ρ.N (ρ.active - 1) with k.i ∉ V.1, F (word V.1ᶜ) := by
  rw [Keyed.held, holderSets, sum_lex k.i (fun V : Sets ρ.N (ρ.active - 1) => V.1ᶜ) (fun _ _ e => Subtype.ext (compl_injective e)) (holders_iff h) F]
  simp only [mem_compl]
theorem mem_held {H : ℕ} : H ∈ k.held ↔ ∃ V : Sets ρ.N (ρ.active - 1), k.i ∉ V.1 ∧ word V.1ᶜ = H := by
  simp only [Keyed.held, holderSets, List.mem_filter, mem_lex, holders_iff h]
  exact ⟨fun ⟨⟨_, ⟨V, rfl⟩, e⟩, b⟩ => ⟨V, mem_compl.1 ((Sd.testBit_word ..).1 (e ▸ b)), e⟩, fun ⟨V, a, e⟩ => ⟨⟨_, ⟨V, rfl⟩, e⟩, e ▸ (Sd.testBit_word ..).2 (mem_compl.2 a)⟩⟩
variable (A : Finset (Fin ρ.N)) (hA : #A = ρ.active) (hi : k.i ∈ A)
include hA hi
theorem class_of (V : Sets ρ.N (ρ.active - 1)) (hV : k.i ∉ V.1) : pop (word V.1ᶜ &&& word A) = #(A \ V.1) ∧ 0 < #(A \ V.1) ∧ #(A \ V.1) ≤ classes ρ := by
  have := Rp.sizes_of ρ h
  refine ⟨by rw [word_and, pop_word (by omega), inter_comm, sdiff_eq_inter_compl], card_pos.2 ⟨_, mem_sdiff.2 ⟨hi, hV⟩⟩, le_min ?_ ((card_le_card sdiff_subset).trans hA.le)⟩
  exact (card_le_card fun x hx => mem_compl.2 (mem_sdiff.1 hx).2).trans ((holders_iff h _).2 ⟨V, rfl⟩).le
theorem by_class (w : ℕ → ℕ) (j i : ℕ) : ∑ c ∈ range (classes ρ), (w (c + 1) : Z64) * (k.held.map fun H => if c = pop (H &&& word A) - 1 then ((pc k H j i : ℤ) : Z64) else 0).sum =
    (co j i (∑ V with k.i ∉ V.1, w #(A \ V.1) • k.draw.piece V) : ℤ) := by
  simp only [sum_held k h, mul_sum, map_sum, map_nsmul, pc_word]
  rw [sum_comm, Int.cast_sum]
  refine sum_congr rfl fun V hV => ?_
  obtain ⟨a, b, c⟩ := class_of k h A hA hi V (by simpa using hV)
  simp only [a, mul_ite, mul_zero]
  rw [sum_ite_eq', if_pos (mem_range.2 (by omega)), Nat.sub_add_cancel b]; simp

theorem sizes (j i : ℕ) : |co j i (k.draw.share k.i A)| < 2 ^ 50 ∧ |Ramp.scale ρ * co j i (k.draw.acc k.i A) + 2 ^ 19| < 2 ^ 63 := by
  have t : ∀ ρ ∈ Coin.rows.take 10, let K := rampOf ρ; let p := max (bound K.piece.1 1) (bound K.piece.2 1); let n := max (bound K.noise.1 1) (bound K.noise.2 1)
      0 ≤ p ∧ 0 ≤ n ∧ (ρ.N.choose (ρ.active - 1) : ℤ) * (Ramp.scale ρ * p) < 2 ^ 50 ∧
      Ramp.scale ρ * ((ρ.N.choose (ρ.active - 1) : ℤ) * (((range 10).sup (K.weight ρ) : ℕ) * p) + ρ.N.choose K.s * (2 ^ 20 * n)) + 2 ^ 19 < 2 ^ 63 := by decide +kernel
  obtain ⟨t1, t2, t3, t4⟩ := t ρ h
  obtain ⟨f1, f2, -⟩ := Rp.draws_of ρ h
  have one {v w B} (hv : Gauss.Allowed (v, 1)) (hw : Gauss.Allowed (w, 1)) (e : B = max (bound v 1) (bound w 1)) (h0 : 0 ≤ B) (X) : |co j i ((Rime.gaussianSample (v, 1) (w, 1) X).getD 0)| ≤ B := by
    rcases q : Rime.gaussianSample (v, 1) (w, 1) X with _ | x
    · simpa using h0
    · show |if h : _ then _ else _| ≤ B
      split
      exacts [e ▸ sample_le hv hw q .., by simpa using h0]
  have many {e : ℕ} (P : Sets ρ.N e → Prop) [DecidablePred P] (w : Sets ρ.N e → ℕ) (x : Sets ρ.N e → Pair) (W : ℕ) (B : ℤ) (h0 : 0 ≤ B) (hw : ∀ V, P V → w V ≤ W) (hx : ∀ V, |co j i (x V)| ≤ B) :
      |co j i (∑ V with P V, w V • x V)| ≤ ρ.N.choose e * (W * B) := by
    rw [map_sum]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (W * B) fun V hV => ?_).trans ?_)
    · rw [map_nsmul, nsmul_eq_mul, abs_mul, Nat.abs_cast]
      exact mul_le_mul (by exact_mod_cast hw V (by simpa using hV)) (hx V) (abs_nonneg _) (by positivity)
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := card_le_univ (univ.filter P)
      rw [Fintype.card_finset_len, Fintype.card_fin] at this
      exact_mod_cast this
  have hp (V) : |co j i (k.draw.piece V)| ≤ max (bound (rampOf ρ).piece.1 1) (bound (rampOf ρ).piece.2 1) := by
    simp only [Keyed.draw, Keyed.piece, Keyed.sample]; exact one f1.1 f1.2.1 rfl t1 _
  have hn (G) : |co j i (k.draw.noise G)| ≤ max (bound (rampOf ρ).noise.1 1) (bound (rampOf ρ).noise.2 1) := by
    simp only [noise_eq, Keyed.noise, Keyed.sample]; exact one f2.1 f2.2.1 rfl t2 _
  refine ⟨(many _ _ _ (Ramp.scale ρ) _ t1 (fun _ _ => Nat.div_le_self ..) hp).trans_lt t3, ?_⟩
  have a := many (fun V => k.i ∉ V.1) (fun V => (rampOf ρ).weight ρ #(A \ V.1)) _ ((range 10).sup ((rampOf ρ).weight ρ)) _ t1
    (fun V hV => le_sup (f := (rampOf ρ).weight ρ) (mem_range.2 (by have := class_of k h A hA hi V hV; have := Rp.sizes_of ρ h; unfold classes at *; omega))) hp
  have b := many (fun G => k.i ∈ G.1) (fun G => (rampOf ρ).beta.getD (#(G.1 ∩ A) - 1) 0) _ (2 ^ 20) _ t2 (fun G _ => (betas ρ h _ (by
    have := card_le_card (inter_subset_left (s₁ := G.1) (s₂ := A)); have := Rp.sizes_of ρ h; have := G.2; omega)).le) hn
  refine ((abs_add_le _ _).trans ?_).trans_lt t4
  rw [abs_mul, Nat.abs_cast, Ramp.Draw.acc, map_add, abs_of_pos (a := (2 : ℤ) ^ 19) (by positivity)]
  have := (abs_add_le _ _).trans (add_le_add a b)
  push_cast at this ⊢
  gcongr

/-- The model's part has these share, rest and kappa. -/
theorem part_eq : (k.part A).share = (scaleOf ρ : Fq)⁻¹ • Common.modq (k.draw.share k.i A).1 ∧ Scores.scaledRest (scaleOf ρ) (k.part A) = k.draw.rest k.i A ∧
    (k.part A).kappa = Squares.shaped ρ (k.draw.rest k.i A) (scaleOf ρ) := by
  have sz := Rp.sizes_of ρ h
  obtain ⟨r1, r2, -⟩ := Ramp.Proof.rests ρ (rampOf ρ) (Ramp.program ρ (scaleOf ρ)) k.draw k.i A (List.mem_of_mem_take h) sz.2.2.2.1 hA hi
  have D : ((scaleOf ρ : ℤ) : ℝ) ≠ 0 := by
    have : 0 < Ramp.scale ρ := by omega
    unfold scaleOf; push_cast; positivity
  have e (p t) : (scaleOf ρ : ℝ) * (k.part A).rest p t = k.draw.rest k.i A p t := by
    rw [Keyed.part, (r2 p t).1]; unfold scaleOf at D ⊢; push_cast at D ⊢; exact mul_div_cancel₀ _ D
  refine ⟨r1.trans (by simp [scaleOf]), funext₂ fun p t => by rw [Scores.scaledRest, e, round_intCast], ?_⟩
  show Squares.shaped ρ (fun p t => ⌊(scaleOf ρ : ℝ) * (k.part A).rest p t⌋) _ = _
  simp only [e, Int.floor_intCast]

end Sto

end Refine.Pingo
