import Refine.Pingo.Proof.Store.Base
import Pingo.Ramp.Statement.Table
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
namespace Rs
open Sto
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
theorem noise_eq (G) : k.draw.noise G = (k.noise G).getD 0 := by
  rw [Ramp.Draw.noise]; simp only [Keyed.draw, add_sub_cancel_right]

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
end Rs
end Refine.Pingo
