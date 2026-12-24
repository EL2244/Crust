import Aggregate.Circuit.Statement.Fidelity.InnerEnd
import Aggregate.Outer.Proof.KeyLists.Form
import Aggregate.Outer.Proof.KeyLists.Top
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fields Aggregate.Iop.MessageClaim

open Classical Finset

namespace Aggregate.Iop.Fidelity.Shown.End

open Aggregate.Iop.KeyLists Aggregate.Iop.Fidelity.Ran Aggregate.Iop.Decode
open Aggregate.Iop.Fields (K E4)

theorem num_word {w : ℕ} (h : w < 2 ^ 64) : num (Fields.word w) = w := by
  have e : ∃ v < 2 ^ 64, Fields.word w = Fields.word v := ⟨w, h, rfl⟩
  rw [num, dif_pos e]
  exact (word_injOn h e.choose_spec.1 e.choose_spec.2).symm

theorem exists_word (k : K) : ∃ w < 2 ^ 64, k = Fields.word w := by
  obtain ⟨w, hw, e⟩ := word_bijOn.surjOn (Set.mem_univ k)
  exact ⟨w, hw, e.symm⟩

theorem sum_testBit (w : ℕ) : ∀ n, ∑ z ∈ range n, 2 ^ z * (if w.testBit z then 1 else 0) = w % 2 ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [sum_range_succ, sum_testBit w n, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ n) with h | h <;> simp [h]

theorem bits_num (k : K) : BitVec.ofNat 64 (num k) = bitsOfK k := by
  obtain ⟨w, hw, rfl⟩ := exists_word k
  rw [num_word hw, bitsOfK]
  refine congrArg (BitVec.ofNat 64) ?_
  have e : ∀ z : Fin 64, 2 ^ z.val * (bit β (Fields.word w) z).val =
      2 ^ z.val * (if w.testBit z then 1 else 0) := fun z => by
    rw [bit_word]; split_ifs <;> rfl
  rw [sum_congr rfl fun z _ => e z,
    Fin.sum_univ_eq_sum_range (fun z => 2 ^ z * (if w.testBit z then 1 else 0)) 64, sum_testBit,
    Nat.mod_eq_of_lt hw]

theorem indices_bitWords (c : Ran.Class) (s : Finset ℕ) (h6 : 6 ≤ c.pins.n)
    (hs : ∀ p ∈ s, p < 2 ^ c.pins.n) : c.indices (inK (bitWords s (2 ^ c.pins.n / 64))) = s := by
  have t := setBits_bitWords s h6 hs []
  rw [List.append_nil] at t
  refine Eq.trans ?_ t
  rw [Class.indices, Entries.setBits]
  refine filter_congr fun i _ => ?_
  rw [inK, getD_word, num_word (Fin.is_lt _), bit_word, Fin.val_ofNat]
  split_ifs with h
  · exact iff_of_true h rfl
  · exact iff_of_false h zero_ne_one

theorem texts_val (ρ : MsgList) (h : ∀ m ∈ ρ, m.length ≤ 207) : (texts ρ).map Subtype.val = ρ := by
  induction ρ with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    rw [texts, List.filterMap_cons, dif_pos ha]
    exact congrArg (a :: ·) (ih fun m hm => h m (by simp [hm]))

theorem msgOf_short (ρ : List sorts.Txt) (j : ℕ) :
    (msgOf (ρ.map Subtype.val) j).length ≤ 207 := by
  rw [msgOf, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ρ[if j < 16 then 0 else j - 16]? with
  | none => simp
  | some a => exact a.2

theorem plane_congr {L L' : ℕ → BitVec 64} {a b π u : ℕ} (h : ∀ x, x / 16 ∈ Icc a b → L x = L' x)
    (hπ : π / 4 ∈ Icc a b) (hu : u < 256) : plane L π u = plane L' π u := by
  rw [plane, plane, h _ (by rw [mem_Icc] at hπ ⊢; omega)]

theorem bits_congr {L L' : ℕ → BitVec 64} {a b π n u : ℕ} (h : ∀ x, x / 16 ∈ Icc a b → L x = L' x)
    (h1 : 4 * a ≤ π) (h2 : π + n ≤ 4 * b + 4) (hu : u < 256) :
    Decode.bits L π n u = Decode.bits L' π n u :=
  sum_congr rfl fun e he => by
    rw [plane_congr h (by rw [mem_range] at he; rw [mem_Icc]; omega) hu]

theorem phase_congr {cl cl' : ℕ → ℕ → BitVec 64} (v : ℕ → ℤ)
    (h1 : ∀ k < 16, ∀ x, x / 16 ∈ Icc 7 14 → cl k x = cl' k x)
    (h2 : ∀ k < 11, ∀ x, x / 16 ∈ Icc 20 24 → cl k x = cl' k x) {c : ℕ} (hc : Live c) :
    phase cl v c = phase cl' v c := by
  obtain ⟨c1, c2⟩ := hc
  have e : ∀ x < 4096, ofParts (fun k u => 2 ^ 14 * Y1 (cl k) u + RX * Z (cl k) 2 u) x =
      ofParts (fun k u => 2 ^ 14 * Y1 (cl' k) u + RX * Z (cl' k) 2 u) x := fun x hx => by
    have g := h1 (x % 16) (Nat.mod_lt _ (by norm_num))
    have hu : x / 16 < 256 := by omega
    simp only [ofParts, Y1, Z]
    rw [bits_congr g (by norm_num) (by norm_num) hu, plane_congr g (by simp) hu,
      bits_congr (π := 20 * 2) g (by norm_num) (by norm_num) hu,
      plane_congr (π := 20 * 2 + 19) g (by simp) hu]
  have g := h2 (c % 16) c2
  have hu : c / 16 < 256 := by omega
  refine congrArg₂ (· - ·) (congrArg (RX * ·) ?_) ?_
  · simp only [ofParts, Z]
    rw [bits_congr g (by norm_num) (by norm_num) hu, plane_congr g (by simp) hu]
  · refine sum_congr rfl fun x hx => ?_
    rw [mem_range] at hx
    split_ifs with hxc
    · rw [e _ (by omega)]
    · rw [e _ (by omega)]

theorem ok_congr {eA} {S : Shard} {l l' : Decode.InnerStmt} {ce : Trapdoor} (hb : l.bm = l'.bm)
    (hM : ∀ j ∈ l.bm, l.M j = l'.M j)
    (h1 : ∀ k < 16, ∀ x, x / 16 ∈ Icc 7 14 → l.clear k x = l'.clear k x)
    (h2 : ∀ k < 11, ∀ x, x / 16 ∈ Icc 20 24 → l.clear k x = l'.clear k x) :
    Decode.Ok eA S l ce → Decode.Ok eA S l' ce := by
  rintro ⟨d, a1, a2, a3, a4⟩
  refine ⟨d, a1, fun c hc => ?_, hb ▸ a3, fun j hj e => ?_⟩
  · rw [← hb, ← phase_congr ce.v h1 h2 hc]; exact a2 c hc
  · rw [← hb] at hj; rw [← hM j hj]; exact a4 j hj e

theorem el_words (u) (v : ℕ → ℕ) :
    Fold.el (unit u) embAlg ((List.range 4).map fun l => Fields.word (v l)) =
      of4 (v 0) (v 1) (v 2) (v 3) := by
  have y : ∀ i, embAlg ((unit u).O.y i) = Y ^ i := fun i => emb_yPow i
  rw [Fold.el, Transcript.elem, map_sum]
  simp only [map_mul, AlgHom.commutes, y, sum_range_succ, sum_range_zero, of4]
  simp [List.range_succ]

theorem entrySum_cast {E : Type} [Field E] {MU M MU' M' : ℕ} (h1 : MU = MU') (h2 : M = M')
    (es : List (Entry E)) (P : ℕ → E) :
    entrySum MU M es (fun k => P k) = entrySum MU' M' es (fun k => P k) := by
  subst h1 h2; rfl

theorem mt_congr {E : Type} [Field E] (ln k : ℕ) {t t' : ℕ → ℕ → ℕ → BitVec 64}
    (h : ∀ c < k, t c = t' c) : (mtEntries ln k t : List (Entry E)) = mtEntries ln k t' :=
  List.flatMap_congr fun c hc => by rw [h c (List.mem_range.1 hc)]

end Aggregate.Iop.Fidelity.Shown.End
