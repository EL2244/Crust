import Refine.Frazil.Proof.Honest.Team
import MoulinTables.Proof.KeyValues
/-! # The move of the key -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding pointP
open seed_engine.keys (Keys)
open Common (Bytes)
open Refine.Mldsa (read)
open Refine.SeedEngine.Large (P pointP)

/-- The piece of place i from the key of a stream. -/
def movingAt (aes : Cipher) (form : seed_engine.keys.Long) (i : ℕ) (κ : Bytes) : ℕ := number (read (longTape aes form κ) (4 * i) 4) % 2 ^ 26
theorem moving_eq (σ : Source) (i a : ℕ) : σ.moving i a = movingAt σ.aes σ.keys.terms.long i (pieceKey σ.keys σ.title a) := by
  simp only [Source.moving, Source.four, Source.tape, pieceTape, movingAt]
/-- The sets of f among n holders are no more than the subsets with f members. -/
theorem sets_length (n f : ℕ) (hn : n ≤ 32) : (sets n f 0).length ≤ n.choose f := by
  rw [← List.toFinset_card_of_nodup (sets_nodup ..), ← Finset.card_range n, ← Finset.card_powersetCard, Finset.card_range]
  refine Finset.card_le_card_of_injOn members (fun U hU => ?_) fun U hU V hV e => ?_
  · have hU := mem_sets.1 (List.mem_toFinset.1 hU)
    exact Finset.mem_powersetCard.2 ⟨fun j hj => Finset.mem_range.2 (member_lt hU.1 hj), hU.2.1⟩
  · have hU := (mem_sets.1 (List.mem_toFinset.1 hU)).1
    have hV := (mem_sets.1 (List.mem_toFinset.1 hV)).1
    refine Nat.eq_of_testBit_eq fun j => ?_
    by_cases c : j < 32
    · have := Finset.ext_iff.1 e j
      simp only [mem_members, c, true_and] at this
      exact Bool.eq_iff_iff.2 this
    · rw [Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow (hV.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]

variable {all : Keys} {k : ℕ → Keys} (h : Dealt all k) (aes : Cipher) (rid : Bytes) (i : ℕ)
include h
/-- The forms of the mask share the sum of its pieces, in each ring. -/
theorem mask_shares {R : Type} [CommRing R] {π : ℕ → R} {z : R} (hx : Apart π z all.terms.n.val) :
    Shares π z all.terms.f.val (2 ^ all.terms.n.val - 1) (fun j => (ofMove aes (k j) rid).form π z 0 fun a => (ofMove aes (k j) rid).moving i a)
      ((∑ a ∈ (ofMove aes all rid).giving 0, (ofMove aes all rid).moving i a : ℕ) : R) := by
  refine (form_shares aes (digest "frazil/move" rid) (fun κ => (movingAt aes all.terms.long i κ : R)) 0 h hx).congr (fun j hj => ?_) ?_
  · simp only [moving_eq, ofMove, (h.held j (members_all hj)).2.1]
  · simp only [moving_eq, ofMove, Source.total, Nat.cast_sum]

theorem opened_sum {p : profile.Profile} (row : Listed p) (fit : Serves all.terms p) (x : ℤ) (hx : |x| ≤ 4) :
    let r := ∑ a ∈ (ofMove aes all rid).giving 0, (ofMove aes all rid).moving i a
    MoulinTables.unwrapped (x + r) = x + r := by
  intro r
  set s := (ofMove aes all rid).giving 0
  have card : s.card ≤ Nat.choose 25 12 := by
    have a : s.card ≤ (sets all.terms.n.val all.terms.f.val 0).length := by
      rw [← h.sets, nats_length]
      exact (Finset.card_filter_le ..).trans (Finset.card_range _).le
    have b := sets_length all.terms.n.val all.terms.f.val (by rw [fit.1]; have := row.sizes; omega)
    have c := row.sets_le.2.1
    rw [fit.1, fit.2.1] at a b
    exact (a.trans (b.trans c)).trans (by decide)
  have e : ∑ U : Fin s.card, (ofMove aes all rid).moving i (s.equivFin.symm U).val = r := by
    rw [Equiv.sum_comp s.equivFin.symm (fun a : s => (ofMove aes all rid).moving i a.val), Finset.sum_coe_sort s]
  have := MoulinTables.keyMove s.card (fun U => (ofMove aes all rid).moving i (s.equivFin.symm U).val) x card
    (fun U => Nat.mod_lt _ (by norm_num)) hx
  simp only [← Nat.cast_sum, e] at this
  omega

omit h in
theorem moves_holds : Moves := by
  intro aes all k p rid i h row fit σ r
  have n : all.terms.n.val = p.n.val := by rw [fit.1]
  have f : all.terms.f.val = p.f.val := by rw [fit.2.1]
  have key : ∀ {R : Type} [CommRing R] {π : ℕ → R} {z : R}, Apart π z p.n.val →
      Shares π z p.f.val (everyone p) (fun j => (σ j).form π z 0 fun a => (σ j).moving i a) (r : R) := fun hx => by
    have := mask_shares h aes rid i (n ▸ hx)
    rwa [n, f] at this
  refine ⟨key (apartP row), fun x hx => ?_⟩
  intro e
  have he : e = x + r := opened_sum h aes rid i row fit x hx
  refine ⟨fun s hs => ((Shares.const _ _ _ _ (e : Fq)).sub (key (apartQ row (by have := row.lanes_le; omega)))).congr (fun _ _ => rfl) ?_,
    fun s hs w => ((Shares.const _ _ _ _ (e : GR (deg p) w)).sub (key (apartG row hs w))).congr (fun _ _ => rfl) ?_⟩ <;>
  · rw [he]; push_cast; ring

end Refine.Frazil.Honest
