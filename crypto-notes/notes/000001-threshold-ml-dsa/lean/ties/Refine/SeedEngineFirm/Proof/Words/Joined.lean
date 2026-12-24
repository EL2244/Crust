import Refine.SeedEngineFirm.Proof.Sweep.Kit
import Refine.SeedEngineFirm.Statement.Words
/-! # The weights of words give the points of the model -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)

open _root_.SeedEngine (Sets Points)
open _root_.RobustTools (wordPoint wordPiece zeros room)

theorem sum_among {n U : ℕ} (hU : U < 2 ^ n) : ∑ u ∈ among n U, 2 ^ u.val = U := by
  have (k : ℕ) : ∑ u ∈ range k, (if U.testBit u then 2 ^ u else 0) = U % 2 ^ k := by
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih => rw [sum_range_succ, ih, Residue.mod_succ_bit]
  rw [among, sum_filter, Fin.sum_univ_eq_sum_range fun u => if U.testBit u then 2 ^ u else 0, this, Nat.mod_eq_of_lt hU]
theorem card_among {n U : ℕ} (hn : n ≤ 32) (hU : U < 2 ^ n) : (among n U).card = (members U).card := by rw [Rings.members_eq hn hU, card_map]
theorem among_and (n U V : ℕ) {_ : DecidableEq (Fin n)} : among n (U &&& V) = among n U ∩ among n V := by ext u; simp [among]
theorem wordsJoined : WordsJoined := by
  intro k hk R _ ρ π T h1 h2 h3 hx ha P hP a b hab r j l hl size
  have hn : k.terms.n.val ≤ 32 := by have := hk.1.valid.2.2.1; omega
  have mem {i} (hi : i ∈ range k.sets.val.length) : (nats k.sets.val)[i]! ∈ sets k.terms.n.val k.terms.f.val (2 ^ k.me.val) :=
    hk.2 ▸ get_of_all (fun _ h => h) (by simpa using hi)
  have bit {U} (hU : U < 2 ^ k.terms.n.val) : U &&& 2 ^ k.me.val = 0 ↔ l ∉ among k.terms.n.val U := by
    rw [and_eq_zero_iff (hU.trans_le (Nat.pow_le_pow_right (by omega) hn)), members_two_pow (by have := hk.1.me; omega), disjoint_singleton_right, ← hl]
    simp [mem_members, among, show l.val < 32 by omega]
  have σ : (univ.filter fun s : Fin k.terms.slots.val => a ≤ s.val ∧ s.val < a + b).map Fin.valEmbedding = Ico a (a + b) := by
    ext s
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨⟨s, by omega⟩, h, rfl⟩⟩
  rw [sum_filter, sum_product, wordPoint, Points.point]
  refine sum_bij (fun i hi => ⟨among _ (nats k.sets.val)[i]!, (card_among hn (mem_sets.1 (mem hi)).1).trans (mem_sets.1 (mem hi)).2.1⟩) (fun i hi => ?_)
    (fun i hi i' hi' e => ?_) (fun V hV => ?_) fun i hi => ?_
  · simpa using (bit (mem_sets.1 (mem hi)).1).1 (mem_sets.1 (mem hi)).2.2
  · have e := congrArg (fun V : Sets _ _ => ∑ u ∈ V.1, 2 ^ u.val) e
    simp only [sum_among (mem_sets.1 (mem hi)).1, sum_among (mem_sets.1 (mem hi')).1] at e
    have nd : (nats k.sets.val).Nodup := hk.2 ▸ (sets_sorted ..).imp ne_of_lt
    rw [getElem!_pos _ i (by simpa using hi), getElem!_pos _ i' (by simpa using hi')] at e
    exact nd.getElem_inj_iff.1 e
  · obtain ⟨U, hU, e⟩ := exists_members hn (s := V.1.map Fin.valEmbedding) fun a ha => by obtain ⟨b, -, rfl⟩ := mem_map.1 ha; exact mem_range.2 b.isLt
    have e' : among _ U = V.1 := map_injective _ ((Rings.members_eq hn hU).symm.trans e)
    have : U ∈ nats k.sets.val := hk.2 ▸ mem_sets.2 ⟨hU, by rw [e, card_map, V.2], (bit hU).2 (by simpa [e'] using hV)⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem this
    exact ⟨i, by simpa using hi, Subtype.ext ((congrArg _ (getElem!_pos _ i hi)).trans e')⟩
  · have key (U : ℕ) (hU : U < 2 ^ k.terms.n.val) (V : Sets (Fin k.terms.n.val) k.terms.f.val) (hV : V.1 = among _ U) :
        ∑ d ∈ range size, (if b + (members (U &&& P)).card + d < size then ρ (wordWeight k.terms P (a, b) j l U d) * r U d else 0) =
          wordPiece T (among _ P) (univ.filter fun s => a ≤ s.val ∧ s.val < a + b) (fun U i => r (∑ u ∈ U.1, 2 ^ u.val) i.val) j V *
            π.phi (π.x j) V.1 (π.x l) := by
      have hUP : U &&& P < 2 ^ k.terms.n.val := Nat.and_le_left.trans_lt hU
      have rm : room (among k.terms.n.val P) (univ.filter fun s : Fin k.terms.slots.val => a ≤ s.val ∧ s.val < a + b) (among k.terms.n.val U) =
          size - b - (members (U &&& P)).card := by
        rw [room, ← among_and, card_among hn hP, card_among hn hUP, ← card_map Fin.valEmbedding, σ]; simp [size]
      have : size ≤ k.terms.n.val := by simpa using card_le_card (members_subset hP)
      simp only [wordPiece, hV, zeros, Points.phi, rm, sum_among hU, ← among_and]
      rw [sum_filter, Fin.sum_univ_eq_sum_range fun d => if d < size - b - (members (U &&& P)).card then r U d * π.x j ^ d else 0, Fintype.card_fin,
        ← sum_subset (range_subset_range.2 this) fun d _ hd => if_neg (by simp at hd; omega), mul_sum, sum_mul]
      refine sum_congr rfl fun d _ => ?_
      by_cases c : b + (members (U &&& P)).card + d < size
      · rw [if_pos c, if_pos (by omega), wordWeight]
        simp only [(h1 _ _).1, h2, h3, (h1 _ _).2.1, (h1 _ 1).2.2, ← σ, Rings.members_eq hn hU, Rings.members_eq hn hUP, prod_map, Fin.valEmbedding_apply, ← hx, ← ha]
        ring
      · rw [if_neg c, if_neg (by omega)]; simp
    exact key _ (mem_sets.1 (mem hi)).1 _ rfl

end Refine.SeedEngineFirm.Proof.Pass
