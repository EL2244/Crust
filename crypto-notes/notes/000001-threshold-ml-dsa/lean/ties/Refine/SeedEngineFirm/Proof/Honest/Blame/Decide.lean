import Refine.SeedEngineFirm.Proof.Honest.Blame.Base
/-! # The decision on an account -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Blame
open Aeneas Aeneas.Std Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof.Fit
open Refine.SeedEngineFirm.Honest.Fit
open Common (Bytes)

theorem decisionSpares : DecisionSpares := fun t A j rings answers y h hj sub hy fit => by
  set said := fun l : ℕ => (answers.find? (·.1 = l)).map fun a => if a.2.length = eachBytes rings then eachOf rings a.2 else none with hsaid
  have honest (l) (hl : l ∈ members A) (ne : l ≠ j) : ∀ v ∈ said l, v = some (y l) := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hv
    rw [if_pos (hy l hl ne a ha).1, (hy l hl ne a ha).2]
  let part (p : Option (List Vec) → Prop) := ∑ l ∈ range t.n.val with l ≠ j ∧ ∃ v ∈ said l, p v, 2 ^ l
  have bits (p l) : (part p).testBit l ↔ l < t.n.val ∧ l ≠ j ∧ ∃ v ∈ said l, p v := by rw [testBit_sum, mem_filter, mem_range]
  have out (p) : (part p).testBit j = false := Bool.eq_false_iff.2 fun c => ((bits p j).1 c).2.1 rfl
  let bad := part (· = none)
  let H := part (·.isSome) + 2 ^ j
  have inH (l) : H.testBit l ↔ l < t.n.val ∧ (l = j ∨ ∃ v ∈ said l, v.isSome) := by
    rw [show H = _ from add_two_pow (out _), Nat.testBit_or, Bool.or_eq_true, bits, Nat.testBit_two_pow, decide_eq_true_eq]
    exact ⟨fun o => o.elim (fun a => ⟨a.1, .inr a.2.2⟩) fun a => ⟨a ▸ hj, .inl a.symm⟩, fun ⟨a, o⟩ =>
      if c : l = j then .inr c.symm else .inl ⟨a, c, o.resolve_left c⟩⟩
  have hH : H < 2 ^ t.n.val := lt_of_bits fun l c => ((inH l).1 c).1
  have jH : j ∈ members H := (bit_iff h.1 hj).2 ((inH j).2 ⟨hj, .inl rfl⟩)
  have good : Disjoint (members bad) (members A) := disjoint_left.2 fun l c m => by
    obtain ⟨-, ne, v, hv, rfl⟩ := (bits (· = none) l).1 (mem_members.1 c).2
    cases honest l m ne _ hv
  have badj : bad.testBit j = false := out _
  let z (i l : ℕ) : Vec := if l = j then .zero rings[i]! 1 else ((said l).join.getD [])[i]!
  have ez (i) : ∀ l ∈ members H, l ∈ members A ∨ l = j → z i l = if l = j then .zero rings[i]! 1 else (y l)[i]! := fun l m o => by
    by_cases c : l = j
    · simp only [z, if_pos c]
    · obtain ⟨v, hv, -⟩ := ((inH l).1 (mem_members.1 m).2).2.resolve_left c
      simp only [z, if_neg c, show said l = some (some (y l)) from honest l (o.resolve_right c) c v hv ▸ hv, Option.join_some, Option.getD_some]
  have ok {i} (hi : i < rings.length) := account_ring (sub.subset (at_mem hi))
  have e : decided t j rings answers = ((List.range rings.length).mapM fun i => agreed t rings[i]! 1 H (z i)).elim (none, bad)
    fun l => (some (!(l.foldl (fun U S => U ||| (H - S)) 0).testBit j), bad ||| l.foldl (fun U S => U ||| (H - S)) 0) := rfl
  simp only [e]
  cases c : (List.range rings.length).mapM fun i => agreed t rings[i]! 1 H (z i) with
  | none =>
    refine ⟨good, nofun, fun many => absurd (mapM_isSome fun i hi => ?_) (by rw [c]; nofun)⟩
    have hi := List.mem_range.1 hi
    refine exists_agreed ⟨h.1, hH, ok hi, one_lt_cap⟩ (fit i hi) (fun l m => ez i l (mem_inter.1 m).1 (.inl (mem_inter.1 m).2)) (few_of h hH)
      (many.trans_le (card_le_card fun l m => ?_))
    obtain ⟨m, o⟩ := mem_filter.1 m
    have lt := members_lt h.2.2.1 m
    refine mem_inter.2 ⟨(bit_iff h.1 lt).2 ((inH l).2 ⟨lt, ?_⟩), m⟩
    by_cases k : l = j
    · exact .inl k
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (o.resolve_left k)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (show (said a.1).isSome by simpa [hsaid] using ⟨a.2, ha⟩)
    exact .inr ⟨v, hv, by rw [honest _ m k v hv]; rfl⟩
  | some L =>
    obtain ⟨len, at'⟩ := mapM_at c
    rw [List.length_range] at len at'
    have each {i} (hi : i < rings.length) := spares h (viewed_ok (ok hi).1 (ok hi).2) hH jH (fit i hi) (ez i)
      (show L[i]! ∈ _ by simpa [hi] using at' i hi)
    have off (l) : (L.foldl (fun U S => U ||| (H - S)) 0).testBit l ↔ ∃ i < rings.length, (H - L[i]!).testBit l := by
      rw [testBit_fold, Nat.zero_testBit, Bool.false_eq_true, false_or]
      refine ⟨fun ⟨S, m, b⟩ => ?_, fun ⟨i, hi, b⟩ => ⟨_, at_mem (len ▸ hi), b⟩⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
      exact ⟨i, len ▸ hi, by rwa [getElem!_pos L i hi]⟩
    refine ⟨?_, ?_, fun _ => rfl⟩
    · rw [Option.elim_some, members_or, disjoint_union_left]
      refine ⟨good, disjoint_left.2 fun l a m => ?_⟩
      obtain ⟨i, hi, b⟩ := (off l).1 (mem_members.1 a).2
      exact disjoint_left.1 (each hi).1 (mem_members.2 ⟨(mem_members.1 a).1, b⟩) m
    · intro b hb
      obtain rfl := Option.some.inj hb
      refine ⟨?_, by simp [badj]⟩
      rw [Bool.not_eq_true', ← Bool.not_eq_true, off, not_exists]
      exact forall_congr' fun i => by rw [not_and]; exact imp_congr_right fun hi => by rw [(each hi).2, not_not]

end Refine.SeedEngineFirm.Honest.Blame
