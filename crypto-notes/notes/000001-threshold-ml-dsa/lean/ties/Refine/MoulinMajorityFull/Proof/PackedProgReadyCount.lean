import Quantum.Proof.BaseServe
import Refine.MoulinMajorityFull.Proof.PackedProgIs
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
open Common MoulinMajority.Packed
open moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {mw ms : Prog} {c : moulin_majority_full.packed.program.Packed}

theorem place_twelve (b : Bool) : place t b 12 = place t b 11 := by
  simp [place, Finset.sum_range_succ, gives]

theorem flat_count (l : List Reveal) (κ : Kind) :
    ((flat l).filter fun x => x.1 = κ).length = ((l.filter fun s => s.kind = κ).map (·.covers.val.length)).sum := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [flat, List.flatMap_cons, List.filter_append, List.length_append] at ih ⊢
    rw [ih]
    by_cases hk : s.kind = κ
    · simp [hk, List.filter_map, Function.comp_def]
    · simp [hk, List.filter_map, Function.comp_def]

theorem placed_snd (p : ℕ) (l : List Reveal) : (placed p l).map (·.2) = l := by
  induction l generalizing p with
  | nil => rfl
  | cons s l ih => simp [placed, ih]

theorem range_filter_le (a n : ℕ) : ((List.range n).filter fun j => decide (a ≤ j)).length = n - a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : a ≤ n
    · simp [h]; omega
    · simp [h]; omega

theorem round_ties (r : Broadcast G) (e : ℕ) :
    ((opensIn t r e).filter fun x => x.1 = .Tie).length = if e = 11 then openedIn t 11 - 2 * attemptGroups t else 0 := by
  unfold opensIn
  rw [List.filter_map, List.length_map]
  by_cases he : e = 11
  · subst he
    rw [if_pos rfl, ← range_filter_le (2 * attemptGroups t) (openedIn t 11)]
    congr 1
    apply List.filter_congr
    intro j _
    by_cases hj : 2 * attemptGroups t ≤ j
    · simp [kindAt, hj]
    · simp only [Function.comp_def, kindAt, hj]
      split_ifs <;> simp_all
  · rw [if_neg he, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro j _
    simp only [Function.comp_def, kindAt]
    split_ifs <;> simp_all

theorem roundsTo_ties (r : Broadcast G) :
    ((roundsTo t r 12).filter fun x => x.1 = .Tie).length = 242 * attemptGroups t := by
  simp only [roundsTo, List.filter_flatMap, List.length_flatMap, round_ties]
  simp [List.range', openedIn, Packed.ahead, zeroed]

theorem Is.next_all (h : Is c t seat keeps V vq cov γ 12 mw ms) (hl : mw.count = mw.landed) :
    c.next.val = c.named.val.length := by
  have hle := h.named.1
  by_contra hne
  have hlt : c.next.val < c.named.val.length := lt_of_le_of_ne hle hne
  obtain ⟨e, he⟩ : ∃ e, c.named.val[c.next.val]? = some e := ⟨_, List.getElem?_eq_getElem hlt⟩
  have hmem : e ∈ c.named.val.drop c.next.val := by
    rw [List.mem_iff_getElem?]; exact ⟨0, by simpa using he⟩
  have h1 := h.named.2.2.2.2.1 e hmem
  have h2 := (h.inWide e (List.mem_of_mem_drop hmem)).2
  have h3 := (h.inWide e (List.mem_of_mem_drop hmem)).1
  have h4 := h.places
  omega

theorem Is.ties_all (h : Is c t seat keeps V vq cov γ 12 mw ms) (hnext : c.next.val = c.named.val.length) :
    c.ties.val = 242 * attemptGroups t := by
  have hn := h.boarded
  rw [h.ties, ← roundsTo_ties (γ 3), ← h.shows, flat_count]
  rw [hnext, List.take_length] at hn
  have e1 : (c.named.val.filter fun e => e.2.1.kind = .Tie).map (·.2.1.covers.val.length) =
      ((c.named.val.map fun e => (e.1.val, e.2.1)).filter fun p => p.2.kind = .Tie).map (·.2.covers.val.length) := by
    simp [List.filter_map, Function.comp_def]
  have e2 : (c.reveals.val.filter fun s => s.kind = .Tie) = ((placed 0 c.reveals.val).filter fun p => p.2.kind = .Tie).map (·.2) := by
    conv_lhs => rw [← placed_snd 0 c.reveals.val]
    rw [List.filter_map]; rfl
  rw [e1, hn, e2, List.map_map, List.filter_filter]
  congr 2
  apply List.filter_congr
  intro p _
  cases hk : p.2.kind <;> simp
end Refine.MoulinMajorityFull.Packed
