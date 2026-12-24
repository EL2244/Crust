import Refine.MoulinMajorityFull.Proof.PlanMap
import Refine.MoulinMajorityFull.Proof.PlanNoteSteps
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Plan
open Classical Aeneas Aeneas.Std Finset moulin_majority_full
variable {G : Setup} {ρ n t : ℕ} {σ : ℕ → Party G}

theorem edge_inj {p q : U8 × U8} (hp : p.1.val < p.2.val) (hq : q.1.val < q.2.val) (e : edge p = edge q) : p = q := by
  have h1 : p.1.val ∈ edge q := e ▸ mem_edge.2 (.inl rfl)
  have h2 : p.2.val ∈ edge q := e ▸ mem_edge.2 (.inr rfl)
  rw [mem_edge] at h1 h2
  exact Prod.ext (UScalar.eq_of_val_eq (by omega)) (UScalar.eq_of_val_eq (by omega))
theorem meet_pos {l : List (U8 × U8)} {s : U8} (h : 0 < meet l s) : ∃ p ∈ l, p.1 = s ∨ p.2 = s := by
  simpa using List.countP_pos_iff.1 h
theorem Newly.indexed {P names L} (h : Newly P names (n + 1) L) : Indexed n L := fun s hs => by
  have := (h.2 s).1 hs; omega
theorem Newly.nodup {P names i L} (h : Newly P names i L) (hd : P.identified.val.Nodup) : (P.identified.val ++ L).Nodup :=
  List.nodup_append.2 ⟨hd, List.Nodup.of_map _ (h.1.imp ne_of_lt), fun a ha b hb e => ((h.2 b).1 hb).2.2.2 (e ▸ ha)⟩
theorem Newly.few {P names L} (h : Newly P names (n + 1) L) (hp : Plain n P.pairs.val) {s : U8} (hs : s ∉ P.identified.val ++ L) :
    meet P.pairs.val s ≤ P.f.val := by
  by_contra x
  obtain ⟨p, h1, h2⟩ := meet_pos (l := P.pairs.val) (s := s) (by omega)
  have := hp p h1
  rw [List.mem_append, not_or, h.2] at hs
  exact hs.2 ⟨by rcases h2 with rfl | rfl <;> omega, by rcases h2 with rfl | rfl <;> omega, .inr (by omega), hs.1⟩

namespace Committee
variable (R : Committee G ρ n t σ)
include R
theorem joined_up {l new : List (U8 × U8)} (h : Plain n l) (hd : l.Nodup) (hn : Two n new) :
    (pairsOf σ new).foldl (fun l e => if e ∈ l then l else l ++ [e]) (pairsOf σ l) = pairsOf σ (joined l new) := by
  induction new using List.reverseRecOn with
  | nil => rfl
  | append_singleton new p ih =>
    have hn' : Two n new := fun q hq => hn q (List.mem_append_left _ hq)
    have hj := (joined_sound h hd hn').1
    have hp := hn.low (p := p) (by simp)
    have hp' : Plain n [lowFirst p] := fun q hq => List.mem_singleton.1 hq ▸ hp
    have e1 : pairsOf σ [p] = [(edge (lowFirst p)).image σ] := by rw [edge_lowFirst, pairsOf_eq]; rfl
    have e2 : (edge (lowFirst p)).image σ ∈ pairsOf σ (joined l new) ↔ lowFirst p ∈ joined l new := by
      rw [pairsOf_eq]
      refine ⟨fun x => ?_, fun x => List.mem_map.2 ⟨_, x, rfl⟩⟩
      obtain ⟨q, hq, e⟩ := List.mem_map.1 x
      rwa [← edge_inj (hj q hq).2.1 hp.2.1 (R.image_inj (hj.edge_subset hq) (hp'.edge_subset (by simp)) e)]
    rw [pairsOf_append, List.foldl_append, ih hn', e1, joined_snoc, List.foldl_cons, List.foldl_nil]
    simp only [e2]
    split_ifs
    · rfl
    · rw [pairsOf_append, pairsOf_eq [_]]; rfl
theorem count_up {l : List (U8 × U8)} (h : Plain n l) {s : U8} (hs : s.val ∈ Icc 1 n) :
    (pairsOf σ l).countP (σ s.val ∈ ·) = meet l s := by
  rw [pairsOf_eq, List.countP_map]
  refine List.countP_congr fun p hp => ?_
  simp only [Function.comp, decide_eq_true_eq, R.mem_image (h.edge_subset hp) hs, mem_edge]
  exact or_congr ⟨fun e => UScalar.eq_of_val_eq e.symm, fun e => e ▸ rfl⟩ ⟨fun e => UScalar.eq_of_val_eq e.symm, fun e => e ▸ rfl⟩
theorem named_up {P : plan.Plan} {names L : List U8} (h : Newly P names (n + 1) L) (hf : P.f.val = G.f ρ) (hp : Plain n P.pairs.val)
    (hn : Indexed n names) (hd : Indexed n P.identified.val) :
    ((partiesOf σ names ++ ((G.members ρ).sort (· ≤ ·)).filter fun i => G.f ρ < (pairsOf σ P.pairs.val).countP (i ∈ ·)).toFinset \
      (partiesOf σ P.identified.val).toFinset).sort (· ≤ ·) = partiesOf σ L := by
  have hL := h.indexed
  have e : (nums L).toFinset.sort (· ≤ ·) = nums L :=
    (List.toFinset_sort (· ≤ ·) (h.1.imp ne_of_lt)).2 (h.1.imp le_of_lt)
  rw [partiesOf_eq L, ← e, ← R.sort_image hL.nums_subset, ← partiesOf_toFinset]
  congr 1
  ext i
  simp only [mem_sdiff, List.mem_toFinset, List.mem_append, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨x | ⟨-, y⟩, z⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 x
      have := hn s hs
      exact List.mem_map_of_mem ((h.2 s).2 ⟨this.1, by omega, .inl hs, fun w => z (List.mem_map_of_mem w)⟩)
    · obtain ⟨s, this, rfl⟩ : ∃ s : U8, (1 ≤ s.val ∧ s.val ≤ n) ∧ i = σ s.val := by
        obtain ⟨e, he, m⟩ := List.countP_pos_iff.1 (Nat.zero_lt_of_lt y)
        obtain ⟨p, hp', rfl⟩ := List.mem_map.1 he
        have := hp p hp'
        rcases mem_insert.1 (of_decide_eq_true m) with rfl | m
        exacts [⟨p.1, by omega, rfl⟩, ⟨p.2, by omega, mem_singleton.1 m⟩]
      rw [R.count_up hp (mem_Icc.2 this), ← hf] at y
      exact List.mem_map_of_mem ((h.2 s).2 ⟨this.1, by omega, .inr y, fun w => z (List.mem_map_of_mem w)⟩)
  · intro x
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 x
    obtain ⟨-, -, h3, h4⟩ := (h.2 s).1 hs
    refine ⟨h3.imp List.mem_map_of_mem fun y => ⟨(mem_sort _).2 (R.mem_on (hL.mem hs)), ?_⟩, mt (R.mem_partiesOf hd (hL.mem hs)).1 h4⟩
    rwa [R.count_up hp (hL.mem hs), ← hf]
theorem unlisted_up {l m : List U8} (hl : Indexed n l) (hm : Indexed n m) :
    (partiesOf σ l).filter (· ∉ partiesOf σ m) = partiesOf σ (l.filter (· ∉ m)) := by
  rw [show partiesOf σ l = l.map fun s => σ s.val from rfl, List.filter_map, show ∀ l, partiesOf σ l = l.map fun s => σ s.val from fun _ => rfl]
  congr 1
  exact List.filter_congr fun s hs => by
    simp only [Function.comp]; exact decide_eq_decide.2 (R.mem_partiesOf hm (hl.mem hs)).not
end Committee
end Refine.MoulinMajorityFull.Plan
