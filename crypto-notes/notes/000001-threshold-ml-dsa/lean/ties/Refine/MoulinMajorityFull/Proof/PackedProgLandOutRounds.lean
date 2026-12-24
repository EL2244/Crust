import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.CircuitPure
import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.PackedProgReadyBoard
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
open Common MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem placed_le' : ∀ {p : ℕ} {l : List Reveal} {e : ℕ × Reveal}, e ∈ placed p l → p ≤ e.1
  | p, s :: l, e, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_rfl
    · have := placed_le' h; omega

theorem flat_placed_get : ∀ {p : ℕ} {l : List Reveal} {e : ℕ × Reveal},
    e ∈ placed p l → ∀ x (hx : x < e.2.covers.val.length),
      (flat l)[e.1 - p + x]? = some (e.2.kind, (e.2.covers.val[x]).val)
  | p, s :: l, e, h, x, hx => by
    rcases List.mem_cons.1 h with rfl | h
    · simp only [flat, List.flatMap_cons, Nat.sub_self, Nat.zero_add]
      rw [List.getElem?_append_left (by simpa using hx)]
      simp [hx]
    · have hle := placed_le' h
      have ih := flat_placed_get h x hx
      simp only [flat, List.flatMap_cons]
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map]
      rw [show e.1 - p + x - s.covers.val.length = e.1 - (p + s.covers.val.length) + x by omega]
      exact ih

theorem valuesTo_prefix (n : ℕ) (hn : n ≤ 12) : valuesTo t n <+: valuesTo t 12 := by
  unfold valuesTo
  have : List.range' 3 (n - 3) ++ List.range' (3 + (n - 3)) (12 - 3 - (n - 3)) = List.range' 3 (12 - 3) := by
    rw [List.range'_append_1]; congr 1; omega
  obtain ⟨l, hl⟩ : List.range' 3 (n - 3) <+: List.range' 3 (12 - 3) := ⟨_, this⟩
  rw [← hl, List.flatMap_append]
  exact List.prefix_append _ _

theorem roundsTo_get (r : Broadcast G) {n P : ℕ} (hn : n ≤ 12) (hP : P < placesTo t n) :
    (roundsTo t r n)[P]? = some (kindAt t r (roundAt t P).1 (roundAt t P).2, coverOf t r (roundAt t P).1 (roundAt t P).2) := by
  have hP12 : P < placesTo t 12 := lt_of_lt_of_le hP (placesTo_mono (t := t) hn)
  obtain ⟨h3, h11, hj, hpe⟩ := roundAt_spec (t := t) hP12
  have hv := valuesTo_get (t := t) h3 h11 hj
  rw [← hpe] at hv
  have hlen : P < (valuesTo t n).length := by rw [← placesTo_eq]; exact hP
  have hpre := valuesTo_prefix (t := t) n hn
  have hvn : (valuesTo t n)[P]? = some ((roundAt t P).1, (roundAt t P).2) := by
    rw [← hv]; obtain ⟨l, hl⟩ := hpre; rw [← hl, List.getElem?_append_left hlen]
  rw [roundsTo_eq, List.getElem?_map, hvn]
  rfl
variable {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp} {γ : ℕ → Broadcast G} {n : ℕ}
  {mw ms : Prog} {c : packed.program.Packed}

theorem Is.placedShow (I : Is c t seat keeps V vq cov γ n mw ms) {p : ℕ} {s : Reveal}
    (hp : (p, s) ∈ placed 0 c.reveals.val) (hpos : 0 < s.covers.val.length) :
    3 ≤ (roundAt t p).1 ∧ (roundAt t p).1 < n ∧ (roundAt t p).2 + s.covers.val.length ≤ openedIn t (roundAt t p).1 ∧
      ∀ x < s.covers.val.length, kindAt t (γ 3) (roundAt t p).1 ((roundAt t p).2 + x) = s.kind := by
  have hwi := I.within _ hp
  simp only at hwi
  have hlen : (roundsTo t (γ 3) n).length = placesTo t n := by
    rw [roundsTo_eq, List.length_map, ← placesTo_eq]
  have hget : ∀ x (hx : x < s.covers.val.length), (roundsTo t (γ 3) n)[p + x]? = some (s.kind, (s.covers.val[x]).val) := by
    intro x hx
    have := flat_placed_get hp x hx
    simp only [Nat.sub_zero] at this
    rwa [I.shows] at this
  have hlt0 : p < placesTo t n := by
    have := hget 0 hpos
    have : p + 0 < (roundsTo t (γ 3) n).length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at this; cases this
    omega
  have hn12 : n ≤ 12 := I.round.2.1
  obtain ⟨h3, h11, hj, hpe⟩ := roundAt_spec (t := t) (lt_of_lt_of_le hlt0 (placesTo_mono (t := t) hn12))
  have hfn : (roundAt t p).1 < n := by
    by_contra hc
    have := placesTo_mono (t := t) (show n ≤ (roundAt t p).1 by omega)
    omega
  refine ⟨h3, hfn, hwi, fun x hx => ?_⟩
  have hx' := hget x hx
  have hlt : p + x < placesTo t n := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hx'; cases hx'
  rw [roundsTo_get (γ 3) hn12 hlt] at hx'
  have hfa : roundAt t (p + x) = ((roundAt t p).1, (roundAt t p).2 + x) := by
    conv_lhs => rw [hpe]
    rw [Nat.add_assoc]
    exact roundAt_eq h3 h11 (by omega)
  rw [hfa] at hx'
  exact (Prod.mk.inj (Option.some.inj hx')).1

theorem Is.landedShow (I : Is c t seat keeps V vq cov γ n mw ms)
    {e : Usize × Reveal × packed.program.Ends} (he : e ∈ c.named.val.take c.next.val)
    (hpos : 0 < e.2.1.covers.val.length) :
    3 ≤ (roundAt t e.1.val).1 ∧ (roundAt t e.1.val).1 < n ∧
      (roundAt t e.1.val).2 + e.2.1.covers.val.length ≤ openedIn t (roundAt t e.1.val).1 ∧
      ∀ x < e.2.1.covers.val.length, kindAt t (γ 3) (roundAt t e.1.val).1 ((roundAt t e.1.val).2 + x) = e.2.1.kind := by
  have hb : (e.1.val, e.2.1) ∈ (placed 0 c.reveals.val).filter fun p => p.2.kind ∈ [.Square, .Mixed, .Nx, .Tie] := by
    rw [← I.boarded]; exact List.mem_map.2 ⟨e, he, rfl⟩
  have hp : (e.1.val, e.2.1) ∈ placed 0 c.reveals.val := (List.mem_filter.1 hb).1
  have hwi := I.within _ hp
  simp only at hwi
  have hlen : (roundsTo t (γ 3) n).length = placesTo t n := by
    rw [roundsTo_eq, List.length_map, ← placesTo_eq]
  have hget : ∀ x (hx : x < e.2.1.covers.val.length), (roundsTo t (γ 3) n)[e.1.val + x]? = some (e.2.1.kind, (e.2.1.covers.val[x]).val) := by
    intro x hx
    have := flat_placed_get hp x hx
    simp only [Nat.sub_zero] at this
    rwa [I.shows] at this
  have hlt0 : e.1.val < placesTo t n := by
    have := hget 0 hpos
    have : e.1.val + 0 < (roundsTo t (γ 3) n).length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at this; cases this
    omega
  have hn12 : n ≤ 12 := I.round.2.1
  obtain ⟨h3, h11, hj, hpe⟩ := roundAt_spec (t := t) (lt_of_lt_of_le hlt0 (placesTo_mono (t := t) hn12))
  have hfn : (roundAt t e.1.val).1 < n := by
    by_contra hc
    have := placesTo_mono (t := t) (show n ≤ (roundAt t e.1.val).1 by omega)
    omega
  refine ⟨h3, hfn, hwi, fun x hx => ?_⟩
  have hx' := hget x hx
  have hlt : e.1.val + x < placesTo t n := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hx'; cases hx'
  rw [roundsTo_get (γ 3) hn12 hlt] at hx'
  have hfa : roundAt t (e.1.val + x) = ((roundAt t e.1.val).1, (roundAt t e.1.val).2 + x) := by
    conv_lhs => rw [hpe]
    rw [Nat.add_assoc]
    exact roundAt_eq h3 h11 (by omega)
  rw [hfa] at hx'
  exact (Prod.mk.inj (Option.some.inj hx')).1
end Refine.MoulinMajorityFull.Packed
