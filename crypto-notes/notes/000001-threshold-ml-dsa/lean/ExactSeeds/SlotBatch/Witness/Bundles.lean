import SeedEngine.Witness.ProgramBundled
/-! # Bundles that are filled slot by slot

The kept and open places of one kind, round and slot are counted in a fixed order. They fill the lanes of a first bundle, then of a
second, and so on. So a round has as many bundles of a kind as its fullest slot needs, and each value reads back. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness
open Finset Function Classical
open SeedEngine

/-- Names for bundles by kind, round and index, and for each kind its lanes with the ways in and back. -/
structure Lanes (G : Setting) where
  lanes : G.S → ℕ
  pos : ∀ s, 0 < lanes s
  name : G.S → ℕ → ℕ → Option G.Bundle
  apart : ∀ {s r i s' r' i' b}, name s r i = some b → name s' r' i' = some b → s = s' ∧ r = r' ∧ i = i'
  way : (s : G.S) → (b : G.Bundle) → ℕ → (G.kind s).Pack (G.carrier b)
  back : (s : G.S) → (b : G.Bundle) → ℕ → (G.carrier b).T →+ (G.kind s).V
  reads : ∀ s r i b, name s r i = some b → ∀ c < lanes s, ∀ c' < lanes s, ∀ v,
    back s b c ((way s b c').map ((G.kind s).up v)) = if c = c' then v else 0

namespace Lanes
variable {G : Setting} [G.Chosen] (L : Lanes G) (P : G.Program)
/-- The kept and open places with the kind, round and slot of `p`. -/
def mates (p : G.Place) : Finset G.Place :=
  {p' | P.Checked p' ∧ G.sort p' = G.sort p ∧ P.round p' = P.round p ∧ P.maskSlot p' = P.maskSlot p}
/-- The number of those that come before `p`. -/
def rank (p : G.Place) : ℕ := #{p' ∈ mates P p | Fintype.equivFin _ p' < Fintype.equivFin _ p}
def bundle (p : G.Place) : Option G.Bundle :=
  if P.Checked p then L.name (G.sort p) (P.round p) (rank P p / L.lanes (G.sort p)) else none
def pack (p : G.Place) (b : G.Bundle) : (G.kind (G.sort p)).Pack (G.carrier b) := L.way _ b (rank P p % L.lanes (G.sort p))
def value (p : G.Place) (b : G.Bundle) (y : (G.carrier b).T) : (G.kind (G.sort p)).V := L.back _ b (rank P p % L.lanes (G.sort p)) y

variable {L P} {p p' : G.Place} {b : G.Bundle}
theorem mem_mates : p' ∈ mates P p ↔ P.Checked p' ∧ G.sort p' = G.sort p ∧ P.round p' = P.round p ∧ P.maskSlot p' = P.maskSlot p :=
  mem_filter.trans (and_iff_right (mem_univ _))
/-- A place has a rank below the number of places of its kind, round and slot. -/
theorem rank_lt (h : P.Checked p) : rank P p < #(mates P p) :=
  card_lt_card ⟨filter_subset _ _, fun s => lt_irrefl _ (mem_filter.1 (s (mem_mates.2 ⟨h, rfl, rfl, rfl⟩))).2⟩
theorem rank_mono (h : p' ∈ mates P p) (lt : Fintype.equivFin _ p' < Fintype.equivFin _ p) : rank P p' < rank P p := by
  obtain ⟨c, a, b, d⟩ := mem_mates.1 h
  have e : mates P p' = mates P p := Finset.ext fun x => by simp only [mem_mates, a, b, d]
  rw [rank, rank, e]
  exact card_lt_card ⟨fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans lt⟩,
    fun s => lt_irrefl _ (mem_filter.1 (s (mem_filter.2 ⟨h, lt⟩))).2⟩
theorem rank_inj (c : P.Checked p) (h : p' ∈ mates P p) (e : rank P p' = rank P p) : p' = p := by
  obtain ⟨-, a, b, d⟩ := mem_mates.1 h
  rcases lt_trichotomy (Fintype.equivFin _ p') (Fintype.equivFin _ p) with l | l | l
  exacts [absurd e (rank_mono h l).ne, (Fintype.equivFin _).injective l,
    absurd e (rank_mono (mem_mates.2 ⟨c, a.symm, b.symm, d.symm⟩) l).ne']
theorem bundle_some (h : L.bundle P p = some b) :
    P.Checked p ∧ L.name (G.sort p) (P.round p) (rank P p / L.lanes (G.sort p)) = some b := Option.ite_none_right_eq_some.1 h

variable {P' : G.Program} (hb : P'.bundle = L.bundle P)
include hb
/-- The places of a bundle have one round. -/
theorem round_eq (hr : P'.round = P.round) (h : P'.bundle p = some b) : P'.round p = P'.when (.bundle b) :=
  SeedEngine.Witness.round_bundle h fun p' h' => by
    rw [hb] at h h'
    rw [hr]
    exact (L.apart (bundle_some h').2 (bundle_some h).2).2.1
/-- **Each packed value reads back.** -/
theorem value_joined (hp : P'.pack = L.pack P) (hs : P'.maskSlot = P.maskSlot) (h : P'.bundle p = some b) (τ : G.Replies) :
    L.value P p b (P'.joined b (fun x => (G.kind _).up (τ x)) (P'.maskSlot p)) = τ p := by
  have other {s s' : G.S} (e : s' = s) {r i} (n : L.name s r i = some b) {c c'} (l : c < L.lanes s) (l' : c' < L.lanes s') (ne : c ≠ c')
      (v) : L.back s b c ((L.way s' b c').map ((G.kind s').up v)) = 0 := by
    subst e
    exact (L.reads _ _ _ _ n c l c' l' v).trans (if_neg ne)
  have own := bundle_some (hb ▸ h)
  rw [value, Setting.Program.joined, map_sum, sum_eq_single_of_mem p (mem_filter.2 ⟨mem_univ _, h, rfl⟩) fun x hx ne => ?_, hp]
  · exact (L.reads _ _ _ _ own.2 _ (Nat.mod_lt _ (L.pos _)) _ (Nat.mod_lt _ (L.pos _)) _).trans (if_pos rfl)
  · obtain ⟨k, t⟩ := (mem_filter.1 hx).2
    have its := bundle_some (hb ▸ k)
    obtain ⟨e, r, i⟩ := L.apart its.2 own.2
    rw [hp]
    refine other e own.2 (Nat.mod_lt _ (L.pos _)) (Nat.mod_lt _ (L.pos _)) (fun m => ne (rank_inj own.1
      (mem_mates.2 ⟨its.1, e, r, hs ▸ t⟩) ?_)) _
    rw [e] at i m
    rw [← Nat.div_add_mod (rank P x) (L.lanes (G.sort p)), i, ← m, Nat.div_add_mod]
end Lanes
end ExactSeeds.SlotBatch.Witness
