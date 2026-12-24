import Gyre.Async.Proof.Model.Alg
import Gyre.Async.Proof.Model.OutputList

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Output

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

variable (c : Ctx K A P)

theorem isPoly_newChunk (s : Sid P A) (η : Shape) (vals : List (Step × List A)) (x : Wire → A) (k : ℕ) :
    IsPoly K s.d' (fun j => (c.newChunk s η vals x k j).1) := by
  simp only [Ctx.newChunk]
  refine (isPoly_const (R := K) _ _).add (isPoly_list_sum _
    (fun g (j : ℕ) => (j : A) ^ g * x (c.coefWire s η k g)) fun g hg => ?_)
  have hg' := List.mem_range'_1.1 hg
  have e : (fun j : ℕ => (j : A) ^ g * x (c.coefWire s η k g)) =
      fun j : ℕ => ((j : K) ^ g) • x (c.coefWire s η k g) := by
    funext j
    rw [Algebra.smul_def, map_pow, map_natCast]
  rw [e]
  exact Alg.isPoly_monomial (by omega) _

theorem newChunk_zero (s : Sid P A) (η : Shape) (vals : List (Step × List A)) (x : Wire → A) (k : ℕ) :
    (c.newChunk s η vals x k 0).1 = c.newVal s η vals x k := by
  simp only [Ctx.newChunk, Nat.cast_zero]
  rw [List.sum_eq_zero, add_zero]
  intro y hy
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
  have := List.mem_range'_1.1 hg
  rw [zero_pow (by omega), zero_mul]

theorem committeeOk_spec {r : Committee P} (h : c.committeeOk r = true) : r.ps.Nodup ∧ 1 ≤ r.f ∧ 2 * r.f + 1 ≤ r.t ∧
    r.t ≤ r.n ∧ 2 * r.n ≤ c.I.N ∧ (r.ps.filter c.cor).length ≤ r.f := by
  simp only [Ctx.committeeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2, h.1.2, h.2⟩

theorem d_lt_t {r : Committee P} (h : c.committeeOk r = true) : r.d < r.t := by
  obtain ⟨-, -, h1, -⟩ := committeeOk_spec c h
  unfold Committee.d Committee.a
  omega

theorem t_le_sub {r : Committee P} (h : c.committeeOk r = true) : r.t ≤ r.n - r.a := by
  obtain ⟨-, -, -, h1, -⟩ := committeeOk_spec c h
  unfold Committee.a
  omega

theorem party_spec {r : Committee P} {j : ℕ} {p : P} (h : r.party j = some p) :
    1 ≤ j ∧ ∃ hj : j - 1 < r.ps.length, r.ps[j - 1] = p := by
  unfold Committee.party at h
  by_cases h0 : j = 0
  · rw [if_pos h0] at h
    cases h
  rw [if_neg h0] at h
  exact ⟨by omega, List.getElem?_eq_some_iff.1 h⟩

theorem party_of_position {r : Committee P} {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ r.n) : ∃ p, r.party j = some p := by
  have hlt : j - 1 < r.ps.length := by unfold Committee.n at h2; omega
  exact ⟨r.ps[j - 1], by unfold Committee.party; rw [if_neg (by omega), List.getElem?_eq_getElem hlt]⟩

theorem party'_mem {s : Sid P A} {j : ℕ} {p : P} (h : s.party' j = some p) : j ∈ s.positions' := by
  obtain ⟨h1, h2, -⟩ := party_spec h
  exact List.mem_range'_1.2 ⟨h1, by unfold Sid.n' Committee.n; omega⟩

theorem party_inj {r : Committee P} (hn : r.ps.Nodup) {j j' : ℕ} {p : P} (h : r.party j = some p)
    (h' : r.party j' = some p) : j = j' := by
  obtain ⟨a0, a1, a2⟩ := party_spec h
  obtain ⟨b0, b1, b2⟩ := party_spec h'
  have := (List.Nodup.getElem_inj_iff hn).1 (a2.trans b2.symm)
  omega

theorem positionIn_of_party {r : Committee P} (hn : r.ps.Nodup) {j : ℕ} {p : P} (h : r.party j = some p) :
    positionIn r p = some j := by
  obtain ⟨a0, a1, a2⟩ := party_spec h
  have hp : p ∈ r.ps := a2 ▸ List.getElem_mem a1
  unfold positionIn
  rw [if_pos hp, ← a2, hn.idxOf_getElem]
  congr 1
  omega

theorem exists_honest {r : Committee P} (hr : c.committeeOk r = true) {js : List ℕ} (hposn : positionSet r.n js = true)
    (hlen : r.f < js.length) : ∃ j ∈ js, ∃ p, r.party j = some p ∧ c.cor p = false := by
  obtain ⟨hnd, -, -, -, -, hbad⟩ := committeeOk_spec c hr
  simp only [positionSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hposn
  obtain ⟨hsnd, hsin⟩ := hposn
  have hsome : ∀ j ∈ js, (r.party j).isSome = true := fun j hj => by
    obtain ⟨p, hp⟩ := party_of_position (hsin j hj).1 (hsin j hj).2
    rw [hp]
    rfl
  by_contra hcon
  have hall : ∀ q ∈ js.filterMap r.party, q ∈ r.ps.filter c.cor := fun q hq => by
    obtain ⟨j, hj, hjq⟩ := List.mem_filterMap.1 hq
    obtain ⟨-, h1, h2⟩ := party_spec hjq
    refine List.mem_filter.2 ⟨h2 ▸ List.getElem_mem h1, ?_⟩
    by_contra hc
    exact hcon ⟨j, hj, q, hjq, by simpa using hc⟩
  have hle := (List.subperm_of_subset
    (List.Nodup.filterMap (fun j j' q h1 h2 => party_inj hnd h1 h2) hsnd) hall).length_le
  rw [length_filterMap_of_isSome hsome] at hle
  omega

theorem exists_honest_ack {s : Sid P A} {acks : Acks A} (hr : c.committeeOk s.hd.target = true)
    (hposn : positionSet s.n' (acks.map (·.1)) = true) (hlen : s.n' - s.a' ≤ acks.length) :
    ∃ a ∈ acks, ∃ p, s.party' a.1 = some p ∧ c.cor p = false := by
  have h1 := t_le_sub c hr
  obtain ⟨-, -, h2, -⟩ := committeeOk_spec c hr
  obtain ⟨j, hj, p, hp, hc⟩ := exists_honest c hr hposn (by
    rw [List.length_map]
    unfold Sid.n' Sid.a' at hlen
    omega)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj
  exact ⟨a, ha, p, hp, hc⟩

theorem lookup_isSome {β : Type} {js : List (ℕ × β)} {k : ℕ} (hk : k ∈ js.map (·.1)) :
    (js.lookup k).isSome = true := by
  induction js with
  | nil => simp at hk
  | cons a rest ih =>
    obtain ⟨a1, a2⟩ := a
    simp only [List.lookup]
    split
    · rfl
    · rename_i hne
      simp only [List.map_cons, List.mem_cons] at hk
      rcases hk with rfl | hk
      · simp at hne
      · exact ih hk

theorem unacked_le {s : Sid P A} {acks : Acks A} (hset : positionSet s.n' (acks.map (·.1)) = true)
    (ht : s.n' - s.a' ≤ acks.length) : (unacked s acks).length ≤ s.a' := by
  simp only [positionSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hset
  obtain ⟨hnd, hr⟩ := hset
  have hsub : ∀ k ∈ acks.map (·.1), k ∈ s.positions'.filter fun j => !(acks.lookup j).isNone := by
    intro k hk
    have h12 := hr k hk
    refine List.mem_filter.2 ⟨List.mem_range'_1.2 ⟨h12.1, by omega⟩, ?_⟩
    have := lookup_isSome hk
    cases e : acks.lookup k with
    | none => rw [e] at this; cases this
    | some v => rfl
  have hle := (List.subperm_of_subset hnd hsub).length_le
  have e1 := List.length_eq_length_filter_add (l := s.positions') fun j => (acks.lookup j).isNone
  have e2 : s.positions'.length = s.n' := List.length_range' ..
  simp only [List.length_map] at hle
  unfold unacked
  omega

end Output

end Gyre.Async
