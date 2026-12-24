import ExactSeeds.Robust.Statement.Completes
import ExactSeeds.Witness.Runs
/-! # The robust form: valid profiles, sessions that fit them, and how online sets meet

Profiles with `3f + 1` holders are valid at the design's slots. The premises of the claims on honest runs can be met with two different
lists of preparers, with each size of the online set, and with attempts in two slots. Two online sets share an honest party under a valid
profile, and they need not with one holder more. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Common
open ExactSeeds.Robust.Completes (Fits Session)

/-- `3f + 1` holders at the design's slots. Kept parts are carried, and all messages are admitted. -/
abbrev holders (f : ℕ) : Profile := ⟨3 * f + 1, f, design, true, fun _ => True⟩
theorem holders_valid {f : ℕ} (h : f ≤ 84) : (holders f).Valid := ⟨rfl, by show 3 * f + 1 ≤ 255; omega⟩

/-- Witness: for 1, 2, 3, 4 and 8 corrupt holders borne, a valid profile exists at the design's slots, where the chance of an overflow
is below 1, and a corrupt set of full size exists. -/
theorem profiles_valid : ∀ f ∈ [1, 2, 3, 4, 8], ∃ (Γ : Profile) (C : Finset (Fin Γ.N)),
    Γ.Valid ∧ Γ.f = f ∧ Γ.σ = design ∧ Γ.σ.delta < 1 ∧ #C = Γ.f := fun f hf => by
  obtain ⟨C, -, hC⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (3 * f + 1)))) (n := f) (by simp; omega)
  refine ⟨holders f, C, holders_valid ?_, rfl, rfl, ExactSeeds.Proof.designDelta.2.trans_lt (by norm_num), hC⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  omega
/-- Witness: a profile is valid for 84 corrupt holders borne and for no more. -/
theorem profiles_largest : (holders 84).Valid ∧ ∀ Γ : Profile, Γ.Valid → Γ.f ≤ 84 :=
  ⟨holders_valid le_rfl, fun Γ h => by have := h.holders; have := h.small; omega⟩
/-- Witness: a short key exists. -/
theorem short_key : ∃ s : Pair, size s.1 ≤ 4 ∧ size s.2 ≤ 4 :=
  ⟨0, by simp [size], by simp [size]⟩

section Sessions
variable (ρ : Rule) (z : ρ.Z) {s : Pair} (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (m : Bytes)
include z hs
/-- Witness: under each valid profile that admits the message, a session with `k ≥ 1` attempts and as many gates fits for each size
of the online set from `2f + 1` to `3f + 1`, with `f` corrupt parties, all of them online. -/
theorem fits_each_size {Γ : Profile} (h : Γ.Valid) (hm : Γ.admits m) {T k : ℕ} (lo : 2 * Γ.f + 1 ≤ T) (hi : T ≤ 3 * Γ.f + 1)
    (hk : 0 < k) : ∃ (C : Finset (Fin Γ.N)) (x : Session Γ ρ), Fits C k s x k k ∧ x.msg = m ∧ #x.O = T ∧ #C = Γ.f ∧ C ⊆ x.O := by
  obtain ⟨O, -, hO⟩ := exists_subset_card_eq (s := (univ : Finset (Fin Γ.N))) (n := T) (by simpa [h.holders] using hi)
  obtain ⟨C, hC, c⟩ := exists_subset_card_eq (s := O) (n := Γ.f) (by omega)
  exact ⟨C, ⟨univ, univ, O, m, z, z, 0, 0, 0⟩, ⟨h, hm, c.le, ⟨hO ▸ lo, subset_univ _, subset_univ _⟩,
    fun _ _ => ⟨le_rfl, by simp⟩, hs, ⟨hk, le_rfl⟩, rfl⟩, rfl, hO, c, hC⟩
/-- Witness: among seven holders with two corrupt, a session fits with five online parties, two lists of preparers of which neither
lies in the other, and two attempts in two different slots. The first gate lies in the slot of the second attempt. Each slot has as
many gates as attempts. -/
theorem fits_two_lists : ∃ (C : Finset (Fin (holders 2).N)) (x : Session (holders 2) ρ), Fits C 2 s x 2 2 ∧ x.msg = m ∧ #C = 2 ∧
    #x.O = 5 ∧ ¬ x.prep ⊆ x.prep' ∧ ¬ x.prep' ⊆ x.prep ∧ x.slot 0 ≠ x.slot 1 ∧ x.gateSlot 0 = x.slot 1 ∧
    ∀ t, #{i ∈ range 2 | x.slot i = t} ≤ #{i ∈ range 2 | x.gateSlot i = t} :=
  ⟨({0, 1} : Finset (Fin 7)), ⟨({0, 1, 2, 3, 4, 5} : Finset (Fin 7)), ({0, 1, 2, 3, 4, 6} : Finset (Fin 7)),
    ({0, 1, 2, 3, 4} : Finset (Fin 7)), m, z, z, 0, fun i => if i = 0 then 0 else (1 : Fin 3), fun i => if i = 0 then 1 else (0 : Fin 3)⟩,
    ⟨holders_valid (by decide), trivial, by decide, by dsimp only; decide, fun _ _ => ⟨le_rfl, by simp⟩, hs, by decide,
      by dsimp only; decide⟩, rfl, by decide, by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
    by dsimp only; decide, by dsimp only; decide, fun t => by
      have e (u v : Fin 3) : #{i ∈ range 2 | (if i = 0 then u else v) = t} = (if u = t then 1 else 0) + if v = t then 1 else 0 := by
        rw [card_filter, sum_range_succ, sum_range_one]; rfl
      convert ((e 0 1).trans ((add_comm ..).trans (e 1 0).symm)).le⟩
/-- Witness: among 25 holders with eight corrupt, a session on one attempt fits with 17 online parties and with all 25. The request
of the second takes the short schedule, and that of the first does not. -/
theorem fits_short_and_long : ∃ (C C' : Finset (Fin (holders 8).N)) (x x' : Session (holders 8) ρ),
    Fits C 1 s x 1 1 ∧ #C = 8 ∧ #x.O = 17 ∧ (x.request 1 1).short = false ∧
    Fits C' 1 s x' 1 1 ∧ #C' = 8 ∧ #x'.O = 25 ∧ (x'.request 1 1).short = true := by
  obtain ⟨C, x, a, -, o, c, -⟩ := fits_each_size ρ z hs [] (Γ := holders 8) (holders_valid (by decide)) trivial (T := 17) le_rfl
    (by decide) Nat.one_pos
  obtain ⟨C', x', a', -, o', c', -⟩ := fits_each_size ρ z hs [] (Γ := holders 8) (holders_valid (by decide)) trivial (T := 25)
    (by decide) le_rfl Nat.one_pos
  exact ⟨C, C', x, x', a, c, o, by simp [Request.short, Request.full, Session.request, o], a', c', o',
    by simp [Request.short, Request.full, Session.request, o']⟩
end Sessions

/-! ## How online sets meet -/

/-- Under a valid profile, two sets of `2f + 1` or more holders share `f + 1` holders, and so an honest one. -/
theorem online_sets_meet {Γ : Profile} (h : Γ.Valid) {C O O' : Finset (Fin Γ.N)} (hC : #C ≤ Γ.f) (hO : 2 * Γ.f + 1 ≤ #O)
    (hO' : 2 * Γ.f + 1 ≤ #O') : Γ.f + 1 ≤ #(O ∩ O') ∧ ∃ j ∈ O, j ∈ O' ∧ j ∉ C := by
  have := h.holders
  have := card_union_add_card_inter O O'
  have : #(O ∪ O') ≤ Γ.N := by simpa using card_le_univ (O ∪ O')
  obtain ⟨j, hj, hj'⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := O ∩ O') (by omega)
  exact ⟨by omega, j, (mem_inter.1 hj).1, (mem_inter.1 hj).2, hj'⟩
/-- Control: with `3f + 2` holders or more, two sets of `2f + 1` holders may share only the members of a set of at most `f`. -/
theorem online_sets_apart {N f : ℕ} (h : 3 * f + 2 ≤ N) :
    ∃ C O O' : Finset (Fin N), #C ≤ f ∧ #O = 2 * f + 1 ∧ #O' = 2 * f + 1 ∧ ∀ j ∈ O, j ∈ O' → j ∈ C := by
  obtain ⟨_, O, O', C, -, -, -, a, b, c, d⟩ := ExactSeeds.Witness.online_sets_apart (N := N) (f := f) (M := 3 * f + 2)
    (T := 2 * f + 1) (by omega) h (by omega)
  exact ⟨C, O, O', c, a, b, d⟩
end ExactSeeds.Robust.Witness
