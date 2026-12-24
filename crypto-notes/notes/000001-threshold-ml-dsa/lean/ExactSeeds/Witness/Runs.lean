import ExactSeeds.Statement.Keys
import ExactSeeds.Proof.Delta
/-! # Valid profiles, and what their bounds give

Five profiles meet all bounds at the design's slots. The premises of the main theorem can be met together. Two online sets
share an honest party under a valid profile that does not fix them, and they need not once the bound on `2 T - M` is dropped. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common

/-! ## Rules for the senders that open a place of Low -/

/-- A place opens once all online parties have sent. -/
def byAll (N : ℕ) : Finset (Fin N) → Fin (6 * 256) → Finset (Fin N) → Prop := fun O _ P => O ⊆ P
/-- A place opens once any `n` online parties have sent, as a packed place does. -/
def byCount (N n : ℕ) : Finset (Fin N) → Fin (6 * 256) → Finset (Fin N) → Prop := fun O _ P => O ⊆ P ∨ n ≤ #P
/-- A place opens once the first `n` online parties have sent, as under a panel. -/
def byPanel (N n : ℕ) : Finset (Fin N) → Fin (6 * 256) → Finset (Fin N) → Prop :=
  fun O _ P => (O.toList.take n).toFinset ⊆ P
/-- The bound on the sets that open a place, as `Profile.Valid` asks it. -/
def OpensWell {N : ℕ} (f T : ℕ) (Opens : Finset (Fin N) → Fin (6 * 256) → Finset (Fin N) → Prop) : Prop :=
  ∀ O k, Opens O k O ∧ ∀ P ⊆ O, ∀ P' ⊆ O, #O = T → Opens O k P → Opens O k P' → f < #(P ∩ P')

theorem byAll_well {N f T : ℕ} (h : f < T) : OpensWell f T (byAll N) := fun _ _ =>
  ⟨Subset.rfl, fun _ _ _ _ c a b => h.trans_le (c ▸ card_le_card (subset_inter a b))⟩
theorem byCount_well {N f T n : ℕ} (hn : n ≤ T) (h : T + f < 2 * n) : OpensWell f T (byCount N n) := fun O _ => by
  refine ⟨.inl Subset.rfl, fun P hP P' hP' c a b => ?_⟩
  have big {X : Finset (Fin N)} (x : O ⊆ X ∨ n ≤ #X) : n ≤ #X := x.elim (fun x => (hn.trans c.ge).trans (card_le_card x)) id
  have := card_union_add_card_inter P P'
  have := card_le_card (union_subset hP hP')
  have := big a
  have := big b
  omega
theorem byPanel_well {N f T : ℕ} (h : f < T) : OpensWell f T (byPanel N (f + 1)) := fun O _ => by
  refine ⟨fun j hj => mem_toList.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj)), fun P _ P' _ c a b => ?_⟩
  have := card_le_card (subset_inter a b)
  rw [List.toFinset_card_of_nodup (O.nodup_toList.sublist (List.take_sublist ..)), List.length_take, length_toList] at this
  omega

/-! ## Five profiles -/

/-- Three holders, one of them corrupt, all online, two approvers, with carried parts. -/
def three : Profile := ⟨3, 1, 3, 3, 2, design, false, true, false, false, false, byAll 3⟩
/-- Seventeen holders, eight of them corrupt, all online and all approving. -/
def seventeen : Profile := ⟨17, 8, 17, 17, 17, design, false, true, false, false, false, byAll 17⟩
/-- Twenty-five preparers, eight of them corrupt, and a named online set of seventeen. -/
def named : Profile := ⟨25, 8, 25, 17, 9, design, true, true, false, false, false, byAll 25⟩
/-- Twenty-five online parties, eight of them corrupt, with the short schedule, a round of approval and the late mark of gates.
Any seventeen senders open a place of Low. -/
def short : Profile := ⟨25, 8, 25, 25, 9, design, true, true, true, true, true, byCount 25 17⟩
/-- The same, with a panel of nine senders for Low. -/
def panelled : Profile := ⟨25, 8, 25, 25, 9, design, true, true, true, true, true, byPanel 25 9⟩

/-- The profile with `(N, f, M, T) = (3, 1, 3, 3)` is valid. -/
theorem three_valid : three.Valid :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, byAll_well (by decide), by decide⟩
/-- The profile with `(N, f, M, T) = (17, 8, 17, 17)` is valid. -/
theorem seventeen_valid : seventeen.Valid :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, byAll_well (by decide), by decide⟩
/-- The profile with `(N, f, M, T) = (25, 8, 25, 17)` and a named online set is valid. -/
theorem named_valid : named.Valid :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, byAll_well (by decide), by decide⟩
/-- The profile with `(N, f, M, T) = (25, 8, 25, 25)`, the short schedule, approval and late gates is valid. -/
theorem short_valid : short.Valid :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, byCount_well (by decide) (by decide), by decide⟩
/-- It is also valid if a panel of nine opens Low. -/
theorem panelled_valid : panelled.Valid :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, byPanel_well (by decide), by decide⟩

/-- A rule for what the functionality leaves open: no coins, no places in idle slots, and the number 0. -/
def plainRule : Rule := ⟨Unit, Unit, fun _ _ => .pure (), fun _ _ _ _ => (none, none), fun _ _ _ _ _ => 0⟩
/-- The premises of the theorem for many keys can be met together: a valid profile at the design's slots, eight corrupt holders,
and a forger that generates a key. -/
theorem premises_met (H : Bytes → Out) (expandA : Rho → Mat) : ∃ (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N))
    (B : Keys.Forger (.plain H expandA) Γ ρ), Γ.Valid ∧ #C = Γ.f ∧ Γ.f = 8 ∧ Γ.σ.delta < 1 ∧ Keys.Generates _ Γ ρ B 1 ∧
    ¬ Keys.Generates _ Γ ρ B 0 := by
  obtain ⟨C, -, hC⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 8) (by simp)
  refine ⟨short, plainRule, C, .ask (.inr .generate) fun _ => .ret (0, [], ⟨[], 0, fun _ => false⟩), short_valid, hC, rfl,
    Proof.designDelta.2.trans_lt (by norm_num), ⟨le_rfl, fun _ => trivial⟩, fun h => Nat.not_succ_le_zero 0 h.1⟩

/-! ## What the bounds give -/

/-- Under a valid profile each online set holds more than `f` honest parties, each set of approvers holds one, and the low part
under a gate stays below `q`. -/
theorem valid_gives {Γ : Profile} (h : Γ.Valid) {C O S : Finset (Fin Γ.N)} (hC : #C ≤ Γ.f) (hO : #O = Γ.T)
    (hS : #S = Γ.approvers) : Γ.f < #(O \ C) ∧ (S \ C).Nonempty ∧ G - 197 + Γ.setting.B < q := by
  have := le_card_sdiff C O
  have := le_card_sdiff C S
  have := h.online; have := h.approvers; have := h.small
  refine ⟨by omega, card_pos.1 (by omega), ?_⟩
  simp only [Online.Setting.B, Profile.setting, G, q]
  push_cast; omega
/-- Under a valid profile that does not fix the online set, two online sets among the same preparers share an honest party. -/
theorem online_sets_meet {Γ : Profile} (h : Γ.Valid) (free : Γ.fixed = false) {prep O O' C : Finset (Fin Γ.N)}
    (hp : #prep = Γ.M) (a : O ⊆ prep) (a' : O' ⊆ prep) (hO : #O = Γ.T) (hO' : #O' = Γ.T) (hC : #C ≤ Γ.f) :
    ∃ j ∈ O, j ∈ O' ∧ j ∉ C := by
  have := h.meet.resolve_left (by simp [free])
  have := card_union_add_card_inter O O'
  have := card_le_card (union_subset a a')
  obtain ⟨j, hj, hj'⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := O ∩ O') (by omega)
  exact ⟨j, (mem_inter.1 hj).1, (mem_inter.1 hj).2, hj'⟩
/-- Control: with `2 T - M ≤ f` two online sets among the same preparers may share corrupt parties only. -/
theorem online_sets_apart {N f M T : ℕ} (hT : T ≤ M) (hM : M ≤ N) (h : 2 * T ≤ M + f) :
    ∃ prep O O' C : Finset (Fin N), #prep = M ∧ O ⊆ prep ∧ O' ⊆ prep ∧ #O = T ∧ #O' = T ∧ #C ≤ f ∧ ∀ j ∈ O, j ∈ O' → j ∈ C := by
  let I (a : ℕ) : Finset (Fin N) := {i | i.val < a}
  have card {a : ℕ} (ha : a ≤ N) : #(I a) = a := Proof.card_start ha
  have sub {a b : ℕ} (hab : a ≤ b) : I a ⊆ I b := fun i hi => by simp only [I, mem_filter, mem_univ, true_and] at hi ⊢; omega
  refine ⟨I M, I T, I M \ I (M - T), I T \ I (min T (M - T)), card hM, sub hT, sdiff_subset, card (by omega), ?_, ?_, fun j a b => ?_⟩
  · rw [card_sdiff_of_subset (sub (by omega)), card hM, card (by omega)]; omega
  · rw [card_sdiff_of_subset (sub (by omega)), card (by omega), card (by omega)]; omega
  · simp only [I, mem_sdiff, mem_filter, mem_univ, true_and] at a b ⊢; omega
end ExactSeeds.Witness
