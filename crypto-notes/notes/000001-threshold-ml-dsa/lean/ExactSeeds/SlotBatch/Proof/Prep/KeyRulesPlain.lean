import ExactSeeds.SlotBatch.Proof.Prep.KeyRulesBuilt
/-! # The program of key generation is plain -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Key.Rules
open Classical Finset Function KeyBatch Lines Key.Design
open SeedEngine (Setting)
open ExactSeeds.Prep (Ring)
open ExactSeeds.Prep.Key.Design (since through line)
open SeedEngine.Setting (Wire Program)
open SeedEngine.Setting.Program (Built)

variable {D : Design} (y : D.Order)

theorem stream_laid : (flat y).Laid (layout y) := by
  refine ⟨fun a b h h' => Prod.ext (Prod.ext_iff.1 h).1 (funext fun p => ?_), fun a m =>
    ⟨(a.1, fun p => if (flat y).Masked p then m p else a.2 p), Prod.ext rfl (funext fun p => ?_), fun p hp => if_pos hp⟩⟩
  · by_cases hp : (flat y).Masked p
    · exact h' p hp
    · exact (if_neg hp).symm.trans ((congrFun (Prod.ext_iff.1 h).2 p).trans (if_neg hp))
  · by_cases hp : (flat y).Masked p
    · exact (if_pos hp).trans (if_pos hp).symm
    · exact (if_neg hp).trans ((if_neg hp).trans (if_neg hp).symm)

/-- A value that a party knows reads the sources only. -/
theorem own_congr {α : Type} [AddCommMonoid α] (g : D.Src → α) {t t' : D.setting.Sets → Option D.setting.Stream}
    (h : ∀ U, (t U).map (layout y).src = (t' U).map (layout y).src) :
    ∑ U, ((t U).map fun a => g a.1).getD 0 = ∑ U, ((t' U).map fun a => g a.1).getD 0 := by
  refine sum_congr rfl fun U _ => ?_
  have e := congrArg (Option.map fun a : D.Src × D.Masks => g a.1) (h U)
  exact congrArg (·.getD 0) (((Option.map_map ..).symm.trans e).trans (Option.map_map ..))

theorem wiredAt (hT : D.times.Ok) (p : Place D.c D.g D.n D.ι D.Node) : (flat y).WiredAt (layout y) p := by
  obtain ⟨-, h₂, h₃, h₄, h₅, -⟩ := hT
  unfold Program.WiredAt
  cases p with
  | enter x =>
    by_cases h : D.since (.inl x) = none
    · simp only [role_unused y h]
    · simp only [role_enter y h]
      exact fun a b t t' ht => by dsimp only; rw [own_congr y (·.1 x.1) ht]
  | node x =>
    refine ⟨fun t ht => ?_, fun w hw => ?_⟩
    · obtain ⟨a, _, rfl⟩ := List.mem_map.1 ht
      have m (z) : Made y ((flat y).round · < D.round x) (fun _ => False) (bitWire y (D.round x) z) := .bitWire (fun _ h => h) z
      exact ⟨(m _).1, (m _).1, (m _).2.trans (m _).2.symm⟩
    · cases List.mem_singleton.1 hw
      exact (Made.bitWire (fun _ h => h) _).1
  | opens x =>
    refine ⟨nofun, fun w hw => ?_⟩
    cases List.mem_singleton.1 hw
    exact (Made.bitWire (fun _ h => h) _).1
  | square l =>
    refine ⟨fun t ht => ?_, nofun⟩
    cases List.mem_singleton.1 ht
    exact ⟨(Made.drawn l).1, (Made.drawn l).1, rfl⟩
  | cube l =>
    refine ⟨fun t ht => ?_, nofun⟩
    cases List.mem_singleton.1 ht
    exact ⟨(Made.drawn l).1, (Made.square (Nat.lt_succ_self 1)).1, rfl⟩
  | diff j =>
    refine ⟨nofun, fun w hw => ?_⟩
    rcases List.mem_pair.1 hw with rfl | rfl
    · exact (Made.combine (fun _ => (Nat.lt_succ_self 1).trans h₂) _ _).1
    · exact (Made.rows ..).1
  | seed i e =>
    refine ⟨nofun, fun w hw => ?_⟩
    cases List.mem_singleton.1 hw
    exact Built.family (P := flat y) (L := layout y) (k := D.base.bits) _ _ fun a : D.Src × D.Masks => one (a.1.2.2 i e)
  | image k =>
    refine ⟨nofun, fun w hw => ?_⟩
    cases List.mem_singleton.1 hw
    exact (Made.combine (fun _ => show 1 < D.times.seed + 1 by omega) _ _).1
  | againQ x =>
    by_cases a : D.again
    · simp only [role_againQ a x]
      refine ⟨nofun, fun w hw => ?_⟩
      cases List.mem_singleton.1 hw
      exact (Made.combine (fun _ => show 1 < if D.again then D.times.depth else 0 by rw [if_pos a]; omega) _ _).1
    · simp only [show (flat y).role (.againQ x) = .idle from if_neg a]
  | againP x =>
    by_cases a : D.again
    · simp only [role_againP a x]
      refine ⟨nofun, fun w hw => ?_⟩
      cases List.mem_singleton.1 hw
      exact (Made.rows ..).1
    · simp only [show (flat y).role (.againP x) = .idle from if_neg a]

theorem mem_numbers {j} {x : Col D.n D.ι} : x ∈ (flat y).numbers j ↔ D.Used x ∧ y.dealer x.2.2 = j :=
  mem_filter.trans (and_iff_right (mem_univ _))
theorem mem_dealers {j} : j ∈ (flat y).dealers ↔ ∃ x, D.Used x ∧ y.dealer x.2.2 = j :=
  mem_filter.trans (and_iff_right (mem_univ _))
theorem since_column {x : Col D.n D.ι} (h : D.Used x) {i : Fin 23} (hi : i.val < width x.1) :
    D.since (.inl (x, i)) = some (D.times.enter x.1) := if_pos ⟨h, hi⟩
theorem round_column {x : Col D.n D.ι} (h : D.Used x) {i : Fin 23} (hi : i.val < width x.1) :
    (flat y).round (.enter (x, i)) = D.times.enter x.1 := congrArg (·.getD 0) (since_column h hi)
theorem bit_column (j) (x : Col D.n D.ι) {i : Fin 23} (hi : i.val < width x.1) :
    (flat y).bit j x i = Design.kept (.enter (x, i)) (some j) := if_pos hi

/-- **The program is plain.** -/
theorem plain (hT : D.times.Ok) : (flat y).Plain (layout y) := by
  refine ⟨⟨stream_laid y, wiredAt y hT, fun c => c.elim, fun j _ x hx i => ?_, fun ι => (Made.side ι).1, fun s o u h => ?_,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun p ⟨S, φ, h⟩ => ?_⟩
  · obtain ⟨h, rfl⟩ := (mem_numbers y).1 hx
    by_cases hi : i.val < width x.1
    · rw [bit_column y _ x hi]
      refine (Made.enter (x := (x, i)) (by simp [since_column h hi]) ?_).1
      rw [round_column y h hi]
      exact Nat.lt_succ_of_le (hT.1 _).2.1
    · have : (flat y).bit (y.dealer x.2.2) x i = .public' D.base.base 0 := if_neg hi
      exact this ▸ (Made.public _ fun _ => rfl).1
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 h).2
    exact ⟨(Made.out hw).1, kind_exact s⟩
  · change role y p = _ at h
    cases p <;> simp only [role] at h <;> (try split_ifs at h) <;> cases h

end ExactSeeds.SlotBatch.Prep.Key.Rules
