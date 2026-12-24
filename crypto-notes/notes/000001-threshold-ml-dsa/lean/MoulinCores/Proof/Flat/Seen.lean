import MoulinCores.Proof.Gauss

/-! # What the rules keep true of the record -/
noncomputable section
namespace MoulinCores
open Common Function Classical
open Finset hiding image
variable {p : Profile} {N : Counts} {s : Seen p}

/-- Facts on plans and entries that each allowed call keeps. -/
structure Seen.Orderly (s : Seen p) : Prop where
  fresh : ∀ a, s.plans a = none → s.entered a = ∅ ∧ s.moves a = 0
  sized : ∀ a π, s.plans a = some π →
    s.covers π.nonce ≠ none ∧ p.sure ≤ #π.honest ∧ #π.honest ≤ 256 ∧ ∑ j ∈ π.honest, π.split.unit j = 1
  sub : ∀ a, s.entered a ⊆ (s.plan a).honest
  turned : ∀ a, s.turn a ≠ none → s.plans a ≠ none ∧ s.entered a = (s.plan a).honest
  settled : ∀ a ∈ s.settled, s.turn a ≠ none
  agreed : ∀ a, s.agreed a ≠ none → a ∈ s.settled
  finite : {a | s.plans a ≠ none}.Finite

theorem Seen.plan_of {a : Name} {π : Plan p} (h : s.plans a = some π) : s.plan a = π := by simp [Seen.plan, h]
theorem Seen.plans_eq {a : Name} (h : s.plans a ≠ none) : s.plans a = some (s.plan a) := by
  obtain ⟨π, e⟩ := Option.ne_none_iff_exists'.1 h
  rw [Seen.plan_of e, e]
theorem Seen.plans_of_mem {a : Name} {j : p.Party} (h : j ∈ (s.plan a).honest) : s.plans a ≠ none := fun e => by
  simp [Seen.plan, e] at h
theorem Seen.orderly_start : ({} : Seen p).Orderly :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ h => by simp at h, fun _ => empty_subset _, fun _ h => absurd rfl h, fun _ h => h.elim,
    fun _ h => absurd rfl h, by simp⟩

theorem Seen.Orderly.note (o : s.Orderly) (x : Ask p) (h : s.Allows N x) (r : x.Reply) : (s.note x r).Orderly := by
  cases x with
  | key | check | kit | block | spoilBlock | spoilDither | top | low | mask | verdict => exact ⟨o.1, o.2, o.3, o.4, o.5, o.6, o.7⟩
  | nonce n known =>
    refine ⟨o.1, fun a π e => ⟨?_, (o.2 a π e).2⟩, o.3, o.4, o.5, o.6, o.7⟩
    by_cases c : π.nonce = n
    · simp [Seen.note, c]
    · simpa [Seen.note, c] using (o.2 a π e).1
  | start a π =>
    obtain ⟨h0, -, h1, -, h2⟩ := h
    have pl (b) (c : b ≠ a) : (s.note (.start a π) r).plan b = s.plan b := by simp [Seen.note, Seen.plan, c]
    have ps (b) (c : b ≠ a) : (s.note (.start a π) r).plans b = s.plans b := by simp [Seen.note, c]
    have pa : (s.note (.start a π) r).plans a = some π := by simp [Seen.note]
    refine ⟨fun b e => ?_, fun b π' e => ?_, fun b => ?_, fun b e => ?_, o.5, o.6, ?_⟩
    · by_cases c : b = a
      · rw [c, pa] at e; cases e
      · exact o.1 b (ps b c ▸ e)
    · by_cases c : b = a
      · rw [c, pa] at e; cases e; exact ⟨h1, h2⟩
      · exact o.2 b π' (ps b c ▸ e)
    · by_cases c : b = a
      · subst c; show s.entered b ⊆ _; rw [(o.1 b h0).1]; exact empty_subset _
      · exact pl b c ▸ o.3 b
    · have c : b ≠ a := fun c => (o.4 b e).1 (c ▸ h0)
      exact pl b c ▸ ps b c ▸ o.4 b e
    · refine (o.7.insert a).subset fun b e => ?_
      by_cases c : b = a
      · exact .inl c
      · exact .inr (show s.plans b ≠ none from ps b c ▸ e)
  | enter a j R u =>
    obtain ⟨h0, h1⟩ := h
    have en (b) (c : b ≠ a) : (s.note (.enter a j R u) r).entered b = s.entered b := by simp [Seen.note, c]
    refine ⟨fun b e => ?_, o.2, fun b => ?_, fun b e => ?_, o.5, o.6, o.7⟩
    · have c : b ≠ a := fun c => Seen.plans_of_mem h0 (c ▸ e)
      simpa [Seen.note, c] using o.1 b e
    · by_cases c : b = a
      · subst c; simpa [Seen.note, Seen.plan, insert_subset_iff] using And.intro h0 (o.3 b)
      · exact en b c ▸ o.3 b
    · have c : b ≠ a := fun c => h1 (c ▸ (o.4 b e).2 ▸ c ▸ h0)
      exact en b c ▸ o.4 b e
  | round a J υ v =>
    refine ⟨o.1, o.2, o.3, fun b e => ?_, fun b e => ?_, o.6, o.7⟩
    · by_cases c : b = a
      · subst c; exact ⟨h.1, h.2.1⟩
      · exact o.4 b (by simpa [Seen.note, c] using e)
    · by_cases c : b = a
      · simp [Seen.note, c]
      · simpa [Seen.note, c] using o.5 b e
  | settle a msg =>
    exact ⟨o.1, o.2, o.3, o.4, fun b e => e.elim (fun c => c ▸ h.1.1) (o.5 b), fun b e => .inr (o.6 b e), o.7⟩
  | truth a v =>
    simp only [Seen.note]
    split_ifs
    · refine ⟨o.1, o.2, o.3, o.4, o.5, fun b e => ?_, o.7⟩
      by_cases c : b = a
      · exact c ▸ h.1.1
      · exact o.6 b (by simpa [c] using e)
    · exact o

end MoulinCores
