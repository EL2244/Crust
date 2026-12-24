import LargeTables.Proof.Join.Blank.Collect

/-! # The reply to a list is taken -/
noncomputable section
namespace LargeTables.Run.Blank.Case
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over

theorem shown_eq (c : Case) : shownKey c.key = some c.key.pub := if_pos c.test
theorem matrix_eq (c : Case) : c.B.matrix = c.S.matrix := by simp only [blank, Over.star, c.shown_eq]; rfl
variable {c : Case} {μ b : Sums} {u v : Right c.F} (h : c.Pair' μ b u v)
include h
theorem Pair'.taken (j a y) : (c.taken c.S j a y u.1).1 = (c.taken c.B j a y v.1).1 ∧ Homes (c.taken c.S j a y u.1).2 (c.taken c.B j a y v.1).2 ∧
    (∀ i, (c.taken c.S j a y u.1).2.stage i = .idle → u.1.1.stage i = .idle) ∧ (Early u.1.1 → Early (c.taken c.S j a y u.1).2) := by
  have same : (none : Option c.F.Sent) = none ∧ Homes u.1.1 v.1.1 ∧ (∀ i, u.1.1.stage i = .idle → u.1.1.stage i = .idle) ∧
      (Early u.1.1 → Early u.1.1) := ⟨rfl, h.alike.homes, fun _ e => e, fun e => e⟩
  have stop : (none : Option c.F.Sent) = none ∧ Homes (u.1.1.at j .stopped) (v.1.1.at j .stopped) ∧
      (∀ i, (u.1.1.at j .stopped).stage i = .idle → u.1.1.stage i = .idle) ∧ (Early u.1.1 → Early (u.1.1.at j .stopped)) :=
    ⟨rfl, h.alike.homes.at rfl, idle_at (by simp), fun e => e.at (by simp) (by simp)⟩
  have st := h.alike.homes.stage j
  have ku := h.left.2.stage j
  have kv := h.right.2.stage j
  unfold Case.taken
  cases hu : u.1.1.stage j <;> cases hv : v.1.1.stage j <;> simp only [hu, hv, bare, reduceCtorEq, Stage.listed.injEq] at st ku kv <;> try exact same
  rename_i l o₁ o₂ own l' o₁' o₂' own'
  obtain ⟨rfl, -, -, rfl⟩ := st
  obtain ⟨dl, p₁, rfl, -, -, ku⟩ := ku
  obtain ⟨-, -, rfl, -, -, kv⟩ := kv
  have late (n₁ : l.number ≠ 1) : ¬ Early u.1.1 := fun e => by
    rw [if_neg n₁] at ku
    obtain ⟨g, z, e₂, -⟩ := ku
    simpa [e₂] using (e.2 j).1 _ _ _ _ hu
  have fs := (h.alike.firsts _ (p₁.passed h.left.1)).1
  simp only
  split_ifs with bad n₁ top n₂ ps n₃
  · exact stop
  · exact stop
  · exact ⟨rfl, h.alike.homes.at rfl, idle_at (by simp), fun e => e.at (by simp) (by simp)⟩
  · have hs : Homes { u.1.1 with seeded := True } { v.1.1 with seeded := True } :=
      ⟨h.alike.homes.salts, h.alike.homes.runs, rfl, h.alike.homes.split, h.alike.homes.book, h.alike.homes.desk, h.alike.homes.stage⟩
    exact ⟨by simp only [listing, fs.third j], hs.at (by simp only [bare, fs.third j]), idle_at (h := { u.1.1 with seeded := True }) (by simp),
      fun e => absurd e (late n₁)⟩
  · exact stop
  · rw [if_neg n₁] at ku kv
    obtain ⟨g, z, e₂, -, p₂, rfl, -, -, -, sd, -⟩ := ku
    obtain ⟨g', z', e₂', -, -, rfl, -⟩ := kv
    obtain rfl : g' = g := Option.some.inj (e₂'.symm.trans e₂)
    have pass := p₂.passed h.left.1
    have e : c.S.last u.1 (u.1.2.outs j g') j = c.B.last v.1 (v.1.2.outs j g') j := by
      simp only [Over.star, blank, hv, c.shown_eq, e₂, Option.map_some, Option.getD_some]
      exact h.fourth pass ((h.made dl).2 (sd (by omega)) _ _ _ pass) j
    exact ⟨by simp only [listing, e], h.alike.homes.at (by simp only [bare, e]), idle_at (by simp), fun e => absurd e (late n₁)⟩
  · have hm := h.alike.homes
    refine ⟨rfl, ⟨hm.salts, hm.runs, hm.seeded, ?_, ?_, fun e => by simp [Over.storedAt] at e, (hm.at (x := .stored (some l.first)) rfl).stage⟩,
      idle_at (x := .stored (some l.first)) (by simp), fun e => absurd e (late n₁)⟩
    · simp only [Over.storedAt, hm.split, hm.book, c.matrix_eq]
    · simp only [Over.storedAt, hm.book, c.matrix_eq]

end LargeTables.Run.Blank.Case
