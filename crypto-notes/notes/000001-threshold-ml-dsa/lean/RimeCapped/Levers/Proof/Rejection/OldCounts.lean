import RimeCapped.Levers.Proof.Rejection.Claims
/-! # Counts of inputs and of attempts that may still meet an aim -/
noncomputable section
namespace RimeCapped.Levers.Reject.Old
open Classical Finset Function Real Common Levers.Row RimeCapped.Reject
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat} {g : Seed → Out} {x : Pair} {H : Type}

/-- 1 for an attempt that may still meet an aim. -/
def waits : Option (Rec ρ × H) → ℕ
  | some (⟨_, _, _, _, .drawn⟩, _) | some (⟨_, _, _, _, .kept ..⟩, _) => 1
  | _ => 0
/-- The attempts that are not yet drawn, and this one if it waits. -/
def rest (t : Shared ρ) (u : Option (Rec ρ × H)) : ℕ := ρ.Qa - t.books.att + waits u
theorem aimAt_cases (t : Shared ρ) (v : Rec ρ) (aim : Option (Core.Aim ρ)) (o : Vec 6 Fq) (I : ρ.Places) (k : ρ.Index) (r : Vec 6 ℤ) (d : Deal ρ) :
    let z := aimAt g x t v aim o I k r d
    z.1.books = t.books ∧ z.1.met.length ≤ t.met.length + ρ.G ∧ (z.2 = none ∨ ∃ w y c, z.2 = some { v with stage := .aimed I w y c }) ∧
      (z.1.old → t.old ∨ ∃ a ∈ aim, ∃ n, inputs a.mu I (place a o I k r) n ∈ t.met) := by
  simp only [aimAt]
  generalize h : Option.filter _ aim = b
  rcases b with _ | a
  · exact ⟨rfl, Nat.le_add_right .., .inl rfl, .inl⟩
  · have ha : a ∈ aim := (Option.filter_eq_some_iff.1 h).1
    have l (y : Fin ρ.G → Bytes) : (List.ofFn y ++ t.met).length ≤ t.met.length + ρ.G := by simp [add_comm]
    simp only [Option.elim_some]
    split_ifs with c
    · exact ⟨rfl, Nat.le_add_right .., .inl rfl, fun _ => .inr ⟨a, ha, c⟩⟩
    generalize picked _ _ _ _ _ _ = z
    rcases z with _ | z
    · exact ⟨rfl, l _, .inl rfl, .inl⟩
    simp only [Option.elim_some]
    split_ifs
    · exact ⟨rfl, l _, .inl rfl, .inl⟩
    · exact ⟨rfl, l _, .inr ⟨_, _, _, rfl⟩, .inl⟩
/-- The call reveals a kept attempt. -/
def Aims (c : Core.Call ρ) (u : Option (Rec ρ × H)) : Prop :=
  ∃ j aim ℓ base keys l e I h, c = .reveal j aim ∧ u = some (⟨ℓ, base, keys, l, .kept e I⟩, h)
theorem step_counts (E : Engine ρ) (c : Core.Call ρ) (t : Shared ρ) (u : Option (Rec ρ × E.H)) : ∀ r ∈ (step κ A g x E c t u).support,
    rest r.2.1 r.2.2 ≤ rest t u ∧ r.2.1.met.length + ρ.G * rest r.2.1 r.2.2 ≤ t.met.length + ρ.G * rest t u + c.isHash.toNat ∧
      (Aims c u ∨ (r.2.1.old → t.old)) := by
  intro r hr
  have same (h : r.2 = (t, u)) : rest r.2.1 r.2.2 ≤ rest t u ∧ r.2.1.met.length + ρ.G * rest r.2.1 r.2.2 ≤ t.met.length + ρ.G * rest t u + c.isHash.toNat ∧
      (Aims c u ∨ (r.2.1.old → t.old)) := by rw [h]; exact ⟨le_rfl, Nat.le_add_right _ _, .inr id⟩
  have calm (h : rest r.2.1 r.2.2 ≤ rest t u) (hm : r.2.1.met = t.met) (ho : r.2.1.old = t.old) :
      rest r.2.1 r.2.2 ≤ rest t u ∧ r.2.1.met.length + ρ.G * rest r.2.1 r.2.2 ≤ t.met.length + ρ.G * rest t u + c.isHash.toNat ∧
      (Aims c u ∨ (r.2.1.old → t.old)) := ⟨h, by have := Nat.mul_le_mul_left ρ.G h; rw [hm]; omega, .inr ho.mp⟩
  rcases c with y | other | _ | _ | ⟨ℓ, base⟩ | ⟨j, e⟩ | ⟨j, aim⟩ | j | j | ℓ
  · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨le_rfl, by simp [rest, Core.Call.isHash]; omega, .inr id⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    split_ifs at calm ⊢ <;> exact calm le_rfl rfl rfl
  · exact same (congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 hr))
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    split_ifs at calm ⊢ <;> exact calm le_rfl rfl rfl
  · simp only [step] at hr
    split_ifs at hr with c
    · obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨keys, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
      have := c.2.1
      exact calm (by simp only [rest, waits, Shared.pay, Books.drawn]; omega) rfl rfl
    · exact same (congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 hr))
  · simp only [step] at hr
    split at hr
    · rename_i ℓ base keys l h
      rcases hp : offer base.offsets (l + base.low) keys e with _ | I <;> rw [hp] at hr
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
        exact calm (by simp [rest, waits]) rfl rfl
      · obtain ⟨⟨b, h'⟩, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact calm (by cases b <;> simp [rest, waits, Shared.pay]) rfl rfl
    · exact same (congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 hr))
  · simp only [step] at hr
    split at hr
    · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact calm (by simp [rest, waits]) rfl rfl
    · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact calm (by simp [rest, waits]) rfl rfl
    · rename_i ℓ base keys l e I h
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨a1, a2, a3, -⟩ := aimAt_cases (g := g) (x := x) t ⟨ℓ, base, keys, l, .kept e I⟩ aim e I v.1 v.2.1 v.2.2.1
      refine and_assoc.1 ⟨?_, .inl ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩⟩
      simp only [rest, a1]
      rcases a3 with a3 | ⟨w, y, c, a3⟩ <;> simp only [a3, Option.map_none, Option.map_some, waits, add_zero, mul_add, mul_one] <;> omega
    · exact same (congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 hr))
  · simp only [step] at hr
    split at hr
    · split_ifs at hr
      · obtain ⟨_ | v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr <;> exact calm le_rfl rfl rfl
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
        exact calm le_rfl rfl rfl
    · exact same (congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 hr))
  · simp only [step] at hr
    split at hr
    · split_ifs at hr
      · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact calm le_rfl rfl rfl
      · exact same (congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 hr))
    · exact same (congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 hr))
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact calm le_rfl rfl rfl
end RimeCapped.Levers.Reject.Old
