import LowerBounds.Aggregate.Salt.Witness
/-! # Two nested nodes with a perfect simulator

Over a finite field, the lower node sends `r₀` and answers `r₀ + G(r₀)`. The upper node proves this answer as
`r₁ + G(r₀, r₁) (r₀ + G(r₀))`. The root object has three field elements, and the verifier makes two calls. Oracle, root and
node object have one joint distribution in the honest and in the simulated world. -/
noncomputable section
namespace LowerBounds.Aggregate.Salt.Chain
open Classical Function Finset LowerBounds.Oracle Witness
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem prog1 {X Y : Type} (G : X → Y) (p : X) (c : Y) : programmed G [(p, c)] = update G p c := by
  funext x
  by_cases h : p = x
  · subst h; simp [programmed]
  · simp [programmed, h, update_of_ne (Ne.symm h)]

theorem bij {Ω : Type} {i : Fintype Ω} {Φ Ψ : Ω → Ω} (h : LeftInverse Ψ Φ) (E E' : Ω → Prop) (hE : ∀ z, E' z ↔ E (Φ z)) :
    Pr E' = Pr E := by
  rw [show E' = fun z => E (Φ z) from funext fun z => propext (hE z)]
  exact Pr_bij (Finite.injective_iff_bijective.1 h.injective) E

theorem or2 {Ω : Type} {i : Fintype Ω} {E A B : Ω → Prop} {a b : ℝ} (h : ∀ z, E z → A z ∨ B z) (ha : Pr A ≤ a) (hb : Pr B ≤ b) :
    Pr E ≤ a + b := (Pr_mono h).trans ((Pr_or _ _).trans (add_le_add ha hb))

variable (F : Type) [Field F] [Fintype F]

def ver2 (a : F × F × F) : Alg (F ⊕ F × F) F Bool :=
  .ask () (.inl a.1) fun c0 => .ask () (.inr (a.1, a.2.1)) fun c1 => .ret (decide (a.2.2 = a.2.1 + c1 * (a.1 + c0)))

def chain : Merge (F ⊕ F × F) F (F × F × F) 2 where
  Ω := Unit
  V := Unit
  R := F
  T := F × F × F
  Obj := (F × F) ⊕ (F × F × F)
  shown _ _ := ()
  obj u _ G r := if u = 0 then .inl (r 0, r 0 + G (.inl (r 0))) else
    .inr (r 0, r 1, r 1 + G (.inr (r 0, r 1)) * (r 0 + G (.inl (r 0))))
  root _ G r := (r 0, r 1, r 1 + G (.inr (r 0, r 1)) * (r 0 + G (.inl (r 0))))
  above _ _ G r o := o.elim (fun p => (p.1, r 1, r 1 + G (.inr (p.1, r 1)) * p.2)) id
  points o _ := {o.elim (fun p => .inl p.1) (fun a => .inr (a.1, a.2.1))}
  sim u _ G τ := if u = 0 then (.inl (τ.2.2 - τ.2.1, τ.2.2), [(.inl (τ.2.2 - τ.2.1), τ.2.1)]) else
    (.inr (τ.1, τ.2.2 - τ.2.1 * (τ.1 + G (.inl τ.1)), τ.2.2),
      [(.inr (τ.1, τ.2.2 - τ.2.1 * (τ.1 + G (.inl τ.1))), τ.2.1)])
  ver _ a := ver2 F a
  root_eq u ω G r := by by_cases h : u = 0 <;> simp [h]
  order u v h ω G r ρ := by
    obtain ⟨rfl, rfl⟩ : u = 0 ∧ v = 1 := by omega
    simp

abbrev C := Unit × (F ⊕ F × F → F) × (Fin 2 → F) × (F × F × F)

/-- Perfect two-sided simulation: oracle, root object and node object have one joint distribution in both worlds. -/
theorem perfect {i : Fintype (C F)} (u : Fin 2) (E : (F ⊕ F × F → F) → F × F × F → (F × F) ⊕ (F × F × F) → Prop) :
    (Pr fun z : C F => E (programmed z.2.1 ((chain F).simulated u z).2) ((chain F).forged u z) ((chain F).simulated u z).1) =
    (Pr fun z : C F => E z.2.1 ((chain F).root z.1 z.2.1 z.2.2.1) ((chain F).obj u z.1 z.2.1 z.2.2.1)) := by
  by_cases h : u = 0
  · subst h
    refine bij (Φ := fun z : C F => (z.1, update z.2.1 (.inl (z.2.2.2.2.2 - z.2.2.2.2.1)) z.2.2.2.2.1,
        update z.2.2.1 0 (z.2.2.2.2.2 - z.2.2.2.2.1), (z.2.2.2.1, z.2.1 (.inl (z.2.2.2.2.2 - z.2.2.2.2.1)), z.2.2.1 0)))
      (Ψ := fun w : C F => (w.1, update w.2.1 (.inl (w.2.2.1 0)) w.2.2.2.2.1, update w.2.2.1 0 w.2.2.2.2.2,
        (w.2.2.2.1, w.2.1 (.inl (w.2.2.1 0)), w.2.2.1 0 + w.2.1 (.inl (w.2.2.1 0))))) ?_ _ _ ?_
    · rintro ⟨ω, G, r, t, c, z⟩; simp
    · rintro ⟨ω, G, r, t, c, z⟩; simp [chain, Merge.forged, Merge.simulated, prog1]; convert Iff.rfl
  · obtain rfl : u = 1 := by omega
    refine bij (Φ := fun z : C F =>
        let k := z.2.2.2.2.2 - z.2.2.2.2.1 * (z.2.2.2.1 + z.2.1 (.inl z.2.2.2.1))
        (z.1, update z.2.1 (.inr (z.2.2.2.1, k)) z.2.2.2.2.1, ![z.2.2.2.1, k], (z.2.2.1 0, z.2.1 (.inr (z.2.2.2.1, k)), z.2.2.1 1)))
      (Ψ := fun w : C F => (w.1, update w.2.1 (.inr (w.2.2.1 0, w.2.2.1 1)) w.2.2.2.2.1, ![w.2.2.2.1, w.2.2.2.2.2],
        (w.2.2.1 0, w.2.1 (.inr (w.2.2.1 0, w.2.2.1 1)),
          w.2.2.1 1 + w.2.1 (.inr (w.2.2.1 0, w.2.2.1 1)) * (w.2.2.1 0 + w.2.1 (.inl (w.2.2.1 0)))))) ?_ _ _ ?_
    · rintro ⟨ω, G, r, t, c, z⟩
      simp
      funext j; fin_cases j <;> rfl
    · rintro ⟨ω, G, r, t, c, z⟩; simp [chain, Merge.forged, Merge.simulated, prog1]; convert Iff.rfl

theorem at_le {i : Fintype (C F)} (p : C F → F ⊕ F × F) (v : C F → F)
    (hp : ∀ z y, p (z.1, update z.2.1 (p z) y, z.2.2) = p z) (hv : ∀ z y, v (z.1, update z.2.1 (p z) y, z.2.2) = v z) :
    (Pr fun z : C F => z.2.1 (p z) = v z) ≤ 1 / Fintype.card F := by
  let l : Lens (C F) F := ⟨fun z => z.2.1 (p z), fun z y => (z.1, update z.2.1 (p z) y, z.2.2),
    by intro z y; simp [hp], by intro z; simp, by intro z y y'; simp [hp]⟩
  exact l.Pr_le fun z => Pr_le_inv fun a b ha hb => by simp [l, hp, hv] at ha hb; rw [ha, hb]

/-- The premises hold with no error in completeness or simulation. -/
theorem premises : (chain F).Premises 2 0 (1 / Fintype.card F + 1 / Fintype.card F) 0 (1 / Fintype.card F) 0 where
  calls ω a G := by simp [chain, ver2, asked, Tree.tr]
  complete := sure fun z => by simp [chain, ver2, Tree.run]
  unforged u := by
    by_cases h : u = 0
    · subst h
      refine or2 (fun z hz => ?_) (at_le F (fun z => .inr (z.2.2.2.2.2 - z.2.2.2.2.1, z.2.2.1 1)) (fun _ => 0) (by simp) (by simp))
        (at_le F (fun z => .inl (z.2.2.2.2.2 - z.2.2.2.2.1)) (fun z => z.2.2.2.2.1) (by simp) (by simp))
      obtain ⟨ω, G, r, t, c, z⟩ := z
      simp [chain, ver2, Tree.run, Merge.forged, Merge.simulated, prog1] at hz ⊢
      have key : ∀ a b d e f : F, a + b * d = a + b * (d - e + f) → b * (f - e) = 0 := fun a b d e f h => by
        linear_combination -h
      have : G (.inr (z - c, r 1)) * (G (.inl (z - c)) - c) = 0 := key _ _ _ _ _ hz
      rcases mul_eq_zero.1 this with e | e
      · left; exact e
      · right; linear_combination e
    · obtain rfl : u = 1 := by omega
      refine or2 (fun z hz => ?_) (at_le F (fun z => .inl z.2.2.2.1) (fun z => - z.2.2.2.1) (by simp) (by simp))
        (at_le F (fun z => .inr (z.2.2.2.1, z.2.2.2.2.2 - z.2.2.2.2.1 * (z.2.2.2.1 + z.2.1 (.inl z.2.2.2.1))))
          (fun z => z.2.2.2.2.1) (by simp) (by simp))
      obtain ⟨ω, G, r, t, c, z⟩ := z
      simp only [chain, ver2, Tree.run, Merge.forged, Merge.simulated] at hz ⊢
      simp at hz ⊢
      have : (G (.inr (t, z - c * (t + G (.inl t)))) - c) * (t + G (.inl t)) = 0 := by linear_combination -hz
      rcases mul_eq_zero.1 this with e | e
      · right; linear_combination e
      · left; linear_combination e
  own u z p hp := by
    by_cases h : u = 0 <;> simp [chain, Merge.simulated, h] at hp ⊢ <;> simp [hp]
  simulates u := by
    rw [add_zero]; exact (perfect F u fun G a o => (chain F).Misses () G a o).ge
  salted := nowhere fun z e => e fun u r x => Pr_le_inv fun a b ha hb => by
    by_cases h : u = 0
    · subst h; simp [chain] at ha hb
      have e : update r 0 a 0 = update r 0 b 0 := Sum.inl.inj (ha.symm.trans hb)
      rwa [update_self, update_self] at e
    · obtain rfl : u = 1 := by omega
      simp [chain] at ha hb
      have e : update r 1 a 1 = update r 1 b 1 := congrArg Prod.snd (Sum.inr.inj (ha.symm.trans hb))
      rwa [update_self, update_self] at e
end LowerBounds.Aggregate.Salt.Chain
