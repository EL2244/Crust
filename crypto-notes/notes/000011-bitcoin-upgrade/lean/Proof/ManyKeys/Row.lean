import Proof.ManyKeys.Uniform
/-! Step 1 for one message: after one more usable digest is planted, the randomizer found by a search is uniform, its
digest is uniform among usable ones, and the rest of the table is uniform. -/
open Sylvanite Classical ENNReal
noncomputable section
namespace Upgrade.ManyKeys
variable (n : ℕ) (R : Type) {D : Type} (U : D → Prop)

/-- The tries, the table of digests, the planted point and digest, a choice among any set of points, and a spare digest. -/
@[ext] structure Row where
  try' : Fin n → R
  H : R → D
  r' : R
  e : {d // U d}
  f : ∀ S : {S : Set R // S.Nonempty}, S.1
  z : D

namespace Row
variable {n R U} (x : Row n R U)
def found : Option R := (List.ofFn x.try').find? fun r => U (x.H r)
def pick : R := x.found.getD (if h : {r | U (x.H r)}.Nonempty then x.f ⟨_, h⟩ else x.r')
def H' (r : R) : D := if r = x.r' ∧ ¬ U (x.H r) then x.e else x.H r
theorem found_usable {r} (h : x.found = some r) : U (x.H r) := by simpa using List.find?_some h
theorem pick_cases : U (x.H x.pick) ∨ (x.pick = x.r' ∧ ¬ U (x.H x.r')) := by
  unfold pick
  cases h : x.found with
  | some r => exact .inl (x.found_usable h)
  | none =>
    simp only [Option.getD_none]
    split_ifs with k
    exacts [.inl (x.f ⟨_, k⟩).2, .inr ⟨rfl, fun u => k ⟨_, u⟩⟩]
theorem H'_of_usable {r} (h : U (x.H r)) : x.H' r = x.H r := ite_eq_right fun k => k.2 h
theorem r'_usable : U (x.H' x.r') := by
  unfold H'; split_ifs with k
  exacts [x.e.2, by simpa using k]
theorem pick_usable : U (x.H' x.pick) := by
  rcases x.pick_cases with h | h
  exacts [x.H'_of_usable h ▸ h, h.1 ▸ x.r'_usable]
def planted : R × {d // U d} × (R → D) := (x.pick, ⟨_, x.pick_usable⟩, Function.update x.H' x.pick x.z)

/-- The fields, with the planted point, digest and table first. -/
def parts : Row n R U ≃ (R × {d // U d} × (R → D)) × (Fin n → R) × (∀ S : {S : Set R // S.Nonempty}, S.1) × D where
  toFun x := ((x.r', x.e, x.H), x.try', x.f, x.z)
  invFun p := ⟨p.2.1, p.1.2.2, p.1.1, p.1.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite R] [Finite D] : Finite (Row n R U) := .of_equiv _ parts.symm
theorem nonempty [Nonempty R] (h : ∃ d, U d) : Nonempty (Row n R U) :=
  ⟨⟨fun _ => Classical.arbitrary _, fun _ => h.choose, Classical.arbitrary _, ⟨_, h.choose_spec⟩,
    fun S => ⟨_, S.2.choose_spec⟩, h.choose⟩⟩

/-- The choices, with two points renamed. -/
def conj (a b : R) (f : ∀ S : {S : Set R // S.Nonempty}, S.1) (S : {S : Set R // S.Nonempty}) : S.1 :=
  let T : {S : Set R // S.Nonempty} := ⟨Equiv.swap a b ⁻¹' S.1, S.2.preimage (Equiv.surjective _)⟩
  ⟨Equiv.swap a b (f T), (f T).2⟩
theorem choice_congr (f : ∀ S : {S : Set R // S.Nonempty}, S.1) {S T} (h : S = T) : (f S : R) = f T := by rw [h]
theorem conj_conj (a b : R) (f) : conj b a (conj a b f) = f := by
  funext S; apply Subtype.ext
  simp only [conj, Equiv.swap_comm b a, Equiv.swap_apply_self]
  exact choice_congr f (Subtype.ext (by ext; simp [Equiv.swap_comm b a]))

/-- Exchanges the roles of the point found and the planted point. -/
def flip : Row n R U :=
  let t := fun j => Equiv.swap x.pick x.r' (x.try' j)
  if h : ¬ U (x.H x.r') ∧ x.pick ≠ x.r' then
    ⟨t, Function.update (Function.update x.H x.pick (x.H x.r')) x.r' x.e, x.pick,
      ⟨x.H x.pick, x.pick_cases.resolve_right fun k => h.2 k.1⟩, conj x.pick x.r' x.f, x.z⟩
  else ⟨t, x.H, x.pick, x.e, conj x.pick x.r' x.f, x.z⟩

theorem flip_try : x.flip.try' = fun j => Equiv.swap x.pick x.r' (x.try' j) := by unfold flip; split_ifs <;> rfl
theorem flip_f : x.flip.f = conj x.pick x.r' x.f := by unfold flip; split_ifs <;> rfl
theorem flip_r' : x.flip.r' = x.pick := by unfold flip; split_ifs <;> rfl
theorem flip_z : x.flip.z = x.z := by unfold flip; split_ifs <;> rfl
theorem flip_usable (r : R) : U (x.flip.H (Equiv.swap x.pick x.r' r)) ↔ U (x.H r) := by
  have c := x.pick_cases
  have e := x.e.2
  unfold flip
  by_cases a : r = x.pick
  · subst a; split_ifs with h
    · simp_all
    · rw [Equiv.swap_apply_left]
      by_cases k : x.pick = x.r'
      · rw [k]
      · exact iff_of_true (by_contra fun j => h ⟨j, k⟩) (c.resolve_right fun j => k j.1)
  by_cases b : r = x.r'
  · subst b; split_ifs with h
    · simp [Function.update_of_ne h.2]
    · rw [Equiv.swap_apply_right]
      by_cases k : x.pick = x.r'
      · rw [k]
      · exact iff_of_true (c.resolve_right fun j => k j.1) (by_contra fun j => h ⟨j, k⟩)
  split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne a b, Function.update_of_ne, a, b]
theorem flip_pick : x.flip.pick = x.r' := by
  have k : x.flip.found = x.found.map (Equiv.swap x.pick x.r') := by
    simp only [found, flip_try]
    rw [show (fun j => Equiv.swap x.pick x.r' (x.try' j)) = Equiv.swap x.pick x.r' ∘ x.try' from rfl, ← List.map_ofFn,
      List.find?_map]
    simp only [Function.comp_def, flip_usable]
  have S : Equiv.swap x.pick x.r' ⁻¹' {r | U (x.flip.H r)} = {r | U (x.H r)} := by ext; exact x.flip_usable _
  have p : x.flip.pick = Equiv.swap x.pick x.r' x.pick ∨ x.pick = x.r' ∧ x.flip.pick = x.flip.r' := by
    cases h : x.found with
    | some r => left; rw [pick, k, h]; simp only [Option.map_some, Option.getD_some]; congr 1; rw [pick, h]; rfl
    | none =>
      by_cases u : {r | U (x.H r)}.Nonempty
      · have u' : {r | U (x.flip.H r)}.Nonempty := let ⟨r, k⟩ := u; ⟨_, (x.flip_usable r).2 k⟩
        left; rw [pick, k, h]
        simp only [Option.map_none, Option.getD_none, dite_eq_left u', flip_f, conj]
        congr 1
        conv_rhs => rw [pick, h]
        simp only [Option.getD_none, dite_eq_left u]
        exact choice_congr _ (Subtype.ext S)
      · have u' : ¬ {r | U (x.flip.H r)}.Nonempty := fun v => u (S ▸ v.preimage (Equiv.surjective _))
        right; constructor
        · rw [pick, h]; simp [u]
        · rw [pick, k, h]; simp [u']
  rcases p with p | ⟨p, p'⟩
  · simpa using p
  · rw [p', flip_r', p]
theorem flip_H' : x.flip.H' = x.H' := by
  funext r
  have c := x.pick_cases
  have e := x.e.2
  unfold H'; rw [flip_r']; unfold flip
  by_cases h : ¬ U (x.H x.r') ∧ x.pick ≠ x.r'
  · rw [dite_eq_left h]
    by_cases a : r = x.pick
    · subst a; simp [h.1, h.2]
    · by_cases b : r = x.r'
      · subst b; simp [h.1, a]
      · simp [a, b]
  · rw [dite_eq_right h]
    by_cases k : x.pick = x.r'
    · rw [k]
    · have u : U (x.H x.r') := by_contra fun j => h ⟨j, k⟩
      have u' := c.resolve_right fun j => k j.1
      rw [ite_eq_right (by rintro ⟨rfl, j⟩; exact j u'), ite_eq_right (by rintro ⟨rfl, j⟩; exact j u)]
theorem flip_flip : x.flip.flip = x := by
  have u : U (x.flip.H x.pick) ↔ U (x.H x.r') := by simpa using x.flip_usable x.r'
  refine Row.ext ?_ ?_ ?_ ?_ ?_ ?_
  · rw [flip_try, flip_pick, flip_r', flip_try]; funext; simp [Equiv.swap_comm x.r']
  · by_cases h : ¬ U (x.H x.r') ∧ x.pick ≠ x.r'
    · rw [flip, dite_eq_left (by rw [flip_r', flip_pick, u]; exact ⟨h.1, h.2.symm⟩)]
      simp only [flip_pick, flip_r']
      funext r; simp only [flip, dite_eq_left h, Function.update_apply]; split_ifs <;> simp_all
    · rw [flip, dite_eq_right (by rw [flip_r', flip_pick, u]; exact fun k => h ⟨k.1, k.2.symm⟩)]
      simp only [flip, dite_eq_right h]
  · rw [flip_r', flip_pick]
  · by_cases h : ¬ U (x.H x.r') ∧ x.pick ≠ x.r'
    · rw [flip, dite_eq_left (by rw [flip_r', flip_pick, u]; exact ⟨h.1, h.2.symm⟩)]
      apply Subtype.ext; simp only [flip_pick]; simp [flip, dite_eq_left h]
    · rw [flip, dite_eq_right (by rw [flip_r', flip_pick, u]; exact fun k => h ⟨k.1, k.2.symm⟩)]
      simp only [flip, dite_eq_right h]
  · rw [flip_f, flip_pick, flip_r', flip_f, conj_conj]
  · rw [flip_z, flip_z]

/-- Moves the digest at the planted point out of the table. -/
def lift : Row n R U :=
  ⟨x.try', Function.update x.H x.r' x.z, x.r', ⟨_, x.r'_usable⟩, x.f, if U (x.H x.r') then x.e else x.H x.r'⟩
theorem lift_inj : Function.Injective (lift : Row n R U → _) := by
  rintro ⟨t, H, r, ⟨e, he⟩, f, z⟩ ⟨t', G, r', ⟨e', he'⟩, f', z'⟩ h
  simp only [lift, H', Row.mk.injEq, Subtype.mk.injEq, true_and] at h ⊢
  obtain ⟨rfl, h1, rfl, h2, rfl, h3⟩ := h
  have hz : z = z' := by simpa using congrFun h1 r
  have : H r = G r ∧ e = e' := by
    by_cases a : U (H r) <;> by_cases b : U (G r) <;> simp_all
  refine ⟨rfl, funext fun s => ?_, rfl, this.2, rfl, hz⟩
  by_cases k : s = r
  exacts [k ▸ this.1, by simpa [k] using congrFun h1 s]

theorem proj [Finite R] [Nonempty R] [Finite D] (_h : ∃ d, U d) : Proj (planted : Row n R U → _) := by
  have inj : Function.Injective fun x : Row n R U => x.flip.lift :=
    lift_inj.comp (Function.Involutive.injective flip_flip)
  refine ⟨_, (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)).trans parts, fun x => ?_⟩
  refine Prod.ext x.flip_r' (Prod.ext (Subtype.ext ?_) ?_)
  · show x.flip.H' x.flip.r' = x.H' x.pick
    rw [flip_H', flip_r']
  · show Function.update x.flip.H x.flip.r' x.flip.z = Function.update x.H' x.pick x.z
    rw [← x.flip_H', flip_z, ← flip_r']
    funext r; by_cases k : r = x.flip.r' <;> simp [k, H']
end Row
end Upgrade.ManyKeys
