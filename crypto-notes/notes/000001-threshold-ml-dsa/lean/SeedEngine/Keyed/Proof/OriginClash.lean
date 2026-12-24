import SeedEngine.Keyed.Proof.OriginWp
import Common.Tools.OracleTable
/-! Off a clash of digests each label of the engine belongs to one request. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {α : Type}

/-- The digest g ends a chain of r calls from the name x, in the table of the oracle. -/
inductive Origin (T : G.oracle.σ) (x : G.Name) : ℕ → G.Dg → Prop
  | name {g} : T (.name x) = some g → Origin T x 0 g
  | chain {r g' e g c} : Origin T x r g' → T (.chain (r + 1) g' e) = some (g, c) → Origin T x (r + 1) g

/-- The name or digest in a label. -/
def digestOf : G.Use → G.Dg
  | .seed n _ | .join n .. => n
  | .pad _ g _ | .verdict g .. | .cover _ g _ => g

/-- The label holds a digest that comes from a request with this program. -/
def Owns (X : G.Profile) (T : G.oracle.σ) (P : G.Program) (u : G.Use) : Prop :=
  ∃ x y r, X.parse x = some y ∧ y.prog = P ∧ Origin T x r (digestOf u)

/-- The digest in an answer to a call for a name or of the chain. -/
def digestAt : (z : G.Hash) → Hash.Ans G z → Option G.Dg
  | .name _, a => some a
  | .chain .., a => some a.1
  | _, _ => none

/-- Two calls gave one digest. -/
def Clash (T : G.oracle.σ) : Prop :=
  ∃ z z' a a' g, z ≠ z' ∧ T z = some a ∧ T z' = some a' ∧ digestAt z a = some g ∧ digestAt z' a' = some g

/-- The second table holds all values of the first. -/
def Within (T T' : G.oracle.σ) : Prop := ∀ z v, T z = some v → T' z = some v

theorem Within.refl (T : G.oracle.σ) : Within T T := fun _ _ h => h
theorem Within.trans (T T' T'' : G.oracle.σ) (a : Within T T') (b : Within T' T'') : Within T T'' :=
  fun z v h => b z v (a z v h)

theorem answer_holds {z : G.Hash} {T : G.oracle.σ} {r : Hash.Ans G z × G.oracle.σ} (hr : r ∈ (G.oracle.answer z T).support) :
    r.2 z = some r.1 := by
  rw [(mem_ro (Hash.law G) hr).1]; exact update_self ..

theorem Within.answer (z : G.Hash) (T : G.oracle.σ) : ∀ r ∈ (G.oracle.answer z T).support, Within T r.2 := by
  intro r hr y v h
  by_cases e : y = z
  · subst e
    rw [answer_holds hr, (mem_ro (Hash.law G) hr).2 v h]
  · rw [(mem_ro (Hash.law G) hr).1]; exact (update_of_ne e _ _).trans h

theorem Origin.mono {T T' : G.oracle.σ} (w : Within T T') {x : G.Name} {r : ℕ} {g : G.Dg} (h : Origin T x r g) :
    Origin T' x r g := by
  induction h with
  | name h => exact .name (w _ _ h)
  | chain _ h ih => exact .chain ih (w _ _ h)

theorem owns_keep (z : G.Hash) (T : G.oracle.σ) (P : G.Program) (u : G.Use) (h : Owns X T P u) :
    ∀ r ∈ (G.oracle.answer z T).support, Owns X r.2 P u := fun r hr =>
  let ⟨x, y, n, a, b, c⟩ := h
  ⟨x, y, n, a, b, c.mono (Within.answer z T r hr)⟩

theorem clash_stay (z : G.Hash) (T : G.oracle.σ) (h : Clash T) : ∀ r ∈ (G.oracle.answer z T).support, Clash r.2 := fun r hr =>
  let ⟨y, y', a, a', g, ne, b, b', c⟩ := h
  ⟨y, y', a, a', g, ne, Within.answer z T r hr _ _ b, Within.answer z T r hr _ _ b', c⟩

theorem Origin.one {T : G.oracle.σ} (h : ¬ Clash T) {x x' : G.Name} {r r' : ℕ} {g : G.Dg} (a : Origin T x r g)
    (b : Origin T x' r' g) : x = x' := by
  induction a generalizing r' with
  | name a =>
    cases b with
    | name b =>
      by_contra ne
      exact h ⟨.name x, .name x', _, _, _, fun e => ne (Hash.name.inj e), a, b, rfl, rfl⟩
    | chain _ b => exact absurd ⟨.name x, .chain .., _, _, _, nofun, a, b, rfl, rfl⟩ h
  | @chain r g₁ e g c o a ih =>
    cases b with
    | name b => exact absurd ⟨.chain .., .name x', _, _, _, nofun, a, b, rfl, rfl⟩ h
    | @chain r' g₂ e' _ c' o' b =>
      by_cases q : Hash.chain (G := G) (r + 1) g₁ e = .chain (r' + 1) g₂ e'
      · obtain ⟨-, rfl, -⟩ := Hash.chain.inj q
        exact ih o'
      · exact absurd ⟨_, _, _, _, _, q, a, b, rfl, rfl⟩ h

theorem owns_one {T : G.oracle.σ} (h : ¬ Clash T) {P P' : G.Program} {u : G.Use} (a : Owns X T P u) (b : Owns X T P' u) :
    P = P' := by
  obtain ⟨x, y, r, p, rfl, o⟩ := a
  obtain ⟨x', y', r', p', rfl, o'⟩ := b
  obtain rfl := o.one h o'
  rw [p] at p'
  rw [Option.some.inj p']

theorem clash_le {p : Prog G.Hash (Hash.Ans G) α} {n : ℕ} (hn : p.Calls (fun _ => true) n) :
    mean (lawWith G.oracle.answer p fun _ => none) (fun r => ind (Clash r.2)) ≤ (n : ℝ≥0∞) ^ 2 / Fintype.card G.Dg := by
  let f : (z : G.Hash) → Hash.Ans G z → G.Hash ⊕ G.Dg := fun z v => (digestAt z v).elim (.inl z) .inr
  have one (y : G.Hash ⊕ G.Dg) : mean (unif G.Dg) (fun g => ind (Sum.inr g = y)) ≤ (Fintype.card G.Dg : ℝ≥0∞)⁻¹ := by
    rcases y with y | y
    · exact mean_le _ fun g _ => (ind_neg nofun).le.trans zero_le
    · simp only [Sum.inr.injEq]
      rw [mean_ind_eq, unif_apply]
  have other {x z : G.Hash} (w : Hash.Ans G z) (ne : x ≠ z) : Sum.inl x ≠ f z w := by
    intro e
    simp only [f] at e
    cases hd : digestAt z w <;> rw [hd] at e
    · exact ne (Sum.inl.inj e)
    · cases e
  have key := ro_birthday (Hash.law G) f (γ := (Fintype.card G.Dg : ℝ≥0∞)⁻¹) (fun x z w ne => by
    cases x with
    | name x => exact one _
    | chain r g e =>
      show mean (unif (G.Dg × G.Coins × G.Tail)) (fun v => ind (Sum.inr v.1 = f z w)) ≤ _
      rw [mean_unif_prod]
      simpa only [mean_const] using one _
    | coin r b o => exact mean_le _ fun v _ => (ind_neg (other w ne)).le.trans zero_le
    | link g j i d a => exact mean_le _ fun v _ => (ind_neg (other w ne)).le.trans zero_le)
    p (s₀ := 0) hn.law (fun _ => none) (by simp [Tab.size, Tab.dom])
  refine le_trans (mean_mono _ fun r _ => ind_mono ?_) (key.trans (le_of_eq ?_))
  · rintro ⟨z, z', a, a', g, ne, b, b', c, c'⟩
    exact ⟨z, z', a, a', ne, b, b', by simp only [f, c, c', Option.elim]⟩
  · rw [ind_neg (by rintro ⟨_, _, _, _, _, h, _⟩; cases h), div_eq_mul_inv]
    simp only [Nat.cast_zero, zero_add, sq, mul_assoc]

end SeedEngine.Keyed.Proof
