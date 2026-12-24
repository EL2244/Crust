import Ml87.Glaze.Centred.Proof.Names.Late
-- A copy of `Glaze.Centred.Proof.Names.Coins` at the constants of ML-DSA-87.
/-! # The coins of the game, of the clerk and of the game below -/
noncomputable section
namespace Glaze.Game.Named
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Argument.Host Early
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {D : Draws Γ.Δ Γ.R} {C : Finset (Party Γ.ρ)} {O σ τ α β : Type} {RO : O → Type}
variable {T T' : Table₇} {a : Rho × Mat} {z c z' : Ideal Γ} {passed : Set B32} {bad bad' : Party Γ.ρ → Prop} {i : Party Γ.ρ} {id : B32}
  {S : Finset (Party Γ.ρ)} {B : Order Γ}

/-- Drawn shares are the named ones, but at the last member. -/
def Agrees (p : Coins Γ) (u : ℕ → Party Γ.ρ → Coin) : Prop := ∀ i ≠ p.last, (u · i) = namedPart p i
theorem drawn_agrees {p : Coins Γ} (h : ∀ u ∈ p.shares, Agrees p u) : ∀ u ∈ (p.shares.elim p.deal .pure).support, Agrees p u := by
  intro u hu
  cases e : p.shares <;> rw [e] at hu
  · exact deal_named p u hu
  · cases (PMF.mem_support_pure_iff ..).1 hu; exact h _ e
variable (C T a) in
/-- The coins under one name: in the game, at the clerk and below. -/
def Pooled (passed : Prop) : Option (Coins Γ) → Option (Coins Γ) → Option (Coins Γ) → Prop
  | none, q, p' => q = none ∧ ¬ passed ∧ p' = none
  | some p, q, p' => (#p.set = (Γ.row p.order.row).T' ∧ p.order.size < 2 ^ 16 ∧ p.last ∈ p.set ∧ p.last ∉ C) ∧ (∀ u ∈ p.shares, Agrees p u) ∧
      (∃ t v, q = some { p with taken := t, shares := v } ∧ (∀ u ∈ v, Agrees p u) ∧ ∀ i ∈ C, (i ∈ t ↔ i ∈ p.taken)) ∧
      (passed → ∃ B t, p' = some { p with order := B, taken := t } ∧ bare B = p.order ∧ Known T a B ∧ ∀ i ∉ C, (i ∈ t ↔ i ∈ p.taken)) ∧
      (¬ passed → p' = none ∧ p.shares = none ∧ ∀ i ∈ p.taken, i ∈ C)
variable (C T a) in
def Coined (z c : Ideal Γ) (passed : Set B32) (z' : Ideal Γ) : Prop := ∀ id, Pooled C T a (id ∈ passed) (z.coins id) (c.coins id) (z'.coins id)
theorem Coined.start : Coined C T a ({} : Ideal Γ) {} ∅ {} := fun _ => ⟨rfl, id, rfl⟩
theorem Coined.grow (h : Coined C T a z c passed z') (g : Grows T T') : Coined C T' a z c passed z' := fun id => by
  have := h id
  cases e : z.coins id <;> rw [e] at this
  · exact this
  · exact ⟨this.1, this.2.1, this.2.2.1, fun m => let ⟨B, t, e₁, e₂, k, r⟩ := this.2.2.2.1 m; ⟨B, t, e₁, e₂, k.grow g, r⟩, this.2.2.2.2⟩
/-- A change under one name. -/
theorem Coined.change (h : Coined C T a z c passed z') {z₁ c₁ z₁' : Ideal Γ} {passed₁ : Set B32} (id : B32)
    (other : ∀ x ≠ id, z₁.coins x = z.coins x ∧ c₁.coins x = c.coins x ∧ z₁'.coins x = z'.coins x ∧ (x ∈ passed₁ ↔ x ∈ passed))
    (here : Pooled C T a (id ∈ passed₁) (z₁.coins id) (c₁.coins id) (z₁'.coins id)) : Coined C T a z₁ c₁ passed₁ z₁' := fun x => by
  by_cases e : x = id
  · exact e ▸ here
  · obtain ⟨e₁, e₂, e₃, e₄⟩ := other x e; rw [e₁, e₂, e₃, e₄]; exact h x

variable (h : Coined C T a z c passed z')
include h
/-- The network makes coins in the game and at the clerk alike. -/
theorem Coined.make (k l N) : Tied (fun r r' => r.1 = r'.1 ∧ Coined C T a r.2 r'.2 passed z')
    (ideal₂ (· ∈ C) k (.make id S B l N) z) (ideal₂ (· ∈ C) k (.make id S B l N) c) := by
  have := h id
  rw [make_eq, make_eq]
  refine Coupled.pure ⟨rfl, ?_⟩
  cases e : z.coins id <;> rw [e] at this
  · rw [this.1]
    split
    · next m =>
      refine h.change id (fun x n => ⟨put_ne n .., put_ne n .., rfl, .rfl⟩) ?_
      rw [put_self, put_self]
      exact ⟨m.2.2, nofun, ⟨_, _, rfl, nofun, fun _ _ => .rfl⟩, fun m => absurd m this.2.1, fun _ => ⟨this.2.2, rfl, nofun⟩⟩
    · exact h
  · obtain ⟨-, -, ⟨t, v, e', -⟩, -⟩ := this
    simpa only [e', reduceCtorEq, false_and, and_false, if_false] using h
/-- A corrupt member gets its named shares on both sides. -/
theorem Coined.corrupt (hi : i ∈ C) : Tied (fun r r' => r.1 = r'.1 ∧ Coined C T a r.2 r'.2 passed z')
    (((z.coins id).bind fun p => if (p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.taken) ∧ p.shares = none ∧ i ≠ p.last then
      some (some (namedPart p i), put z id { p with taken := insert i p.taken }) else none).elim (ideal₂ bad (some i) (.take id S B) z) .pure)
    (ideal₂ bad' (some i) (.take id S B) c) := by
  have := h id
  rw [take_eq, take_eq]
  cases e : z.coins id <;> rw [e] at this
  · rw [this.1]; exact Coupled.pure ⟨rfl, h⟩
  rename_i p
  obtain ⟨made, ag, ⟨t, v, e', av, ht⟩, after, before⟩ := this
  have ne : i ≠ p.last := fun m => made.2.2.2 (m ▸ hi)
  simp only [e', Option.bind_some, Option.elim_some, ht i hi]
  by_cases m : p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.taken
  swap; · simp only [m, false_and, if_false, Option.elim_none]; exact Coupled.pure ⟨rfl, h⟩
  have e₁ : ((if (p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.taken) ∧ p.shares = none ∧ i ≠ p.last then
      some (some (namedPart p i), put z id { p with taken := insert i p.taken }) else none).elim
      (if p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.taken then (p.shares.elim p.deal .pure).map fun u =>
        (some (u · i), put z id { p with taken := insert i p.taken, shares := some u }) else .pure (none, z)) PMF.pure) =
      .pure (some (namedPart p i), put z id { p with taken := insert i p.taken }) := by
    cases s : p.shares with
    | none => rw [if_pos ⟨m, rfl, ne⟩]; rfl
    | some u => rw [if_neg (by simp), if_pos m, Option.elim_none, Option.elim_some, ← ag u s i ne]; exact PMF.pure_map ..
  rw [e₁, if_pos m]
  refine Tied.imp (Tied.left (Coupled.of_forall (Rel := fun r r' => r = (some (namedPart p i), put z id { p with taken := insert i p.taken }) →
    r.1 = r'.1 ∧ Coined C T a r.2 r'.2 passed z') _ fun r hr _ e => e ▸ ?_)) fun _ _ e => e.1 ((PMF.mem_support_pure_iff ..).1 e.2)
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have au : Agrees p u := drawn_agrees (p := { p with taken := t, shares := v }) av u hu
  refine ⟨congrArg some (au i ne).symm, h.change id (fun x n => ⟨put_ne n .., put_ne n .., rfl, .rfl⟩) ?_⟩
  rw [put_self, put_self]
  refine ⟨made, ag, ⟨_, _, rfl, fun _ e => Option.some.inj e ▸ au, fun j hj => by simp only [mem_insert, ht j hj]⟩, fun m => ?_, fun m => ?_⟩
  · obtain ⟨B, t, e₁, e₂, k, r⟩ := after m
    exact ⟨B, t, e₁, e₂, k, fun j hj => by simp only [mem_insert, r j hj, show j ≠ i from fun e => hj (e ▸ hi), false_or]⟩
  · exact ⟨(before m).1, (before m).2.1, fun j hj => (mem_insert.1 hj).elim (· ▸ hi) ((before m).2.2 j)⟩
omit h in
/-- Coins of the clerk that fit the request have been named below. -/
def Passed (c : Ideal Γ) (passed : Set B32) (id : B32) (S : Finset (Party Γ.ρ)) (B : Order Γ) : Prop :=
  ∀ q ∈ c.coins id, q.set = S → q.order = bare B → id ∈ passed
/-- An honest member takes the same shares on both sides. -/
theorem Coined.honest (hi : i ∉ C) (nc : ¬ Collides T) (k : Known T a B) (ok : Passed c passed id S B) :
    Tied (fun r r' => r.1 = r'.1 ∧ Coined C T a r.2 c passed r'.2) (ideal₂ bad (some i) (.take id S (bare B)) z) (ideal₂ bad' (some i) (.take id S B) z') := by
  have := h id
  rw [take_eq, take_eq]
  cases e : z.coins id <;> rw [e] at this
  · rw [this.2.2]; exact Coupled.pure ⟨rfl, h⟩
  rename_i p
  obtain ⟨made, ag, ⟨t, v, e', av, ht⟩, after, before⟩ := this
  by_cases m : id ∈ passed
  swap
  · rw [(before m).1, Option.elim_some, if_neg fun n => m (ok _ e' n.1 n.2.1)]; exact Coupled.pure ⟨rfl, h⟩
  obtain ⟨B', t', e₁, e₂, k', r⟩ := after m
  have iff : B' = B ↔ p.order = bare B := ⟨fun e => e ▸ e₂.symm, fun e => k'.unique nc k (e₂.trans e)⟩
  simp only [e₁, Option.elim_some, iff, r i hi]
  split
  swap; · exact Coupled.pure ⟨rfl, h⟩
  rw [show Coins.deal { p with order := B', taken := t' } = p.deal by obtain ⟨_, _, _, _, _, _⟩ := p; cases e₂; rfl]
  refine Tied.maps _ fun u hu => ⟨rfl, h.change id (fun x n => ⟨put_ne n .., rfl, put_ne n .., .rfl⟩) ?_⟩
  rw [put_self, put_self]
  exact ⟨made, fun _ e => Option.some.inj e ▸ drawn_agrees ag u hu,
    ⟨t, v, e', av, fun j hj => by simp only [mem_insert, ht j hj, show j ≠ i from fun e => hi (e ▸ hj), false_or]⟩,
    fun _ => ⟨B', _, rfl, e₂, k', fun j hj => by simp only [mem_insert, r j hj]⟩, fun n => absurd m n⟩
/-- The clerk names fitting coins below. -/
theorem Coined.pass (k : Known T a B) {q} (e : c.coins id = some q) (m : id ∉ passed ∧ q.set = S ∧ q.order = bare B) :
    ∃ z₁, ideal₂ (· ∈ C) none (.make id S B q.last q.named) z' = .pure ((), z₁) ∧ Coined C T a z c (insert id passed) z₁ := by
  have := h id
  cases e₀ : z.coins id <;> rw [e₀] at this
  · cases e.symm.trans this.1
  rename_i p
  obtain ⟨made, ag, ⟨t, v, e', av, ht⟩, -, before⟩ := this
  obtain rfl := Option.some.inj (e.symm.trans e')
  obtain ⟨n, rfl, o⟩ := m
  dsimp only at o
  refine ⟨_, by rw [make_eq, if_pos ⟨rfl, (before n).1, by rw [o] at made; exact made⟩], h.change id (fun x ne => ⟨rfl, rfl, put_ne ne .., by simp [ne]⟩) ?_⟩
  rw [put_self, e₀]
  exact ⟨made, ag, ⟨t, v, e', av, ht⟩, fun _ => ⟨B, ∅, by rw [(before n).2.1], o.symm, k, fun j hj => by
    simpa using fun m => hj ((before n).2.2 j m)⟩, fun m => absurd (Set.mem_insert ..) m⟩

end Glaze.Game.Named
