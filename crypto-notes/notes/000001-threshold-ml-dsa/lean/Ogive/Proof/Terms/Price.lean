import Ogive.Proof.Terms.Basic
/-! # Terms: bounds on prices -/
noncomputable section
namespace Ogive.Terms
open Classical Function Common Common.Hop
open scoped ENNReal
variable {𝒯 : Terms} {facts facts' : List 𝒯.Fact} {E E' : 𝒯.Vals → Prop} {a : 𝒯.Vals} {e : 𝒯.Move}

/-- The values fit all facts. -/
abbrev Fits (facts : List 𝒯.Fact) (a : 𝒯.Vals) : Prop := ∀ φ ∈ facts, φ.Holds a
/-- The move keeps one fact. -/
abbrev Move.Spares (e : 𝒯.Move) (φ : 𝒯.Fact) : Prop := ∀ a, φ.Holds (e.act a) ↔ φ.Holds a
/-- The move keeps the laws. -/
abbrev Move.Lawful (e : 𝒯.Move) : Prop := ∀ h v, 𝒯.μ h (e h v) = 𝒯.μ h v
theorem Move.Keeps.fits (k : e.Keeps facts) (h : Fits facts a) : Fits facts (e.act a) := fun φ m => (k.2 φ m a).2 (h φ m)
theorem Move.Keeps.mono (k : e.Keeps facts') (h : ∀ φ ∈ facts, φ ∈ facts') : e.Keeps facts := ⟨k.1, fun φ m => k.2 φ (h φ m)⟩
/-- A fact is kept if the move fixes all handles that it reads. -/
theorem Move.spares_of_fixed {φ : 𝒯.Fact} (h : ∀ d ∈ φ.reads, ∀ v, e d v = v) : e.Spares φ := fun a => Fact.holds_iff fun d m => h d m (a d)
theorem Move.spares_seen {b : 𝒯.L} (y : 𝒯.Y b) (h : ∀ a, 𝒯.view b (e.act a) = 𝒯.view b a) : e.Spares (.seen b y) :=
  fun a => by simp only [Fact.Holds, h a]
theorem Move.spares_at {x : 𝒯.H} (z : 𝒯.Z) (h : ∀ a, 𝒯.point x (e.act a) = 𝒯.point x a) : e.Spares (.at x z) :=
  fun a => by simp only [Fact.Holds, h a]
theorem Move.spares_has {x : 𝒯.H} (v : 𝒯.V x) (h : ∀ v, e x v = v) : e.Spares (.has x v) := fun a => by simp only [Fact.Holds, Move.act, h]
theorem Move.point_act {x : 𝒯.H} (h : ∀ d ∈ 𝒯.needs x, ∀ v, e d v = v) (a : 𝒯.Vals) : 𝒯.point x (e.act a) = 𝒯.point x a :=
  𝒯.point_local x _ _ fun d m => h d m (a d)

/-! ## General bounds -/
theorem price_le_of_cheap {n : ℕ} (h : Cheap facts E n) : price facts E ≤ (n : ℝ≥0∞)⁻¹ := iInf₂_le n h
/-- Moves listed by any finite type. -/
theorem price_le_card {D : Type} [Fintype D] (e : D → 𝒯.Move) (keeps : ∀ δ, (e δ).Keeps facts)
    (sharp : ∀ a, Fits facts a → ∀ δ δ', E ((e δ).act a) → E ((e δ').act a) → δ = δ') : price facts E ≤ (Fintype.card D : ℝ≥0∞)⁻¹ :=
  price_le_of_cheap ⟨fun i => e ((Fintype.equivFin D).symm i), fun _ => keeps _,
    fun a h _ _ x y => (Fintype.equivFin D).symm.injective (sharp a h _ _ x y)⟩
theorem keeps_refl (facts : List 𝒯.Fact) : Move.Keeps (fun _ => Equiv.refl _) facts := ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩
theorem price_le_one : price facts E ≤ 1 := by
  simpa using price_le_card (D := Unit) (E := E) (fun _ _ => Equiv.refl _) (fun _ => keeps_refl facts) fun _ _ _ _ _ _ => rfl
/-- An event that the facts rule out costs nothing. -/
theorem price_zero (h : ∀ a, Fits facts a → ¬ E a) : price facts E = 0 := by
  by_contra k
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt k
  exact hn.not_ge (price_le_of_cheap ⟨fun _ _ => Equiv.refl _, fun _ => keeps_refl facts, fun a m _ _ x _ => (h a m x).elim⟩)
theorem price_le_of_zero {p : ℝ≥0∞} (h : ∀ a, Fits facts a → ¬ E a) : price facts E ≤ p := (price_zero h).trans_le zero_le
theorem price_mono (h : ∀ a, Fits facts a → E a → E' a) : price facts E ≤ price facts E' :=
  le_iInf₂ fun _ ⟨e, k, s⟩ => price_le_of_cheap ⟨e, k, fun a m δ δ' x y => s a m δ δ' (h _ ((k δ).fits m) x) (h _ ((k δ').fits m) y)⟩
theorem price_congr (h : ∀ a, Fits facts a → (E a ↔ E' a)) : price facts E = price facts E' :=
  le_antisymm (price_mono fun a m => (h a m).1) (price_mono fun a m => (h a m).2)
theorem price_symm {x x' : 𝒯.H} : (price facts fun a => 𝒯.point x a = 𝒯.point x' a) = price facts fun a => 𝒯.point x' a = 𝒯.point x a :=
  price_congr fun _ _ => eq_comm
/-- A value that has shown and differs rules a point out. -/
theorem price_zero_of_has {d : 𝒯.H} {v : 𝒯.V d} (m : Fact.has d v ∈ facts) (h : ∀ a, a d = v → ¬ E a) : price facts E = 0 :=
  price_zero fun a k => h a (k _ m)
theorem price_zero_of_seen {b : 𝒯.L} {y : 𝒯.Y b} (m : Fact.seen b y ∈ facts) (h : ∀ a, 𝒯.view b a = y → ¬ E a) : price facts E = 0 :=
  price_zero fun a k => h a (k _ m)

/-! ## Points -/
section Points
variable {D : Type} [Fintype D] (e : D → 𝒯.Move) (keeps : ∀ δ, (e δ).Keeps facts) {x x' : 𝒯.H}
include keeps
theorem price_point (one : ∀ a, Injective fun δ => 𝒯.point x ((e δ).act a)) (z : 𝒯.Z) :
    price facts (𝒯.point x · = z) ≤ (Fintype.card D : ℝ≥0∞)⁻¹ := price_le_card e keeps fun a _ _ _ h h' => one a (h.trans h'.symm)
theorem price_pair (one : ∀ a, Injective fun δ => 𝒯.point x ((e δ).act a)) (still : ∀ δ a, 𝒯.point x' ((e δ).act a) = 𝒯.point x' a) :
    (price facts fun a => 𝒯.point x a = 𝒯.point x' a) ≤ (Fintype.card D : ℝ≥0∞)⁻¹ :=
  price_le_card e keeps fun a _ _ _ h h' => one a (h.trans ((still _ a).trans ((still _ a).symm.trans h'.symm)))
theorem price_pair' (one : ∀ a, Injective fun δ => 𝒯.point x ((e δ).act a)) (still : ∀ δ a, 𝒯.point x' ((e δ).act a) = 𝒯.point x' a) :
    (price facts fun a => 𝒯.point x' a = 𝒯.point x a) ≤ (Fintype.card D : ℝ≥0∞)⁻¹ := price_symm.trans_le (price_pair e keeps one still)
/-- An event that fixes a value on which the moves are one-to-one. -/
theorem price_value {β : Type} (f : 𝒯.Vals → β) (one : ∀ a, Injective fun δ => f ((e δ).act a)) (y : β) (h : ∀ a, Fits facts a → E a → f a = y) :
    price facts E ≤ (Fintype.card D : ℝ≥0∞)⁻¹ :=
  price_le_card e keeps fun a m _ _ k k' => one a ((h _ ((keeps _).fits m) k).trans (h _ ((keeps _).fits m) k').symm)
end Points

/-! ## Moves that add -/
/-- All values have one mass. -/
def Flat {β : Type} (p : PMF β) : Prop := ∀ v v', p v = p v'
theorem flat_unif (β : Type) [Fintype β] [Nonempty β] : Flat (unif β) := fun _ _ => by simp
theorem Flat.of_heq {β β' : Type} {p : PMF β} {p' : PMF β'} (e : β = β') (h : HEq p p') (f : Flat p') : Flat p := by subst e; cases h; exact f
theorem Move.lawful_of_flat (h : ∀ d, (∀ v, e d v = v) ∨ Flat (𝒯.μ d)) : e.Lawful := fun d v => (h d).elim (fun k => by rw [k]) fun k => k _ _
section Add
variable {A : Type} [AddGroup A] (U : 𝒯.H → Prop)
/-- Adds δ to the value of each handle in U, read through ι. -/
def Move.shift (ι : ∀ h, U h → 𝒯.V h ≃ A) (δ : A) : 𝒯.Move := fun h =>
  if m : U h then (ι h m).trans ((Equiv.addRight δ).trans (ι h m).symm) else Equiv.refl _
/-- The same, where the values of these handles lie in A. -/
def Move.add (ty : ∀ h, U h → 𝒯.V h = A) (δ : A) : 𝒯.Move := Move.shift U (fun h m => Equiv.cast (ty h m)) δ
variable {U} {ι : ∀ h, U h → 𝒯.V h ≃ A} {ty : ∀ h, U h → 𝒯.V h = A} {δ : A} {h : 𝒯.H}
theorem Move.shift_of_not (m : ¬ U h) (v : 𝒯.V h) : Move.shift U ι δ h v = v := by simp [Move.shift, m]
theorem Move.shift_of_mem (m : U h) (v : 𝒯.V h) : ι h m (Move.shift U ι δ h v) = ι h m v + δ := by simp [Move.shift, m]
theorem Move.add_of_not (m : ¬ U h) (v : 𝒯.V h) : Move.add U ty δ h v = v := Move.shift_of_not m v
theorem Move.add_of_mem (m : U h) (v : 𝒯.V h) : cast (ty h m) (Move.add U ty δ h v) = cast (ty h m) v + δ :=
  Move.shift_of_mem (ι := fun h m => Equiv.cast (ty h m)) m v
theorem Move.act_add_of_not (m : ¬ U h) (a : 𝒯.Vals) : (Move.add U ty δ).act a h = a h := Move.add_of_not m _
/-- Where the type of the values is A by definition, both casts vanish by definition. -/
theorem Move.act_add_of_mem (m : U h) (a : 𝒯.Vals) : cast (ty h m) ((Move.add U ty δ).act a h) = cast (ty h m) (a h) + δ := Move.add_of_mem m _
theorem Move.keeps_shift (flat : ∀ h, U h → Flat (𝒯.μ h)) (k : ∀ φ ∈ facts, (∀ d ∈ φ.reads, ¬ U d) ∨ (Move.shift U ι δ).Spares φ) :
    (Move.shift U ι δ).Keeps facts :=
  ⟨Move.lawful_of_flat fun d => (Classical.em (U d)).elim (fun m => .inr (flat d m)) fun m => .inl (Move.shift_of_not m),
    fun φ m => (k φ m).elim (fun n => Move.spares_of_fixed fun d r => Move.shift_of_not (n d r)) id⟩
/-- The move keeps the facts if each of them reads no handle in U or is kept for a reason of its own. -/
theorem Move.keeps_add (flat : ∀ h, U h → Flat (𝒯.μ h)) (k : ∀ φ ∈ facts, (∀ d ∈ φ.reads, ¬ U d) ∨ (Move.add U ty δ).Spares φ) :
    (Move.add U ty δ).Keeps facts := Move.keeps_shift flat k
theorem Move.point_add {x : 𝒯.H} (n : ∀ d ∈ 𝒯.needs x, ¬ U d) (a : 𝒯.Vals) : 𝒯.point x ((Move.add U ty δ).act a) = 𝒯.point x a :=
  Move.point_act (fun d m => Move.add_of_not (n d m)) a
theorem price_add [Fintype A] (U : 𝒯.H → Prop) (ty : ∀ h, U h → 𝒯.V h = A) (flat : ∀ h, U h → Flat (𝒯.μ h))
    (k : ∀ φ ∈ facts, (∀ d ∈ φ.reads, ¬ U d) ∨ ∀ δ, (Move.add U ty δ).Spares φ)
    (sharp : ∀ a, Fits facts a → ∀ δ δ', E ((Move.add U ty δ).act a) → E ((Move.add U ty δ').act a) → δ = δ') :
    price facts E ≤ (Fintype.card A : ℝ≥0∞)⁻¹ :=
  price_le_card (Move.add U ty) (fun δ => Move.keeps_add flat fun φ m => (k φ m).imp_right (· δ)) sharp
end Add

/-! ## One hidden handle -/
/-- No fact reads d, and at most one value of d meets the event. -/
theorem price_hidden (d : 𝒯.H) [Fintype (𝒯.V d)] (flat : Flat (𝒯.μ d)) (k : ∀ φ ∈ facts, d ∉ φ.reads)
    (sharp : ∀ a, Fits facts a → ∀ v v', E (update a d v) → E (update a d v') → v = v') : price facts E ≤ (Fintype.card (𝒯.V d) : ℝ≥0∞)⁻¹ := by
  haveI : NeZero (Fintype.card (𝒯.V d)) := ⟨(Fintype.card_pos_iff.2 ⟨𝒯.blank d⟩).ne'⟩
  let ι : ∀ h, h = d → 𝒯.V h ≃ Fin (Fintype.card (𝒯.V d)) := fun h m => (Equiv.cast (congrArg 𝒯.V m)).trans (Fintype.equivFin _)
  have act δ (a : 𝒯.Vals) : (Move.shift (· = d) ι δ).act a = update a d (Move.shift (· = d) ι δ d (a d)) := funext fun h => by
    by_cases m : h = d
    · subst m; rw [update_self]; rfl
    · rw [update_of_ne m]; exact Move.shift_of_not (U := (· = d)) m _
  have := price_le_card (E := E) (Move.shift (· = d) ι)
    (fun δ => Move.keeps_shift (fun h m => m ▸ flat) fun φ m => .inl fun h r n => k φ m (n ▸ r)) fun a m δ δ' x y => by
      rw [act] at x y
      have := congrArg (ι d rfl) (sharp a m _ _ x y)
      rwa [Move.shift_of_mem (U := (· = d)) rfl, Move.shift_of_mem (U := (· = d)) rfl, add_right_inj] at this
  rwa [Fintype.card_fin] at this
section Hidden
variable (d : 𝒯.H) [Fintype (𝒯.V d)] (flat : Flat (𝒯.μ d)) (k : ∀ φ ∈ facts, d ∉ φ.reads) {x x' : 𝒯.H}
  (one : ∀ a, Injective fun v => 𝒯.point x (update a d v))
include flat k one
theorem price_point_hidden (z : 𝒯.Z) : price facts (𝒯.point x · = z) ≤ (Fintype.card (𝒯.V d) : ℝ≥0∞)⁻¹ :=
  price_hidden d flat k fun a _ _ _ h h' => one a (h.trans h'.symm)
theorem price_pair_hidden (n : d ∉ 𝒯.needs x') : (price facts fun a => 𝒯.point x a = 𝒯.point x' a) ≤ (Fintype.card (𝒯.V d) : ℝ≥0∞)⁻¹ :=
  have still a v : 𝒯.point x' (update a d v) = 𝒯.point x' a := 𝒯.point_local x' _ _ fun h m => update_of_ne (fun e : h = d => n (e ▸ m)) _ _
  price_hidden d flat k fun a _ _ _ h h' => one a (h.trans ((still a _).trans ((still a _).symm.trans h'.symm)))
theorem price_pair_hidden' (n : d ∉ 𝒯.needs x') : (price facts fun a => 𝒯.point x' a = 𝒯.point x a) ≤ (Fintype.card (𝒯.V d) : ℝ≥0∞)⁻¹ :=
  price_symm.trans_le (price_pair_hidden d flat k one n)
end Hidden
theorem inv_card_bits (n : ℕ) : (Fintype.card (Fin n → ZMod 2) : ℝ≥0∞)⁻¹ = 1 / 2 ^ n := by simp
end Ogive.Terms
