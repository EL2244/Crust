import MoulinHelped.Adaptive.Proof.WrapPlay
/-! # Pairs of distributions along a relation -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open scoped ENNReal
variable {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {p : PMF α} {q : PMF β}

theorem Pair.pure {a : α} {b : β} (h : R a b) : Pair R (PMF.pure a) (PMF.pure b) :=
  ⟨fun F F' e => by rw [avg_pure, avg_pure]; exact e a b h, fun F F' e => by rw [avg_pure, avg_pure]; exact e a b h⟩
theorem Pair.mono {R' : α → β → Prop} (h : Pair R p q) (e : ∀ a b, R a b → R' a b) : Pair R' p q :=
  ⟨fun F F' l => h.1 F F' fun a b r => l a b (e a b r), fun F F' l => h.2 F F' fun a b r => l a b (e a b r)⟩
theorem Pair.bind {f : α → PMF γ} {f' : β → PMF δ} (h : Pair R p q) (e : ∀ a b, R a b → Pair S (f a) (f' b)) :
    Pair S (p.bind f) (q.bind f') :=
  ⟨fun F F' l => by rw [avg_bind, avg_bind]; exact h.1 _ _ fun a b r => (e a b r).1 F F' l,
    fun F F' l => by rw [avg_bind, avg_bind]; exact h.2 _ _ fun a b r => (e a b r).2 F F' l⟩
theorem Pair.map {f : α → γ} {f' : β → δ} (h : Pair R p q) (e : ∀ a b, R a b → S (f a) (f' b)) : Pair S (p.map f) (q.map f') :=
  h.bind fun a b r => Pair.pure (e a b r)
theorem Pair.map_left {f : α → γ} {S : γ → β → Prop} (h : Pair R p q) (e : ∀ a b, R a b → S (f a) b) : Pair S (p.map f) q := by
  simpa only [PMF.map_id] using h.map (f := f) (f' := id) e
theorem Pair.map_right {f : β → δ} {S : α → δ → Prop} (h : Pair R p q) (e : ∀ a b, R a b → S a (f b)) : Pair S p (q.map f) := by
  simpa only [PMF.map_id] using h.map (f := id) (f' := f) e
theorem Pair.refl (p : PMF α) : Pair Eq p p :=
  ⟨fun _ _ e => avg_le_avg fun a _ => e a a rfl, fun _ _ e => avg_le_avg fun a _ => e a a rfl⟩
/-- One draw serves both sides. -/
theorem Pair.draw (p : PMF α) {f : α → PMF γ} {f' : α → PMF δ} (e : ∀ a ∈ p.support, Pair S (f a) (f' a)) : Pair S (p.bind f) (p.bind f') :=
  ⟨fun F F' l => by rw [avg_bind, avg_bind]; exact avg_le_avg fun a ha => (e a ha).1 F F' l,
    fun F F' l => by rw [avg_bind, avg_bind]; exact avg_le_avg fun a ha => (e a ha).2 F F' l⟩
theorem Pair.both (p : PMF α) {f : α → γ} {f' : α → δ} (e : ∀ a ∈ p.support, S (f a) (f' a)) : Pair S (p.map f) (p.map f') :=
  Pair.draw p fun a ha => Pair.pure (e a ha)
theorem avg_congr_on {F F' : α → ℝ≥0∞} (e : ∀ a ∈ p.support, F a = F' a) : avg p F = avg p F' :=
  le_antisymm (avg_le_avg fun a ha => (e a ha).le) (avg_le_avg fun a ha => (e a ha).ge)
/-- The relation may be cut to the supports. -/
theorem Pair.on (h : Pair R p q) : Pair (fun a b => R a b ∧ a ∈ p.support ∧ b ∈ q.support) p q := by
  constructor
  · intro F F' l
    rw [avg_congr_on (F' := fun a => if a ∈ p.support then F a else 0) fun a ha => (if_pos ha).symm,
      avg_congr_on (F := F') (F' := fun b => if b ∈ q.support then F' b else ⊤) fun a ha => (if_pos ha).symm]
    refine h.1 _ _ fun a b r => ?_
    split_ifs with ha hb
    exacts [l a b ⟨r, ha, hb⟩, le_top, zero_le, zero_le]
  · intro F F' l
    rw [avg_congr_on (F := F') (F' := fun b => if b ∈ q.support then F' b else 0) fun a ha => (if_pos ha).symm,
      avg_congr_on (F := F) (F' := fun a => if a ∈ p.support then F a else ⊤) fun a ha => (if_pos ha).symm]
    refine h.2 _ _ fun a b r => ?_
    split_ifs with hb ha
    exacts [l a b ⟨r, ha, hb⟩, le_top, zero_le, zero_le]
theorem Pair.left {P : α → Prop} (h : Pair R p q) (e : ∀ a ∈ p.support, P a) : Pair (fun a b => R a b ∧ P a) p q :=
  h.on.mono fun a _ r => ⟨r.1, e a r.2.1⟩
/-- All points of the supports are related. -/
theorem Pair.all (e : ∀ a ∈ p.support, ∀ b ∈ q.support, R a b) : Pair R p q := by
  have t : Pair (fun _ _ => True) p q := by
    constructor
    · intro F F' l
      calc avg p F ≤ avg p fun _ => ⨅ b, F' b := avg_le_avg fun a _ => le_iInf fun b => l a b trivial
        _ = avg q fun _ => ⨅ b, F' b := by rw [avg_const, avg_const]
        _ ≤ _ := avg_le_avg fun b _ => iInf_le _ b
    · intro F F' l
      calc avg q F' ≤ avg q fun _ => ⨅ a, F a := avg_le_avg fun b _ => le_iInf fun a => l a b trivial
        _ = avg p fun _ => ⨅ a, F a := by rw [avg_const, avg_const]
        _ ≤ _ := avg_le_avg fun a _ => iInf_le _ a
  exact t.on.mono fun a b r => e a r.2.1 b r.2.2
end MoulinHelped.Adaptive.Wrap
