import RimeCapped.Proof.Counts.Ways
import RimeCapped.Proof.Counts.Game
/-! # Both ways of keeping counts pass only steps that the true books allow -/
noncomputable section
namespace RimeCapped
open Classical Finset Function Common Row Relation
namespace Counts
variable {ρ : Row} {way : Way} {w w' : World ρ} {span : ℕ}

/-- The share that earlier processes had. -/
def past : Way → World ρ → ℝ | .disk, _ => 0 | .clock span, w => (min w.since span : ℕ) / span
/-- By a clock, the ticks lie between the recovery and the present, before the end date, and the process has spent its share at most. -/
def Timed : Way → World ρ → Prop
  | .disk, _ => True
  | .clock span, w => w.since ≤ w.now ∧ (w.ticks = 0 ∨ w.since + w.ticks ≤ min w.now span) ∧ ∃ o ∈ w.own, Spent o (w.ticks / span)
def Inv (way : Way) (w : World ρ) : Prop := (∀ o ∈ w.own, Tracks w.books o (past way w)) ∧ Timed way w

theorem past_add_le (h : Timed (.clock span) w) :
    past (.clock span) w + (Way.clock span).share w.ticks ≤ (min w.now span : ℕ) / span := by
  obtain ⟨a, b, -⟩ := h
  simp only [past, Way.share, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : min w.since span + w.ticks ≤ min w.now span)) (Nat.cast_nonneg _)
theorem Timed.share (h : Timed way w) : past way w + way.share w.ticks ≤ 1 := by
  cases way with
  | disk => simp [past, Way.share]
  | clock span => exact (past_add_le h).trans (div_le_one_of_le₀ (Nat.cast_le.2 (min_le_right _ _)) (Nat.cast_nonneg _))
/-- A step that keeps the times keeps Timed, if it keeps what is spent. -/
theorem Timed.keep (h : Timed way w) {o o' : Own ρ} (e : w.own = some o) (b : Books ρ)
    (k : Spent o (way.share w.ticks) → Spent o' (way.share w.ticks)) : Timed way { w with books := b, own := some o' } := by
  cases way with
  | disk => trivial
  | clock span =>
    obtain ⟨a, c, u, hu, S⟩ := h
    obtain rfl : o = u := Option.some.inj (e.symm.trans hu)
    exact ⟨a, c, o', rfl, k S⟩
theorem past_keep (way : Way) (w : World ρ) (b : Books ρ) (o : Option (Own ρ)) :
    past way { w with books := b, own := o } = past way w := by cases way <;> rfl
theorem inv_of {o' : Own ρ} {b : Books ρ} (T : Tracks b o' (past way w)) (t : Timed way { w with books := b, own := some o' }) :
    Inv way { w with books := b, own := some o' } := ⟨fun _ e => Option.some.inj e ▸ (past_keep way w b _).symm ▸ T, t⟩
theorem att_le {n k m t : ℕ} (h : n + k ≤ way.amount t m) : (n + k : ℝ) ≤ way.share t * m :=
  le_trans (by exact_mod_cast h) (amount_le way t m)
theorem res_le {n m t : ℕ} (h : n < way.amount t m) : (n + 1 : ℝ) ≤ way.share t * m :=
  le_trans (by exact_mod_cast h) (amount_le way t m)

theorem Inv.step (L : ρ.Ledgered) (h : Inv way w) (s : Step way w w') : Inv way w' := by
  cases s with
  | wait =>
    cases way with
    | disk => exact h
    | clock span => exact ⟨h.1, h.2.1.trans (Nat.le_succ _), h.2.2.1.imp_right fun a => a.trans (by simp only; omega), h.2.2.2⟩
  | read span _ elapsed late a b c =>
    obtain ⟨T, d, e, o, ho, S⟩ := h
    exact ⟨T, d, by simp only; omega, o, ho, S.mono L (div_le_div_of_nonneg_right (Nat.cast_le.2 (le_max_left _ _)) (Nat.cast_nonneg _))⟩
  | «open» _ _ o e a r => exact inv_of (h.1 o e).open (h.2.keep e _ fun S => S.open L (h.1 o e).bounds (att_le a) r _)
  | answer _ _ o ℓ I c U1 U2 e a m p B => exact inv_of ((h.1 o e).answer B) (h.2.keep e _ fun S => S.answer L (res_le a) m p U1 U2)
  | close _ _ o s e => exact inv_of ((h.1 o e).close s) (h.2.keep e _ fun S => S.close L s)
  | reset _ _ o U1 U2 e B => exact inv_of ((h.1 o e).reset B) (h.2.keep e _ fun S => ⟨S.att, S.res, S.one, S.two⟩)
  | load _ o o' e l => exact inv_of ((h.1 o e).load L l) trivial
  | lose => exact ⟨fun _ e => (nomatch e), trivial⟩
  | recover span =>
    have p := past_add_le h.2
    obtain ⟨T, -, -, o, ho, S⟩ := h
    exact ⟨fun _ e => Option.some.inj e ▸ (T o ho).recover L S p, le_rfl, .inl rfl, .zero, rfl, by simpa using Spent.zero⟩
theorem inv_start (way : Way) : Inv way (.start : World ρ) := by
  cases way with
  | disk => exact ⟨fun _ e => Option.some.inj e ▸ tracks_start, trivial⟩
  | clock span =>
    exact ⟨fun _ e => Option.some.inj e ▸ by simpa [past, World.start] using tracks_start, le_rfl, .inl rfl, .zero, rfl,
      by simpa [World.start] using Spent.zero⟩
theorem Inv.allowed (L : ρ.Ledgered) (h : Inv way w) (s : Step way w w') : w'.books = w.books ∨ Books.Step w.books w'.books := by
  cases s with
  | wait | read | reset => exact .inl rfl
  | «open» _ _ o e a r => have := (h.1 o e).may_open L h.2.share (att_le a) r; exact .inr (.open _ this.1 this.2)
  | answer _ _ o ℓ I c U1 U2 e a m p B => exact .inr (.answer _ _ _ _ ((h.1 o e).may_answer h.2.share (res_le a) m) p)
  | close | load | lose | recover => exact .inr (.close _ _)
end Counts

theorem Counts.inv_of_reach {ρ : Row} (L : ρ.Ledgered) {way : Counts.Way} {w : Counts.World ρ}
    (r : ReflTransGen (Counts.Step way) .start w) : Counts.Inv way w := by
  induction r with
  | refl => exact Counts.inv_start way
  | tail _ t ih => exact ih.step L t
theorem waysKeep : WaysKeep := fun _ L _ _ _ r s => (Counts.inv_of_reach L r).allowed L s
end RimeCapped
