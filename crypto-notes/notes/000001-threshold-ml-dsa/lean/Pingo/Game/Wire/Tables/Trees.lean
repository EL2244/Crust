import Pingo.Game.Wire.Tables.Base

/-! # Pingo: inputs that the book finds behind a digest -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {g : Table Γ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {s : Mir Γ} {L L' : Rec Γ} {p : Point Γ} {d : Dig}

theorem source_table {B : Book Γ} (h : B.source d = some p) : B.table (.other (.digest p)) = some d := by
  unfold Book.source at h; split_ifs at h with e
  cases h; exact e.choose_spec
namespace Tabs
variable (T : Tabs g C key s L)
include T
theorem source_gave (h : s.book.source d = some p) : L.Gave p d := T.table _ _ (source_table h)
theorem source_eq (nc : ¬ L.Clash) (h : s.book.table (.other (.digest p)) = some d) : s.book.source d = some p := by
  have e : ∃ p, s.book.table (.other (.digest p)) = some d := ⟨p, h⟩
  rw [Book.source, dif_pos e, Rec.Gave.inj (T.table _ _ e.choose_spec) (T.table _ _ h) T.once nc]
/-- An input in the record that is not hidden is in the table. -/
theorem shown (h : L.Gave p d) (n : ¬ s.Hit C (.digest p)) : s.book.table (.other (.digest p)) = some d :=
  (T.covered _ _ h).resolve_right fun ⟨_, e, u⟩ => by cases e; exact u.elim n id
theorem source_of (nc : ¬ L.Clash) (h : L.Gave p d) (n : ¬ s.Hit C (.digest p)) : s.book.source d = some p := T.source_eq nc (T.shown h n)
/-- The input of a seen digest in a later record is the one that the book finds now. -/
theorem source_later (r : L <:+ L') (nc : ¬ L'.Clash) (o : L'.Once) (w : L.Saw d) (h : L'.Gave p d) (n : ¬ s.Hit C (.digest p)) :
    s.book.source d = some p := T.source_of (fun c => nc (c.mono r)) (h.early o nc r w) n
/-- A climb in a later record to a seen value retraces a descent. -/
theorem climbs (r : L <:+ L') (nc : ¬ L'.Clash) (o : L'.Once) {pid b k i} (n : ℕ) {path : List Dig} {h : ℕ} {x root : Dig}
    (c : L'.Climbs pid b i (n / 2 ^ h) x path root) (w : L.Saw root) :
    L.Saw x ∧ s.book.descend pid b k i n (h + path.length) root = s.book.descend pid b k i n h x := by
  induction path generalizing h x with
  | nil => cases c; exact ⟨w, rfl⟩
  | cons y l ih =>
    obtain ⟨d, u, c⟩ := c
    have e : n / 2 ^ h / 2 = n / 2 ^ (h + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [e] at u c
    obtain ⟨w', q⟩ := ih c
    have v := u.early o nc r w'
    have src := T.source_later r nc o w' u (by split_ifs <;> exact id)
    refine ⟨by split_ifs at v <;> exact Rec.Has.saw v (by simp [Rec.holds]), ?_⟩
    rw [List.length_cons, ← add_assoc, add_right_comm, q, Book.descend, src]
    split_ifs <;> simp
/-- **The leaf of a cheater that a later record opens to a noted root is the one that the book finds now.** -/
theorem descend (law : Legal C s.ledger) {Y : Layout Γ} {m : Place Γ → Roots Γ} {pid b k j v root} (bad : Y.S j ∈ C)
    (e : (m j).root b = some root) (w : L.Saw root) :
    L.Later fun L' => L'.Opens Y m pid b k j v → s.book.descend pid b k (Y.S j) (2 ^ Y.depth + k) Y.depth root = some v := by
  rintro L' r nc o ⟨salt, d, path, root', u, len, e', c⟩
  cases e.symm.trans e'
  obtain ⟨w', q⟩ := T.climbs (k := k) r nc o (2 ^ Y.depth + k) (h := 0) (by simpa using c) w
  rw [zero_add, len] at q
  rw [q, Book.descend, T.source_later r nc o w' u]
  · simp
  · rintro ⟨Y', hY, j', e, ⟨a, ha, -⟩, -⟩
    obtain ⟨Y'', hY', n, -⟩ := law.backed ((T.att pid b k j').1 (by simp [Option.mem_def.1 ha]))
    cases hY.symm.trans hY'
    exact n (e ▸ bad)
end Tabs
end Pingo.Game
