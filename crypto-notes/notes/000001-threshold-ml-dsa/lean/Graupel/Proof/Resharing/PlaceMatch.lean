import Graupel.Proof.Resharing.BookTurn
/-! # Graupel across resharing: the names of keys and their places match one to one -/
noncomputable section
namespace Graupel.Reshare.Runs
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Out (hashed drawn Hid)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {P : Past L}
  {core : Seat L → Core E L} {l : Trace E L} {v : Vault L kem.CT} {table : Table} {Begun : Seat L → ℕ → Prop}
  {s s' : Seat L} {j j' : Party} {n n' : Name L kem.CT}
theorem pair_cases {a b c d : Party} (lo : min a b = min c d) (hi : max a b = max c d) : a = c ∧ b = d ∨ a = d ∧ b = c := by
  have := congrArg Fin.val lo; have := congrArg Fin.val hi
  simp only [Fin.coe_min, Fin.coe_max, Fin.ext_iff] at *
  omega
variable (C P v) in
/-- The three kinds of hidden keys that a machine stores. -/
def Kind (s : Seat L) (j : Party) (n : Name L kem.CT) : Prop :=
  s.1 = 0 ∧ (v.ring s).rid = 0 ∧ n = .dealt (min s.2 j) (max s.2 j) ∨ ∃ r o w, P.joined s r = some (o, (v.ring s).rid) ∧
    o.me = newNo s.2 ∧ s.1 = o.q.new ∧ s.1 ≠ 0 ∧ Heard C P v s r o (v.ring s).rid w ∧ ((∃ h, j = s.2 ∧ n = .coin s h) ∨
      j ≠ s.2 ∧ ∃ m, (v.ring s).made r (newNo j) = .inr m ∧ n = .stored m (v.ring s).rid (min s.2 j) (max s.2 j))
namespace Book
variable (B : Book F C P core l v table Begun)
include B
theorem kind (hs : s ∉ C) (held : (core s).held.isSome) (e : (v.ring s).held j = .inr n) : Kind C P v s j n := by
  obtain ⟨st, m⟩ := Option.isSome_iff_exists.1 held
  obtain ⟨-, -, -, -, -, ⟨a, -, b, c⟩ | ⟨r, o, w, h, ls, a, b, -, c, -, -, d⟩⟩ := B.held s hs st m
  · have := c j
    rw [e] at this
    split_ifs at this
    · cases this
    · exact .inl ⟨a, b, Sum.inr.inj this⟩
  · obtain ⟨-, ok, seat, -⟩ := (B.joined _ _ _ _ a).1
    have new : s.1 = o.q.new := by rw [seat, seat_new _ (b ▸ new_ge _)]
    refine .inr ⟨r, o, w, a, b, new, new ▸ Fin.pos_iff_ne_zero.1 (lt_of_le_of_lt (Fin.zero_le _) ok.2.2), c, ?_⟩
    by_cases u : j = s.2
    · exact .inl ⟨h, u, Sum.inr.inj (e.symm.trans (u ▸ d.1))⟩
    · refine .inr ⟨u, ?_⟩
      cases k : (v.ring s).made r (newNo j) with
      | inl y => have := (d.2 j u).2 (by rw [k]; rfl); rw [e] at this; cases this
      | inr m => exact ⟨m, rfl, Sum.inr.inj (e.symm.trans ((d.2 j u).1 m k))⟩
theorem stored_match (ap : Apart F l) (hs : s ∉ C) (hs' : s' ∉ C) (a : (core s).held.isSome) (b : (core s').held.isSome)
    (e : (v.ring s).held j = .inr n) (e' : (v.ring s').held j' = .inr n') : n = n' ↔
      ((s.1, (v.ring s).rid, min s.2 j, max s.2 j) : Site L) = (s'.1, (v.ring s').rid, min s'.2 j', max s'.2 j') := by
  have x := B.kind hs a e; have y := B.kind hs' b e'
  constructor
  · rintro rfl
    rcases x with ⟨x₁, x₂, rfl⟩ | ⟨r, o, w, x₁, -, x₃, -, -, ⟨h, rfl, rfl⟩ | ⟨-, m, -, rfl⟩⟩ <;>
      rcases y with ⟨y₁, y₂, y⟩ | ⟨r', o', w', y₁, -, y₃, -, -, ⟨h', z, y⟩ | ⟨-, m', -, y⟩⟩ <;> try cases y
    · obtain ⟨u, t⟩ := Name.dealt.inj y; rw [x₁, x₂, y₁, y₂, u, t]
    · rw [z]
    · obtain ⟨-, d, u, t⟩ := Name.stored.inj y
      rw [x₃, y₃, B.request ap x₁ (d ▸ y₁), d, u, t]
  · intro site
    obtain ⟨p, d, lo, hi⟩ : s.1 = s'.1 ∧ (v.ring s).rid = (v.ring s').rid ∧ min s.2 j = min s'.2 j' ∧ max s.2 j = max s'.2 j' := by
      simpa using site
    by_cases same : s.2 = s'.2
    · obtain rfl : s = s' := Prod.ext p same
      obtain rfl : j = j' := (pair_cases lo hi).elim (·.2) fun u => u.2.trans u.1
      exact Sum.inr.inj (e.symm.trans e')
    obtain ⟨rfl, rfl⟩ : s.2 = j' ∧ j = s'.2 := (pair_cases lo hi).resolve_left fun u => same u.1
    rcases x with ⟨x₁, -, rfl⟩ | ⟨r, o, w, x₁, x₂, x₃, x₄, x₅, ⟨h, u, -⟩ | ⟨-, m, k, rfl⟩⟩ <;>
      rcases y with ⟨y₁, -, rfl⟩ | ⟨r', o', w', y₁, y₂, -, y₄, -, ⟨h', z, -⟩ | ⟨-, m', k', rfl⟩⟩ <;>
      first | exact (same u.symm).elim | exact (same z).elim | exact (y₄ (p ▸ x₁)).elim | exact (x₄ (p ▸ y₁)).elim | skip
    · rw [lo, hi]
    · obtain ⟨o₁, d₁, j₁, keyed⟩ := B.made s r (newNo s'.2) (by rw [k]; rfl)
      cases j₁.symm.trans x₁
      have seat : o.q.seat (newNo s'.2) = s' := by rw [seat_new _ (new_ge _), party_new, ← x₃, p]
      obtain ⟨r₂, o₂, a₁, a₂, -, a₄⟩ := x₅ _ (keyed.2.resolve_right fun u => absurd u.1.1 (Nat.not_lt.2 (new_ge _))) keyed.1
        (seat.symm ▸ hs')
      rw [seat] at a₁ a₄
      obtain ⟨-, rfl⟩ := B.unique ap a₁ (d ▸ y₁) (a₂.trans y₂.symm)
      rw [x₂, k', k] at a₄
      rw [Sum.inr.inj a₄, d, lo, hi]
/-- Values that were read at one input have one name exactly if they have one place. -/
theorem matched (ap : Apart F l) {reads : List (Read L kem.CT)} (h : ∀ e ∈ reads, Fair C P core v e) :
    Hop.Rename.Matched reads := by
  rintro ⟨x, n, o⟩ m ⟨x', n', o'⟩ m' (rfl : x = x')
  rcases h _ m with ⟨s, hs, a, j, y, u, e, site⟩ | ⟨d, lo, hi, pad, s, r, q, u, site, j, me, e⟩ <;>
    rcases h _ m' with ⟨s', hs', a', j', y', u', e', site'⟩ | ⟨d', lo', hi', pad', s', r', q', u', site', j', me', e'⟩ <;>
    dsimp only at * <;> subst site site'
  · exact (B.stored_match ap hs hs' a a' e e').trans Option.some_inj.symm
  · cases u.symm.trans u'
  · cases u.symm.trans u'
  · cases u.symm.trans u'
    obtain ⟨rfl, rfl⟩ := B.unique ap j j' (me.trans me'.symm)
    exact ⟨fun _ => rfl, fun _ => Sum.inr.inj (e.symm.trans e')⟩
end Book
end Graupel.Reshare.Runs
