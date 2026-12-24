import RimeCapped.Proof.Counts.Holds
/-! # The books of a process against the true books -/
noncomputable section
namespace RimeCapped.Counts
open Classical Finset Function Common Row Relation
variable {ρ : Row} {b : Books ρ} {o o' : Own ρ} {past cur cur' : ℝ} {ℓ : ℕ} {I : Places ρ.m} {c : Challenge}

/-- The true books pass those of the process by no more than the share that earlier processes had. -/
structure Tracks (b : Books ρ) (o : Own ρ) (past : ℝ) : Prop where
  att : (b.att : ℝ) ≤ o.att + past * ρ.Qa
  res : (b.res : ℝ) ≤ o.res + past * ρ.Q
  slots : b.slots = o.slots
  one : ∀ v, charge1 b.charged v ≤ charge1 o.pairs v + past * ρ.pool1 * energy v
  two : ∀ v, charge2 b.charged v ≤ charge2 o.pairs v + past * ρ.pool2 * energy v
  bounds : o.Bounds
/-- The process has spent no more than its share. -/
structure Spent (o : Own ρ) (cur : ℝ) : Prop where
  att : (o.att : ℝ) ≤ cur * ρ.Qa
  res : (o.res : ℝ) ≤ cur * ρ.Q
  one : ∀ v, charge1 o.pairs v + #o.slots * Books.reserve1 ρ * energy v ≤ cur * ρ.pool1 * energy v
  two : ∀ v, charge2 o.pairs v + #o.slots * Books.reserve2 ρ * energy v ≤ cur * ρ.pool2 * energy v

theorem amount_le (way : Way) (t n : ℕ) : (way.amount t n : ℝ) ≤ way.share t * n := by
  cases way with
  | disk => simp [Way.amount, Way.share]
  | clock span => refine Nat.cast_div_le.trans (le_of_eq ?_); simp only [Way.share]; push_cast; ring
/-- The test of the process bounds its exact charges. -/
theorem room_exact (h : o.Room cur) (B : o.Bounds) :
    (∀ v, charge1 o.pairs v + (#o.slots + ρ.ns) * Books.reserve1 ρ * energy v ≤ cur * ρ.pool1 * energy v) ∧
    ∀ v, charge2 o.pairs v + (#o.slots + ρ.ns) * Books.reserve2 ρ * energy v ≤ cur * ρ.pool2 * energy v := by
  obtain ⟨p1, p2, π1, π2, a1, a2, b1, b2, c1, c2⟩ := h
  have n : (0 : ℝ) ≤ #o.slots + ρ.ns := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨fun v => (add_le_add (B.1 v) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a1 n) (energy_nonneg v))).trans
      ((c1 v).trans (mul_le_mul_of_nonneg_right b1 (energy_nonneg v))),
    fun v => (add_le_add (B.2 v) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a2 n) (energy_nonneg v))).trans
      ((c2 v).trans (mul_le_mul_of_nonneg_right b2 (energy_nonneg v)))⟩

namespace Tracks
variable (T : Tracks b o past)
include T
theorem may_open (L : ρ.Ledgered) (s : past + cur ≤ 1) (h : (o.att + ρ.K : ℝ) ≤ cur * ρ.Qa) (r : o.Room cur) :
    b.att + ρ.K ≤ ρ.Qa ∧ b.Holds ρ.ns := by
  obtain ⟨r1, r2⟩ := room_exact r T.bounds
  have q : (0 : ℝ) ≤ ρ.Qa := Nat.cast_nonneg _
  refine ⟨by exact_mod_cast (by nlinarith [T.att] : (b.att + ρ.K : ℝ) ≤ ρ.Qa), fun v => ?_, fun v => ?_⟩
  · have e := mul_le_mul_of_nonneg_right s (mul_nonneg L.2.2.2.2.2.2.2.1 (energy_nonneg v))
    have := T.one v; have := r1 v
    show charge1 b.charged v + _ ≤ _
    rw [T.slots]; linarith
  · have e := mul_le_mul_of_nonneg_right s (mul_nonneg L.2.2.2.2.2.2.2.2 (energy_nonneg v))
    have := T.two v; have := r2 v
    show charge2 b.charged v + _ ≤ _
    rw [T.slots]; linarith
theorem may_answer (s : past + cur ≤ 1) (h : (o.res + 1 : ℝ) ≤ cur * ρ.Q) (m : ℓ ∈ o.slots) : b.MayAnswer ℓ := by
  have q : (0 : ℝ) ≤ ρ.Q := Nat.cast_nonneg _
  exact ⟨by exact_mod_cast (by nlinarith [T.res] : (b.res + 1 : ℝ) ≤ ρ.Q), T.slots ▸ m⟩
theorem «open» : Tracks ((b.opened ρ.ns).drawn ρ.K) { o with att := o.att + ρ.K, slots := o.slots ∪ Ico b.next (b.next + ρ.ns) } past :=
  ⟨by show ((b.att + ρ.K : ℕ) : ℝ) ≤ (o.att + ρ.K : ℕ) + _; push_cast; linarith [T.att], T.res, congrArg (· ∪ _) T.slots, T.one, T.two, T.bounds⟩
theorem answer {U1 U2} (B : Own.Bounds ⟨o.att, o.res + 1, o.slots.erase ℓ, (I, c) :: o.pairs, U1, U2⟩) :
    Tracks (b.answered ℓ I c) ⟨o.att, o.res + 1, o.slots.erase ℓ, (I, c) :: o.pairs, U1, U2⟩ past :=
  ⟨T.att, by show ((b.res + 1 : ℕ) : ℝ) ≤ (o.res + 1 : ℕ) + _; push_cast; linarith [T.res], congrArg (·.erase ℓ) T.slots,
    fun v => by show charge1 ((I, c) :: b.charged) v ≤ charge1 ((I, c) :: o.pairs) v + _; simp only [charge1_cons]; linarith [T.one v],
    fun v => by show charge2 ((I, c) :: b.charged) v ≤ charge2 ((I, c) :: o.pairs) v + _; simp only [charge2_cons]; linarith [T.two v], B⟩
theorem close (s : Finset ℕ) : Tracks (b.closed s) { o with slots := o.slots \ s } past :=
  ⟨T.att, T.res, congrArg (· \ s) T.slots, T.one, T.two, T.bounds⟩
theorem reset {U1 U2} (B : Own.Bounds { o with U1 := U1, U2 := U2 }) : Tracks b { o with U1 := U1, U2 := U2 } past :=
  ⟨T.att, T.res, T.slots, T.one, T.two, B⟩
theorem load (L : ρ.Ledgered) (h : o.Loads o') : Tracks (b.closed b.slots) o' past :=
  ⟨T.att.trans (add_le_add (Nat.cast_le.2 h.1) le_rfl), T.res.trans (add_le_add (Nat.cast_le.2 h.2.1) le_rfl),
    (Finset.sdiff_self _).trans h.2.2.2.1.symm, fun v => (T.one v).trans (add_le_add (L.charge1_suffix h.2.2.1 v) le_rfl),
    fun v => (T.two v).trans (add_le_add (L.charge2_suffix h.2.2.1 v) le_rfl), h.2.2.2.2⟩
theorem recover (L : ρ.Ledgered) (S : Spent o cur) {past' : ℝ} (s : past + cur ≤ past') : Tracks (b.closed b.slots) .zero past' := by
  have q : (0 : ℝ) ≤ ρ.Qa := Nat.cast_nonneg _
  have q' : (0 : ℝ) ≤ ρ.Q := Nat.cast_nonneg _
  have n : (0 : ℝ) ≤ #o.slots := Nat.cast_nonneg _
  refine ⟨?_, ?_, Finset.sdiff_self _, fun v => ?_, fun v => ?_, fun _ => le_rfl, fun _ => le_rfl⟩
  · show (b.att : ℝ) ≤ (0 : ℕ) + _; push_cast; nlinarith [T.att, S.att]
  · show (b.res : ℝ) ≤ (0 : ℕ) + _; push_cast; nlinarith [T.res, S.res]
  · have e := mul_le_mul_of_nonneg_right s (mul_nonneg L.2.2.2.2.2.2.2.1 (energy_nonneg v))
    have := mul_nonneg (mul_nonneg n L.reserve1_nonneg) (energy_nonneg v)
    show charge1 b.charged v ≤ 0 + _
    linarith [T.one v, S.one v]
  · have e := mul_le_mul_of_nonneg_right s (mul_nonneg L.2.2.2.2.2.2.2.2 (energy_nonneg v))
    have := mul_nonneg (mul_nonneg n L.reserve2_nonneg) (energy_nonneg v)
    show charge2 b.charged v ≤ 0 + _
    linarith [T.two v, S.two v]
end Tracks
theorem tracks_start : Tracks (.empty : Books ρ) .zero 0 :=
  ⟨by simp [Books.empty, Own.zero], by simp [Books.empty, Own.zero], rfl, fun _ => by simp [Books.empty, Own.zero],
    fun _ => by simp [Books.empty, Own.zero], fun _ => le_rfl, fun _ => le_rfl⟩

namespace Spent
theorem zero : Spent (.zero : Own ρ) 0 := ⟨by simp [Own.zero], by simp [Own.zero], fun _ => by simp [Own.zero, charge1], fun _ => by simp [Own.zero, charge2]⟩
variable (S : Spent o cur) (L : ρ.Ledgered)
include S L
theorem mono (h : cur ≤ cur') : Spent o cur' :=
  ⟨S.att.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)), S.res.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)),
    fun v => (S.one v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h L.2.2.2.2.2.2.2.1) (energy_nonneg v)),
    fun v => (S.two v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h L.2.2.2.2.2.2.2.2) (energy_nonneg v))⟩
theorem «open» (B : o.Bounds) (h : (o.att + ρ.K : ℝ) ≤ cur * ρ.Qa) (r : o.Room cur) (k : ℕ) :
    Spent { o with att := o.att + ρ.K, slots := o.slots ∪ Ico k (k + ρ.ns) } cur := by
  obtain ⟨r1, r2⟩ := room_exact r B
  have n : (#(o.slots ∪ Ico k (k + ρ.ns)) : ℝ) ≤ #o.slots + ρ.ns := by
    have := card_union_le o.slots (Ico k (k + ρ.ns))
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  exact ⟨by exact_mod_cast h, S.res,
    fun v => (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right n L.reserve1_nonneg) (energy_nonneg v))).trans (r1 v),
    fun v => (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right n L.reserve2_nonneg) (energy_nonneg v))).trans (r2 v)⟩
theorem answer (h : (o.res + 1 : ℝ) ≤ cur * ρ.Q) (m : ℓ ∈ o.slots) (p : Peak ρ.P c) (U1 U2) :
    Spent ⟨o.att, o.res + 1, o.slots.erase ℓ, (I, c) :: o.pairs, U1, U2⟩ cur := by
  have n : (#(o.slots.erase ℓ) : ℝ) = #o.slots - 1 := by rw [← card_erase_add_one m]; simp
  refine ⟨S.att, by exact_mod_cast h, fun v => ?_, fun v => ?_⟩
  · show charge1 ((I, c) :: o.pairs) v + #(o.slots.erase ℓ) * _ * _ ≤ _
    rw [charge1_cons, n]; linarith [S.one v, L.charge1_le p v]
  · show charge2 ((I, c) :: o.pairs) v + #(o.slots.erase ℓ) * _ * _ ≤ _
    rw [charge2_cons, n]; linarith [S.two v, L.charge2_le p I v]
theorem close (s : Finset ℕ) : Spent { o with slots := o.slots \ s } cur :=
  have n : (#(o.slots \ s) : ℝ) ≤ #o.slots := Nat.cast_le.2 (card_le_card sdiff_subset)
  ⟨S.att, S.res,
    fun v => (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right n L.reserve1_nonneg) (energy_nonneg v))).trans (S.one v),
    fun v => (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right n L.reserve2_nonneg) (energy_nonneg v))).trans (S.two v)⟩
end Spent
end RimeCapped.Counts
