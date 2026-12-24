import Refine.Serac.Proof.Turns.Rings
/-! # Lifted wires -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch (Ring node shown step lanesOf)
open Refine.SeedEngine.Batch.Build (vec)
open Turn
open seed_engine (lifts.add)
variable {r : run.Run} {m h n : ℕ}

theorem two_zero (hh : h ≤ 64) : (2 : GR m h) ^ 64 = 0 := by
  have : ((2 ^ h : ℕ) : GR m h) = 0 := by
    rw [← map_natCast (AdjoinRoot.of _), ZMod.natCast_self, map_zero]
  rw [show 64 = h + (64 - h) by omega, pow_add, show (2 : GR m h) ^ h = 0 by exact_mod_cast this, zero_mul]
theorem cast_mod (hh : h ≤ 64) {a : ℕ} {c k : ℤ} (e : (a : ℤ) = c + k * 2 ^ 64) : (a : GR m h) = c := by
  have := congrArg (Int.cast : ℤ → GR m h) e
  rw [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, two_zero hh, mul_zero, add_zero] at this
  exact this
theorem pointsG_length (l) : (pointsG m h n l).length = n := by simp [pointsG]
theorem pointsG_zero (k) : pointsG m h n (List.replicate k 0#u64) = List.replicate n 0 := by
  refine List.ext_getElem (by simp [pointsG]) fun i _ _ => ?_
  simp only [pointsG, List.getElem_map, List.getElem_replicate, laneG, along, List.getElem_range]
  refine Finset.sum_eq_zero fun c _ => ?_
  have : (nats (List.replicate k 0#u64))[c * n + i]! = 0 := by
    simp only [nats, List.map_replicate, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  rw [this]; simp
theorem pointsG_neg (hh : h ≤ 64) {a b : List U64} (hl : b.length = a.length)
    (e : ∀ i (h1 : i < a.length) (h2 : i < b.length), (b[i].val + a[i].val) % 2 ^ 64 = 0) : pointsG m h n b = (pointsG m h n a).map (-·) := by
  simp only [pointsG, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [laneG, along, Function.comp, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← neg_mul]
  congr 1
  by_cases hc : c * n + i < a.length
  · rw [getElem!_pos _ _ (by simpa [nats, hl] using hc), getElem!_pos _ _ (by simpa [nats] using hc)]
    simp only [nats, List.getElem_map]
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero (e _ hc (hl ▸ hc))
    rw [cast_mod hh (c := -(a[c * n + i].val : ℤ)) (k := k) (by have := congrArg (Nat.cast : ℕ → ℤ) hk; push_cast at this ⊢; linarith)]
    simp
  · rw [getElem!_neg _ _ (by simpa [nats, hl] using hc), getElem!_neg _ _ (by simpa [nats] using hc)]
    simp

theorem lifted_fixed {x : Wire × Public} {under y} (e : lifted m h n x under r = some y) : y.2 = r := by
  unfold lifted at e
  obtain ⟨a, -, e⟩ := (reads_point _).bind e
  obtain ⟨ϱ, -, e⟩ := (reads_ring _ _ _).bind e
  obtain ⟨b, -, e⟩ := (reads_told _).bind e
  obtain ⟨θ, -, e⟩ := (reads_numbers _).bind e
  have rd : Reads (under.elim (pure (List.replicate n false)) fun u => do clear (← told u)) := by
    cases under
    · exact reads_pure _
    · exact (reads_told _).then reads_clear
  obtain ⟨bits, -, e⟩ := rd.bind e
  obtain ⟨-, e⟩ := need_bind e
  split at e
  · rcases bind_some e with ⟨_, _, f, rfl⟩ | ⟨_, _, f, -⟩ <;> cases f; rfl
  · cases pure_some e; rfl
/-- One lifted wire, against a call of add with a weight that is c modulo 2^64. -/
theorem lifted_add (hm : Degree m) {x : Wire × Public} {under y} (e : lifted m h n x under r = some y) :
    ∃ rho squares kept, run.Run.wide r x.1 = ok rho ∧ run.Run.public_wide r x.2 = ok squares ∧ y.2 = r ∧
      (under = none → kept = none) ∧ (∀ u, under = some u → ∃ b, kept = some b ∧ run.Run.public_bits r u = ok b) ∧
      ∀ (into : Slice U64) (w : U64) (c k : ℤ) t, into.val.length = m * n → (1 ≤ h → h ≤ 64 → pointsG m h n into.val = t) →
        (w.val : ℤ) = c + k * 2 ^ 64 → lifts.add into rho squares kept w ⦃ res out => out.val.length = m * n ∧ match y.1 with
          | .error err => res = .Err err
          | .ok v => res = .Ok () ∧ (1 ≤ h → h ≤ 64 → pointsG m h n out.val = plusTimes t c v) ⦄ := by
  unfold lifted at e
  obtain ⟨a, p1, e⟩ := (reads_point _).bind e
  obtain ⟨ϱ, p2, e⟩ := (reads_ring _ _ _).bind e
  obtain ⟨b, p3, e⟩ := (reads_told _).bind e
  obtain ⟨θ, p4, e⟩ := (reads_numbers _).bind e
  obtain ⟨rho, a1, a2, a3, -, rfl⟩ := ring_some p2
  obtain ⟨sq, b1, b2, -, -, rfl⟩ := numbers_some p4
  have rd : Reads (under.elim (pure (List.replicate n false)) fun u => do clear (← told u)) := by
    cases under
    · exact reads_pure _
    · exact (reads_told _).then reads_clear
  obtain ⟨bits, p5, e⟩ := rd.bind e
  obtain ⟨⟨l1, l2, l3⟩, e⟩ := need_bind e
  rw [pointsG_length] at l1
  have ls : sq.val.length = n := by simpa [nats] using l2
  obtain ⟨kept, k1, k2, k3, k4⟩ : ∃ kept : Option (Slice U64), (under = none → kept = none) ∧
      (∀ u, under = some u → ∃ b, kept = some b ∧ run.Run.public_bits r u = ok b) ∧ (∀ s, kept = some s → n ≤ 64 * s.val.length) ∧
      ∀ i < n, kept.elim false (bit ·.val i) = bits[i]! := by
    cases under with
    | none => cases pure_some p5; exact ⟨none, fun _ => rfl, nofun, nofun, fun i hi => by simp [hi]⟩
    | some u =>
      obtain ⟨d, q1, q2⟩ := (reads_told _).bind p5
      obtain ⟨v, c1, c2, -, rfl⟩ := clear_some q2
      have : d.2 = n := by simpa using l3
      refine ⟨some v.deref, nofun, fun _ e => ?_, fun _ e => ?_, fun i hi => ?_⟩
      · cases e; exact ⟨_, rfl, public_bits_eq q1 c1⟩
      · cases e; rw [deref_val, c2]; omega
      · simp [this, hi, deref_val]
  refine ⟨rho.deref, sq.deref, kept, wide_eq p1 a1, public_wide_eq p3 b1, ?_, k1, k2, fun into w c k t hi ht hw => ?_⟩
  · split at e
    · rcases bind_some e with ⟨_, _, f, rfl⟩ | ⟨_, _, f, -⟩ <;> cases f; rfl
    · cases pure_some e; rfl
  refine spec_mono (liftsAdd' hm into rho.deref sq.deref kept w (by rw [deref_val]; omega) (by rw [deref_val, ls, hi])
    (by rw [deref_val, deref_val, ls, a2, l1]) (by rwa [deref_val, ls])) ?_
  rintro ⟨res, out⟩ g
  simp only [deref_val, uncurry'_pair, ls] at g ⊢
  split at e <;> rename_i odd
  · rcases bind_some e with ⟨_, _, f, rfl⟩ | ⟨_, _, f, -⟩ <;> cases f
    rw [if_pos odd] at g
    exact ⟨g.2 ▸ hi, g.1⟩
  · cases pure_some e
    rw [if_neg odd] at g
    refine ⟨g.2.1.trans hi, g.1, fun h1 h2 => ?_⟩
    rw [← ht h1 h2]
    refine List.ext_getElem (by simp [pointsG, plusTimes]) fun i i1 _ => ?_
    have i1 : i < n := by simpa [pointsG] using i1
    simp [pointsG, plusTimes, g.2.2 h h1 h2 i i1, cast_mod h2 hw, k4 i i1, l1, i1]

end Refine.Serac.Proof
