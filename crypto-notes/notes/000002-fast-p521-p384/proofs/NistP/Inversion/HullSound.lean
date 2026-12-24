import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import NistP.Inversion.DivstepLemmas
import NistP.Inversion.Hull

/-!
# Soundness of the step-count checker
-/
namespace NistP.Inversion

/-- The point `(x, z)` lies in the slab. -/
def Slab.Mem (s : Slab) (x z : ℝ) : Prop := |(s.a : ℝ) * x + s.b * z| ≤ s.c

/-- The point `(x, z)` lies in every slab of the list. -/
def Poly.Mem (P : Poly) (x z : ℝ) : Prop := ∀ s ∈ P, s.Mem x z

private theorem cast_natAbs (i : Int) : ((i.natAbs : ℕ) : ℝ) = |(i : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem Slab.cross_cast (s t : Slab) : (s.cross t : ℝ) = |(s.a : ℝ) * t.b - s.b * t.a| := by
  unfold Slab.cross
  rw [cast_natAbs]
  show |((s.a * t.b - s.b * t.a : Int) : ℝ)| = _
  push_cast; rfl

theorem pairImplies_sound {s t w : Slab} (h : pairImplies s t w = true) {x z : ℝ}
    (hs : s.Mem x z) (ht : t.Mem x z) : w.Mem x z := by
  simp only [pairImplies, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : (w.cross t : ℝ) * s.c + (s.cross w : ℝ) * t.c ≤ (s.cross t : ℝ) * w.c := by
    exact_mod_cast h1
  have h2' : (0 : ℝ) < (s.cross t : ℝ) := by exact_mod_cast h2
  simp only [Slab.cross_cast] at h1' h2'
  unfold Slab.Mem at *
  refine le_of_mul_le_mul_left (le_trans ?_ h1') h2'
  rw [← abs_mul]
  have : ((s.a : ℝ) * t.b - s.b * t.a) * (w.a * x + w.b * z) =
      (w.a * t.b - w.b * t.a) * (s.a * x + s.b * z) + (s.a * w.b - s.b * w.a) * (t.a * x + t.b * z) := by
    ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr

theorem anyPair_sound {w first : Slab} {x z : ℝ} (hf : first.Mem x z) :
    ∀ (ts : List Slab) (s : Slab), anyPair w first s ts = true → s.Mem x z → Poly.Mem ts x z → w.Mem x z
  | [], _, h, hs, _ => pairImplies_sound h hs hf
  | t :: ts, s, h, hs, hts => by
    simp only [anyPair, Bool.or_eq_true] at h
    have ht : t.Mem x z := hts t (by simp)
    rcases h with h | h
    · exact pairImplies_sound h hs ht
    · exact anyPair_sound hf ts t h ht fun u hu => hts u (by simp [hu])

theorem Poly.implies_sound {P : Poly} {w : Slab} (h : P.implies w = true) {x z : ℝ} (hP : P.Mem x z) :
    w.Mem x z := by
  cases P with
  | nil => simp [Poly.implies] at h
  | cons s ts =>
    have hs := hP s (by simp)
    exact anyPair_sound hs ts s h hs fun u hu => hP u (by simp [hu])

theorem Poly.maps_sound {P Q : Poly} {A B : Nat} {p q r s : Int} (h : P.maps A B p q r s Q = true)
    (hB : 0 < B) {x z : ℝ} (hP : P.Mem x z) :
    Q.Mem ((A : ℝ) / B * (p * x + q * z)) ((A : ℝ) / B * (r * x + s * z)) := by
  intro w hw
  have := Poly.implies_sound (List.all_eq_true.1 h w hw) hP
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  unfold Slab.Mem at *
  push_cast at this
  have e : (w.a : ℝ) * (A / B * (p * x + q * z)) + w.b * (A / B * (r * x + s * z)) =
      (A * (w.a * p + w.b * r) * x + A * (w.a * q + w.b * s) * z) / B := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hB', div_le_iff₀ hB']
  linarith

private theorem abs_same {a b x z : ℝ} (h : 0 ≤ a * b) (h' : 0 ≤ x * z) :
    |a * x + b * z| = |a| * |x| + |b| * |z| := by
  rw [← abs_mul, ← abs_mul]
  apply (abs_add_eq_add_abs_iff _ _).2
  have : 0 ≤ (a * x) * (b * z) := by nlinarith [mul_nonneg h h']
  exact mul_nonneg_iff.1 this

theorem Poly.excludes_sound {P : Poly} {u v d : Nat} (h : P.excludes u v d = true) {x z : ℝ}
    (hP : P.Mem x z) (hu : (u : ℝ) ≤ d * |x|) (hv : (v : ℝ) ≤ d * |z|) : False := by
  have hd : (0 : ℝ) ≤ d := by positivity
  have key : ∀ s ∈ P, s.c * d < s.a.natAbs * u + s.b.natAbs * v →
      |(s.a : ℝ) * x + s.b * z| = |(s.a : ℝ)| * |x| + |(s.b : ℝ)| * |z| → False := by
    intro s hs hlt e
    have h1 : (s.c : ℝ) * d < (s.a.natAbs : ℕ) * u + (s.b.natAbs : ℕ) * v := by exact_mod_cast hlt
    rw [cast_natAbs, cast_natAbs] at h1
    have h2 := hP s hs
    unfold Slab.Mem at h2
    rw [e] at h2
    have := mul_le_mul_of_nonneg_left hu (abs_nonneg (s.a : ℝ))
    have := mul_le_mul_of_nonneg_left hv (abs_nonneg (s.b : ℝ))
    have := mul_le_mul_of_nonneg_right h2 hd
    nlinarith
  simp only [Poly.excludes, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
    Nat.blt_eq] at h
  rcases h with (⟨⟨s, hs, s1, s2⟩, ⟨t, ht, t1, t2⟩⟩ | ⟨h0, h⟩) | ⟨h0, h⟩
  · rcases le_total 0 (x * z) with hxz | hxz
    · exact key s hs s2 (abs_same (by exact_mod_cast s1) hxz)
    · refine key t ht t2 ?_
      have t1' : (t.a : ℝ) * t.b ≤ 0 := by exact_mod_cast t1
      have := abs_same (a := t.a) (b := -t.b) (x := x) (z := -z) (by linarith) (by linarith)
      simpa using this
  · have := Poly.implies_sound h hP
    simp only [Slab.Mem, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero, abs_mul,
      abs_of_nonneg hd, Nat.cast_sub h0] at this
    push_cast at this; linarith
  · have := Poly.implies_sound h hP
    simp only [Slab.Mem, Int.cast_natCast, Int.cast_zero, zero_mul, zero_add, abs_mul,
      abs_of_nonneg hd, Nat.cast_sub h0] at this
    push_cast at this; linarith

namespace Cert
variable {C : Cert}

/-- The numeric side conditions, over the reals. -/
structure Numbers (C : Cert) : Prop where
  B : 0 < C.B
  T : 0 < C.T
  down : 0 < C.down
  downE : C.down ≤ C.E
  Eup : C.E ≤ C.up
  len : 0 < C.phases.length

theorem checkNumbers_sound (h : C.checkNumbers = true) : C.Numbers := by
  simp only [checkNumbers, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h
  exact ⟨a, b, c, d, e, f⟩

theorem box_mem (hN : C.Numbers) (F i G j m : Nat) (x z : ℝ) :
    (C.box F i G j m).Mem x z ↔
      C.T * |x| ≤ F * ((i : ℝ) / C.E) ^ m ∧ C.T * |z| ≤ G * ((j : ℝ) / C.E) ^ m := by
  have hE : (0 : ℝ) < C.E := by exact_mod_cast lt_of_lt_of_le hN.down hN.downE
  have hEm : (0 : ℝ) < (C.E : ℝ) ^ m := by positivity
  have h1 : |(C.T : ℝ) * C.E ^ m| = C.T * C.E ^ m := abs_of_nonneg (by positivity)
  simp only [box, Poly.Mem, Slab.Mem, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero, zero_add, abs_mul, div_pow,
    ← mul_div_assoc, le_div_iff₀ hEm]
  push_cast
  rw [h1]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

private theorem pick_eq (hN : C.Numbers) (b : Bool) (x : Nat) :
    (C.pick b x : ℝ) = C.E * ((x : ℝ) / C.E) ^ (bit b).toNat := by
  have hE : (0 : ℝ) < C.E := by exact_mod_cast lt_of_lt_of_le hN.down hN.downE
  cases b
  · simp [pick, bit]
  · simp only [pick, bit, ite_true]; simp; field_simp

/-- One step in the real plane: each map allowed at counter `y` leads into the next set. -/
theorem maps_of_check (hN : C.Numbers) {p p' : Phase} (hT : C.checkTails p p' = true)
    (hS : ∀ i < 2 * C.D + 2, C.checkState p p' ((i : Int) - C.D - 1) = true) (y : Int) {x z : ℝ}
    (h : (C.polyAt p y).Mem x z) :
    (C.polyAt p' (y + bit p.kind.inc)).Mem (C.A / C.B * x) (C.A / C.B * (z / 2)) ∧
    (0 ≤ y → (C.polyAt p' (-y - bit p.kind.off)).Mem (C.A / C.B * z)
      (C.A / C.B * ((z + sign p.kind.swapAdd * x) / 2))) ∧
    (y < 0 → (C.polyAt p' (y + bit p.kind.inc)).Mem (C.A / C.B * x)
      (C.A / C.B * ((z + sign p.kind.keepAdd * x) / 2))) := by
  have hB : (0 : ℝ) < C.B := by exact_mod_cast hN.B
  have hE : (0 : ℝ) < C.E := by exact_mod_cast lt_of_lt_of_le hN.down hN.downE
  by_cases hy : -(C.D : Int) - 1 ≤ y ∧ y ≤ C.D
  · have hs := hS (y + C.D + 1).toNat (by omega)
    rw [show (((y + C.D + 1).toNat : Int) - C.D - 1) = y by omega] at hs
    simp only [checkState, Bool.and_eq_true] at hs
    have h2B : 0 < 2 * C.B := by have := hN.B; omega
    refine ⟨?_, fun h0 => ?_, fun h0 => ?_⟩
    · convert Poly.maps_sound hs.1 h2B h using 1 <;> push_cast <;> field_simp <;> ring
    · have := hs.2; rw [ite_eq_left h0] at this
      convert Poly.maps_sound this h2B h using 1 <;> push_cast <;> field_simp <;> ring
    · have := hs.2; rw [ite_eq_right (by omega)] at this
      convert Poly.maps_sound this h2B h using 1 <;> push_cast <;> field_simp <;> ring
  · simp only [checkTails, Bool.and_eq_true, decide_eq_true_eq] at hT
    obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
    obtain ⟨α, hα⟩ : ∃ α : ℝ, (C.up : ℝ) / C.E = α := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β : ℝ, (C.down : ℝ) / C.E = β := ⟨_, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L : ℝ, (C.A : ℝ) / C.B = L := ⟨_, rfl⟩
    have hL0 : 0 ≤ L := by rw [← hL]; positivity
    have hβ0 : 0 < β := hβ ▸ div_pos (by exact_mod_cast hN.down) hE
    have hβα : β ≤ α := hα ▸ hβ ▸
      div_le_div_of_nonneg_right (by exact_mod_cast hN.downE.trans hN.Eup) hE.le
    rw [hL]
    have hα0 : 0 < α := hβ0.trans_le hβα
    have hA : (C.A : ℝ) = L * C.B := by rw [← hL]; field_simp
    have hBE : (0 : ℝ) < C.B * C.E := by positivity
    have hi := bit_cases p.kind.inc
    have ho := bit_cases p.kind.off
    have half : ∀ σ : Bool, |L * ((z + sign σ * x) / 2)| ≤ L / 2 * (|x| + |z|) := fun σ => by
      have : |z + sign σ * x| ≤ |x| + |z| := by
        refine (abs_add_le _ _).trans ?_
        rcases sign_cases σ with e | e <;> simp [e, add_comm]
      rw [abs_mul, abs_of_nonneg hL0, abs_div, abs_two]
      linarith [mul_le_mul_of_nonneg_left this hL0]
    have hx : |L * x| = L * |x| := by rw [abs_mul, abs_of_nonneg hL0]
    have hz : |L * z| = L * |z| := by rw [abs_mul, abs_of_nonneg hL0]
    have hz2 : |L * (z / 2)| = L / 2 * |z| := by
      rw [abs_mul, abs_of_nonneg hL0, abs_div, abs_two]; ring
    have hT0 : (0 : ℝ) ≤ C.T := by positivity
    by_cases hpos : (C.D : Int) < y
    · -- large positive counter
      obtain ⟨m, hm⟩ : ∃ m : ℕ, y = C.D + 1 + m := ⟨(y - C.D - 1).toNat, by omega⟩
      rw [polyAt, ite_eq_left hpos, show (y - C.D - 1).toNat = m by omega, box_mem hN, hα, hβ] at h
      obtain ⟨h1, h2⟩ := h
      have hm1 : β ^ m ≤ α ^ m := pow_le_pow_left₀ hβ0.le hβα m
      have r1 : L * p.fp ≤ p'.fp * α ^ (bit p.kind.inc).toNat := by
        have : (C.A : ℝ) * p.fp * C.E ≤ C.B * p'.fp * C.pick p.kind.inc C.up := by exact_mod_cast t1
        rw [pick_eq hN, hα, hA] at this
        exact le_of_mul_le_mul_right (by linarith) hBE
      have r2 : L / 2 * p.gp ≤ p'.gp * β ^ (bit p.kind.inc).toNat := by
        have : (C.A : ℝ) * p.gp * C.E ≤ 2 * C.B * p'.gp * C.pick p.kind.inc C.down := by
          exact_mod_cast t2
        rw [pick_eq hN, hβ, hA] at this
        exact le_of_mul_le_mul_right (by linarith) hBE
      have r3 : L * p.gp ≤ p'.fm * β ^ (bit p.kind.off).toNat := by
        have : (C.A : ℝ) * p.gp * C.E ≤ C.B * p'.fm * C.pick p.kind.off C.down := by exact_mod_cast t3
        rw [pick_eq hN, hβ, hA] at this
        exact le_of_mul_le_mul_right (by linarith) hBE
      have r4 : L / 2 * (p.fp + p.gp) ≤ p'.gm * α ^ (bit p.kind.off).toNat := by
        have : (C.A : ℝ) * (p.fp + p.gp) * C.E ≤ 2 * C.B * p'.gm * C.pick p.kind.off C.up := by
          exact_mod_cast t4
        rw [pick_eq hN, hα, hA] at this
        exact le_of_mul_le_mul_right (by linarith) hBE
      have hαm : 0 ≤ α ^ m := by positivity
      have hβm : 0 ≤ β ^ m := by positivity
      refine ⟨?_, fun _ => ?_, fun h0 => by omega⟩
      · rw [polyAt, ite_eq_left (by omega),
          show (y + bit p.kind.inc - C.D - 1).toNat = m + (bit p.kind.inc).toNat by omega, box_mem hN, hα, hβ,
          hx, hz2, pow_add, pow_add]
        constructor
        · linarith [mul_le_mul_of_nonneg_left h1 hL0, mul_le_mul_of_nonneg_left r1 hαm]
        · linarith [mul_le_mul_of_nonneg_left h2 hL0, mul_le_mul_of_nonneg_left r2 hβm]
      · rw [polyAt, ite_eq_right (by omega), ite_eq_left (by omega),
          show (-(-y - bit p.kind.off) - C.D - 1).toNat = m + (bit p.kind.off).toNat by omega,
          box_mem hN, hα, hβ, hz, pow_add, pow_add]
        constructor
        · linarith [mul_le_mul_of_nonneg_left h2 hL0, mul_le_mul_of_nonneg_left r3 hβm]
        · have g1 : (p.gp : ℝ) * β ^ m ≤ p.gp * α ^ m := by gcongr
          linarith [mul_le_mul_of_nonneg_left (half p.kind.swapAdd) hT0,
            mul_le_mul_of_nonneg_left h1 hL0, mul_le_mul_of_nonneg_left (h2.trans g1) hL0,
            mul_le_mul_of_nonneg_left r4 hαm]
    · -- large negative counter
      obtain ⟨m, hm⟩ : ∃ m : ℕ, y + bit p.kind.inc = -(C.D + 1 + m) :=
        ⟨(-(y + bit p.kind.inc) - C.D - 1).toNat, by omega⟩
      rw [polyAt, ite_eq_right hpos, ite_eq_left (by omega),
        show (-y - C.D - 1).toNat = m + (bit p.kind.inc).toNat by omega, box_mem hN, hα, hβ] at h
      obtain ⟨h1, h2⟩ := h
      have hm1 : β ^ (m + (bit p.kind.inc).toNat) ≤ α ^ (m + (bit p.kind.inc).toNat) :=
        pow_le_pow_left₀ hβ0.le hβα _
      have g1 : (p.fm : ℝ) * β ^ (m + (bit p.kind.inc).toNat) ≤
        p.fm * α ^ (m + (bit p.kind.inc).toNat) := by gcongr
      have r5 : L * p.fm * β ^ (bit p.kind.inc).toNat ≤ p'.fm := by
        have : (C.A : ℝ) * p.fm * C.pick p.kind.inc C.down ≤ C.B * p'.fm * C.E := by exact_mod_cast t5
        rw [pick_eq hN, hβ, hA] at this
        exact le_of_mul_le_mul_right (by linarith) hBE
      have r6 : L / 2 * (p.fm + p.gm) * α ^ (bit p.kind.inc).toNat ≤ p'.gm := by
        have : (C.A : ℝ) * (p.fm + p.gm) * C.pick p.kind.inc C.up ≤ 2 * C.B * p'.gm * C.E := by
          exact_mod_cast t6
        rw [pick_eq hN, hα, hA] at this
        exact le_of_mul_le_mul_right (by linarith) hBE
      have hαm : 0 ≤ α ^ m := by positivity
      have hβm : 0 ≤ β ^ m := by positivity
      have h1' := h1.trans g1
      rw [pow_add] at h1 h2 h1'
      have hf : C.T * (L * |x|) ≤ p'.fm * β ^ m := by
        linarith [mul_le_mul_of_nonneg_left h1 hL0, mul_le_mul_of_nonneg_left r5 hβm]
      have hg : C.T * (L / 2 * (|x| + |z|)) ≤ p'.gm * α ^ m := by
        linarith [mul_le_mul_of_nonneg_left h1' hL0, mul_le_mul_of_nonneg_left h2 hL0,
          mul_le_mul_of_nonneg_left r6 hαm]
      have e : C.polyAt p' (y + bit p.kind.inc) = C.box p'.fm C.down p'.gm C.up m := by
        rw [polyAt, ite_eq_right (by omega), ite_eq_left (by omega),
          show (-(y + bit p.kind.inc) - C.D - 1).toNat = m by omega]
      refine ⟨?_, fun h0 => by omega, fun _ => ?_⟩
      · rw [e, box_mem hN, hα, hβ, hx, hz2]
        refine ⟨hf, le_trans ?_ hg⟩
        have := abs_nonneg x
        gcongr; linarith
      · rw [e, box_mem hN, hα, hβ, hx]
        exact ⟨hf, (mul_le_mul_of_nonneg_left (half _) hT0).trans hg⟩

theorem phase_mod (k : Nat) : C.phase (k % C.phases.length) = C.phase k := by simp [phase]

theorem phase_mod_succ (k : Nat) : C.phase (k % C.phases.length + 1) = C.phase (k + 1) := by
  simp [phase]

/-- What `check` says, phase by phase (so that a long check can be split). -/
structure Valid (C : Cert) : Prop where
  numbers : C.checkNumbers = true
  phases : ∀ k < C.phases.length, C.checkPhase k = true

theorem Valid.of_check (h : C.check = true) : C.Valid := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1, h.2⟩

/-- The certificate is about the rule `r`. -/
def Describes (C : Cert) (r : Rule) : Prop := ∀ k, r k = (C.phase k).kind

/-- STATUS: soundness of the checker: if `f` is odd and `t (f, g)` lies in the set of phase 0 and the
starting counter, then after `n` steps `L^n t (f, g)` lies in the set of phase `n` and the current
counter. -/
theorem invariant (hC : C.Valid) {r : Rule} (hr : C.Describes r) (s : State) (hf : s.f % 2 = 1) (t : ℝ)
    (h0 : (C.polyAt (C.phase 0) s.y).Mem (t * s.f) (t * s.g)) (n : Nat) :
    (C.polyAt (C.phase n) (run r s n).y).Mem (((C.A : ℝ) / C.B) ^ n * t * (run r s n).f)
      (((C.A : ℝ) / C.B) ^ n * t * (run r s n).g) := by
  have hN := checkNumbers_sound hC.numbers
  induction n with
  | zero => simpa [run] using h0
  | succ n ih =>
    have hp := hC.phases (n % C.phases.length) (Nat.mod_lt _ hN.len)
    simp only [checkPhase, phase_mod, phase_mod_succ, Bool.and_eq_true, List.all_eq_true,
      List.mem_range] at hp
    obtain ⟨m1, m2, m3⟩ := maps_of_check hN hp.1 hp.2 _ ih
    have hc := step_cases (r n) (run r s n) (run_odd r s hf n)
    show (C.polyAt _ (step _ _).y).Mem (_ * ((step _ _).f : ℝ)) (_ * ((step _ _).g : ℝ))
    rw [← hr n] at m1 m2 m3
    rcases hc with ⟨_, e1, e2, e3⟩ | ⟨_, hy, e1, e2, e3⟩ | ⟨_, hy, e1, e2, e3⟩
    · have e3' := congrArg (Int.cast : Int → ℝ) e3
      push_cast at e3'
      rw [e1, e2]; convert m1 using 1
      · ring
      · rw [← e3']; ring
    · have e3' := congrArg (Int.cast : Int → ℝ) e3
      push_cast at e3'
      rw [e1, e2]; convert m2 hy using 1
      · ring
      · rw [pow_succ]; linear_combination (C.A / C.B : ℝ) ^ n * (C.A / C.B) * t / 2 * e3'
    · have e3' := congrArg (Int.cast : Int → ℝ) e3
      push_cast at e3'
      rw [e1, e2]; convert m3 hy using 1
      · ring
      · rw [pow_succ]; linear_combination (C.A / C.B : ℝ) ^ n * (C.A / C.B) * t / 2 * e3'

theorem checkStart_sound {lo hi : Int} {d e : Nat} (h : C.checkStart lo hi d e = true) (hd : 0 < d)
    {x z : ℝ} (hx0 : 0 ≤ x) (hx : e * x ≤ d) (h1 : lo * x ≤ d * z) (h2 : d * z ≤ hi * x) :
    (C.polyAt (C.phase 0) 0).Mem x z := by
  intro s hs
  have := List.all_eq_true.1 h s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have a : (((s.a * d + s.b * lo).natAbs : ℕ) : ℝ) ≤ s.c * e := by exact_mod_cast this.1
  have b : (((s.a * d + s.b * hi).natAbs : ℕ) : ℝ) ≤ s.c * e := by exact_mod_cast this.2
  rw [cast_natAbs, abs_le] at a b
  push_cast at a b
  have hcx := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) s.c)
  have a1 := mul_le_mul_of_nonneg_right a.1 hx0
  have a2 := mul_le_mul_of_nonneg_right a.2 hx0
  have b1 := mul_le_mul_of_nonneg_right b.1 hx0
  have b2 := mul_le_mul_of_nonneg_right b.2 hx0
  unfold Slab.Mem
  refine le_of_mul_le_mul_right ?_ hd'
  rw [← abs_of_pos hd', ← abs_mul, abs_of_pos hd', abs_le]
  rcases le_total 0 (s.b : ℝ) with hb | hb
  · have := mul_le_mul_of_nonneg_left h1 hb
    have := mul_le_mul_of_nonneg_left h2 hb
    constructor <;> linarith
  · have := mul_le_mul_of_nonpos_left h1 hb
    have := mul_le_mul_of_nonpos_left h2 hb
    constructor <;> linarith

theorem tailExcludes_sound (hN : C.Numbers) {S G s g d m₀ : Nat} (h : C.tailExcludes S G s g d m₀ = true)
    (m : Nat) {a b : ℝ} (h1 : C.T * a ≤ S * ((C.down : ℝ) / C.E) ^ m)
    (h2 : C.T * b ≤ G * ((C.up : ℝ) / C.E) ^ m) (ha : (s : ℝ) ≤ d * a) (hb : (g : ℝ) ≤ d * b) :
    False := by
  have hE : (0 : ℝ) < C.E := by exact_mod_cast lt_of_lt_of_le hN.down hN.downE
  have hT0 : (0 : ℝ) ≤ C.T := by positivity
  have hd : (0 : ℝ) ≤ d := by positivity
  simp only [tailExcludes, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases le_or_gt m₀ m with hm | hm
  · have a1 : (S : ℝ) * C.down ^ m₀ * d < s * C.T * C.E ^ m₀ := by exact_mod_cast h.1
    have a2 : (S : ℝ) * ((C.down : ℝ) / C.E) ^ m₀ * d < s * C.T := by
      rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; exact a1
    have a3 : ((C.down : ℝ) / C.E) ^ m ≤ ((C.down : ℝ) / C.E) ^ m₀ :=
      pow_le_pow_of_le_one (by positivity) ((div_le_one hE).2 (by exact_mod_cast hN.downE)) hm
    have a4 : (S : ℝ) * ((C.down : ℝ) / C.E) ^ m ≤ S * ((C.down : ℝ) / C.E) ^ m₀ := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left ha hT0, mul_le_mul_of_nonneg_left (h1.trans a4) hd]
  · have h' := h.2.resolve_left (by omega)
    have a1 : (G : ℝ) * C.up ^ (m₀ - 1) * d < g * C.T * C.E ^ (m₀ - 1) := by exact_mod_cast h'
    have a2 : (G : ℝ) * ((C.up : ℝ) / C.E) ^ (m₀ - 1) * d < g * C.T := by
      rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; exact a1
    have a3 : ((C.up : ℝ) / C.E) ^ m ≤ ((C.up : ℝ) / C.E) ^ (m₀ - 1) :=
      pow_le_pow_right₀ ((one_le_div hE).2 (by exact_mod_cast hN.Eup)) (by omega)
    have a4 : (G : ℝ) * ((C.up : ℝ) / C.E) ^ m ≤ G * ((C.up : ℝ) / C.E) ^ (m₀ - 1) := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left hb hT0, mul_le_mul_of_nonneg_left (h2.trans a4) hd]

theorem excludes_sound (hN : C.Numbers) {p : Phase} {u v d : Nat} (h : C.excludes p u v d = true)
    (y : Int) {x z : ℝ} (hP : (C.polyAt p y).Mem x z) (hu : (u : ℝ) ≤ d * |x|)
    (hv : (v : ℝ) ≤ d * |z|) : False := by
  simp only [excludes, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  unfold polyAt at hP
  split_ifs at hP with h1 h2
  · rw [box_mem hN] at hP
    exact tailExcludes_sound hN h.1.1 _ hP.2 hP.1 hv hu
  · rw [box_mem hN] at hP
    exact tailExcludes_sound hN h.1.2 _ hP.1 hP.2 hu hv
  · exact Poly.excludes_sound (h.2 _ (by omega)) hP hu hv

/-- The inputs covered by a start check: `0 ≤ t f ≤ d / e` and `lo f ≤ d g ≤ hi f`. -/
theorem start_mem {lo hi : Int} {d e : Nat} (h : C.checkStart lo hi d e = true) (hd : 0 < d) {f g : Int}
    {t : ℝ} (ht : 0 ≤ t) (h0 : 0 ≤ f) (hf : e * (t * f) ≤ d) (h1 : lo * f ≤ d * g) (h2 : d * g ≤ hi * f) :
    (C.polyAt (C.phase 0) (start f g).y).Mem (t * (start f g).f) (t * (start f g).g) := by
  have h0' : (0 : ℝ) ≤ f := by exact_mod_cast h0
  have h1' : (lo : ℝ) * f ≤ d * g := by exact_mod_cast h1
  have h2' : (d : ℝ) * g ≤ hi * f := by exact_mod_cast h2
  refine checkStart_sound h hd (by simp only [start]; positivity) hf ?_ ?_ <;> simp only [start]
  · linarith [mul_le_mul_of_nonneg_left h1' ht]
  · linarith [mul_le_mul_of_nonneg_left h2' ht]

/-- STATUS: if no set of phase `n` has a point with `d |x| ≥ u`, `d |z| ≥ v`, and `L^n t` is large enough,
then no run from a start with odd `f` and `t (f, g) ∈ K` has `|f| ≥ q` and `|g| ≥ q'` after `n` steps. -/
theorem not_large (hC : C.Valid) {r : Rule} (hr : C.Describes r) (s : State) (hf : s.f % 2 = 1) {t : ℝ}
    (ht : 0 ≤ t) (h0 : (C.polyAt (C.phase 0) s.y).Mem (t * s.f) (t * s.g)) {n u v d : Nat} {q q' : Int}
    (hx : C.excludes (C.phase n) u v d = true)
    (hu : (u : ℝ) ≤ d * (((C.A : ℝ) / C.B) ^ n * t * q)) (hv : (v : ℝ) ≤ d * (((C.A : ℝ) / C.B) ^ n * t * q')) :
    |(run r s n).f| < q ∨ |(run r s n).g| < q' := by
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  have hs : (0 : ℝ) ≤ ((C.A : ℝ) / C.B) ^ n * t := by positivity
  have h1 : (q : ℝ) ≤ |((run r s n).f : ℝ)| := by exact_mod_cast hcon.1
  have h2 : (q' : ℝ) ≤ |((run r s n).g : ℝ)| := by exact_mod_cast hcon.2
  refine excludes_sound (checkNumbers_sound hC.numbers) hx _ (invariant hC hr s hf t h0 n)
    (hu.trans ?_) (hv.trans ?_) <;> rw [abs_mul, abs_of_nonneg hs] <;> gcongr

/-- STATUS: if the checker accepts a certificate for the rule, the start `(lo, hi, d)` and the end
`(n, M, q, q')`, then for every odd `f` with `0 ≤ f ≤ M` and `lo f ≤ d g ≤ hi f`, after `n` steps
`|f| < q` or `|g| < q'`. -/
theorem final_sound (hC : C.Valid) {r : Rule} (hr : C.Describes r) {lo hi : Int} {d : Nat}
    (hs : C.checkStart lo hi d d = true) (hd : 0 < d) {n M q q' : Nat} (hM : 0 < M)
    (hx : C.final n M q q' = true) {f g : Int} (hf : f % 2 = 1) (h0 : 0 ≤ f) (hfM : f ≤ M)
    (h1 : lo * f ≤ d * g) (h2 : d * g ≤ hi * f) :
    |(run r (start f g) n).f| < q ∨ |(run r (start f g) n).g| < q' := by
  have hB : (0 : ℝ) < C.B := by exact_mod_cast (checkNumbers_sound hC.numbers).B
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hf' : (M : ℝ)⁻¹ * f ≤ 1 := by
    rw [inv_mul_le_iff₀ hM', mul_one]; exact_mod_cast hfM
  refine not_large hC hr _ hf (t := (M : ℝ)⁻¹) (by positivity)
    (start_mem hs hd (by positivity) h0 (mul_le_of_le_one_right (by positivity) hf') h1 h2) hx ?_ ?_ <;>
    (apply le_of_eq; push_cast; rw [div_pow]; field_simp)

/-- From `L^Y ≥ 2^X` and `(u / d)^X L^Z ≤ L^W` to the scale condition for all sizes. -/
theorem scale_of_linear {A B X Y Z W u d : Nat} (hB : 0 < B) (hAB : B ≤ A) (hX : 0 < X)
    (h1 : 2 ^ X * B ^ Y ≤ A ^ Y) (h2 : u ^ X * A ^ Z * B ^ W ≤ d ^ X * B ^ Z * A ^ W)
    {b n : Nat} (h : Y * b + W ≤ X * n + Z) : (u : ℝ) * 2 ^ b ≤ d * ((A : ℝ) / B) ^ n := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  obtain ⟨L, hL⟩ : ∃ L : ℝ, (A : ℝ) / B = L := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := hL ▸ (one_le_div hB').2 (by exact_mod_cast hAB)
  have hA : (A : ℝ) = L * B := by rw [← hL]; field_simp
  have h1' : (2 : ℝ) ^ X ≤ L ^ Y := by
    have : (2 : ℝ) ^ X * B ^ Y ≤ A ^ Y := by exact_mod_cast h1
    rw [hA, mul_pow] at this
    exact le_of_mul_le_mul_right this (by positivity)
  have h2' : (u : ℝ) ^ X * L ^ Z ≤ d ^ X * L ^ W := by
    have : (u : ℝ) ^ X * A ^ Z * B ^ W ≤ d ^ X * B ^ Z * A ^ W := by exact_mod_cast h2
    rw [hA, mul_pow L, mul_pow L] at this
    exact le_of_mul_le_mul_right (a := (B : ℝ) ^ Z * B ^ W) (by linarith) (by positivity)
  have key : ((u : ℝ) * 2 ^ b) ^ X ≤ (d * L ^ n) ^ X := by
    have hZ : (0 : ℝ) < L ^ Z := by positivity
    refine le_of_mul_le_mul_right ?_ hZ
    calc ((u : ℝ) * 2 ^ b) ^ X * L ^ Z = (u ^ X * L ^ Z) * (2 ^ X) ^ b := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm b X]; ring
      _ ≤ (d ^ X * L ^ W) * (L ^ Y) ^ b := by gcongr
      _ = d ^ X * L ^ (Y * b + W) := by rw [← pow_mul]; ring
      _ ≤ d ^ X * L ^ (X * n + Z) := by gcongr
      _ = (d * L ^ n) ^ X * L ^ Z := by rw [mul_pow (d : ℝ), ← pow_mul, mul_comm n X]; ring
  rw [hL]
  exact le_of_pow_le_pow_left₀ hX.ne' (by positivity) key

/-- The finite check behind a bound for all sizes: `L^Y ≥ 2^X`, `(u e₀ / (d d₀))^X L^Z ≤ L^W`, and every phase
excludes the corner `(q u / d, q' u / d)`. -/
def linear (C : Cert) (d₀ e₀ X Y Z W u d q q' : Nat) : Bool :=
  decide (C.B ≤ C.A) && decide (0 < X) && decide (0 < e₀) && decide (0 < d₀) &&
  decide (2 ^ X * C.B ^ Y ≤ C.A ^ Y) &&
  decide ((u * e₀) ^ X * C.A ^ Z * C.B ^ W ≤ (d * d₀) ^ X * C.B ^ Z * C.A ^ W) &&
  (List.range C.phases.length).all fun k => C.excludes (C.phase k) (q * u) (q' * u) d

/-- STATUS: a bound for all sizes: if the checker accepts, then for odd `0 ≤ f ≤ 2^b` and `lo f ≤ d₀ g ≤ hi f`,
after `n` steps with `Y b + W ≤ X n + Z` we have `|f| < q` or `|g| < q'`. -/
theorem linear_sound (hC : C.Valid) {r : Rule} (hr : C.Describes r) {lo hi : Int} {d₀ e₀ : Nat}
    (hs : C.checkStart lo hi d₀ e₀ = true) {X Y Z W u d q q' : Nat}
    (hl : C.linear d₀ e₀ X Y Z W u d q q' = true) {b n : Nat} (h : Y * b + W ≤ X * n + Z)
    {f g : Int} (hf : f % 2 = 1) (h0 : 0 ≤ f) (hfM : f ≤ 2 ^ b) (h1 : lo * f ≤ d₀ * g) (h2 : d₀ * g ≤ hi * f) :
    |(run r (start f g) n).f| < q ∨ |(run r (start f g) n).g| < q' := by
  have hN := checkNumbers_sound hC.numbers
  simp only [linear, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hl
  obtain ⟨⟨⟨⟨⟨⟨hAB, hX⟩, he⟩, hd⟩, l1⟩, l2⟩, hx⟩ := hl
  have hx' := hx _ (Nat.mod_lt n hN.len)
  rw [phase_mod] at hx'
  have he' : (0 : ℝ) < e₀ := by exact_mod_cast he
  have s := scale_of_linear hN.B hAB hX l1 l2 h
  have s' : (u : ℝ) ≤ d * (((C.A : ℝ) / C.B) ^ n * (d₀ / (e₀ * 2 ^ b))) := by
    rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    push_cast at s; linarith
  have hf' : (f : ℝ) ≤ 2 ^ b := by exact_mod_cast hfM
  refine not_large hC hr _ hf (t := d₀ / (e₀ * 2 ^ b)) (by positivity)
    (start_mem hs hd (by positivity) h0 ?_ h1 h2) hx' ?_ ?_
  · rw [show (e₀ : ℝ) * (d₀ / (e₀ * 2 ^ b) * f) = d₀ * f / 2 ^ b by field_simp,
      div_le_iff₀ (by positivity)]
    gcongr
  · have := mul_le_mul_of_nonneg_left s' (Nat.cast_nonneg (α := ℝ) q)
    push_cast; linarith
  · have := mul_le_mul_of_nonneg_left s' (Nat.cast_nonneg (α := ℝ) q')
    push_cast; linarith

end Cert

end NistP.Inversion
