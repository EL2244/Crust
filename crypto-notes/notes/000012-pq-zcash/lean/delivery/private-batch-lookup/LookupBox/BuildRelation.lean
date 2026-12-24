import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
/-! The build relation, reply map M, dropped parts E, masks W; the identity M W + E = Rot(c). Any commutative ring. -/
open Finset Matrix
set_option linter.unusedSectionVars false
namespace LookupBox.BuildRelation
variable {A Q ρ ι κ : Type*} [CommRing A] [CommRing Q] [Fintype ρ] [Fintype ι] [Fintype κ]

/-- sigma (x -> x^5), tau (x -> 1/x), chain length T = n/2 - 1. -/
structure Aut (A : Type*) [CommRing A] where
  σ : A →+* A
  τ : A →+* A
  T : ℕ
/-- level l of half h: sigma^l, or tau sigma^l -/
def Aut.at (a : Aut A) (h : Bool) (l : ℕ) : A →+* A := (if h then a.τ else 1) * a.σ ^ l

/-- The short words of one block: table columns as one ring element a row, digits d, dropped parts r. -/
structure Blk (A ρ ι κ : Type*) where
  D : ρ → A
  d1 : Bool → ℕ → ι → A
  r1 : Bool → ℕ → A
  (dA dB dS : κ → A)
  (rA rB rS : A)

/-- An upload: rows, key 1, key 2, shift keys, zero keys (index j >= 1 is used). -/
abbrev Up (A ρ ι κ : Type*) := (ρ → A) × (ι → A) × (κ → A) × (ℕ → κ → A) × (ℕ → κ → A)

/-- Ans: block i of a group whose last block is i + u. Reads the short words and the upload only. -/
def M (a : Aut A) (B : ℕ → Blk A ρ ι κ) (i u : ℕ) (w : Up A ρ ι κ) : A :=
  (B i).D ⬝ᵥ w.1 + ∑ p ∈ univ ×ˢ range a.T, (B i).d1 p.1 p.2 ⬝ᵥ (fun j => a.at p.1 p.2 (w.2.1 j))
    + ((B i).dA ⬝ᵥ (fun j => a.τ (w.2.2.1 j)) + (B i).dB ⬝ᵥ w.2.2.1)
    + ∑ v ∈ range u, (B (i+v+1)).dS ⬝ᵥ w.2.2.2.1 (v+1) + ∑ v ∈ range u, (B (i+v+1)).dB ⬝ᵥ w.2.2.2.2 (v+1)

/-- The dropped parts; rM = sent mask less true mask. -/
def E (a : Aut A) (B : ℕ → Blk A ρ ι κ) (rM : A) (i u : ℕ) (S : ℕ → A) : A :=
  -(∑ p ∈ univ ×ˢ range a.T, (B i).r1 p.1 p.2 * a.at p.1 (p.2+1) (S 0)) - (B i).rA * S 0 - (B i).rB * a.τ (S 0)
    + (rM * S u - ∑ v ∈ range u, (B (i+v+1)).rS * S v)

/-- Public masks and gadgets; row j has mask s -> Tr(ar j * s). -/
structure Par (Q ρ ι κ : Type*) where
  ar : ρ → Q
  ka : ι → Q
  (la mu : κ → Q)
  g1 : ι → ℤ
  g2 : κ → ℤ
def Aut.tr (a : Aut A) (z : A) : A := ∑ p ∈ univ ×ˢ range (a.T + 1), a.at p.1 p.2 z

/-- w = -W S + e + mu. -/
def Wm (a : Aut Q) (P : Par Q ρ ι κ) (S : ℕ → Q) : Up Q ρ ι κ :=
  (fun j => a.tr (P.ar j * S 0), fun j => P.ka j * S 0 - P.g1 j * a.σ (S 0), fun j => P.la j * S 0 - P.g2 j * a.τ (S 0),
   fun v j => P.mu j * S v - P.g2 j * S (v-1), fun v j => P.la j * S v)

def gad (g : ι → ℤ) (d : ι → Q) : Q := ∑ j, g j * d j

/-- The chain on inputs ag h l (half h, level l): ANY digits d and dropped parts r that satisfy it; al h 0 are the ends. -/
structure Chain (a : Aut Q) (P : Par Q ρ ι κ) (ag : Bool → ℕ → Q) (d : Bool → ℕ → ι → Q) (r al : Bool → ℕ → Q) : Prop where
  top : ∀ h, al h a.T = ag h a.T
  dig : ∀ h, ∀ l < a.T, al h (l+1) = r h l + gad P.g1 (d h l)
  step : ∀ h, ∀ l < a.T, al h l = ag h l + d h l ⬝ᵥ fun j => a.at h l (P.ka j)
/-- The build relation of blocks 0..m (c' 0 is free; build takes c' 0 = a0, dA = 0). -/
structure Rel (a : Aut Q) (P : Par Q ρ ι κ) (B : ℕ → Blk Q ρ ι κ) (m : ℕ) (al : ℕ → Bool → ℕ → Q) (c' c : ℕ → Q) : Prop where
  ch : ∀ i ≤ m, Chain a P (fun h l => (B i).D ⬝ᵥ fun j => a.at h l (P.ar j)) (B i).d1 (B i).r1 (al i)
  hA : ∀ i ≤ m, al i false 0 - c' i = (B i).rA + gad P.g2 (B i).dA
  hB : ∀ i ≤ m, al i true 0 + (B i).dA ⬝ᵥ (fun j => a.τ (P.la j)) = (B i).rB + gad P.g2 (B i).dB
  hc : ∀ i ≤ m, c i = c' i + (B i).dB ⬝ᵥ P.la
  hS : ∀ i < m, c i = (B (i+1)).rS + gad P.g2 (B (i+1)).dS
  hc' : ∀ i < m, c' (i+1) = (B (i+1)).dS ⬝ᵥ P.mu

theorem M_add (a : Aut A) (B : ℕ → Blk A ρ ι κ) (i u) (w w' : Up A ρ ι κ) : M a B i u (w + w') = M a B i u w + M a B i u w' := by
  simp only [M, dotProduct, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, mul_add, sum_add_distrib]; ring
theorem M_neg (a : Aut A) (B : ℕ → Blk A ρ ι κ) (i u) (w : Up A ρ ι κ) : M a B i u (-w) = -M a B i u w := by
  simp only [M, dotProduct, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, map_neg, mul_neg, sum_neg_distrib]; ring

theorem E_add (a : Aut A) (B : ℕ → Blk A ρ ι κ) (rM : A) (i u) (S S' : ℕ → A) : E a B rM i u (S + S') = E a B rM i u S + E a B rM i u S' := by
  simp only [E, Pi.add_apply, map_add, mul_add, sum_add_distrib]; ring
/-- Samples are linear in the secrets: the reduction adds -W t_S + t_e to its challenge. -/
theorem Wm_add (a : Aut Q) (P : Par Q ρ ι κ) (S S' : ℕ → Q) : Wm a P (S + S') = Wm a P S + Wm a P S' := by
  simp only [Wm, Aut.tr, Pi.add_apply, map_add, mul_add, sum_add_distrib, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨rfl, ?_, ?_, ?_, rfl⟩ <;> funext <;> simp only [Pi.add_apply] <;> ring

/-- One switch: digits against key masks. -/
theorem sw (f : Q →+* Q) (g : ι → ℤ) (d k : ι → Q) (s s' : Q) :
    d ⬝ᵥ (fun j => f (k j * s - g j * s')) = (d ⬝ᵥ fun j => f (k j)) * f s - gad g d * f s' := by
  simp only [dotProduct, gad, map_sub, map_mul, map_intCast, sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem tele (T : ℕ) (ag al x r t : ℕ → Q) (top : al T = ag T) (st : ∀ l < T, x l = (al l - ag l) * t l - (al (l+1) - r l) * t (l+1)) :
    ∑ l ∈ range (T+1), ag l * t l + ∑ l ∈ range T, x l - ∑ l ∈ range T, r l * t (l+1) = al 0 * t 0 := by
  have : ∀ n ≤ T, ∑ l ∈ range n, ag l * t l + ∑ l ∈ range n, x l - ∑ l ∈ range n, r l * t (l+1) = al 0 * t 0 - al n * t n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, sum_range_succ, sum_range_succ, st n hn]; linear_combination ih (by omega)
  rw [sum_range_succ, ← top]; linear_combination this T le_rfl

variable {a : Aut Q} {P : Par Q ρ ι κ} {B : ℕ → Blk Q ρ ι κ} {m : ℕ} {al : ℕ → Bool → ℕ → Q} {c' c : ℕ → Q}

/-- M W + E = Rot(mask): for every block i and every prefix i + u <= m of the group, under the secret S_u. -/
theorem MW_E (hτ : ∀ z, a.τ (a.τ z) = z) (R : Rel a P B m al c' c) {i u : ℕ} (h : i + u ≤ m) (rM : Q) (S : ℕ → Q) :
    M a B i u (Wm a P S) + E a B rM i u S = (c (i+u) + rM) * S u := by
  have hi : i ≤ m := by omega
  have ch (h : Bool) := tele a.T (fun l => (B i).D ⬝ᵥ fun j => a.at h l (P.ar j)) (al i h)
    (fun l => (B i).d1 h l ⬝ᵥ fun j => a.at h l (P.ka j * S 0 - P.g1 j * a.σ (S 0))) ((B i).r1 h) (fun l => a.at h l (S 0))
    ((R.ch i hi).top h) fun l hl => by
      have e : a.at h l (a.σ (S 0)) = a.at h (l+1) (S 0) := by simp only [Aut.at, pow_succ, ← mul_assoc]; rfl
      rw [sw, e, (R.ch i hi).dig h l hl, (R.ch i hi).step h l hl]; ring
  have tr : (B i).D ⬝ᵥ (fun j => a.tr (P.ar j * S 0)) =
      ∑ h, ∑ l ∈ range (a.T+1), ((B i).D ⬝ᵥ fun j => a.at h l (P.ar j)) * a.at h l (S 0) := by
    simp only [Aut.tr, dotProduct, map_mul, mul_sum, sum_mul, mul_assoc, sum_product]
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
  have sh : ∀ u, i + u ≤ m → ∑ v ∈ range u, (B (i+v+1)).dS ⬝ᵥ (fun j => P.mu j * S (v+1) - P.g2 j * S v)
      + ∑ v ∈ range u, (B (i+v+1)).dB ⬝ᵥ (fun j => P.la j * S (v+1)) - ∑ v ∈ range u, (B (i+v+1)).rS * S v
      = c (i+u) * S u - c i * S 0 := by
    intro u hu
    induction u with
    | zero => simp
    | succ u ih =>
      have s1 := sw (RingHom.id Q) P.g2 (B (i+u+1)).dS P.mu (S (u+1)) (S u)
      have s2 : (B (i+u+1)).dB ⬝ᵥ (fun j => P.la j * S (u+1)) = (B (i+u+1)).dB ⬝ᵥ P.la * S (u+1) := by
        simp only [dotProduct, sum_mul, mul_assoc]
      simp only [RingHom.id_apply] at s1
      rw [sum_range_succ, sum_range_succ, sum_range_succ, s1, s2, ← Nat.add_assoc, R.hc (i+u+1) hu, R.hc' (i+u) hu]
      linear_combination ih (by omega) + S u * R.hS (i+u) hu
  have k1 := sw a.τ P.g2 (B i).dA P.la (S 0) (a.τ (S 0))
  have k2 := sw (RingHom.id Q) P.g2 (B i).dB P.la (S 0) (a.τ (S 0))
  have f0 : a.at false 0 (S 0) = S 0 := rfl
  have t0 : a.at true 0 (S 0) = a.τ (S 0) := rfl
  have c0 := ch false; have c1 := ch true
  simp only [RingHom.id_apply, hτ, f0, t0] at k1 k2 c0 c1
  simp only [M, E, Wm, sum_product, Fintype.sum_bool, add_tsub_cancel_right, tr, k1, k2]
  linear_combination c0 + c1 + sh u h + S 0 * R.hA i hi + a.τ (S 0) * R.hB i hi - S 0 * R.hc i hi

/-- The identity: M w + c S = M mu + M e + E S for w = -W S + e + mu. -/
theorem identity (hτ : ∀ z, a.τ (a.τ z) = z) (R : Rel a P B m al c' c) {i u : ℕ} (h : i + u ≤ m) (rM : Q) (S : ℕ → Q)
    (e μ : Up Q ρ ι κ) :
    M a B i u (-Wm a P S + e + μ) + (c (i+u) + rM) * S u = M a B i u μ + (M a B i u e + E a B rM i u S) := by
  rw [M_add, M_add, M_neg, ← MW_E hτ R h]; ring

/-- The message Dl (1_I, 0) gives Dl Y, Y the sum of the asked rows. -/
theorem M_msg [DecidableEq ρ] (a : Aut A) (B : ℕ → Blk A ρ ι κ) (i u) (Dl : A) (I : Finset ρ) :
    M a B i u (fun j => if j ∈ I then Dl else 0, 0) = Dl * ∑ j ∈ I, (B i).D j := by
  simp [M, dotProduct, mul_sum, mul_comm]

/-- Every table has a build: given digit maps whose digits and remainders satisfy p1 and p2, some blocks with rows D satisfy Rel, with all digits and remainders satisfying p1 and p2, and dA = 0 at block 0. -/
theorem build (a : Aut Q) (P : Par Q ρ ι κ) (D : ℕ → ρ → Q) (p1 : (ι → Q) → Q → Prop) (p2 : (κ → Q) → Q → Prop)
    (h1 : ∀ z, ∃ d r, p1 d r ∧ z = r + gad P.g1 d) (h2 : ∀ z, ∃ d r, p2 d r ∧ z = r + gad P.g2 d) (h0 : p2 0 0) (m : ℕ) :
    ∃ B al c' c, Rel a P B m al c' c ∧ (B 0).dA = 0 ∧ ∀ i, (B i).D = D i ∧ (∀ h l, p1 ((B i).d1 h l) ((B i).r1 h l)) ∧
      p2 (B i).dA (B i).rA ∧ p2 (B i).dB (B i).rB ∧ p2 (B i).dS (B i).rS := by
  choose d1 r1 q1 e1 using h1
  choose d2 r2 q2 e2 using h2
  let ag (i h l) := D i ⬝ᵥ fun j => a.at h l (P.ar j)
  let dn (i h) : ℕ → Q := fun n => Nat.rec (ag i h a.T) (fun n z => ag i h (a.T - (n+1)) + d1 z ⬝ᵥ fun j => a.at h (a.T - (n+1)) (P.ka j)) n
  let al (i h l) := dn i h (a.T - l)
  let dA (i : ℕ) (x : Q) : κ → Q := if i = 0 then 0 else d2 (al i false 0 - x)
  let zB (i : ℕ) (x : Q) := al i true 0 + dA i x ⬝ᵥ fun j => a.τ (P.la j)
  let c' : ℕ → Q := fun n => Nat.rec (al 0 false 0) (fun n x => d2 (x + d2 (zB n x) ⬝ᵥ P.la) ⬝ᵥ P.mu) n
  let c (i : ℕ) := c' i + d2 (zB i (c' i)) ⬝ᵥ P.la
  refine ⟨fun i => ⟨D i, fun h l => d1 (al i h (l+1)), fun h l => r1 (al i h (l+1)), dA i (c' i), d2 (zB i (c' i)), d2 (c (i-1)),
    if i = 0 then 0 else r2 (al i false 0 - c' i), r2 (zB i (c' i)), r2 (c (i-1))⟩, al, c', c,
    ⟨fun i _ => ⟨fun h => by simp [al, dn, ag], fun h l _ => e1 _, fun h l hl => ?_⟩, fun i _ => ?_, fun i _ => e2 _, fun _ _ => rfl,
     fun i _ => e2 _, fun _ _ => rfl⟩, rfl, fun i => ⟨rfl, fun _ _ => q1 _, ?_, q2 _, q2 _⟩⟩
  · have e : a.T - l = (a.T - (l+1)) + 1 := by omega
    have e' : a.T - (a.T - (l+1) + 1) = l := by omega
    simp only [al]; rw [e]; simp only [dn, e', ag]
  · cases i with
    | zero => simp [dA, c', gad]
    | succ i => simpa [dA] using e2 _
  · cases i with
    | zero => simpa [dA] using h0
    | succ i => simpa [dA] using q2 _

/-! Naturality: the same short words read over Z, mod q, or over the reals. -/
def Blk.map (π : A →+* Q) (b : Blk A ρ ι κ) : Blk Q ρ ι κ :=
  ⟨fun j => π (b.D j), fun h l j => π (b.d1 h l j), fun h l => π (b.r1 h l), fun j => π (b.dA j), fun j => π (b.dB j), fun j => π (b.dS j),
   π b.rA, π b.rB, π b.rS⟩
def Up.map (π : A →+* Q) (w : Up A ρ ι κ) : Up Q ρ ι κ :=
  (fun j => π (w.1 j), fun j => π (w.2.1 j), fun j => π (w.2.2.1 j), fun v j => π (w.2.2.2.1 v j), fun v j => π (w.2.2.2.2 v j))
structure Over (π : A →+* Q) (b : Aut A) (a : Aut Q) : Prop where
  σ : ∀ z, π (b.σ z) = a.σ (π z)
  τ : ∀ z, π (b.τ z) = a.τ (π z)
  T : b.T = a.T
theorem Over.at {π : A →+* Q} {b : Aut A} (o : Over π b a) (h l z) : π (b.at h l z) = a.at h l (π z) := by
  have : ∀ l z, π ((b.σ ^ l) z) = (a.σ ^ l) (π z) := fun l => by
    induction l with
    | zero => exact fun _ => rfl
    | succ l ih => intro z; rw [pow_succ, pow_succ]; exact (ih _).trans (congrArg _ (o.σ z))
  cases h
  · exact this l z
  · exact (o.τ _).trans (congrArg _ (this l z))
theorem map_N {π : A →+* Q} {b : Aut A} (o : Over π b a) (B : ℕ → Blk A ρ ι κ) (rM : A) (i u) (S : ℕ → A) (e : Up A ρ ι κ) :
    π (M b B i u e + E b B rM i u S) =
      M a (fun i => (B i).map π) i u (e.map π) + E a (fun i => (B i).map π) (π rM) i u fun v => π (S v) := by
  simp only [M, E, Blk.map, Up.map, dotProduct, map_add, map_sub, map_neg, map_sum, map_mul, o.at, o.τ, o.T]
end LookupBox.BuildRelation
