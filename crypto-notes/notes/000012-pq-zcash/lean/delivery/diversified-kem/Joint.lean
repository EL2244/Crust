/- Joint uniformity of the rounding errors, soundness of acceptance, and ranges. -/
import Scheme
import Round
import Loops
set_option linter.deprecated false
namespace DiversifiedKem
open Finset

abbrev Dith := (Fin 4 → P) × (Fin 4 → P) × P
/-- [0,2^20)^(4x256) x [0,2^21)^(4x256) x [0,2^27)^256 -/
def box : Set Dith := {p | (∀ j i, 0 ≤ p.1 j i ∧ p.1 j i < 2 ^ 20) ∧
  (∀ k i, 0 ≤ p.2.1 k i ∧ p.2.1 k i < 2 ^ 21) ∧ ∀ i, 0 ≤ p.2.2 i ∧ p.2.2 i < 2 ^ 27}

/-- triangular map: the third family may read the first dither in any way -/
theorem tri (yb yu : Fin 4 → P) (yv : (Fin 4 → P) → P) :
    Set.BijOn (fun p : Dith => ((fun j i => (yb j i + p.1 j i) % 2 ^ 20,
      fun k i => (yu k i + p.2.1 k i) % 2 ^ 21, fun i => (yv p.1 i + p.2.2 i) % 2 ^ 27) : Dith))
      box box := by
  refine ⟨fun p _ => ⟨fun j i => ?_, fun j i => ?_, fun i => ?_⟩, ?_, ?_⟩
  · simp only; omega
  · simp only; omega
  · simp only; omega
  · rintro ⟨a, b, c⟩ ⟨h1, h2, h3⟩ ⟨a', b', c'⟩ ⟨g1, g2, g3⟩ e
    simp only [Prod.mk.injEq] at e h1 h2 h3 g1 g2 g3 ⊢
    obtain ⟨e1, e2, e3⟩ := e
    obtain rfl : a = a' := by
      funext j i
      have := congrFun (congrFun e1 j) i; have := h1 j i; have := g1 j i; omega
    refine ⟨rfl, ?_, ?_⟩
    · funext j i
      have := congrFun (congrFun e2 j) i; have := h2 j i; have := g2 j i; omega
    · funext i
      have := congrFun e3 i; have := h3 i; have := g3 i; omega
  · rintro ⟨a, b, c⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    refine ⟨(fun j i => (a j i - yb j i) % 2 ^ 20, fun k i => (b k i - yu k i) % 2 ^ 21,
      fun i => (c i - yv (fun j i => (a j i - yb j i) % 2 ^ 20) i) % 2 ^ 27),
      ⟨fun j i => ?_, fun j i => ?_, fun i => ?_⟩, ?_⟩
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · simp only [Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · funext j i; have := h1 j i; omega
      · funext j i; have := h2 j i; omega
      · funext i; have := h3 i; omega

variable {R : Type} [CommRing R] (co : R ≃+ (Fin 256 → Zq))

/-- the residues (y + t) mod D of the three roundings, as a function of the dithers -/
def resid (A : Fin 4 → Fin 4 → R) (s e r e1 : Fin 4 → R) (e2 : R) (p : Dith) : Dith :=
  (fun j i => (toZ co (∑ k, A j k * s k + e j) i + p.1 j i) % 2 ^ 20,
   fun k i => (toZ co (∑ j, r j * A j k + e1 k) i + p.2.1 k i) % 2 ^ 21,
   fun i => (toZ co (∑ j, r j * LfR co 12 (RdR co 12 (∑ k, A j k * s k + e j) (p.1 j)) (p.1 j) + e2) i
     + p.2.2 i) % 2 ^ 27)

/-- for all fixed A, s, e, r, e1, e2 the residues are a permutation of the dithers -/
theorem resid_bij (A : Fin 4 → Fin 4 → R) (s e r e1 : Fin 4 → R) (e2 : R) :
    Set.BijOn (resid co A s e r e1 e2) box box :=
  tri (fun j => toZ co (∑ k, A j k * s k + e j)) (fun k => toZ co (∑ j, r j * A j k + e1 k))
    (fun t => toZ co (∑ j, r j * LfR co 12 (RdR co 12 (∑ k, A j k * s k + e j) (t j)) (t j) + e2))

/-- the noise from the residues; it does not read A -/
def noiseOf (s e r e1 : Fin 4 → R) (e2 : R) (x : Dith) : R :=
  ∑ j, r j * (e j + ofZ co (fun i => 2 ^ 19 - x.1 j i))
    - ∑ k, (e1 k + ofZ co (fun i => 2 ^ 20 - x.2.1 k i)) * s k
    + e2 + ofZ co (fun i => 2 ^ 26 - x.2.2 i)

variable (O : Ora R)

theorem xi_resid (dk : W) (d : Ix) (G : (Fin 4 → R) × (Fin 4 → R) × R) :
    xi co O dk d G = noiseOf co (O.S dk) (O.E dk d (O.F dk d)) G.1 G.2.1 G.2.2
      (resid co (O.X d (O.F dk d)).1 (O.S dk) (O.E dk d (O.F dk d)) G.1 G.2.1 G.2.2
        ((O.X d (O.F dk d)).2, O.Tu, O.Tv)) := by
  simp only [xi, noiseOf, resid, eps, Addr, Nat.reduceSub]

/-- an acceptance is an opening -/
theorem dec_sound (dk : W) (c : Ct) (ad : W) (cx : Ix → Option W) (d : Ix) (mu : Seed) (K : W)
    (h : Dec co O dk c ad cx = some (d, mu, K)) :
    (∀ j, 247 ≤ j → mu j = false) ∧ d = c.x ^^^ O.M mu ad ∧
      (c, K) = Enc co O (Addr co O dk d) mu ad (cx d) := by
  have hz := (dec_w 6 (fun i => inp (zI co O dk c i))).2
  rw [pos6] at hz
  simp only [Dec] at h
  generalize (dec 6 (fun i => inp (zI co O dk c i))).1 = m at h hz
  split_ifs at h with e
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨hz, rfl, Prod.ext e.symm rfl⟩

/-- every packed value fits its field -/
theorem ranges (dk : W) (d : Ix) (a : Address) (mu : Seed) (ad : W) (cx : Option W) :
    (∀ j i, 0 ≤ (Addr co O dk d).b j i ∧ (Addr co O dk d).b j i < 2 ^ 12) ∧
    (∀ k i, 0 ≤ (Enc co O a mu ad cx).1.u k i ∧ (Enc co O a mu ad cx).1.u k i < 2 ^ 11) ∧
    (∀ i, 0 ≤ (Enc co O a mu ad cx).1.v i ∧ (Enc co O a mu ad cx).1.v i < 32) :=
  ⟨fun _ _ => Rd_range 12 (by norm_num) _ _, fun _ _ => Rd_range 11 (by norm_num) _ _,
    fun _ => ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩⟩

/-- for v (b < 32): each value b has exactly D preimages -/
theorem rd_fibre_v (t : ℤ) (c : Bool) (b : ℤ) (h0 : 0 ≤ b) (h1 : b < 32) :
    ((Finset.Ico (0 : ℤ) (2 ^ 32)).filter (fun y => (Rd 5 y t + 16 * bit c) % 32 = b)).card
      = 2 ^ (32 - 5) := by
  rw [← rd_fibre 5 (by norm_num) t ((b - 16 * bit c) % 32) (by omega) (by omega)]
  refine congrArg Finset.card (Finset.filter_congr fun y _ => ?_)
  have := Rd_range 5 (by norm_num) y t
  omega

#print axioms resid_bij
#print axioms xi_resid
#print axioms dec_sound
#print axioms ranges
#print axioms rd_fibre_v
end DiversifiedKem
