import QuantumRewinding.ConcreteDefinition
import QuantumRewinding.ThreeRoundErrors
/-! The three-round instance joined to the proof format: the bad sets of a three-round type, their bounds eps, the wires W*, and what a good pair gives. -/
open Finset Polynomial
noncomputable section
namespace QuantumRewinding
open Classical Sig

/-- π maps the uniform law to the uniform law. -/
def Unif {X Y : Type} [Fintype X] [Fintype Y] (π : X → Y) : Prop :=
  ∀ T : Finset Y, (univ.filter fun x => π x ∈ T).card * Fintype.card Y = T.card * Fintype.card X
/-- How a three-round type reads strings and challenges.  Each slot has its own constraints. -/
structure LigT (S : Sig) (Lin Trp : Type) (k0 k1 k2 : ℕ) where
  L : S.Slot → Lig S.K S.Pos Lin Trp (S.Cont × S.Str) k0 k1 S.k
  col : S.Str → Fin k1 → S.K
  m2 : S.Str → S.K[X]
  (g g' : S.Slot → S.Str → S.K[X])
  π1 : S.Rs → S.K
  π2 : S.Rs → Lin ⊕ Trp × Fin k0 → S.K
  π3 : S.Rs → Fin k2 → S.Pos

namespace LigT
variable {S : Sig} {Lin Trp : Type} [Fintype Lin] [Fintype Trp] {k0 k1 k2 : ℕ} (T : LigT S Lin Trp k0 k1 k2)
/-- Message i and challenge i of a prefix. -/
def pm (p : S.Pre) (i : ℕ) : S.Str := p.2.2.2.2.1.getD i default
def pc (p : S.Pre) (i : ℕ) : S.Val := p.2.2.2.2.2.getD i (0, default)
/-- The wires W* of a prefix of round 2 or 3, and the bad sets. -/
def W (p : S.Pre) : Fin k1 → Fin k0 → S.K := (T.L p.1).W (T.col ∘ p.2.2.1) (T.π1 (pc p 0).2.2) (T.m2 (pm p 1))
def bad (p : S.Pre) : ℕ → Finset S.Rs
  | 0 => univ.filter fun x => T.π1 x ∈ (T.L p.1).B1 (T.col ∘ p.2.2.1)
  | 1 => univ.filter fun x => T.π2 x ∈ (T.L p.1).B2 (p.2.1, pm p 0) (T.col ∘ p.2.2.1) (T.π1 (pc p 0).2.2) (T.m2 (pm p 1))
  | _ => univ.filter fun x => T.π3 x ∈ (T.L p.1).B3 k2 (T.col ∘ p.2.2.1) (T.π1 (pc p 0).2.2) (T.m2 (pm p 1)) (pc p 1).1
      (T.π2 (pc p 1).2.2) (T.g p.1 (pm p 2)) (T.g' p.1 (pm p 2))
/-- ε₁ = k₁ℓ/|K|, ε₂ = 1/|K|, ε₃ = (5/8)^k₂. -/
def eps (S : Sig) (k0 k1 k2 : ℕ) : ℕ → ℝ
  | 0 => k1 * (8 * k0) / Fintype.card S.K
  | 1 => 1 / Fintype.card S.K
  | _ => (5 / 8) ^ k2
/-- The type τ of D has three rounds and these bad sets, and Dn with the native values makes the tests of the format. -/
structure Is (D : RoundNodeSpec S) (τ : S.Ty) : Prop where
  u1 : Unif T.π1
  u2 : Unif T.π2
  u3 : Unif T.π3
  r : D.rounds τ = 3 ∧ 3 ≤ S.r
  B : ∀ p : S.Pre, p.2.2.2.1.1.1 = τ → D.B p = univ.filter fun v => v.2.2 ∈ T.bad p p.2.2.2.1.2.1
  tests : ∀ c R f z nv m ch, z.1.1 = τ → D.dn (z, nv) m f → D.fits (z, nv) c R ch →
    (T.m2 (m 1)).degree < k0 ∧ (T.g c (m 2)).degree < (3 * k0 : ℕ) ∧ (T.g' c (m 2)).degree < (3 * k0 : ℕ) ∧
    ∑ s, (T.g c (m 2)).eval ((T.L c).σ s) = (T.L c).nv (R, m 0) (T.π2 (ch 1).2.2) ∧
    ∑ s, (T.g' c (m 2)).eval ((T.L c).σ s) = D.y τ (last (trunc z 2)).2 c ∧
    ∀ j, (T.L c).fit (T.col ∘ f) (T.π1 (ch 0).2.2) (T.m2 (m 1)) (ch 1).1 (T.π2 (ch 1).2.2) (T.g c (m 2)) (T.g' c (m 2))
      (T.π3 (ch 2).2.2 j)
theorem unif_le {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] {π : X → Y} (u : Unif π) {U : Finset Y} {ε : ℝ}
    (h : (U.card : ℝ) ≤ ε * Fintype.card Y) : ((univ.filter fun x => π x ∈ U).card : ℝ) ≤ ε * Fintype.card X := by
  have p : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have e : ((univ.filter fun x => π x ∈ U).card : ℝ) * Fintype.card Y = U.card * Fintype.card X := by exact_mod_cast u U
  refine le_of_mul_le_mul_right ?_ p
  rw [e, mul_right_comm]; exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
variable {T} {D : RoundNodeSpec S} {τ : S.Ty} (h : T.Is D τ)
include h
theorem Is.bad_le (p : S.Pre) (i : ℕ) : ((T.bad p i).card : ℝ) ≤ eps S k0 k1 k2 i * Fintype.card S.Rs := by
  have c : (0 : ℝ) < Fintype.card S.K := by exact_mod_cast Fintype.card_pos
  have : Nonempty (Fin k2 → S.Pos) := ⟨T.π3 default⟩
  rcases i with _ | _ | i
  · refine le_trans (le_of_eq (by congr 2)) (unif_le h.u1 (U := (T.L p.1).B1 (T.col ∘ p.2.2.1)) ?_)
    rw [eps, div_mul_cancel₀ _ c.ne']
    exact_mod_cast ((T.L p.1).B1_card _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  · refine le_trans (le_of_eq (by congr 2; ext; simp [bad])) (unif_le h.u2 (U := (T.L p.1).B2 (p.2.1, pm p 0) (T.col ∘ p.2.2.1)
      (T.π1 (pc p 0).2.2) (T.m2 (pm p 1))) ?_)
    rw [eps, div_mul_eq_mul_div, one_mul, le_div_iff₀ c]
    exact_mod_cast (T.L p.1).B2_card _ _ _ _
  · exact le_trans (le_of_eq (by congr 2; ext; simp [bad])) (unif_le h.u3 ((T.L p.1).B3_card k2 (T.col ∘ p.2.2.1)
      (T.π1 (pc p 0).2.2) (T.m2 (pm p 1)) (pc p 1).1 (T.π2 (pc p 1).2.2) (T.g p.1 (pm p 2)) (T.g' p.1 (pm p 2))))
theorem Is.dens (p : S.Pre) (e : p.2.2.2.1.1.1 = τ) :
    ((D.ok p.2.2.2.1 ∩ D.B p).card : ℝ) ≤ eps S k0 k1 k2 p.2.2.2.1.2.1 * (D.ok p.2.2.2.1).card := by
  set Z : Finset (Fin S.bm → Bool) := univ.filter fun x => ∀ j : Fin S.bm, j < D.b p.2.2.2.1.1.1 p.2.2.2.1.2.1 → x j = false
  have a : D.ok p.2.2.2.1 ∩ D.B p = univ ×ˢ Z ×ˢ T.bad p p.2.2.2.1.2.1 := by ext v; simp [h.B p e, RoundNodeSpec.ok, Z]
  have b : D.ok p.2.2.2.1 = univ ×ˢ Z ×ˢ univ := by ext v; simp [RoundNodeSpec.ok, Z]
  rw [a, b]
  simp only [card_product, card_univ, Nat.cast_mul, mul_left_comm (eps S k0 k1 k2 _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.bad_le p _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
theorem Is.good {c : S.Slot} {R : S.Cont} {f : S.Pos → S.Str} {z : S.Pt} {m : ℕ → S.Str} {ch : ℕ → S.Val} (e : z.1.1 = τ)
    (g : D.good c R f z m ch) : (T.L c).res (R, m 0) (T.W (pre c R f (trunc z 1) m ch)) = 0 ∧
    D.y τ (last (trunc z 2)).2 c
      = (ch 1).1 ⬝ᵥ fun n => T.W (pre c R f (trunc z 1) m ch) ((T.L c).loc n).1 ((T.L c).loc n).2 := by
  obtain ⟨nb, nv, a, b⟩ := g
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := h.tests c R f z nv m ch e a b
  have r := h.r.2
  have n : ∀ i < 3, (ch i).2.2 ∉ T.bad (c, R, f, trunc z i, (List.range (i + 1)).map m, (List.range i).map ch) i :=
    fun i hi k => nb i (by rw [RoundNodeSpec.rd, e, h.r.1]; exact hi) (by
      rw [h.B _ e]
      simpa only [pre, show ((trunc z i).2.1 : ℕ) = i from min_eq_left (by omega), mem_filter, mem_univ, true_and] using k)
  rw [pre, show ((trunc z 1).2.1 : ℕ) = 1 from min_eq_left (by omega)]
  exact (T.L c).good (fun k => n 0 (by omega) (mem_filter.2 ⟨mem_univ _, k⟩))
    (fun k => n 1 (by omega) (mem_filter.2 ⟨mem_univ _, k⟩)) (fun k => n 2 (by omega) (mem_filter.2 ⟨mem_univ _, k⟩))
    t1 t2 t3 t4 t5 t6
end LigT

end QuantumRewinding
