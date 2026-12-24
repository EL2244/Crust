import Extraction.RoundSoundness
/-! Row systems and the six rounds. F is the bit field (F_2). Slots, gates and
positions in a row count from 0. -/
open Finset Polynomial Classical AllButCoins
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems.NodeRounds
/-- Row systems and the constants of the protocol. J indexes the basis of B, I the packed rows, A1 × A2 the grid,
T2 the columns of the word, E the equations, σ the variables of round 2, Q the strata. -/
structure Sys (F B K : Type) [Field F] [Field B] [Field K] [Algebra F B] (J I A1 A2 T2 E σ Q : Type) where
  (k m d r Θ cb w : ℕ)
  β : Module.Basis J F B
  βs : J → B
  tr : B →ₗ[F] F
  gate : Fin m → MvPolynomial (Fin k) K
  p1 : A1 → K
  p2 : A2 → K
  /-- the cell π of slot c holds the combination of bit rows with these coefficients -/
  co : Fin cb → A1 → A2 → I × J → K
  U : Fin cb → E → A1 → A2 → Fin k → K
  /-- the packing of bits of cells into the word -/
  pk : Fin cb → A2 → Fin k → T2 → K
  mon : E → σ →₀ ℕ
  Dom : Finset B
  /-- K minus K', and bin, of degree at most w = 127 -/
  Th : Finset K
  bin : K → K → F[X]
  St : Q → Finset Dom

namespace Sys
variable {F B K' K J I A1 A2 T2 E σ Q : Type} [Field F] [Field B] [Field K'] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K'] [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E] [Fintype σ]
  [Fintype Q] (S : Sys F B K J I A1 A2 T2 E σ Q)
structure OK : Prop where
  dual : ∀ j j', S.tr (S.βs j * S.β j') = if j' = j then 1 else 0
  (k1 : 1 ≤ S.k) (d1 : 1 ≤ S.d)
  deg : ∀ j, (S.gate j).totalDegree ≤ S.d
  (i1 : Function.Injective S.p1) (i2 : Function.Injective S.p2) (two : 2 ≤ Fintype.card A1)
  mon_inj : Function.Injective S.mon
  mon_deg : ∀ e, (S.mon e).sum (fun _ n => n) ≤ 3
  Th_ne : S.Th.Nonempty
  bin : ∀ θ ∈ S.Th, ∀ γ, (S.bin θ γ).natDegree ≤ S.w ∧ aeval θ (S.bin θ γ) = γ
  disj : ∀ q q', q ≠ q' → Disjoint (S.St q) (S.St q')
  Θ : S.k + S.r - 1 + max (2 * S.r) S.w ≤ S.Θ
abbrev Rows := I × J → Fin S.k → F
abbrev Gam := E → A1 → A2 → Fin S.m → K
def cell (W : S.Rows) (c : Fin S.cb) (a : A1) (b : A2) (n : Fin S.k) : K := ∑ x, S.co c a b x * algebraMap F K (W x n)
/-- ⟨Γ, S(v)⟩ + ⟨U, v⟩ -/
noncomputable def form (G : Fin S.m → K) (U v : Fin S.k → K) : K :=
  ∑ j, G j * MvPolynomial.eval v (S.gate j) + ∑ n, U n * v n
/-- The equations of slot c; y e is ⟨U_0, y⟩. -/
def Eqs (W : S.Rows) (c : Fin S.cb) (Γ : S.Gam) (y : E → K) : Prop :=
  ∀ e, ∑ a, ∑ b, S.form (Γ e a b) (S.U c e a b) (S.cell W c a b) = y e
def word (W : S.Rows) (c : Fin S.cb) (a : A1) (t : T2) : K := ∑ b, ∑ n, S.pk c b n t * S.cell W c a b n
def la (s : σ → K) (e : E) : K := (S.mon e).prod fun i n => s i ^ n
/-- The interpolant on the grid. -/
noncomputable def ex2 (t : A1 → A2 → K) (x1 x2 : K) : K := ex S.p1 (fun a => ex S.p2 (t a) x2) x1
noncomputable def G2 (Γ : S.Gam) (s : σ → K) (x1 x2 : K) (j : Fin S.m) : K := S.ex2 (fun a b => ∑ e, S.la s e * Γ e a b j) x1 x2
noncomputable def U2 (c : Fin S.cb) (s : σ → K) (x1 x2 : K) (n : Fin S.k) : K :=
  S.ex2 (fun a b => ∑ e, S.la s e * S.U c e a b n) x1 x2
noncomputable def U' (c : Fin S.cb) (a' : T2 → K) (x2 : K) (n : Fin S.k) : K := ex S.p2 (fun b => ∑ t, S.pk c b n t * a' t) x2
noncomputable def Gh (G : Fin S.m → K) : K[X] := ∑ j, C (G j) * X ^ (S.m - 1 - j)
noncomputable def Sh (v : Fin S.k → K) : K[X] := ∑ j, C (MvPolynomial.eval v (S.gate j)) * X ^ (j : ℕ)
noncomputable def γ (x1 x2 x5 : K) (x : I × J) : K := ∑ c : Fin S.cb, x5 ^ (c : ℕ) * S.ex2 (fun a b => S.co c a b x) x1 x2
noncomputable def ψh (x1 x2 x5 θ : K) (i : I) : B[X] :=
  ∑ j, C (S.βs j) * (S.bin θ (S.γ x1 x2 x5 (i, j))).map (algebraMap F B)
def Fit (f : I → S.Dom → B) (ψ : I → K'[X]) (g : K'[X]) (p : S.Dom) : Prop :=
  g.eval (algebraMap B K' p) = ∑ i, (ψ i).eval (algebraMap B K' p) * algebraMap B K' (f i p)
/-- The formats, the first four checks for slot c with native value nv, and the fifth and sixth. ρ2 = (variables, a, a'),
ρ3 = (ξ1, ξ3), ρ5 = (θ, ξ5, ξ4). -/
structure Accept (c : Fin S.cb) (y : E → K) (nv : K) (f : I → S.Dom → B) (ψ : I → K'[X]) (g : K'[X])
    (ρ2 : (σ → K) × (A1 → K) × (T2 → K)) (P1 P' : K[X]) (ω : K) (ρ3 : K × K) (P2 : K[X]) (ξ2 : K)
    (v : Fin S.cb → Fin S.k → K) (Jp : K[X]) (ρ5 : S.Th × K × K) (g' : B[X]) (ρ6 : ∀ q, S.St q) : Prop where
  dg : g.degree < (S.k + S.r : ℕ)
  d1 : P1.natDegree ≤ (S.d + 1) * (Fintype.card A1 - 1)
  d' : P'.natDegree ≤ Fintype.card A1 - 1
  d2 : P2.natDegree ≤ (S.d + 1) * (Fintype.card A2 - 1)
  dJ : Jp.natDegree ≤ 2 * S.m - 2
  dg' : g'.natDegree ≤ S.k - 1 + S.w
  c1 : ∑ a, P1.eval (S.p1 a) = ∑ e, S.la ρ2.1 e * y e ∧ ∑ a, ρ2.2.1 a * P'.eval (S.p1 a) = ω
  c2 : ∑ b, P2.eval (S.p2 b) = P1.eval ρ3.1 + ρ3.2 * P'.eval ρ3.1
  c3 : Jp.coeff (S.m - 1) + ∑ n, (S.U2 c ρ2.1 ρ3.1 ξ2 n + ρ3.2 * S.U' c ρ2.2.2 ξ2 n) * v c n = P2.eval ξ2
  c4 : Jp.eval ρ5.2.2 = nv * (S.Sh (v c)).eval ρ5.2.2
  c5 : aeval ρ5.1.1 (cf S.tr g') = ∑ c' : Fin S.cb, ρ5.2.1 ^ (c' : ℕ) * ∑ n, v c' n * ρ5.1.1 ^ (n : ℕ)
  c6 : ∀ q, S.Fit f ψ g (ρ6 q) ∧ g'.eval (ρ6 q).1.1 = ∑ i, (S.ψh ρ3.1 ξ2 ρ5.2.1 ρ5.1 i).eval (ρ6 q).1.1 * f i (ρ6 q)
/-- The conclusion of the test for the multipliers ψ. -/
def Pinned (f : I → S.Dom → B) (ψ : I → K'[X]) : Prop := ∀ g : K'[X], g.degree < (S.k + S.r : ℕ) →
  ∀ G : Finset S.Dom, (∀ p ∈ G, S.Fit f ψ g p) → S.Θ < #G → ∃ (D : B[X]) (fh : I → B[X]), D ≠ 0 ∧ D.natDegree ≤ S.r ∧
    ∀ i, (fh i).degree < (S.k + S.r : ℕ) ∧ ∀ p ∈ G, D.eval p.1 * f i p = (fh i).eval p.1
noncomputable def e3 : ℝ := ((S.d + 1) * (Fintype.card A1 - 1) : ℕ) / Fintype.card K
noncomputable def e4 : ℝ := ((S.d + 1) * (Fintype.card A2 - 1) : ℕ) / Fintype.card K
noncomputable def e5 : ℝ := (max (2 * S.m - 2) (S.k + Fintype.card J * S.r + S.cb - 2) : ℕ) / #S.Th
noncomputable def e6 : ℝ := ((S.Θ : ℝ) / Fintype.card Q) ^ Fintype.card Q / ∏ q, (#(S.St q) : ℝ)
/-- Rounds 2 to 6 are sound for slot c and the rows W. -/
def Sound (f : I → S.Dom → B) (ψ : I → K'[X]) (g : K'[X]) (W : S.Rows) (c : Fin S.cb) (Γ : S.Gam) (y : E → K) : Prop :=
  AllBut ((3 : ℕ) / Fintype.card K) fun ρ2 => ∀ P1 P' ω, AllBut S.e3 fun ρ3 => ∀ P2, AllBut S.e4 fun ξ2 => ∀ v Jp,
    AllBut S.e5 fun ρ5 => ∀ g', AllBut S.e6 fun ρ6 =>
      S.Accept c y ((S.Gh (S.G2 Γ ρ2.1 ρ3.1 ξ2)).eval ρ5.2.2) f ψ g ρ2 P1 P' ω ρ3 P2 ξ2 v Jp ρ5 g' ρ6 →
        S.Eqs W c Γ y ∧ ω = ∑ a, ∑ t, ρ2.2.1 a * S.word W c a t * ρ2.2.2 t

/-! ### The honest functions -/
noncomputable def rr (W : S.Rows) (c : Fin S.cb) (x1 x2 : K) (n : Fin S.k) : K := S.ex2 (fun a b => S.cell W c a b n) x1 x2
noncomputable def Φ (W : S.Rows) (c : Fin S.cb) (Γ : S.Gam) (s : σ → K) (x1 x2 : K) : K :=
  S.form (S.G2 Γ s x1 x2) (S.U2 c s x1 x2) (S.rr W c x1 x2)
noncomputable def Φ' (W : S.Rows) (c : Fin S.cb) (a' : T2 → K) (x1 x2 : K) : K := ∑ n, S.U' c a' x2 n * S.rr W c x1 x2 n
variable {S}
theorem ex2_sum {ι : Type} [Fintype ι] (t : ι → A1 → A2 → K) (u : ι → K) (x1 x2) :
    S.ex2 (fun a b => ∑ x, t x a b * u x) x1 x2 = ∑ x, S.ex2 (t x) x1 x2 * u x := by
  simp only [ex2, ex, mul_sum, sum_mul, mul_assoc]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
theorem coef (G v) : (S.Gh G * S.Sh v).coeff (S.m - 1) = ∑ j, G j * MvPolynomial.eval v (S.gate j) := by
  simp only [Gh, Sh, sum_mul_sum, finset_sum_coeff, mul_mul_mul_comm (C _) _ (C _), ← C_mul, ← pow_add, coeff_C_mul_X_pow]
  refine sum_congr rfl fun j _ => (sum_eq_single j (fun j' _ n => if_neg fun e => n (Fin.ext ?_)) (by simp)).trans (if_pos ?_)
  all_goals have := j.2; omega
theorem GS_deg (G v) : (S.Gh G * S.Sh v).natDegree ≤ 2 * S.m - 2 :=
  natDegree_mul_le.trans ((add_le_add (natDegree_sum_le_of_forall_le _ _ (n := S.m - 1) fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)) (natDegree_sum_le_of_forall_le _ _ (n := S.m - 1) fun j _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt j.2))).trans (by omega))
variable (h : S.OK)
include h
theorem ex2_at (t a b) : S.ex2 t (S.p1 a) (S.p2 b) = t a b := by rw [ex2, ex_at h.i1, ex_at h.i2]
theorem pf2 (t x1) : PF (Fintype.card A2 - 1) (S.ex2 t x1) := PF.sum _ fun a _ => (PF.ex h.i2 (t a)).cmul _
theorem pf_lin {n} {U v : K → Fin S.k → K} (hU : ∀ j, PF n (U · j)) (hv : ∀ j, PF n (v · j)) :
    PF ((S.d + 1) * n) fun x => ∑ j, U x j * v x j := PF.sum _ fun j _ => ((hU j).mul (hv j)).le (by nlinarith [h.d1])
theorem pf_form {n} {G : K → Fin S.m → K} {U v : K → Fin S.k → K}
    (hG : ∀ j, PF n (G · j)) (hU : ∀ j, PF n (U · j)) (hv : ∀ j, PF n (v · j)) :
    PF ((S.d + 1) * n) fun x => S.form (G x) (U x) (v x) :=
  (PF.sum _ fun j _ => ((hG j).mul (PF.mv _ (h.deg j) hv)).le (le_of_eq (by ring))).add (pf_lin h hU hv)
theorem pfP1 (W c Γ s) : PF ((S.d + 1) * (Fintype.card A1 - 1)) fun x => ∑ b, S.Φ W c Γ s x (S.p2 b) :=
  PF.sum _ fun _ _ => pf_form h (fun _ => PF.ex h.i1 _) (fun _ => PF.ex h.i1 _) fun _ => PF.ex h.i1 _
theorem pfP' (W c a') : PF (Fintype.card A1 - 1) fun x => ∑ b, S.Φ' W c a' x (S.p2 b) :=
  PF.sum _ fun _ _ => PF.sum _ fun _ _ => (PF.ex h.i1 _).cmul _
theorem pfP2 (W c Γ s a' x1 x3) : PF ((S.d + 1) * (Fintype.card A2 - 1)) fun x => S.Φ W c Γ s x1 x + x3 * S.Φ' W c a' x1 x :=
  (pf_form h (fun _ => pf2 h _ _) (fun _ => pf2 h _ _) fun _ => pf2 h _ _).add
    ((pf_lin h (fun _ => PF.ex h.i2 _) fun _ => pf2 h _ _).cmul _)
theorem sumΦ (W c Γ s) : ∑ a, ∑ b, S.Φ W c Γ s (S.p1 a) (S.p2 b) =
    ∑ e, S.la s e * ∑ a, ∑ b, S.form (Γ e a b) (S.U c e a b) (S.cell W c a b) := by
  have : ∀ a b, S.rr W c (S.p1 a) (S.p2 b) = S.cell W c a b := fun a b => funext fun n => ex2_at h _ a b
  simp only [mul_sum]
  refine (sum_congr rfl fun a _ => (sum_congr rfl fun b _ => ?_).trans sum_comm).trans sum_comm
  simp only [Φ, this, form, G2, U2, ex2_at h, sum_mul, mul_add, mul_sum, sum_add_distrib, mul_assoc]
  exact congrArg₂ _ sum_comm sum_comm
theorem sumΦ' (W c a') (a0 : A1 → K) : ∑ a, a0 a * ∑ b, S.Φ' W c a' (S.p1 a) (S.p2 b) =
    ∑ a, ∑ t, a0 a * S.word W c a t * a' t := by
  simp only [Φ', rr, U', ex2_at h, ex_at h.i2, word, sum_mul, mul_sum]
  refine sum_congr rfl fun a _ => ((sum_congr rfl fun _ _ => sum_comm).trans sum_comm).trans ?_
  simp only [mul_comm, mul_left_comm]
theorem tr_dual (j) (p : B[X]) : cf S.tr (C (S.βs j) * p) = cf (S.β.coord j) p := by
  ext n
  have : S.tr ∘ₗ LinearMap.mulLeft F (S.βs j) = S.β.coord j := S.β.ext fun j' => by simp [h.dual, Finsupp.single_apply]
  rw [cf_coeff, cf_coeff, coeff_C_mul, ← this]; rfl
theorem ψ_deg (x1 x2 x5) (θ : S.Th) (i) : (S.ψh x1 x2 x5 θ i).natDegree ≤ S.w :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (h.bin θ θ.2 _).1)
/-- Tr of Σ ψ̂_i p_i at θ reads the components of the p_i with weights γ. -/
theorem tr_read (x1 x2 x5) (θ : S.Th) (p : I → B[X]) : aeval θ.1 (cf S.tr (∑ i, S.ψh x1 x2 x5 θ i * p i)) =
    ∑ c : Fin S.cb, x5 ^ (c : ℕ) * ∑ x, S.ex2 (fun a b => S.co c a b x) x1 x2 * aeval θ.1 (cf (S.β.coord x.2) (p x.1)) := by
  simp only [ψh, sum_mul, mul_comm (C (S.βs _)) (map _ _), mul_assoc, map_sum, cf_mul, tr_dual h, map_mul, (h.bin θ θ.2 _).2,
    γ, mul_sum, Fintype.sum_prod_type]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
end Sys
end TapeTheorems.NodeRounds
