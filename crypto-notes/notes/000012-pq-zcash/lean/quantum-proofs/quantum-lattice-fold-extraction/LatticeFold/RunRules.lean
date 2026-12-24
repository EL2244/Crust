import QuantumRewinding.RunBounds
import LatticeFold.EarlySteps
/-! Rules for counting runs: tests, amplification, and sequences of measurements. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical
variable {E F G H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {P : Type} (𝒲 : Gates P E)

/-- T u is the effect "the program does not stop" of one program with at most n runs. -/
def Tests (n : ℕ) (T : P → F →ₗ[ℂ] F) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H) (p : P → Prog F H Unit),
    PRuns 𝒲 n p ∧ ∀ u x, ev (T u) x = (p u).wt x
/-- A game whose first stage makes at most a runs and whose second stage makes at most b. The label and the register
depend on the outcome of the first stage alone. -/
def Staged {X Lb : Type} (a b : ℕ) (g : P → Game F G X Lb) : Prop :=
  ∃ (β : Type) (p : P → Prog F G β) (lab : β → Lb) (B : β → X → G →ₗ[ℂ] G) (T : P → β → G →ₗ[ℂ] G),
    PRuns 𝒲 a p ∧ (∀ l, Tests 𝒲 b fun u => T u l) ∧ ∀ u, (g u).Same ((p u).bind fun l => Prog.one ⟨lab l, B l, T u l⟩ 1)

variable {𝒲}
theorem Tests.more {m n} {T : P → F →ₗ[ℂ] F} (h : Tests 𝒲 m T) (k : m ≤ n) : Tests 𝒲 n T :=
  let ⟨H, a, b, c, p, d, e⟩ := h; ⟨H, a, b, c, p, d.more k, e⟩
theorem Tests.after {m n α} {p : P → Prog F G α} (h : PRuns 𝒲 m p) {T : P → G →ₗ[ℂ] G} (k : Tests 𝒲 n T)
    {S : P → F →ₗ[ℂ] F} (e : ∀ u x, ev (S u) x = (p u).ex (fun _ => ev (T u)) x) : Tests 𝒲 (m + n) S := by
  obtain ⟨H, a, b, c, q, d, f⟩ := k
  refine ⟨H, a, b, c, fun u => (p u).bind fun _ => q u, h.bind fun _ => d, fun u x => ?_⟩
  rw [e, Prog.wt, Prog.ex_bind]; exact congrArg ((p u).ex · x) (funext₂ fun _ y => f u y)
theorem runs_mul {m n} {A B : P → F →ₗ[ℂ] F} (a : Runs 𝒲 m A) (b : Runs 𝒲 n B) : Runs 𝒲 (m + n) fun u => A u * B u :=
  (b.comp a).of (fun _ => rfl)
theorem runs_uni {A : F →ₗ[ℂ] F} (h : Uni A) : Runs 𝒲 0 fun _ => A := Runs.free A fun x => (h.norm x).le
theorem phase_conj {V Q : F →ₗ[ℂ] F} (h : Uni V) (θ : ℝ) : phase θ (V† * Q * V) = V† * phase θ Q * V := by
  simp only [phase, mul_add, add_mul, mul_one, h.left, mul_smul_comm, smul_mul_assoc]
theorem runs_gates {m n} {D S : P → F →ₗ[ℂ] F} (d : ∀ θ, Runs 𝒲 m fun u => phase θ (D u))
    (s : ∀ θ, Runs 𝒲 n fun u => phase θ (S u)) : ∀ l, Runs 𝒲 (l.length * (m + n)) fun u => gates (D u) (S u) l
  | [] => (runs_uni Uni.one).more (Nat.zero_le _)
  | a :: l => (runs_mul (runs_gates d s l) (runs_mul (d a.2) (s a.1))).more (by rw [List.length_cons, add_one_mul])
theorem runs_phase {n} {V : P → F →ₗ[ℂ] F} (v : Runs 𝒲 n V) (h : ∀ u, Uni (V u)) {Q : F →ₗ[ℂ] F} (q : Proj Q) (θ : ℝ) :
    Runs 𝒲 (2 * n) fun u => phase θ ((V u)† * Q * V u) :=
  (runs_mul (runs_mul v.adj (runs_uni (phase_uni q θ))) v).of fun u => phase_conj (h u) θ
/-- A measurement in the frame V. -/
theorem framed {n α ι} [Fintype ι] {V : P → F →ₗ[ℂ] F} (v : Runs 𝒲 n V) (o : ι → α) (K : ι → F →ₗ[ℂ] F)
    (h : ∀ x, ∑ i, ‖K i x‖ ^ 2 ≤ ‖x‖ ^ 2) : PRuns 𝒲 (2 * n) fun u => Prog.meas o fun i => (V u)† * K i * V u :=
  ((PRuns.one () v).bind fun _ => (PRuns.free o K h).bind fun a => PRuns.one a v.adj).same (by omega) fun u f _ ψ => by
    simp
theorem sum_cons {n} {Z : Type} [Fintype Z] (f : (Fin (n + 1) → Z) → ℝ) : ∑ W, f W = ∑ z, ∑ W, f (Fin.cons z W) := by
  rw [← (Fin.consEquiv fun _ => Z).sum_comp, Fintype.sum_prod_type]; rfl
theorem runs_seq {m} {Z : Type} [Fintype Z] : ∀ {k} {V : Fin k → P → Z → F →ₗ[ℂ] F},
    (∀ j, PRuns 𝒲 m fun u => Prog.meas id (V j u)) → PRuns 𝒲 (k * m) fun u => Prog.meas id fun W : Fin k → Z => seq fun j => V j u (W j)
  | 0, _, _ => (PRuns.free id (fun _ => 1) fun x => by simp).more (Nat.zero_le _)
  | k + 1, V, h => ((h 0).bind fun z => (runs_seq (V := Fin.tail V) fun j => h j.succ).bind fun W =>
      PRuns.one (Fin.cons z W : Fin (k + 1) → Z) (runs_uni Uni.one)).same (by rw [add_one_mul]; omega) fun u f _ ψ => by
      simp only [Prog.ex_meas, Prog.ex_bind, Prog.ex_one, id, Module.End.one_apply]
      exact sum_cons _
theorem runs_there_back {m} {Z : Type} [Fintype Z] : ∀ {k} {V : Fin k → P → Z → F →ₗ[ℂ] F} {R : Fin k → P → F →ₗ[ℂ] F},
    (∀ j, PRuns 𝒲 m fun u => Prog.meas id (V j u)) → (∀ j, Runs 𝒲 m (R j)) → (∀ j u z, (R j u)† * V j u z = V j u z) →
    PRuns 𝒲 ((2 * k - 1) * m) fun u => Prog.meas id fun W : Fin k → Z => (seq fun j => R j u)† * seq fun j => V j u (W j)
  | 0, _, _, _, _, _ => (PRuns.free id (fun _ => 1† * 1) fun x => by simp [adj_one]).more (Nat.zero_le _)
  | 1, V, R, h, _, e => ((h 0).bind fun z => PRuns.one (fun _ => z) (runs_uni Uni.one)).same (by omega) fun u f _ ψ => by
      simp only [Prog.ex_meas, Prog.ex_bind, Prog.ex_one, id, Module.End.one_apply]
      rw [sum_cons]
      refine sum_congr rfl fun z _ => (Fintype.sum_unique _).trans ?_
      simp only [seq, one_mul, Fin.cons_zero, e]; congr 1; ext i; exact Fin.cases rfl (fun i => i.elim0) i
  | k + 2, V, R, h, r, e => ((h 0).bind fun z => (runs_there_back (V := Fin.tail V) (R := Fin.tail R) (fun j => h j.succ)
      (fun j => r j.succ) fun j => e j.succ).bind fun W => PRuns.one (Fin.cons z W : Fin (k + 2) → Z) (r 0).adj).same
      (by rw [show 2 * (k + 2) - 1 = 2 * (k + 1) - 1 + 1 + 1 by omega, add_one_mul, add_one_mul]; omega) fun u f _ ψ => by
      simp only [Prog.ex_meas, Prog.ex_bind, Prog.ex_one, id]
      rw [sum_cons]
      refine sum_congr rfl fun z _ => sum_congr rfl fun W _ => congrArg _ ?_
      rw [seq, adj_mul]; rfl
theorem tests_reject {m} : ∀ {k} {R : Fin k → P → F →ₗ[ℂ] F}, (∀ j u, Proj (R j u)) →
    (∀ j, PRuns 𝒲 m fun u => Prog.meas id fun b : Bool => if b then R j u else 1 - R j u) →
    ∃ p : P → Prog F F Unit, PRuns 𝒲 (k * m) p ∧ ∀ u x, ev (1 - (seq fun j => R j u)† * seq fun j => R j u) x = (p u).wt x
  | 0, _, _, _ => ⟨_, (PRuns.one () (Runs.free 0 fun x => by simp)).more (Nat.zero_le _), fun u x => by
      simp [ev_rej, seq, Prog.wt]⟩
  | k + 1, R, q, h => by
    obtain ⟨p, a, b⟩ := tests_reject (R := Fin.tail R) (fun j => q j.succ) fun j => h j.succ
    refine ⟨fun u => (Prog.meas id fun b : Bool => if b then R 0 u else 1 - R 0 u).bind fun b => if b then p u else Prog.one () 1,
      ((h 0).bind fun c => ?_).more (n := (k + 1) * m) (m := m + k * m) (by rw [add_one_mul]; omega), fun u x => ?_⟩
    · cases c; exacts [(PRuns.one () (runs_uni Uni.one)).more (Nat.zero_le _), a]
    · have := b u (R 0 u x)
      rw [ev_rej, Prog.wt] at this
      simp only [ev_rej, Prog.wt, Prog.ex_bind, Prog.ex_meas, Fintype.sum_bool, id, if_true, Bool.false_eq_true, if_false,
        Prog.ex_one, Module.End.one_apply, ← this]
      linarith [(q 0 u).pyth x, show ‖seq (fun j => R j u) x‖ = ‖seq (fun j => Fin.tail R j u) (R 0 u x)‖ ^ 1 by simp; rfl,
        show ‖seq (fun j => R j u) x‖ ^ 2 = ‖seq (fun j => Fin.tail R j u) (R 0 u x)‖ ^ 2 from rfl]
theorem runs_finder {m} {X : Type} [Fintype X] : ∀ {k} {R : Fin k → P → F →ₗ[ℂ] F} {C : Fin k → P → X → F →ₗ[ℂ] F},
    (∀ j, PRuns 𝒲 m fun u => Prog.meas id fun o : Option X => o.elim (R j u) (C j u)) →
    PRuns 𝒲 (k * m) fun u => finder (fun j => R j u) fun j => C j u
  | 0, _, _, _ => (PRuns.free (ι := Empty) (fun e => e.elim) (fun _ => 0) fun x => by simp).more (Nat.zero_le _)
  | k + 1, R, C, h => ((h 0).bind (n := k * m) (q := fun u o => o.elim (finder (fun j => Fin.tail R j u) fun j => Fin.tail C j u)
      fun a => Prog.one a 1) fun o => by
        cases o
        exacts [runs_finder fun j => h j.succ, (PRuns.one _ (runs_uni Uni.one)).more (Nat.zero_le _)]).same
      (by rw [add_one_mul]; omega) fun u f _ ψ => by
      rw [finder_succ]
      simp only [Prog.ex_bind, Prog.ex_meas, Fintype.sum_option, id, Option.elim, Prog.ex_one, Module.End.one_apply, add_comm]
      rfl
theorem runs_conj {n} {ι : Type} [Fintype ι] {V : P → ι → F →ₗ[ℂ] F} (v : Runs 𝒲 n fun u => blk (V u)) {K : ι → F →ₗ[ℂ] F}
    (h : ∀ a, Proj (K a)) : Runs 𝒲 (2 * n) fun u => blk fun a => (V u a)† * K a * V u a :=
  (runs_mul (runs_mul v.adj (Runs.free (blk K) (blk_proj h).le)) v).of fun u => by rw [adj_blk]; rfl
theorem tests_lifted {ι T N : Type} [Fintype ι] [Fintype T] [Fintype N] {J : F →ₗ[ℂ] G} (hJ : J† ∘ₗ J = 1)
    {D : ι → T → F →ₗ[ℂ] F} (hD : ∀ i, Orth (D i)) {V : P → G →ₗ[ℂ] G} (B : Runs 𝒲 1 V) (uB : ∀ u, Uni (V u))
    {Q : T → G →ₗ[ℂ] G} (cp : ∀ y, Proj (Q y)) {S : P → T → G →ₗ[ℂ] G} (fl : ∀ u y, (V u)†† * Q y * (V u)† = S u y)
    (l : List (ℝ × ℝ)) {c : ℝ} (c0 : 0 ≤ c) (c1 : c * Fintype.card ι ≤ 1) :
    Tests 𝒲 (2 * l.length + 1) fun u => (blk fun _ => (c : ℂ) • ∑ i, ∑ y,
      (gates (J ∘ₗ D i y ∘ₗ J†) (S u y) l ∘ₗ J ∘ₗ D i y)† ∘ₗ (1 - S u y) ∘ₗ (gates (J ∘ₗ D i y ∘ₗ J†) (S u y) l ∘ₗ J ∘ₗ D i y) :
        Reg N F →ₗ[ℂ] Reg N F) := by
  have K := fun (t : ι × T) => Runs.amp N (((((runs_gates
    (fun θ => runs_uni (phase_uni (proj_iso hJ ((hD t.1).proj t.2)) θ))
    (runs_phase B.adj (fun u => (uB u).adj) (cp t.2)) l).pre J fun x => by
      rw [← ev_gram', hJ, ev_one]).comp B.adj).post _ (cp t.2).compl.le))
  refine ⟨_, _, _, _, _, ((PRuns.free id (fun t : ι × T => (blk fun _ => ((√c : ℝ) : ℂ) • D t.1 t.2 :
    Reg N F →ₗ[ℂ] Reg N F)) fun x => ?_).bind fun t => PRuns.one () (K t)).more (by omega), fun u x => ?_⟩
  · simp only [reg_norm (F := F), blk_ap, LinearMap.smul_apply, nsmul, Real.sq_sqrt c0]
    rw [sum_comm]; refine sum_le_sum fun n _ => ?_
    rw [Fintype.sum_prod_type]
    refine (sum_le_sum fun i _ => (mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left ((hD _).sum_le _ (x n)) c0)).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_comm _ c]
    exact mul_le_of_le_one_left (sq_nonneg _) c1
  · simp only [Prog.wt, Prog.ex_bind, Prog.ex_meas, Prog.ex_one, id, ev_blk, ev_smul, ev_sum]
    simp only [reg_norm (ι := N), amp_ap, blk_ap, LinearMap.smul_apply, map_smul, nsmul, Real.sq_sqrt c0]
    rw [sum_comm]; refine sum_congr rfl fun n _ => ?_
    rw [Fintype.sum_prod_type, mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun y _ => congrArg _ ?_
    rw [ev_conj, LinearMap.comp_apply (1 - Q y), ← (cp y).compl.ev_eq, fl]
    refine Eq.trans ?_ (ev_conj' (V u) _ _)
    refine congrArg (ev · _) ?_
    rw [← fl, LinearMap.adjoint_adjoint]
    show _ = V u * ((1 - Q y) * (V u)†)
    rw [sub_mul, mul_sub, one_mul, (uB u).right, mul_assoc]
end LatticeFold
