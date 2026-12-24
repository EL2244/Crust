import TableFilling.Chain
import TableFilling.Counted
/-! The passes that the extractor and its games make. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical Fmt

section
variable {E G H P : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {X : Type} [Fintype X]
theorem iso_back {𝒲 : Gates P E} {α : P → E →ₗ[ℂ] G} {a : G →ₗ[ℂ] H} (ha : a† ∘ₗ a = 1) (h : Iso 𝒲 fun u => a ∘ₗ α u) :
    Iso 𝒲 α := by
  have i : ∀ x, a† (a x) = x := LinearMap.congr_fun ha
  have c : ∀ x, ‖a† x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x => by
    simpa using adj_bound (T := a) zero_le_one (fun x => by rw [iso_norm ha, one_mul]) x
  refine ⟨fun u => gram_eq Proj.one fun x => ?_, (h.one.post _ c).of fun u => by ext1 x; exact (i _).symm,
    ((h.two.pre a fun x => (iso_norm ha x).le).post _ c).of fun u => ?_⟩
  · rw [← iso_norm ha]; exact iso_norm (h.iso u) x
  · ext1 x
    simp only [adjoint_comp, two_mul, LinearMap.sub_apply, LinearMap.add_apply, comp_apply, map_sub, map_add,
      Module.End.one_apply, i]
/-- A flag, beside the control bit 0 and clean ancillas. -/
def clean (a : X) : Reg Bool E →ₗ[ℂ] Reg (Bool × Bool × X) E :=
  col fun i => if i.1 = false ∧ i.2.2 = a then cmp i.2.1 else 0
theorem clean_iso (a : X) : (clean a : Reg Bool E →ₗ[ℂ] _)† ∘ₗ clean a = 1 := gram_eq Proj.one fun x => by
  have : ∀ (p : Prop) [Decidable p] c, ‖(if p then cmp c else 0 : Reg Bool E →ₗ[ℂ] E) x‖ ^ 2 = if p then ‖x c‖ ^ 2 else 0 :=
    fun p _ c => by split_ifs <;> simp [cmp_apply]
  simp [clean, col_norm, Fintype.sum_prod_type, reg_norm x, this]
theorem clean_adj (a : X) (y : Reg (Bool × Bool × X) E) (h : ∀ c b, y (false, c, b) = 0) : (clean a)† y = 0 := by
  rw [clean, adj_col, row_ap]
  refine sum_eq_zero fun ⟨i, c, b⟩ _ => ?_
  cases i
  · rw [h, map_zero]
  · simp
/-- The test accepts. -/
def yes : Reg (Bool × Bool × X) E →ₗ[ℂ] Reg (Bool × Bool × X) E := blk fun i => if i.1 = true ∧ i.2.1 = true then 1 else 0
theorem yes_proj : Proj (yes : Reg (Bool × Bool × X) E →ₗ[ℂ] _) := blk_proj fun _ => Proj.one.ite _
theorem yes_norm (y : Reg (Bool × Bool × X) E) : ‖yes y‖ ^ 2 = ∑ a, ‖y (true, true, a)‖ ^ 2 := by
  simp [yes, reg_norm, Fintype.sum_prod_type]
theorem test_ex {M : E →ₗ[ℂ] E} (h : Pos M) (k : M ≼ 1) : ∃ T : E →ₗ[ℂ] Reg (Bool × Bool × Bool) E,
    (∀ x, ‖T x‖ ^ 2 = ‖x‖ ^ 2) ∧ (∀ x c a, T x (false, c, a) = 0) ∧ ∀ x, ∑ a, ‖T x (true, true, a)‖ ^ 2 = ev M x := by
  obtain ⟨ι, Y, a, b, c⟩ := realise h k
  refine ⟨col fun i => if i.1 = true then cmp i.2.2 ∘ₗ (if i.2.1 = true then Y else 1 - Y) ∘ₗ ι else 0, fun x => ?_,
    fun x c a => by simp, fun x => ?_⟩
  · rw [← iso_norm a x, ← b.pyth (ι x), reg_norm (Y _), reg_norm ((1 - Y) _)]
    simp [col_norm, Fintype.sum_prod_type, cmp_apply]
  · rw [← c, ev_conj, b.ev_eq, reg_norm (Y _)]; simp [cmp_apply]
end

variable {F : Fmt} {A : Type} [Fintype A]
/-- What a pass does: the start, ι or the test for H in round j, or the clock test at one point. -/
inductive Part (F : Fmt)
  | start
  | pass (j : Fin F.r)
  | single (j : Fin F.r) (z : F.Pt)
/-- Unitaries on a control bit, a flag, ancillas X and the prover's space.  They are the only way in which the counted
programs reach the prover and the hashes. -/
structure Passes (V : Iop F) (out : A → F.Prf) (P : Par) (X : Type) [Fintype X] where
  W : Part F → Run F A → Reg (Bool × Bool × X) (Sp F A) →ₗ[ℂ] Reg (Bool × Bool × X) (Sp F A)
  a : X
  uni : ∀ o u, Uni (W o u)
  start : ∀ u, W .start u ∘ₗ Arg.ket (false, false, a) = clean a ∘ₗ u.flag V out ∘ₗ u.upto P.T0
  flag : ∀ j u, W (.pass j) u ∘ₗ Arg.ket (false, false, a) = clean a ∘ₗ u.flag V out
  keep : ∀ j u x c b, W (.pass j) u (Arg.ket (true, false, a) x) (false, c, b) = 0
  test : ∀ (j : Fin F.r) u x,
    P.ν F j * ∑ b, ‖W (.pass j) u (Arg.ket (true, false, a) x) (true, true, b)‖ ^ 2 = ev (u.H V out P j) x
  single : ∀ j z u x, ∑ b, ‖W (.single j z) u (Arg.ket (true, false, a) x) (true, true, b)‖ ^ 2
    = ev (u.won V out j z - (u.rej V out P j z)† ∘ₗ u.rej V out P j z) x
variable {V : Iop F} {out : A → F.Prf} {P : Par} {X : Type} [Fintype X]
@[reducible] def Passes.gates (U : Passes V out P X) : Gates (Run F A) (Sp F A) :=
  { O := Part F, I := fun _ => Bool × Bool × X, W := U.W }

theorem passes_ex (V : Iop F) (out : A → F.Prf) (hF : F.Hyp) (hP : P.Ok F) (q0 : 0 ≤ P.q) : Nonempty (Passes V out P Bool) := by
  have s : ∀ u : Run F A, ∃ W, Uni W ∧ W ∘ₗ Arg.ket (false, false, false) = clean false ∘ₗ u.flag V out ∘ₗ u.upto P.T0 :=
    fun u => Arg.dilate (fun x => by
      rw [comp_apply, comp_apply, iso_norm (clean_iso _), iso_norm (u.flag_iso out V), (u.upto_uni _).norm]) (Arg.ket_iso _)
  have p : ∀ (j : Fin F.r) (u : Run F A), ∃ W : Reg (Bool × Bool × Bool) (Sp F A) →ₗ[ℂ] Reg (Bool × Bool × Bool) (Sp F A),
      Uni W ∧ W ∘ₗ Arg.ket (false, false, false) = clean false ∘ₗ u.flag V out ∧
      (∀ x c b, W (Arg.ket (true, false, false) x) (false, c, b) = 0) ∧
      ∀ x, P.ν F j * ∑ b, ‖W (Arg.ket (true, false, false) x) (true, true, b)‖ ^ 2 = ev (u.H V out P j) x := fun j u => by
    have ν0 : 0 < P.ν F j := mul_pos (by linarith [hP.χ]) (sub_pos.2 (by exact_mod_cast j.2))
    obtain ⟨T, a, b, c⟩ := test_ex ((u.H_pos (V := V) out hP j).smul (inv_pos.2 ν0).le) fun x => by
      rw [ev_smul, ev_one, inv_mul_le_iff₀ ν0]; exact u.H_le hF out hP q0 (F.r - j) j (by omega) x
    obtain ⟨W, w, e⟩ := Arg.dilate (F := Pr (Sp F A) (Sp F A)) (J := (clean false ∘ₗ u.flag V out) ∘ₗ fstL + T ∘ₗ sndL)
      (a := Arg.ket (false, false, false) ∘ₗ fstL + Arg.ket (true, false, false) ∘ₗ sndL) (fun x => by
        rw [LinearMap.add_apply, nadd, comp_apply, comp_apply, comp_apply, iso_norm (clean_iso _),
          iso_norm (u.flag_iso out V), a, ← adjoint_inner_right, clean_adj _ _ (b _), inner_zero_right, Complex.zero_re,
          mul_zero, add_zero]
        exact (pr_norm _ _).symm) (gram_eq Proj.one fun x => by
        rw [LinearMap.add_apply, nadd, comp_apply, comp_apply, iso_norm (Arg.ket_iso _), iso_norm (Arg.ket_iso _),
          PiLp.inner_apply, sum_eq_zero fun i _ => by simp only [Arg.ket, col_ap]; split_ifs <;> simp_all,
          Complex.zero_re, mul_zero, add_zero]
        exact (pr_norm _ _).symm)
    have f1 : ∀ x y : Sp F A, fstL (pr x y) = x := fun _ _ => rfl
    have f2 : ∀ x y : Sp F A, sndL (pr x y) = y := fun _ _ => rfl
    have e1 : ∀ x, W (Arg.ket (true, false, false) x) = T x := fun x => by
      simpa [f1, f2] using LinearMap.congr_fun e (pr 0 x)
    refine ⟨W, w, LinearMap.ext fun x => ?_, fun x => e1 x ▸ b x, fun x => ?_⟩
    · simpa [f1, f2] using LinearMap.congr_fun e (pr x 0)
    · rw [e1, c, ev_smul, mul_inv_cancel_left₀ ν0.ne']
  have g : ∀ (j : Fin F.r) z (u : Run F A), ∃ W : Reg (Bool × Bool × Bool) (Sp F A) →ₗ[ℂ] Reg (Bool × Bool × Bool) (Sp F A),
      Uni W ∧ ∀ x, ∑ b, ‖W (Arg.ket (true, false, false) x) (true, true, b)‖ ^ 2
        = ev (u.won V out j z - (u.rej V out P j z)† ∘ₗ u.rej V out P j z) x := fun j z u => by
    rcases isEmpty_or_nonempty F.Dd with n | ⟨⟨d⟩⟩
    · have : IsEmpty A := ⟨fun a => n.elim ((out a).2.2.2.1 j)⟩
      refine ⟨1, Uni.one, fun x => ?_⟩
      rw [show x = 0 by ext b; exact isEmptyElim b.1]; simp
    have k := (u.digest_valid hF V out hP q0 j).ok (z, d) 0
    obtain ⟨T, a, -, c⟩ := test_ex k.pos k.le
    obtain ⟨W, w, e⟩ := Arg.dilate a (Arg.ket_iso (true, false, false))
    exact ⟨W, w, fun x => by rw [← comp_apply, e]; exact c x⟩
  choose W1 a1 b1 using s
  choose W2 a2 b2 c2 d2 using p
  choose W3 a3 b3 using g
  exact ⟨⟨fun o => match o with
    | .start => W1
    | .pass j => W2 j
    | .single j z => W3 j z, false, fun o u => by cases o; exacts [a1 _, a2 _ _, a3 _ _ _], b1, b2, c2, d2, b3⟩⟩

namespace Passes
variable (U : Passes V out P X) {e : Fin F.r → ℝ} (hV : V.Hyp e)
theorem iso (j : Fin F.r) : Iso U.gates fun u => u.flag V out :=
  iso_back (clean_iso U.a) (funext (U.flag j) ▸ Iso.gate (𝒲 := U.gates) (.pass j) (U.uni _) (Arg.ket_iso (false, false, U.a)))
theorem mixed (j : Fin F.r) (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    Iso U.gates fun u => mix a (u.flag V out) (U.W (.pass j) u ∘ₗ Arg.ket (true, false, U.a)) := by
  have q := (piso_of (clean_iso (E := Sp F A) U.a) rfl).tgt
  have i : ∀ x : Reg Bool (Sp F A), (clean U.a)† (clean U.a x) = x := LinearMap.congr_fun (clean_iso U.a)
  have g := (Iso.gate (𝒲 := U.gates) (.pass j) (U.uni _) (F := Sp F A)
    (a := ((√a : ℝ) : ℂ) • Arg.ket (false, false, U.a) + ((√(1 - a) : ℝ) : ℂ) • Arg.ket (true, false, U.a))
    (gram_eq Proj.one fun x => by
      rw [LinearMap.add_apply, nadd, LinearMap.smul_apply, LinearMap.smul_apply, nsmul, nsmul, iso_norm (Arg.ket_iso _),
        iso_norm (Arg.ket_iso _), re_smul_left, re_smul_right, PiLp.inner_apply,
        sum_eq_zero fun i _ => by simp only [Arg.ket, col_ap]; split_ifs <;> simp_all, Real.sq_sqrt a0,
        Real.sq_sqrt (sub_nonneg.2 a1), Module.End.one_apply]
      simp only [Complex.zero_re]; ring)).post (H := Pr (Reg Bool (Sp F A)) (Reg (Bool × Bool × X) (Sp F A)))
    (a := pair (clean U.a)† (1 - clean U.a ∘ₗ (clean U.a)†)) (gram_eq Proj.one fun x => by
      rw [pair_ap, pr_norm, Module.End.one_apply, ← q.pyth x, ← iso_norm (clean_iso U.a)]; rfl)
  convert g using 2 with u
  ext1 x
  have f := LinearMap.congr_fun (U.flag j u) x
  have z := clean_adj U.a _ (U.keep j u x)
  simp only [comp_apply] at f
  simp only [comp_apply, pair_ap, mix_ap, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, map_add, map_smul,
    Module.End.one_apply, f, z, i, map_zero, sub_self, sub_zero, pr_smul, pr_add, smul_zero, add_zero, zero_add]
theorem energy (hP : P.Ok F) (j : Fin F.r) (u : Run F A) : u.H V out P j = (P.ν F j : ℂ) •
    (U.W (.pass j) u ∘ₗ Arg.ket (true, false, U.a))† ∘ₗ yes ∘ₗ U.W (.pass j) u ∘ₗ Arg.ket (true, false, U.a) :=
  eq_of_ev (u.H_pos out hP j).sym (sym_rsmul (sym_conj _ yes_proj.sym) _) fun x => by
    rw [ev_smul, ev_conj, yes_proj.ev_eq, yes_norm, ← U.test]; rfl
theorem tiso (o : Part F) (u : Run F A) (b) : (U.W o u ∘ₗ Arg.ket b)† ∘ₗ U.W o u ∘ₗ Arg.ket b = 1 :=
  gram_eq Proj.one fun x => by rw [comp_apply, (U.uni o u).norm, iso_norm (Arg.ket_iso _)]; rfl
theorem begin_runs : Runs U.gates 1 fun u => u.begin out P V := by
  have c : ∀ x : Reg (Bool × Bool × X) (Sp F A), ‖(cmp (false, true, U.a) : _ →ₗ[ℂ] Sp F A) x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x => by
    rw [reg_norm x]; exact single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  refine (((Runs.call (𝒲 := U.gates) .start).pre (Arg.ket (false, false, U.a))
    fun x => (iso_norm (Arg.ket_iso _) x).le).post _ c).of fun u => ?_
  show _ = cmp _ ∘ₗ U.W .start u ∘ₗ _
  rw [U.start]
  ext1 x
  simp [clean, cmp_apply, Run.flag, Run.begin]
theorem read_runs {κ α : Type} [Fintype κ] (f : F.Tr → κ) (o : κ → α) :
    PRuns U.gates 0 fun _ => Prog.meas o fun v => on out fun τ => f τ = v :=
  PRuns.free _ _ fun x => (pj_orth (p := fun v b => f (tr out b) = v) fun _ _ _ x y => x.symm.trans y).sum_le _ _
end Passes
/-- The transcripts of round j, apart from ι. -/
def shape (out : A → F.Prf) {e : Fin F.r → ℝ} (hV : V.Hyp e) (j : ℕ) (s : F.St) :
    Supply (Reg Bool (Sp F A)) (Reg Bool (Sp F A)) F.Tr F.Pos F.Path where
  J := 1
  V τ := blk fun c => if c = true then on out (· = τ) else 0
  s := {τ | view j (it τ) = s.2 ∧ ∀ i < j, ∀ p ∈ opens V i τ, s.1 i p ≠ none}
  pl := F.pl j
  opens := opens V j
  val τ := op τ j
  con _ := le_rfl
  orth := ⟨fun _ => blk_proj fun _ => (pj_proj _).ite _, fun ω ω' ne => by
    rw [blk_mul]
    refine (congrArg blk (funext fun c => ?_)).trans blk_zero
    split_ifs
    · exact (pj_mul _ _).trans (pj_false fun b x => ne (x.1.symm.trans x.2))
    · simp⟩
  sub τ p hp := (hV.reads _ _ _ _ (mem_filter.1 hp).2).2
namespace Passes
variable (U : Passes V out P X) {e : Fin F.r → ℝ} (hV : V.Hyp e) (hP : P.Ok F)
include hP
theorem fill_runs {j : ℕ} (hj : j < F.r) (s : F.St) :
    PRuns U.gates (P.J j * (2 * P.n j + 2 * P.C j)) fun u => (u.fin out P hV j s).gfill := by
  rcases hP.fill j hj with ⟨-, z, -⟩ | p
  · simp only [FillIn.gfill, Run.fin, z]
    exact (PRuns.one _ (Runs.free 1 fun _ => le_rfl)).more (Nat.zero_le _)
  · exact (shape out hV j s).fillX_runs (U.iso ⟨j, hj⟩) yes_proj (fun u => U.tiso _ u _) (U.mixed ⟨j, hj⟩) p.ν0
      (U.energy hP ⟨j, hj⟩) p.two _ _ _ _ (div_pos p.ζ0 (by have := p.t1; show (0 : ℝ) < 2 * F.t j; linarith))
theorem pre_runs : ∀ j ≤ F.r, PRuns U.gates (1 + ∑ i ∈ range j, P.J i * (2 * P.n i + 2 * P.C i)) fun u => u.pre out P hV j
  | 0, _ => PRuns.meas _ ((U.begin_runs.post (col fun v => on out fun τ => view 0 (it τ) = v) fun x => (col_norm _ _).trans_le
      ((pj_orth (p := fun v b => view 0 (it (tr out b)) = v) fun _ _ _ x y => x.symm.trans y).sum_le _ _)).of fun _ => rfl)
  | j + 1, hj => by
    rw [sum_range_succ, ← add_assoc]
    exact (pre_runs j (by omega)).bind fun s => (U.fill_runs hV hP hj s).bind fun tb => U.read_runs _ _
theorem extractor_runs :
    PRuns U.gates (1 + ∑ i ∈ range F.r, P.J i * (2 * P.n i + 2 * P.C i)) fun u => u.extractor out P hV :=
  (U.pre_runs hV hP F.r le_rfl).bind fun s => U.read_runs (fun τ => τ) _
theorem epoch_game {j : ℕ} (hj : j < F.r) {i : ℕ} (hi : i < P.J j) (l : ℕ) (s : F.St) :
    Stages U.gates ((i + 1) * (2 * P.n j + 2 * P.C j) + 1)
      ⌊4 + 252 * (P.ν F j + 3 / 2) * P.J j * #(F.pl j) / P.ζ j⌋₊ fun u => (u.fin out P hV j s).ggame i l := by
  rcases hP.fill j hj with ⟨-, z, -⟩ | p
  · omega
  refine ((shape out hV j s).ggameX_runs (U.iso ⟨j, hj⟩) yes_proj
    (fun u => U.tiso _ u _) (U.mixed ⟨j, hj⟩) p.ν0 (U.energy hP ⟨j, hj⟩) p.two (P.C j) (chains j s.2.2.1) p.small.1 l i _
    (fun _ => none) p.small.2).more le_rfl (Nat.le_floor ?_)
  have := p.ν0; have := p.ζ0; have := p.t1; have := p.tN
  have J0 : (0 : ℝ) < P.J j := by exact_mod_cast p.J0
  have N0 : (0 : ℝ) < #(F.pl j) := by linarith
  have k := (tpar_calls (τ := (P.ζ j / (3 * P.J j * #(F.pl j)) / 7 / (P.ν F j + 3 / 2)) ^ 2) (by positivity)).trans_eq
    (b := _) (c := 1 + 63 * (P.ν F j + 3 / 2) * P.J j * #(F.pl j) / P.ζ j) (by rw [Real.sqrt_sq (by positivity)]; field_simp; ring)
  have w : 0 ≤ 63 * (P.ν F j + 3 / 2) * P.J j * #(F.pl j) / P.ζ j := by positivity
  rw [show 252 * (P.ν F j + 3 / 2) * P.J j * #(F.pl j) / P.ζ j = 4 * (63 * (P.ν F j + 3 / 2) * P.J j * #(F.pl j) / P.ζ j) by ring]
  generalize (tpar _).2 = m at *
  cases m with
  | zero => simp only [Nat.zero_sub, zero_mul, Nat.cast_zero]; linarith
  | succ m => push_cast at k ⊢; linarith
theorem tree_runs {j : ℕ} (hj : j < F.r) {i : ℕ} (hi : i < P.J j) (l : ℕ) :
    Stages U.gates (2 + ∑ a ∈ range j, P.J a * (2 * P.n a + 2 * P.C a) + (i + 1) * (2 * P.n j + 2 * P.C j))
      ⌊4 + 252 * (P.ν F j + 3 / 2) * P.J j * #(F.pl j) / P.ζ j⌋₊ fun u => u.treeGame out P hV j i l :=
  (Stages.after (U.pre_runs hV hP j hj.le) (U.epoch_game hV hP hj hi l)).more (by omega) le_rfl
omit hP in
theorem digest_runs (j : Fin F.r) : Stages U.gates 1 1 fun u => u.digestGame out P V j := by
  refine ⟨F.Pt × F.Dd, fun u => Prog.meas (fun x => x) fun x => on out (fun τ => name j τ.1 = x.1 ∧ τ.1.2.2.2.1 j = x.2) ∘ₗ u.begin out P V,
    fun x => x.2, fun _ μ => on out (mu j · = μ), fun u x => u.won V out j x.1 - (u.rej V out P j x.1)† ∘ₗ u.rej V out P j x.1,
    PRuns.meas _ ((U.begin_runs.post (col fun x : F.Pt × F.Dd => on out fun τ => name j τ.1 = x.1 ∧ τ.1.2.2.2.1 j = x.2)
      fun x => (col_norm _ _).trans_le ((pj_orth (p := fun (v : F.Pt × F.Dd) b => name j (tr out b).1 = v.1 ∧ (tr out b).1.2.2.2.1 j = v.2)
        fun _ _ _ x y => Prod.ext (x.1.symm.trans y.1) (x.2.symm.trans y.2)).sum_le _ _)).of fun _ => rfl),
    fun x => ⟨_, _, _, _, _, ((Runs.call (𝒲 := U.gates) (.single j x.1)).pre (Arg.ket (true, false, U.a))
      fun x => (iso_norm (Arg.ket_iso _) x).le).post yes yes_proj.le, fun u => ?_⟩, fun u f _ ψ => ?_⟩
  · exact eq_of_ev ((pj_proj _).sym.sub (pos_gram' _).sym) (pos_gram' _).sym fun y => by
      rw [ev_gram', ← U.single]; exact (yes_norm _).symm
  · simp only [Run.digestGame, Prog.ex_bind, Prog.ex_meas, Prog.ex_one]; rfl
omit hP in
theorem bind (u v : Run F A) {ε : ℝ} (ε0 : 0 ≤ ε) (hε : ∀ o x, ‖U.W o u x - U.W o v x‖ ≤ ε * ‖x‖) (n : ℕ) (ψ : Sp F A)
    (hψ : ‖ψ‖ = 1) {G α Str Dg : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] [Fintype Str] :
    (∀ p : Run F A → Prog (Sp F A) G α, PRuns U.gates n p → ∀ Q, |(p u).pr Q ψ - (p v).pr Q ψ| ≤ 2 * n * ε) ∧
    ∀ (g : Run F A → Game (Sp F A) G Str Dg) (a b : ℕ), a + b = n → Stages U.gates a b g →
      ∀ M : Dg → (Str → G →ₗ[ℂ] G) → Str → G →ₗ[ℂ] G, (∀ d B x, ∑ m, ‖M d B m x‖ ^ 2 ≤ ‖x‖ ^ 2) →
        |(g u).ex (fun o x => ∑ m, ev o.T (M o.dig o.B m x)) ψ - (g v).ex (fun o x => ∑ m, ev o.T (M o.dig o.B m x)) ψ|
          ≤ 2 * n * ε := by
  refine ⟨fun p k Q => ?_, fun g a b e k M hM => by
    have := (e ▸ k.gruns).near U.uni ε0 hε M hM ψ
    rwa [hψ, one_pow, mul_one] at this⟩
  have := k.near U.uni ε0 hε (fun a => if Q a then 1 else 0) (fun a => ⟨(Proj.one.ite _).pos, fun x => by
    split_ifs <;> simp⟩) ψ
  rw [show (fun a => ev (if Q a then (1 : G →ₗ[ℂ] G) else 0)) = fun a x => if Q a then ‖x‖ ^ 2 else 0 from
    funext₂ fun a x => by split_ifs <;> simp, hψ, one_pow, mul_one] at this
  exact this
omit hP in
theorem zero {G α : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
    (p : Run F A → Prog (Sp F A) G α) (k : PRuns U.gates 0 p) (u v : Run F A) : (p u).Same (p v) := k.zero rfl u v
end Passes

end TableFilling
