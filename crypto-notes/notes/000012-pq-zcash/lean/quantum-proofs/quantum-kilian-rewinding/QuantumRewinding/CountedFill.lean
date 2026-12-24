import QuantumRewinding.WideSupply
/-! The uses of the prover and the hash by Fill, P' and the games. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding
open Classical

variable {E F G H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

variable {P : Type} {𝒲 : Gates P E}

theorem Iso.dpStd {α : P → F →ₗ[ℂ] G} (h : Iso 𝒲 α) {M : G →ₗ[ℂ] G} (hM : Pos M ∧ M ≼ 1) {X : P → F →ₗ[ℂ] F}
    (hX : ∀ u, Pos (X u) ∧ X u ≼ 1) (e : ∀ u, X u = (α u)† ∘ₗ M ∘ₗ α u) {n : ℕ} (hn : 2 ≤ n) (C : ℕ) :
    PRuns 𝒲 (2 * n + 2 * C) fun u => dpStd n C (X u) := by
  obtain ⟨a, b, c⟩ := rlz_spec hM.1 hM.2
  refine PRuns.same le_rfl ((h.post a).dephase b hn C) fun u f _ ψ => ?_
  obtain ⟨a', b', c'⟩ := rlz_spec (hX u).1 (hX u).2
  refine dephase_indep a' b' c' ((h.post a).iso u) b ?_ n C f ψ
  ext1 x
  rw [e, adjoint_comp, comp_apply, comp_apply, comp_apply, comp_apply, comp_apply, comp_apply]
  exact congrArg _ (LinearMap.congr_fun c _)

namespace Supply
variable {Ω Pl Vv Str Dg : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
  (S : Supply H F Ω Pl Vv)
/-- The same supply behind another map J. -/
@[reducible] def under (J : G →ₗ[ℂ] F) (c : ∀ x, ‖J x‖ ^ 2 ≤ ‖x‖ ^ 2) : Supply G F Ω Pl Vv := { S with J := J, con := c }
abbrev top : Supply F F Ω Pl Vv := S.under 1 fun _ => le_rfl
variable {J : G →ₗ[ℂ] F} (hJ : J† ∘ₗ J = 1) (μ : ℝ) (tb : Bx Pl Vv)
theorem conj_sum {ι : Type} (s : Finset ι) (X : ι → F →ₗ[ℂ] F) (J : G →ₗ[ℂ] F) :
    J† ∘ₗ (∑ i ∈ s, X i) ∘ₗ J = ∑ i ∈ s, J† ∘ₗ X i ∘ₗ J := by ext x; simp
theorem cpl_under (p : Pl) (Θ : Vv → F →ₗ[ℂ] F) : cpl p J Θ = (amp J)† ∘ₗ cpl p 1 Θ ∘ₗ amp J := by
  ext1 ξ
  simp only [cpl, adj_amp, adj_one, comp_apply, LinearMap.sum_apply, map_sum, Module.End.mul_apply, LinearMap.add_apply,
    mv_amp, ← map_add]
  rfl
include hJ
theorem base_under : (amp ((S.under J fun x => (iso_norm hJ x).le).gH 0 + (S.under J fun x => (iso_norm hJ x).le).Pen μ tb) :
    Reg (Bx Pl Vv) G →ₗ[ℂ] _) = (amp J)† ∘ₗ amp (S.top.gH 0 + S.top.Pen μ tb) ∘ₗ amp J := by
  rw [adj_amp]; ext1 ξ; ext1 β
  have : J† (J (ξ β)) = ξ β := LinearMap.congr_fun hJ _
  simp only [gH, Pen, Vc, adj_one, comp_apply, amp_ap, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, map_add, map_sub, map_sum, map_smul, Module.End.one_apply, LinearMap.zero_apply, map_zero, this]
  rfl
theorem amp_iso {ι : Type} [Fintype ι] : (amp J : Reg ι G →ₗ[ℂ] _)† ∘ₗ amp J = 1 := by
  rw [adj_amp]; ext1 x; ext1 i; exact LinearMap.congr_fun hJ _
theorem scale_under (ν : ℝ) : scale ν ((S.under J fun x => (iso_norm hJ x).le).Hp
      ((S.under J fun x => (iso_norm hJ x).le).gH 0) μ tb)
    = (amp J)† ∘ₗ scale ν (S.top.Hp (S.top.gH 0) μ tb) ∘ₗ amp J := by
  rw [scale, scale, Hp, Hp, base_under S hJ]
  simp only [cpl_under (J := J), add_comp, comp_add, smul_comp, comp_smul, conj_sum,
    show ∀ X : Reg (Bx Pl Vv) G →ₗ[ℂ] Reg (Bx Pl Vv) F, 1 ∘ₗ X = X from fun _ => rfl, amp_iso hJ]
  rfl
theorem Del_under (ν e : ℝ) (p : Pl) : (S.under J fun x => (iso_norm hJ x).le).Del
      ((S.under J fun x => (iso_norm hJ x).le).gH 0) ν μ tb e p
    = (amp J)† ∘ₗ S.top.Del (S.top.gH 0) ν μ tb e p ∘ₗ amp J := by
  rw [Del, Del, base_under S hJ]
  simp only [cpl_under (J := J), add_comp, comp_add, sub_comp, comp_sub, smul_comp, comp_smul, conj_sum,
    show ∀ X : Reg (Bx Pl Vv) G →ₗ[ℂ] Reg (Bx Pl Vv) F, 1 ∘ₗ X = X from fun _ => rfl, amp_iso hJ]
  rfl
theorem gS_under (c e : ℝ) (p : Pl) : (S.under J fun x => (iso_norm hJ x).le).gS 0 0 c μ tb e p
    = (side (side (amp J)))† ∘ₗ S.top.gS 0 0 c μ tb e p ∘ₗ side (amp J) := by
  rw [gS, gS, Del_under S hJ, adj_side, adj_side]
  ext1 ξ
  simp only [comp_apply, rateS_ap, side_ap, pr_smul, pr_fst, pr_snd, map_smul, map_sub, map_neg, adj_amp, adj_one]
  rfl
omit hJ
theorem eff {μ : ℝ} (tb : Bx Pl Vv) (hμ : 0 < μ) : Pos (scale (0 - 6 / 7 + 2) (S.Hp (S.gH 0) μ tb)) ∧
    scale (0 - 6 / 7 + 2) (S.Hp (S.gH 0) μ tb) ≼ 1 := by
  have r := S.gHp_range (ν := 0) Pos.zero (fun x => by rw [ev_zero, zero_mul]) hμ.le tb
  have s := scale_range (ν' := 0 - 6 / 7 + 2) (by norm_num) r.1 r.2
  generalize scale (0 - 6 / 7 + 2) (S.Hp (S.gH 0) μ tb) = X at s
  exact ⟨⟨s.1, fun x => le_trans (by positivity) (s.2 x).1⟩, fun x => by
    rw [ev_one]; nlinarith [(s.2 x).2, sq_nonneg ‖x‖]⟩
variable {J : P → G →ₗ[ℂ] F} (h : Iso 𝒲 J) {n : ℕ} (hn : 2 ≤ n) (C : ℕ) {μ}
/-- The supply of the prover u. -/
abbrev at' (u : P) : Supply G F Ω Pl Vv := S.under (J u) fun x => (iso_norm (h.iso u) x).le
include hn
theorem dp_runs (hμ : 0 < μ) : PRuns 𝒲 (2 * n + 2 * C) fun u => (Prog.one () emb).bind fun _ =>
    dpStd n C (scale (0 - 6 / 7 + 2) ((S.at' h u).Hp ((S.at' h u).gH 0) μ tb)) := by
  have e := fun u => scale_under S (h.iso u) μ tb (0 - 6 / 7 + 2)
  have a := h.amp (Bx Pl Vv)
  have b := S.top.eff tb hμ
  have c := fun u => (S.at' h u).eff tb hμ
  have k := Iso.dpStd (X := fun u => scale (0 - 6 / 7 + 2) ((S.at' h u).Hp ((S.at' h u).gH 0) μ tb)) a b
  have k := k c
  have k := k e hn C
  have o : PRuns 𝒲 0 fun _ : P => (Prog.one () emb : Prog G (Reg (Bx Pl Vv) G) Unit) :=
    PRuns.one () (Runs.free (emb : G →ₗ[ℂ] Reg (Bx Pl Vv) G) fun x => (emb_norm (Pl := Pl) (Vv := Vv) x).le)
  exact (PRuns.bind (q := fun u _ => dpStd n C (scale (0 - 6 / 7 + 2) ((S.at' h u).Hp ((S.at' h u).gH 0) μ tb))) o
    fun _ => k).more (zero_add _).le
theorem epoch_runs (hμ : 0 < μ) : PRuns 𝒲 (2 * n + 2 * C) fun u =>
    (S.at' h u).epoch ((S.at' h u).gH 0) (0 - 6 / 7) (dpStd n C) μ tb :=
  (S.dp_runs tb h hn C hμ).bind fun _ => PRuns.free _ _ fun x => (reg_norm x).ge
theorem fill_runs (k : ℕ) : ∀ μ tb, 0 < μ → PRuns 𝒲 (k * (2 * n + 2 * C)) fun u =>
    (S.at' h u).gfill 0 0 (dpStd n C) k μ tb := by
  induction k with
  | zero => exact fun μ tb _ => (PRuns.one tb (Runs.free 1 fun _ => le_rfl)).more (by omega)
  | succ k ih =>
    intro μ tb hμ
    by_cases c : μ < 1
    · simp only [gfill, fill, if_pos c]
      exact ((S.epoch_runs tb h hn C hμ).bind fun t => ih _ t (by positivity)).more (by rw [Nat.succ_mul k]; omega)
    · simp only [gfill, fill, if_neg c]
      exact (PRuns.one tb (Runs.free 1 fun _ => le_rfl)).more (by omega)
omit hn
theorem gT_runs {c : ℝ} (c0 : 0 < c) (hc : c ≤ μ) (h1 : μ ≤ 1) (e : ℝ) {p : Pl} (hp : p ∈ S.pl) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H)
      (A : P → Reg Bool (Reg (Bx Pl Vv) F) →ₗ[ℂ] H), Runs 𝒲 (1 + ((tpar ((c / 7 / (0 + 3 / 2)) ^ 2)).2 - 1) * 4) A ∧
      ∀ u, pin2† ∘ₗ (S.at' h u).gT 0 0 c tstStd μ tb e p ∘ₗ pin2 = (A u)† ∘ₗ A u := by
  have le := S.top.gS_le (ν := 0) Pos.zero le_rfl (by simp) (c0.trans_le hc) h1 hc tb e hp
  set T := S.top.gS 0 0 c μ tb e p
  obtain ⟨a, b, d⟩ := rlz_spec (Pos.gram T) le
  set D := pair ((1 - (rlz (T ∘ₗ T†)).2) ∘ₗ (rlz (T ∘ₗ T†)).1) T†
  have hD : D† ∘ₗ D = 1 := gram_eq Proj.one fun x => by
    have := b.pyth ((rlz (T ∘ₗ T†)).1 x)
    rw [← b.ev_eq, ← ev_conj, d, ev_gram, iso_norm a] at this
    exact (pr_norm _ _).trans ((add_comm _ _).trans this)
  have L := ((h.amp (Bx Pl Vv)).side (H := Reg (Bx Pl Vv) F)).side (H := Reg (Bx Pl Vv) F) |>.post hD
  have R := (h.amp (Bx Pl Vv)).side (H := Reg (Bx Pl Vv) F)
  let j : Pr (Reg (Bx Pl Vv) F) (Reg (Bx Pl Vv) F) →ₗ[ℂ] Pr (Reg Bool (Tri F F Pl Vv))
    (Pr (Reg (Bx Pl Vv) F) (Reg (Bx Pl Vv) F)) := pair 0 1
  let Y : P → _ := fun u => j ∘ₗ (side (amp (J u)) ∘ₗ
    (side (amp (J u)) : Pr (Reg (Bx Pl Vv) F) (Reg (Bx Pl Vv) G) →ₗ[ℂ] _)†) ∘ₗ j†
  have Yap : ∀ u x, Y u x = pr 0 (side (amp (J u)) ((side (amp (J u)))† x.snd)) := fun u x => by
    simp only [Y, j, comp_apply, adj_pair, map_zero, adj_one, LinearMap.zero_apply, zero_add]; rfl
  have hY : ∀ u, Proj (Y u) := fun u => ⟨sym_conj' _ (Pos.gram _).sym, LinearMap.ext fun x => by
    rw [Module.End.mul_apply, Yap, Yap, pr_snd, R.ap]⟩
  have rY : Runs 𝒲 2 fun u => 1 - 2 * Y u := ((R.two.post (-1) fun x => by simp).side _).of fun u => by
    ext1 x
    rw [two_mul, two_mul, LinearMap.sub_apply, LinearMap.add_apply, Yap]
    exact pr_ext (by simp [side_ap]) (by simp [side_ap])
  have τ0 : 0 < (c / 7 / (0 + 3 / 2)) ^ 2 := by positivity
  refine ⟨_, _, _, _, _, (L.test rY (tpar_spec τ0).pos.le _).pre pin2 fun y => ?_, fun u => ?_⟩
  · rw [reg_norm y, Fintype.sum_bool]
    exact ((pr_norm _ _).trans (by rw [pr_norm]; simp)).le
  · obtain ⟨a', b', d'⟩ := rlz_spec (Pos.gram _)
      ((S.at' h u).gS_le (ν := 0) Pos.zero le_rfl (by simp) (c0.trans_le hc) h1 hc tb e hp)
    rw [gT, tstStd, test_indep a' b' d' (L.iso u) (hY u) ?_, test]
    · simp only [adjoint_comp, comp_assoc, Module.End.mul_eq_comp]
    rw [gS_under S (h.iso u)]
    ext1 x
    simp only [adjoint_comp, comp_apply, Yap, D, adj_pair, pair_ap, pr_fst, pr_snd, map_zero, zero_add, adjoint_adjoint, T]
include hn
theorem ggame_runs (ch : Chains Pl Vv Str Dg) {c : ℝ} (c0 : 0 < c)
    (l j : ℕ) : ∀ μ tb, c ≤ μ → ∃ (β : Type) (p : P → Prog G (Reg Bool (Reg (Bx Pl Vv) F)) β) (dig : β → Dg)
      (B : β → Str → _ →ₗ[ℂ] _) (T : P → β → _ →ₗ[ℂ] _), PRuns 𝒲 ((j + 1) * (2 * n + 2 * C) + 1) p ∧
    (∀ x, ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H)
      (A : P → _ →ₗ[ℂ] H), Runs 𝒲 (1 + ((tpar ((c / 7 / (0 + 3 / 2)) ^ 2)).2 - 1) * 4) A ∧ ∀ u, T u x = (A u)† ∘ₗ A u) ∧
    ∀ u, ((S.at' h u).ggame ch 0 0 c (dpStd n C) l j μ tb).Same ((p u).bind fun x => Prog.one ⟨dig x, B x, T u x⟩ 1) := by
  have stop : PRuns 𝒲 0 fun _ : P => (Prog.stop : Prog G (Reg Bool (Reg (Bx Pl Vv) F)) Empty) :=
    PRuns.free _ _ fun x => by simp
  induction j with
  | zero =>
    intro μ tb hμ
    have μ0 := c0.trans_le hμ
    by_cases m : μ < 1
    swap
    · exact ⟨_, _, Empty.elim, Empty.elim, fun _ => Empty.elim, stop.more (by omega), fun x => x.elim,
        fun u f _ ψ => by simp [ggame, m, Prog.stop]⟩
    refine ⟨ℝ × Pl × (Fin l → Str), fun u => ((Prog.one () emb).bind fun _ => dpStd n C (scale (0 - 6 / 7 + 2)
      ((S.at' h u).Hp ((S.at' h u).gH 0) μ tb))).bind fun e => Prog.meas (fun x => (e, x)) fun x =>
        (S.top.glast ch 0 0 c l μ tb e).K x ∘ₗ amp (J u), fun x => ch.dig x.2.1 l x.2.2,
      fun x a => ∑ m ∈ univ.filter fun m => ch.lk m l = a, amp (amp (S.Th μ tb x.2.1 m)),
      fun u x => if x.2.1 ∈ S.pl then pin2† ∘ₗ (S.at' h u).gT 0 0 c tstStd μ tb x.1 x.2.1 ∘ₗ pin2 else 0,
      ((S.dp_runs tb h hn C μ0).bind fun e => PRuns.meas _ (((h.amp _).one.post (col (S.top.glast ch 0 0 c l μ tb e).K)
        fun x => (col_norm _ _).trans_le (endG_wt (fun p => amp_orth (amp_orth (S.top.Th_orth μ tb p))) (gΨ_wt μ0.le tb) x)).of (fun _ => rfl) le_rfl)).more (by omega),
      fun x => ?_, fun u f f0 ψ => ?_⟩
    · by_cases q : x.2.1 ∈ S.pl
      · simpa only [if_pos q] using S.gT_runs tb h c0 hμ m.le x.1 q
      · exact ⟨ℂ, _, _, _, fun _ => 0, (Runs.free 0 fun x => by simp).more (by omega), fun u => by simp [q]⟩
    · simp only [ggame, if_pos m, Prog.ex_bind, Prog.ex_one, Prog.ex_meas, glast, endG, Module.End.one_apply]
      congr 1; funext e y
      refine sum_congr rfl fun x _ => ?_
      by_cases q : x.1 ∈ S.pl ∧ l < ch.len x.1
      · refine congrArg₂ f (by rw [if_pos q.1]; rfl) ?_
        show (if _ then _ else _ : _ →ₗ[ℂ] _) y = (if _ then _ else _ : _ →ₗ[ℂ] _) (amp (J u) y)
        rw [if_pos q, if_pos q]
        rw [comp_apply, comp_apply]
        refine congrArg _ ?_
        ext1 b; cases b
        · simp only [gΨ_f, psi', mv_amp]; rfl
        · simp only [gΨ_t, psi, mv_amp]; rfl
      · show f _ ((if _ then _ else _ : _ →ₗ[ℂ] _) y) = f _ ((if _ then _ else _ : _ →ₗ[ℂ] _) (amp (J u) y))
        rw [if_neg q, if_neg q, LinearMap.zero_apply, LinearMap.zero_apply, f0, f0]
  | succ j ih =>
    intro μ tb hμ
    have μ0 := c0.trans_le hμ
    by_cases m : μ < 1
    swap
    · exact ⟨_, _, Empty.elim, Empty.elim, fun _ => Empty.elim, stop.more (by omega), fun x => x.elim,
        fun u f _ ψ => by simp [ggame, m, Prog.stop]⟩
    choose β q dig B T a1 a2 a3 using fun t => ih (5 / 4 * μ) t (by linarith)
    refine ⟨Σ x, β x, fun u => ((S.at' h u).epoch ((S.at' h u).gH 0) (0 - 6 / 7) (dpStd n C) μ tb).bind fun x =>
      (q x u).bind fun y => Prog.one ⟨x, y⟩ 1, fun z => dig z.1 z.2, fun z => B z.1 z.2, fun u z => T z.1 u z.2,
      ((S.epoch_runs tb h hn C μ0).bind fun x => (a1 x).bind fun y => PRuns.one _ (Runs.free 1 fun _ => le_rfl)).more
        (by rw [Nat.succ_mul (j + 1)]; omega), fun z => a2 z.1 z.2, fun u f f0 ψ => ?_⟩
    simp only [ggame, if_pos m, Prog.ex_bind, Prog.ex_one, fun x => a3 x u f f0, Module.End.one_apply]
end Supply

namespace Arg
variable (A : Arg E)
/-- The same argument with another hash and another prover. -/
@[reducible] def set (u : (A.Str → A.Dg) × (A.Ms → E →ₗ[ℂ] E) × (ℕ → A.Ms → A.Tr → E →ₗ[ℂ] E)) : Arg E :=
  { A with h := u.1, K0 := u.2.1, K := u.2.2 }
/-- All pairs of a hash and a prover for the argument. -/
def Provers := {u // (A.set u).Hyp}
/-- The parts of the prover that can be run after the first message m and the transcript σ of i rounds. -/
inductive Part
  | first
  | round (i : Fin A.r) (m : A.Ms) (σ : A.Tr)
  | rest (i : Fin A.r) (m : A.Ms) (σ : A.Tr)
variable {A}
theorem wide_norm (h : A.Hyp) (i : ℕ) (m : A.Ms) (σ : A.Tr) (x : E) : ‖col (fun y : A.Tr × Bool =>
      if ext i σ y.1 ∧ (y.2 = true ↔ acc m y.1) then A.rest m y.1 (A.r - i) i else 0) x‖ ^ 2
    = ∑ ω ∈ univ.filter fun ω => ext i σ ω ∧ True, ‖A.rest m ω (A.r - i) i x‖ ^ 2 := by
  rw [col_norm, Fintype.sum_prod_type, sum_filter]
  exact sum_congr rfl fun ω _ => by by_cases e : ext i σ ω <;> by_cases a : acc m ω <;> simp [e, a]
/-- The supply of round i with the verifier's decision recorded: ι_i runs the rest of the interaction and one
verification, and V_ω = |ω, accept⟩⟨ω, accept|. -/
def wide (h : A.Hyp) (i : ℕ) (s : A.St) : Supply E (Reg (A.Tr × Bool) E) A.Tr A.Pos A.Vv where
  J := col fun x => if ext i s.2.2 x.1 ∧ (x.2 = true ↔ acc s.1 x.1) then A.rest s.1 x.1 (A.r - i) i else 0
  V ω := blk fun x => if x = (ω, true) then 1 else 0
  s := univ.filter fun ω => ext i s.2.2 ω ∧ ∀ j < i, ∀ p ∈ opens s.1 j ω, s.2.1 j p ≠ none
  pl := A.pl i
  opens := opens s.1 i
  val ω := A.op s.1 ω i
  con x := ((wide_norm h i s.1 s.2.2 x).trans (h.tot s.1 _ i s.2.2 x rfl)).le
  orth := ⟨fun ω => blk_proj fun _ => Proj.one.ite _, fun ω ω' ne => by
    rw [blk_mul]
    refine (congrArg blk (funext fun x => ?_)).trans blk_zero
    split_ifs with a b
    · exact absurd (congrArg Prod.fst (a.symm.trans b)) ne
    all_goals simp⟩
  sub := (supply h i s).sub
/-- The collapsing game of round i, epoch j and link l. -/
def cgame (h : A.Hyp) (ζ : ℝ) (J C : ℕ) (n : ℕ → ℕ) (i j l : ℕ) :
    Game E (Reg Bool (Reg A.Tb (Reg (A.Tr × Bool) E))) A.Str A.Dg :=
  (pre h ζ J C n i).bind fun s => (wide h i s).ggame (chains s.1 s.2.2 i) 0 0 (ζ / A.r / (3 * J * (A.pl i).card))
    (dpStd (n i) C) l j (ζ / A.r / (2 * min (A.t : ℝ) (A.pl i).card)) fun _ => none
/-- P' and the games, as functions of the hash and the prover. -/
def Provers.pre (u : A.Provers) (ζ : ℝ) (J C : ℕ) (n : ℕ → ℕ) (i : ℕ) : Prog E E A.St :=
  Arg.pre (A := A.set u.1) u.2 ζ J C n i
def Provers.game (u : A.Provers) (ζ : ℝ) (J C : ℕ) (n : ℕ → ℕ) (i j l : ℕ) :
    Game E (Reg Bool (Reg A.Tb (Reg (A.Tr × Bool) E))) A.Str A.Dg := cgame (A := A.set u.1) u.2 ζ J C n i j l
/-- The register that a part writes. -/
@[reducible] def Part.I : A.Part → Type
  | first => A.Ms
  | round .. => A.Ch × A.Ms
  | rest .. => A.Tr × Bool
instance Part.fin : ∀ o : A.Part, Fintype o.I
  | first => (inferInstance : Fintype A.Ms)
  | round .. => (inferInstance : Fintype (A.Ch × A.Ms))
  | rest .. => (inferInstance : Fintype (A.Tr × Bool))
/-- Its Kraus operators: the first message; a uniform challenge and the reply; all the remaining rounds
and one verification, which is the only use of the hash. -/
def Part.K (u : A.Provers) : ∀ o : A.Part, o.I → E →ₗ[ℂ] E
  | first => u.1.2.1
  | round i m σ => fun y => (A.set u.1).step i m (upd σ i y)
  | rest i m σ => fun x => if ext i σ x.1 ∧ (x.2 = true ↔ acc (A := A.set u.1) m x.1) then
      (A.set u.1).rest m x.1 (A.r - i) i else 0
/-- |b⟩ ⊗ ·. -/
def ket {ι : Type} [Fintype ι] (b : ι) : E →ₗ[ℂ] Reg ι E := col fun i => if i = b then 1 else 0
variable (A) in
/-- Unitaries that run the parts coherently from the register contents b. -/
structure Unitaries where
  W : ∀ o : A.Part, A.Provers → Reg o.I E →ₗ[ℂ] Reg o.I E
  b : ∀ o : A.Part, o.I
  uni : ∀ o u, Uni (W o u)
  run : ∀ o u, W o u ∘ₗ ket (b o) = col (o.K u)
@[reducible] def Unitaries.gates (U : A.Unitaries) : Gates A.Provers E := { O := A.Part, I := Part.I, W := U.W }

theorem ket_iso {ι : Type} [Fintype ι] (b : ι) : (ket b : E →ₗ[ℂ] _)† ∘ₗ ket b = 1 := gram_eq Proj.one fun x => by
  rw [ket, col_norm, sum_eq_single b (fun i _ ne => by simp [ne]) (by simp), if_pos rfl]
theorem Unitaries.iso (U : A.Unitaries) (o : A.Part) : Iso U.gates fun u => col (o.K u) :=
  funext (U.run o) ▸ Iso.gate (𝒲 := U.gates) o (U.uni o) (ket_iso (U.b o))
theorem dilate {J a : F →ₗ[ℂ] G} (hJ : ∀ x, ‖J x‖ ^ 2 = ‖x‖ ^ 2) (ha : a† ∘ₗ a = 1) : ∃ W, Uni W ∧ W ∘ₗ a = J := by
  have n : ∀ {x : G} {y : F}, ‖x‖ ^ 2 = ‖y‖ ^ 2 → ‖x‖ = ‖y‖ := fun e =>
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 e
  let a' : F →ₗᵢ[ℂ] G := ⟨a, fun x => n (iso_norm ha x)⟩
  let J' : F →ₗᵢ[ℂ] G := ⟨J, fun x => n (hJ x)⟩
  let L := (J'.comp a'.equivRange.symm.toLinearIsometry).extend
  have l : L.toLinearMap† * L.toLinearMap = 1 := gram_eq Proj.one fun x => congrArg (· ^ 2) (L.norm_map x)
  refine ⟨L.toLinearMap, ⟨l, mul_eq_one_comm.1 l⟩, LinearMap.ext fun x => ?_⟩
  exact (LinearIsometry.extend_apply _ (a'.equivRange x)).trans (congrArg J (a'.equivRange.symm_apply_apply x))
/-- Such unitaries exist. -/
theorem unitaries_ex (m₀ : A.Ms) : Nonempty A.Unitaries := by
  let b : ∀ o : A.Part, o.I := fun o => match o with
    | .first => m₀
    | .round _ m _ => (Classical.arbitrary _, m)
    | .rest _ _ σ => (σ, false)
  have : ∀ (o : A.Part) u, ∃ W, Uni W ∧ W ∘ₗ ket (b o) = col (o.K u) := fun o u => dilate (fun x => by
    cases o with
    | first => exact (col_norm _ _).trans (u.2.K0 x)
    | round i m σ => exact (col_norm _ _).trans (u.2.step_wt i.2 m σ x)
    | rest i m σ => exact (wide_norm u.2 i m σ x).trans (u.2.tot m _ i σ x rfl)) (ket_iso _)
  choose W a c using this
  exact ⟨⟨W, b, a, c⟩⟩
theorem wide_wide (h : A.Hyp) (i : ℕ) (s : A.St) : (supply h i s).Wide (wide h i s)
    (col fun x : A.Tr × Bool => if (x.2 = true ↔ acc s.1 x.1) then cmp x.1 else 0) where
  iso := gram_eq Proj.one fun y => by
    rw [col_norm, Fintype.sum_prod_type, Module.End.one_apply, reg_norm y]
    exact sum_congr rfl fun ω _ => by by_cases a : acc s.1 ω <;> simp [a, cmp_apply]
  J := by
    ext1 y; ext1 x
    by_cases e : ext i s.2.2 x.1 <;> by_cases a : (x.2 = true ↔ acc s.1 x.1) <;> simp [wide, supply, e, a, cmp_apply]
  pl := rfl
  opens := rfl
  val := rfl
  sub ω m := mem_filter.2 ⟨mem_univ _, (mem_filter.1 m).2.1, (mem_filter.1 m).2.2.2⟩
  V ω m y := by
    have k : ω ∈ (supply h i s).s ↔ acc s.1 ω := ⟨fun a => (mem_filter.1 a).2.2.1, fun a =>
      mem_filter.2 ⟨mem_univ _, (mem_filter.1 m).2.1, a, (mem_filter.1 m).2.2⟩⟩
    simp only [k]
    ext1 ⟨ω', b⟩
    by_cases a : acc s.1 ω <;> by_cases e : ω' = ω <;> cases b <;> simp [wide, supply, a, e, cmp_apply]
    all_goals split_ifs <;> simp [cmp_apply, e]
variable (h : A.Hyp) (U : A.Unitaries) {ζ : ℝ} {J C : ℕ} {n : ℕ → ℕ}
  (par : ∀ i < A.r, GPar 0 (ζ / A.r) (A.pl i).card (min A.t (A.pl i).card) J (n i) C)
include par
theorem small {i : ℕ} (hi : i < A.r) : 0 < ζ / A.r / (3 * J * (A.pl i).card) ∧
    ζ / A.r / (3 * J * (A.pl i).card) ≤ ζ / A.r / (2 * min (A.t : ℝ) (A.pl i).card) := by
  have p := par i hi
  have := p.JN; have := p.ζ0; have := p.t1; have := p.tN
  have J1 : (1 : ℝ) ≤ J := by exact_mod_cast p.J0
  exact ⟨div_pos p.ζ0 (by linarith), div_le_div_of_nonneg_left p.ζ0.le (by linarith) (by nlinarith)⟩
include h
theorem cgame_spec {i : ℕ} (hi : i < A.r) (j l : ℕ) : Game.Valid A.h (cgame h ζ J C n i j l) ∧
    ∀ ψ, Game.diff (cgame h ζ J C n i j l) ψ = Game.diff (game h ζ J C n i j l) ψ := by
  have k := fun s => (wide_wide h i s).ggame (fin_ok h par hi s).chains (small par hi).1 (dp := dpStd (n i) C)
    (fun μ tb y hμ => ((supply h i s).gdeph Pos.zero le_rfl (fin_ok h par hi s).le (dpStd_ok (par i hi).two C)
      (by positivity) (par i hi).res hμ tb).wt_le y) l j _ (fun _ => none) (small par hi).2
  exact ⟨Game.Valid.after _ (pre_wt h par i hi.le) fun s => (k s).1, fun ψ => by
    rw [cgame, game, Game.diff_after, Game.diff_after]; exact congrArg (Prog.ex _ · ψ) (funext₂ fun s => (k s).2)⟩
theorem pre_runs : ∀ i ≤ A.r, PRuns U.gates (1 + ∑ a ∈ range i, (J * (2 * n a + 2 * C) + 1))
    fun u : A.Provers => u.pre ζ J C n i
  | 0, _ => PRuns.meas (fun m => ((m, fun _ _ => none, fun _ => (Classical.arbitrary _, m)) : A.St)) (U.iso .first).one
  | i + 1, hi => by
    rw [sum_range_succ, ← add_assoc]
    refine (pre_runs i (by omega)).bind fun s => PRuns.bind (PRuns.same
      (q := fun u : A.Provers => show Prog E E A.Tb from (fin (A := A.set u.1) u.2 ζ J C n i s).gfill) le_rfl ((wide h i s).fill_runs
      (U.iso (.rest ⟨i, hi⟩ s.1 s.2.2)) (par i hi).two C J _ (fun _ => none) (fin_ok h par hi s).μ0) fun u f _ ψ => ?_)
      fun tb => PRuns.meas (fun y => ((s.1, Function.update s.2.1 i tb, upd s.2.2 i y) : A.St))
        (U.iso (.round ⟨i, hi⟩ s.1 s.2.2)).one
    exact congrArg (Prog.ex · f ψ) ((wide_wide (A := A.set u.1) u.2 i s).gfill _ _ _ _).symm
theorem game_runs' {i : ℕ} (hi : i < A.r) {j : ℕ} (hj : j < J) (l : ℕ) :
    GRuns U.gates (2 + ∑ a ∈ range (i + 1), (J * (2 * n a + 2 * C) + 1)
      + ((tpar ((ζ / A.r / (3 * J * (A.pl i).card) / 7 / (0 + 3 / 2)) ^ 2)).2 - 1) * 4)
      fun u : A.Provers => u.game ζ J C n i j l := by
  refine (pre_runs h U par i hi.le).after' (fun s => (wide h i s).ggame_runs (U.iso (.rest ⟨i, hi⟩ s.1 s.2.2))
    (par i hi).two C (chains s.1 s.2.2 i) (small par hi).1 l j _ (fun _ => none) (small par hi).2) ?_
  have := Nat.mul_le_mul_right (2 * n i + 2 * C) (show j + 1 ≤ J from hj)
  rw [sum_range_succ]; omega
end Arg

end QuantumRewinding
