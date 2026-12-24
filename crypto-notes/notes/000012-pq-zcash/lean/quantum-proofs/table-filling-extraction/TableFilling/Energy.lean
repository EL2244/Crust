import TableFilling.Clock
/-! Lemmas 4 and 5 for provers on the purified oracle. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical Fmt

variable {F : Fmt} {A : Type} [Fintype A] (hF : F.Hyp) (u : Run F A) (V : Iop F) (out : A → F.Prf) {P : Par}

attribute [local irreducible] clock reject hist fr
/-- The first j entries of a partial list. -/
def recut {n : ℕ} {α : Type} (j : ℕ) (f : Fin n → Option α) : Fin n → Option α := fun i => if i.1 < j then f i else none
theorem recut_cut {n : ℕ} {α : Type} {i j : ℕ} (h : i ≤ j) (f : Fin n → α) : recut i (cut j f) = cut i f := by
  funext k; simp only [recut, cut]; split_ifs with a b
  exacts [rfl, absurd (a.trans_le h) b, rfl]
theorem cut_congr {n : ℕ} {α : Type} {i : ℕ} {f g : Fin n → α} (h : ∀ k : Fin n, k.1 < i → f k = g k) : cut i f = cut i g := by
  funext k; simp only [cut]; split_ifs with a
  exacts [congrArg _ (h k a), rfl]
theorem card_valid : #F.valid = Fintype.card F.Ch := by
  rw [show F.valid = {fun _ => false} ×ˢ univ by ext v; simp only [valid, mem_filter, mem_univ, mem_product, mem_singleton, true_and, and_true], card_product, card_singleton, one_mul, card_univ]
theorem valid_ne : F.valid.Nonempty := card_pos.1 (card_valid ▸ Fintype.card_pos)
theorem dens_valid : ((#F.valid : ℂ) / (#(univ : Finset F.Ans) : ℂ)) = (F.ϖ : ℝ) := by
  have : (Fintype.card F.Ch : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [card_valid, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fmt.ϖ]
  push_cast; field_simp
theorem ϖ_range : 0 < F.ϖ ∧ F.ϖ ≤ 1 :=
  ⟨by unfold Fmt.ϖ; positivity, (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)⟩
theorem start_norm (ψ : Reg A ℂ) : ‖start F ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have : (Fintype.card (F.Y → F.Ans) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [reg_norm, reg_norm, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [start, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_sqrt_sq, sum_const, card_univ,
    nsmul_eq_mul]
  field_simp
theorem start_unif (ψ : Reg A ℂ) (y : F.Y) : cell y (avg univ) (start F ψ) = start F ψ := by
  ext b
  have c : (Fintype.card F.Ans : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [cell_ap, avg_ap, start, mem_univ, and_self, if_true, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ c, one_mul]

namespace Run
theorem upto_uni : ∀ t, Uni (u.upto t)
  | 0 => Uni.one
  | t + 1 => (u.uni t).mul (upto_uni t)
theorem upto_cell (c : (F.Y → F.Ans) → Prop) : ∀ t, pj (fun b => c b.2) * u.upto t = u.upto t * pj fun b => c b.2
  | 0 => by rw [upto, mul_one, one_mul]
  | t + 1 => by rw [upto, ← mul_assoc, step, pj_ctrl, mul_assoc, upto_cell c t, mul_assoc]
/-- From time t to time T₀. -/
def fw (T0 t : ℕ) : Sp F A →ₗ[ℂ] Sp F A := u.upto T0 * (u.upto t)†
theorem fw_uni (T0 t : ℕ) : Uni (u.fw T0 t) := (u.upto_uni T0).mul (u.upto_uni t).adj
theorem fw_cell (c : (F.Y → F.Ans) → Prop) (T0 t : ℕ) :
    pj (fun b => c b.2) * u.fw T0 t = u.fw T0 t * pj fun b => c b.2 := by
  rw [fw, ← mul_assoc, upto_cell, mul_assoc, comm_adj (pj_proj _).sym (u.upto_cell c t), mul_assoc]
theorem fw_succ (T0 t : ℕ) : u.fw T0 t = u.fw T0 (t + 1) * u.step t := by
  rw [fw, fw, upto, adj_mul, mul_assoc, mul_assoc, show (u.step t)† * u.step t = 1 from (u.uni t).left, mul_one]
theorem fw_back (T0 t : ℕ) (x : Sp F A) : (u.fw T0 t)† (u.upto T0 x) = u.upto t x := by
  rw [fw, adj_mul, adjoint_adjoint]
  exact congrArg _ (LinearMap.congr_fun (u.upto_uni T0).left x)
theorem fr_succ (T0 t : ℕ) {X : Sp F A →ₗ[ℂ] Sp F A} (h : X * u.step t = u.step t * X) :
    fr (u.fw T0 t) X = fr (u.fw T0 (t + 1)) X := by
  rw [fw_succ, ← fr_fix (u.uni t) h]
  conv_lhs => rw [show fr (ctrl _) X = X from fr_fix (u.uni t) h]
  simp only [fr, adj_mul, mul_assoc]
  rfl
theorem step_addr (t : ℕ) (p : Option F.Y → Prop) :
    pj (fun b => p (u.addr t b.1)) * u.step t = u.step t * pj fun b => p (u.addr t b.1) := by
  ext x b
  simp only [step, Module.End.mul_apply, pj_ap, ctrl_ap, Matrix.of_apply]
  split_ifs with c
  · refine sum_congr rfl fun a _ => ?_
    split_ifs with d e
    exacts [rfl, absurd (d ▸ c) e, rfl, by simp]
  · refine (sum_eq_zero fun a _ => ?_).symm
    split_ifs with d e
    exacts [absurd (d ▸ e) c, by simp, by simp, by simp]
theorem step_cell (t : ℕ) (y : F.Y) (m : Matrix F.Ans F.Ans ℂ) {x : Sp F A} (h : pj (fun b => u.addr t b.1 = some y) x = 0) :
    cell y m (u.step t x) = u.step t (cell y m x) := by
  have z : ∀ a g, u.addr t a = some y → x (a, g) = 0 := fun a g e => by
    have := congrArg (· (a, g)) h
    simpa [pj_ap, e] using this
  ext b
  simp only [step, cell_ap, ctrl_ap, Finset.mul_sum, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun v _ => ?_
  by_cases e : u.addr t b.1 = u.addr t a
  · by_cases k : u.addr t a = some y
    · simp [z a _ k]
    · have : (u.addr t a).map (Function.update b.2 y v) = (u.addr t a).map b.2 := by
        cases c : u.addr t a with
        | none => rfl
        | some y' => exact congrArg some (Function.update_of_ne (fun e : y' = y => k (c.trans (congrArg some e))) _ _)
      rw [if_pos e, if_pos e, e, this]; ring
  · simp [e]
/-- Step t queries the point of (j, z), or at T₀ the proof names it. -/
def names (T0 : ℕ) (j : Fin F.r) (z : F.Pt) (t : ℕ) : Sp F A →ₗ[ℂ] Sp F A :=
  pj fun b => if t < T0 then u.addr t b.1 = some (F.enc (j, z)) else name j (out b.1) = z
theorem names_step {T0 t : ℕ} (ht : t < T0) (j z) :
    u.names out T0 j z t * u.step t = u.step t * u.names out T0 j z t := by
  simp only [names, if_pos ht]; exact u.step_addr t (· = some (F.enc (j, z)))
theorem block (T0 : ℕ) (j : Fin F.r) (z : F.Pt) :
    Block T0 F.ϖ (pj fun b => b.2 (F.enc (j, z)) ∈ F.valid) (u.won V out j z)
      (fun t => fr (u.fw T0 t) (cell (F.enc (j, z)) (avg univ))) (fun t => fr (u.fw T0 t) (cell (F.enc (j, z)) (avg F.valid)))
      fun t => fr (u.fw T0 t) (u.names out T0 j z t) := by
  have U := u.fw_uni T0
  have f := fun t => fr_fix (U t) (u.fw_cell (fun g => g (F.enc (j, z)) ∈ F.valid) T0 t)
  have nc : ∀ t m, u.names out T0 j z t * cell (F.enc (j, z)) m = cell (F.enc (j, z)) m * u.names out T0 j z t :=
    fun t m => pj_cell_comm _ _ _ fun _ _ _ => Iff.rfl
  exact
    { hV := pj_proj _, hPi := pj_proj _
      hP := fun t => fr_proj (U t) (avg_proj _ univ_nonempty)
      hP' := fun t => fr_proj (U t) (avg_proj _ valid_ne)
      hX := fun t => fr_proj (U t) (pj_proj _)
      dens := fun t => by
        rw [← f t, fr_mul (U t), fr_mul (U t), pj_cell, cell_mul, cell_mul, avg_diag, cell_smul, ← dens_valid]
        simp [fr]
      P'V := fun t => by rw [← f t, fr_mul (U t), fr_mul (U t), avg_absorb _ valid_ne]
      XV := fun t => by rw [← f t, fr_mul (U t), fr_mul (U t), names, pj_comm]
      XP := fun t => by rw [fr_mul (U t), fr_mul (U t), nc]
      XP1 := fun t ht => by rw [u.fr_succ T0 t (u.names_step out ht j z), fr_mul (U _), fr_mul (U _), nc]
      off := fun t ht x h => by
        have a : u.names out T0 j z t ((u.fw T0 t)† x) = 0 := by
          have := fr_norm (U t) (u.names out T0 j z t) x
          rw [h] at this
          simpa using this.symm
        simp only [names, if_pos ht] at a
        have b : (u.fw T0 (t + 1))† x = u.step t ((u.fw T0 t)† x) := by
          rw [u.fw_succ T0 t, adj_mul]
          exact (LinearMap.congr_fun (u.uni t).right _).symm
        simp only [fr, Module.End.mul_apply]
        rw [b, u.step_cell t _ _ a]
        exact (LinearMap.congr_fun (u.fw_succ T0 t) _).symm
      XX := fun t ht => by
        rw [u.fr_succ T0 t (u.names_step out ht j z), fr_mul (U _), fr_mul (U _), names, names, pj_comm]
      PiV := pj_mul_of fun b c => by rw [← show name j (out b.1) = z from c.2]; exact c.1.1 j
      PiX := by
        rw [fw, (u.upto_uni T0).right, fr_fix Uni.one (by simp)]
        exact pj_mul_of fun b c => by rw [if_neg (lt_irrefl _)]; exact c.2 }

/-- The clock operator of the pair (j, z). -/
def clk (P : Par) (j : Fin F.r) (z : F.Pt) : Reg (Fin (P.T + 1)) (Sp F A) →ₗ[ℂ] Reg (Fin (P.T + 1)) (Sp F A) :=
  clock P.T P.T0 (RealClock.pg P.T P.q F.r F.ϖ) (u.won V out j z)
    fun t => fr (u.fw P.T0 t) (cell (F.enc (j, z)) (avg F.valid))
theorem rej_ap (j : Fin F.r) (z : F.Pt) (x : Sp F A) :
    u.rej V out P j z x = reject P.L P.A (u.clk V out P j z) (hist P.T (u.won V out j z x)) := rfl
theorem energy_ev (j : Fin F.r) (x : Sp F A) : ev (u.energy V out P j) x
    = ∑ z, ∑ μ, ‖u.rej V out P j z (on out (mu j · = μ) x)‖ ^ 2 := by
  simp only [energy, ev_sum, ev_gram', comp_apply]
theorem energy_comm (j : Fin F.r) (p : F.Tr → Prop) (h : ∀ z μ, ∃ c : (F.Y → F.Ans) → Prop,
    (∀ g v, c (Function.update g (F.enc (j, z)) v) ↔ c g) ∧
      ∀ b, u.acc V (tr out b) → name j (out b.1) = z → mu j (tr out b) = μ → (p (tr out b) ↔ c b.2)) :
    Commute (on out p) (u.energy V out P j) := by
  refine Commute.sum_right _ _ _ fun z _ => Commute.sum_right _ _ _ fun μ _ => ?_
  obtain ⟨c, c1, c2⟩ := h z μ
  have s : (pj fun b : Bas A F.Y F.Ans => c b.2).IsSymmetric := (pj_proj _).sym
  refine gram_comm (C := amp (pj fun b => c b.2)) (pj_proj _).sym (sym_of_adj (by rw [adj_amp, sym_adj s])) ?_
  have r := reject_comm (T := P.T) (T0 := P.T0) (g := RealClock.pg P.T P.q F.r F.ϖ) (Pi := u.won V out j z)
    (P := fun t => fr (u.fw P.T0 t) (cell (F.enc (j, z)) (avg F.valid))) s (pj_comm _ _)
    (fun t => fr_comm (u.fw_uni _ t) (u.fw_cell c _ t) (pj_cell_comm _ _ _ fun _ g v => c1 g v)) P.L P.A
  have e : u.won V out j z * (on out (mu j · = μ) * on out p)
      = pj (fun b => c b.2) * (u.won V out j z * on out (mu j · = μ)) := by
    simp only [won, on, pj_mul]
    exact pj_congr fun b => ⟨fun ⟨a, b', d⟩ => ⟨(c2 b a.1 a.2 b').1 d, a, b'⟩, fun ⟨d, a, b'⟩ => ⟨a, b', (c2 b a.1 a.2 b').2 d⟩⟩
  ext1 x
  exact (congrArg (fun y => reject _ _ _ (hist P.T y)) (LinearMap.congr_fun e x)).trans (LinearMap.congr_fun r _)
end Run

theorem Run.energy_pos (j : Fin F.r) : Pos (u.energy V out P j) :=
  Pos.sum _ fun _ _ => Pos.sum _ fun _ _ => pos_gram' _
theorem Run.energy_acc (j : Fin F.r) : Commute (on out (u.acc V)) (u.energy V out P j) :=
  u.energy_comm V out j _ fun _ _ => ⟨fun _ => True, fun _ _ => Iff.rfl, fun _ a _ _ => iff_of_true a trivial⟩
include hF
/-- Lemma 5(a). -/
theorem Run.energy_view {i : ℕ} {j : Fin F.r} (h : i ≤ j.1) (v : F.View) :
    Commute (on out fun τ => view i (it τ) = v) (u.energy V out P j) := by
  refine u.energy_comm V out j _ fun z μ => ⟨fun g => (z.1, recut (i + 1) μ,
    cut i fun k => (g (F.enc (k, z.1, recut (k + 1) z.2))).2) = v, fun g a => ?_, fun b _ e1 e2 => ?_⟩
  · refine iff_of_eq (congrArg (fun c => (z.1, recut (i + 1) μ, c) = v) (cut_congr fun k hk => ?_))
    rw [Function.update_of_ne fun e => ?_]
    have := congrArg (fun x => x.1.1) (hF.enc e)
    simp only at this; omega
  · subst e1 e2
    refine iff_of_eq (congrArg (· = v) (Prod.ext rfl (Prod.ext (recut_cut (by omega) _).symm (cut_congr fun k hk => ?_))))
    simp only [it, tr, name]
    rw [recut_cut (by omega)]
variable (hP : P.Ok F) (q0 : 0 ≤ P.q)
include hP q0
theorem pg_range : 0 < RealClock.pg P.T P.q F.r F.ϖ ∧ RealClock.pg P.T P.q F.r F.ϖ ≤ 0.001 := by
  obtain ⟨a, b⟩ := RealClock.pg_le q0 hP.q (show (1 : ℝ) ≤ F.r by exact_mod_cast hF.r1) (ϖ_range (F := F)).1 ϖ_range.2
  have t4 : (4000 : ℝ) ≤ P.T := by exact_mod_cast hP.T
  exact ⟨a, b.trans (by rw [div_le_iff₀ (by positivity)]; linarith)⟩
theorem Run.clock_range (j : Fin F.r) (z : F.Pt) : Rng (u.clk V out P j z) :=
  clock_rng (u.block V out P.T0 j z).hPi (u.block V out P.T0 j z).hP' hP.T0 (pg_range hF hP q0).1.le (pg_range hF hP q0).2
theorem Run.rej_le (j : Fin F.r) (z : F.Pt) (x : Sp F A) : ‖u.rej V out P j z x‖ ^ 2 ≤ ‖u.won V out j z x‖ ^ 2 := by
  obtain ⟨a, b⟩ := u.clock_range hF V out hP q0 j z
  rw [u.rej_ap]
  exact (reject_le a b hP.A hP.L _).trans_eq (hist_norm _)
theorem Run.energy_le (j : Fin F.r) (x : Sp F A) : ev (u.energy V out P j) x ≤ ‖x‖ ^ 2 := by
  rw [u.energy_ev, ← Fintype.sum_prod_type']
  refine (sum_le_sum fun y _ => u.rej_le hF V out hP q0 j _ _).trans ?_
  simp only [Run.won, on, ← Module.End.mul_apply, pj_mul]
  exact (pj_orth fun y y' b c d => Prod.ext (c.1.2.symm.trans d.1.2) (c.2.symm.trans d.2)).sum_le _ _
theorem Run.digest_valid (j : Fin F.r) : Game.Valid u.hd (u.digestGame out P V j) := by
  refine ⟨fun ψ => ?_, fun x ψ => ⟨pj_orth fun _ _ _ a b => a.symm.trans b, ?_, ⟨(pj_proj _).sym.sub (pos_gram' _).sym,
    fun y => ?_⟩, fun y => ?_⟩⟩
  · exact ((pj_orth fun y y' b (c : name j (tr out b).1 = y.1 ∧ (tr out b).1.2.2.2.1 j = y.2) d =>
      Prod.ext (c.1.symm.trans d.1) (c.2.symm.trans d.2)).sum_le _ _).trans
      (((pj_proj _).le _).trans_eq ((u.upto_uni _).norm ψ))
  · show ∑ m ∈ univ.filter fun m => u.hd m = x.2, on out (mu j · = m) (on out _ (on out _ _)) = on out _ (on out _ _)
    rw [← LinearMap.sum_apply]
    simp only [on]
    rw [pj_sum _ fun _ _ _ _ _ a b => a.symm.trans b]
    refine pj_fix_iff.2 fun b n => ?_
    rw [pj_ap, pj_ap] at n
    split_ifs at n with c d
    exacts [⟨_, mem_filter.2 ⟨mem_univ _, (d.2.1 j).symm.trans c.2⟩, rfl⟩, absurd rfl n, absurd rfl n]
  · show 0 ≤ ev (u.won V out j x.1 - _) y
    rw [ev_sub, ev_gram', show ev (u.won V out j x.1) y = _ from (pj_proj _).ev_eq y]
    exact sub_nonneg.2 (u.rej_le hF V out hP q0 j _ _)
  · show ev (u.won V out j x.1 - _) y ≤ _
    rw [ev_sub, ev_gram', show ev (u.won V out j x.1) y = _ from (pj_proj _).ev_eq y, ev_one]
    exact (sub_le_self _ (sq_nonneg _)).trans ((pj_proj _).le y)
/-- Lemma 5(c). -/
theorem Run.energy_bad (j : Fin F.r) (v : F.View) (D : Finset F.Ch) {e : ℝ} (hD : (#D : ℝ) ≤ e * Fintype.card F.Ch)
    (x : Sp F A) (hx : on out (fun τ => u.acc V τ ∧ view j (it τ) = v) x = x) :
    ‖on out (fun τ => (τ.2 j).2 ∈ D) x‖ ^ 2 ≤ (1 + P.χ) * ev (u.energy V out P j) x
      + (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A) * e * ‖x‖ ^ 2 := by
  set z : F.Pt := (v.1, fun i => if i.1 < j + 1 then some (u.hd (recut (i + 1) v.2.1)) else none) with hz
  have sup : ∀ b, x b ≠ 0 → (u.acc V (tr out b) ∧ name j (out b.1) = z) ∧ mu j (tr out b) = v.2.1 := fun b n => by
    obtain ⟨a, c⟩ := pj_fix_iff.1 hx b n
    subst c
    refine ⟨⟨a, Prod.ext rfl (funext fun i => ?_)⟩, rfl⟩
    simp only [name, cut, hz]
    split_ifs with d
    · exact congrArg some ((a.2.1 i).trans (congrArg u.hd (recut_cut (by omega) _).symm))
    · rfl
  set a := on out (fun τ => (τ.2 j).2 ∈ D) x with ha
  have sa : ∀ b, a b ≠ 0 → x b ≠ 0 ∧ ((tr out b).2 j).2 ∈ D := fun b n => by
    rw [ha, on, pj_ap] at n
    split_ifs at n with c
    exacts [⟨n, c⟩, absurd rfl n]
  have wx : u.won V out j z x = x := pj_fix_iff.2 fun b n => (sup b n).1
  have mx : on out (mu j · = v.2.1) x = x := pj_fix_iff.2 fun b n => (sup b n).2
  have wa : u.won V out j z a = a := pj_fix_iff.2 fun b n => (sup b (sa b n).1).1
  have ca : pj (fun b : Bas A F.Y F.Ans => b.2 (F.enc (j, z)) ∈ univ.filter fun r : F.Ans => r.2 ∈ D) a = a :=
    pj_fix_iff.2 fun b n => by
      rw [← (sup b (sa b n).1).1.2]; exact mem_filter.2 ⟨mem_univ _, (sa b n).2⟩
  have c0 : (0 : ℝ) < Fintype.card F.Ch := by exact_mod_cast Fintype.card_pos
  have e0 : 0 ≤ e := nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg _) hD) c0
  have cd : ((F.valid ∩ univ.filter fun r : F.Ans => r.2 ∈ D).card : ℝ) ≤ e * F.valid.card := by
    rw [card_valid]
    refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn Prod.snd (fun r h => ?_) fun r h r' h' k => ?_)) hD
    · exact (mem_filter.1 (mem_inter.1 h).2).2
    · exact Prod.ext ((mem_filter.1 (mem_inter.1 h).1).2.trans (mem_filter.1 (mem_inter.1 h').1).2.symm) k
  have mk : ∀ t, ‖fr (u.fw P.T0 t) (cell (F.enc (j, z)) (avg F.valid)) a‖ ^ 2 ≤ e * ‖a‖ ^ 2 := fun t => by
    have k := LinearMap.congr_fun (comm_adj (pj_proj _).sym
      (u.fw_cell (fun g => g (F.enc (j, z)) ∈ univ.filter fun r : F.Ans => r.2 ∈ D) P.T0 t)) a
    rw [Module.End.mul_apply, Module.End.mul_apply, ca] at k
    rw [fr_norm (u.fw_uni _ t), ← (u.fw_uni P.T0 t).adj.norm a]
    nth_rw 1 [← k]
    exact swap_bound (pj_proj _) (avg_proj _ valid_ne) e0 (dens_bound _ valid_ne _ cd) _
  obtain ⟨g0, -⟩ := pg_range hF hP q0
  obtain ⟨p, l⟩ := u.clock_range hF V out hP q0 j z
  have cf : ev (u.clk V out P j z) (hist P.T a) ≤ _ := clock_confined hP.T0 g0.le e0 a wa mk
  have gk : RealClock.pg P.T P.q F.r F.ϖ = 0.998 * P.κ F := by unfold Par.κ RealClock.pg RealClock.k0; ring
  have A0 : 0 < P.A := by linarith [hP.A]
  have L0 : (0 : ℝ) < P.L := A0.trans_le hP.L
  have th : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.tanh s := fun s h => by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.2 h) (Real.cosh_pos s).le
  have s0 : 0 ≤ slope P.L P.A := div_nonneg (mul_nonneg L0.le (th _ A0.le)) (th _ (by positivity))
  have κ0 : 0 ≤ P.κ F := by linarith
  have iso : (hist P.T : Sp F A →ₗ[ℂ] _)† ∘ₗ hist P.T = 1 := gram_eq Proj.one hist_norm
  have main := passes_rarely (reject_le p l hP.A hP.L) (a := hist P.T a) (x := hist P.T x)
    (e := 4 * P.κ F * slope P.L P.A * e) (by
      rw [← adjoint_inner_right, show (hist P.T)† (hist P.T x) = x from LinearMap.congr_fun iso x, hist_norm, re_symm]
      exact (pj_proj _).ev_eq x) (by positivity) hP.χ ((reject_first p l hP.A hP.L _).trans (by
      rw [hist_norm]
      have := mul_le_mul_of_nonneg_left cf (show 0 ≤ 4 * slope P.L P.A by positivity)
      rw [gk] at this
      have : 0 ≤ P.κ F * slope P.L P.A * e * ‖a‖ ^ 2 := by positivity
      linarith))
  rw [hist_norm, hist_norm] at main
  have one : ‖reject P.L P.A (u.clk V out P j z) (hist P.T x)‖ ^ 2 ≤ ev (u.energy V out P j) x := by
    rw [u.energy_ev]
    refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ z))
    refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ v.2.1))
    rw [u.rej_ap, mx, wx]
  have := mul_le_mul_of_nonneg_left one (show 0 ≤ 1 + P.χ by linarith [hP.χ])
  linarith
omit hF hP q0 in
theorem Run.energy_split (j : Fin F.r) (φ : Sp F A) : ev (u.energy V out P j) (u.begin out P V φ)
    = ∑ z, ‖u.rej V out P j z (u.upto P.T0 φ)‖ ^ 2 + Game.diff (u.digestGame out P V j) φ := by
  have k : ∀ z (q : F.Tr → Prop) y, ∑ d, ‖u.rej V out P j z (on out q (on out
      (fun τ => name j τ.1 = z ∧ τ.1.2.2.2.1 j = d) y))‖ ^ 2 = ‖u.rej V out P j z (on out q y)‖ ^ 2 := fun z q y => by
    have n : ∀ τ : F.Tr, name j τ.1 = z → z.2 j = some (τ.1.2.2.2.1 j) := fun τ e => by
      rw [← e]; exact if_pos (Nat.lt_succ_self _)
    simp only [u.rej_ap, Run.won, on, ← Module.End.mul_apply, pj_mul]
    cases c : z.2 j with
    | none =>
      rw [pj_false fun b h => by have := n _ h.1.2; rw [c] at this; cases this]
      refine (sum_eq_zero fun d _ => ?_).trans (by simp)
      rw [pj_false fun b h => by have := n _ h.1.2; rw [c] at this; cases this]; simp
    | some d =>
      rw [sum_eq_single d (fun d' _ ne => ?_) (by simp)]
      · refine congrArg (fun X : Sp F A →ₗ[ℂ] Sp F A => ‖reject P.L P.A (u.clk V out P j z) (hist P.T (X y))‖ ^ 2)
          (pj_congr fun b => ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1.2,
            Option.some.inj ((n _ h.1.2).symm.trans c)⟩⟩)
      · rw [pj_false fun b h => ne (h.2.2.2.symm.trans (Option.some.inj ((n _ h.1.2).symm.trans c)))]; simp
  have t : ∀ z y, ev (u.won V out j z - (u.rej V out P j z)† ∘ₗ u.rej V out P j z) y
      = ‖u.won V out j z y‖ ^ 2 - ‖u.rej V out P j z y‖ ^ 2 := fun z y => by
    rw [ev_sub, ev_gram', (u.block V out 0 j z).hPi.ev_eq]
  have m : ∀ z y, ∑ μ, ‖u.won V out j z (on out (mu j · = μ) y)‖ ^ 2 = ‖u.won V out j z y‖ ^ 2 := fun z y => by
    have o := pj_orth (B := Bas A F.Y F.Ans) (p := fun μ b => mu j (tr out b) = μ) fun _ _ _ a b => a.symm.trans b
    have s := o.norm_sum univ (u.won V out j z y)
    rw [pj_sum _ fun _ _ _ _ _ a b => a.symm.trans b, pj_true fun b => ⟨_, mem_univ _, rfl⟩] at s
    refine Eq.trans (sum_congr rfl fun μ _ => ?_) s.symm
    exact congrArg (‖·‖ ^ 2) (LinearMap.congr_fun (pj_comm _ _) y)
  have k1 := fun z y => k z (fun _ => True) y
  have o1 : on out (fun _ => True) = (1 : Sp F A →ₗ[ℂ] _) := pj_true fun _ => trivial
  simp only [o1, Module.End.one_apply] at k1
  rw [u.energy_ev, Game.diff, Run.digestGame, Prog.ex_meas, Fintype.sum_prod_type (α₁ := F.Pt) (α₂ := F.Dd), ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  simp only [t, sum_sub_distrib, m, comp_apply, k1]
  rw [sum_comm (s := (univ : Finset F.Dd))]
  simp only [k]
  have b : u.rej V out P j z (u.begin out P V φ) = u.rej V out P j z (u.upto P.T0 φ) := by
    rw [u.rej_ap, u.rej_ap]
    exact congrArg (fun y => reject _ _ _ (hist P.T y)) (LinearMap.congr_fun (pj_mul_of fun b c => c.1) _)
  rw [b]; ring
omit u V q0
/-- Lemma 5(b), before dividing by the probability of acceptance. -/
theorem energy_start {K : Type} [Fintype K] (w : K → ℝ) (w0 : ∀ κ, 0 ≤ w κ) (w1 : ∑ κ, w κ = 1) (u : K → Run F A)
    (V : K → Iop F) (ψ : Reg A ℂ) (hψ : ‖ψ‖ = 1) (hq : ∑ κ, w κ * (u κ).queries P.T0 (start F ψ) ≤ P.q) {b : ℝ} (b0 : 0 < b)
    (hb : b ≤ ∑ κ, w κ * ‖(u κ).begin out P (V κ) (start F ψ)‖ ^ 2) :
    ∑ κ, w κ * ∑ j, ev ((u κ).energy (V κ) out P j) ((u κ).begin out P (V κ) (start F ψ))
      ≤ (∑ κ, w κ * ‖(u κ).begin out P (V κ) (start F ψ)‖ ^ 2)
          * (F.r / Real.cosh P.A ^ 2 + tailc P.A * P.Φ F b / (4 * P.L ^ 2))
        + ∑ j, ∑ κ, w κ * Game.diff ((u κ).digestGame out P (V κ) j) (start F ψ) := by
  set b' := ∑ κ, w κ * ‖(u κ).begin out P (V κ) (start F ψ)‖ ^ 2 with hb'
  have q0 : 0 ≤ P.q := le_trans (sum_nonneg fun κ _ => mul_nonneg (w0 κ) (sum_nonneg fun _ _ => sq_nonneg _)) hq
  have n1 : ∀ κ t, ‖(u κ).upto t (start F ψ)‖ ^ 2 = 1 := fun κ t => by
    rw [((u κ).upto_uni t).norm, start_norm, hψ, one_pow]
  have sw : ∀ κ (y : Sp F A), ‖((√(w κ) : ℝ) : ℂ) • y‖ ^ 2 = w κ * ‖y‖ ^ 2 := fun κ y => by rw [nsmul, Real.sq_sqrt (w0 κ)]
  have nm : ∀ t, ∑ i : K × Fin F.r × F.Pt, ‖fr ((u i.1).fw P.T0 t) ((u i.1).names out P.T0 i.2.1 i.2.2 t)
      (((√(w i.1) : ℝ) : ℂ) • (u i.1).upto P.T0 (start F ψ))‖ ^ 2 = ∑ κ, w κ * ∑ y : Fin F.r × F.Pt,
        ‖(u κ).names out P.T0 y.1 y.2 t ((u κ).upto t (start F ψ))‖ ^ 2 := fun t => by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun κ _ => ?_
    simp only [map_smul, sw, fr_norm ((u κ).fw_uni _ t), Run.fw_back, mul_sum]
  have qs : ∀ t < P.T0, ∀ κ (y : Sp F A), ∑ i : Fin F.r × F.Pt, ‖(u κ).names out P.T0 i.1 i.2 t y‖ ^ 2
      ≤ ‖pj (fun b => (u κ).addr t b.1 ≠ none) y‖ ^ 2 := fun t ht κ y => by
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) ((pj_orth (p := fun (i : Fin F.r × F.Pt) (b : Bas A F.Y F.Ans) =>
      (u κ).addr t b.1 = some (F.enc i)) fun i k b c d => hF.enc (Option.some.inj (Eq.trans (Eq.symm c) d))).sum_le univ _)
    simp only [Run.names, if_pos ht]
    rw [← Module.End.mul_apply, pj_mul_of fun b c => by rw [c]; simp]
  have nz : ∀ (p : F.Tr → Prop) (y : Sp F A), ∑ i : Fin F.r × F.Pt, ‖on out (fun τ => p τ ∧ name i.1 τ.1 = i.2) y‖ ^ 2
      = F.r * ‖on out p y‖ ^ 2 := fun p y => by
    rw [Fintype.sum_prod_type, sum_congr rfl (g := fun _ => ‖on out p y‖ ^ 2) fun j _ => ?_]
    · simp
    · have o := pj_orth (B := Bas A F.Y F.Ans) (p := fun z b => p (tr out b) ∧ name j (tr out b).1 = z)
        fun _ _ _ a b => a.2.symm.trans b.2
      refine (o.norm_sum univ y).symm.trans ?_
      rw [pj_sum _ fun _ _ _ _ _ a b => a.2.symm.trans b.2, pj_congr (q := fun b => p (tr out b)) fun b =>
        ⟨fun ⟨_, _, c⟩ => c.1, fun c => ⟨_, mem_univ _, c, rfl⟩⟩]
      rfl
  have wn : ∑ i : K × Fin F.r × F.Pt, ‖(u i.1).won (V i.1) out i.2.1 i.2.2
      (((√(w i.1) : ℝ) : ℂ) • (u i.1).upto P.T0 (start F ψ))‖ ^ 2 = F.r * b' := by
    rw [Fintype.sum_prod_type, hb', mul_sum]
    refine sum_congr rfl fun κ _ => ?_
    simp only [map_smul, sw, ← mul_sum, Run.won, nz]
    rw [mul_left_comm]; rfl
  obtain ⟨v0, v1⟩ := ϖ_range (F := F)
  have b1 := b0.trans_le hb
  obtain ⟨R, R0, RS, hR⟩ := potential (T := P.T) (q := P.q) (r := F.r) (b := b')
    (φ := fun i : K × Fin F.r × F.Pt => ((√(w i.1) : ℝ) : ℂ) • (u i.1).upto P.T0 (start F ψ))
    (fun i => (u i.1).block (V i.1) out P.T0 i.2.1 i.2.2)
    (fun i => by
      rw [map_smul, fr, Module.End.mul_apply, Module.End.mul_apply, Run.fw_back]
      show _ • (u i.1).fw P.T0 0 (cell _ _ (start F ψ)) = _
      rw [start_unif, Run.fw, Run.upto, adj_one, mul_one])
    hP.T0 q0 hP.q (by exact_mod_cast hF.r1) v0 v1 b1
    (fun t ht => by
      rw [nm, ← w1]
      exact sum_le_sum fun κ _ => mul_le_of_le_one_right (w0 κ) ((qs t ht κ _).trans (((pj_proj _).le _).trans_eq (n1 κ t))))
    (by
      refine le_trans ?_ hq
      simp only [nm, Run.queries, mul_sum (range _)]
      rw [sum_comm]
      exact sum_le_sum fun κ _ => sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (qs t (mem_range.1 ht) κ _) (w0 κ))
    (by
      rw [nm, ← one_mul (F.r : ℝ), ← w1, sum_mul]
      refine le_of_eq (sum_congr rfl fun κ _ => congrArg _ ?_)
      have := nz (fun _ => True) ((u κ).upto P.T0 (start F ψ))
      rw [show on out (fun _ => True) = (1 : Sp F A →ₗ[ℂ] _) from pj_true fun _ => trivial, Module.End.one_apply, n1,
        mul_one] at this
      simp only [true_and] at this
      simp only [Run.names, lt_irrefl, if_false]
      exact this)
    wn.le
  have each : ∀ i : K × Fin F.r × F.Pt, w i.1 * ‖(u i.1).rej (V i.1) out P i.2.1 i.2.2 ((u i.1).upto P.T0 (start F ψ))‖ ^ 2
      ≤ ‖(u i.1).won (V i.1) out i.2.1 i.2.2 (((√(w i.1) : ℝ) : ℂ) • (u i.1).upto P.T0 (start F ψ))‖ ^ 2 / Real.cosh P.A ^ 2
        + tailc P.A / (4 * P.L ^ 2) * (R i + 1000 * ‖(u i.1).won (V i.1) out i.2.1 i.2.2
          (((√(w i.1) : ℝ) : ℂ) • (u i.1).upto P.T0 (start F ψ))‖ ^ 2) := fun i => by
    obtain ⟨p, l⟩ := (u i.1).clock_range hF (V i.1) out hP q0 i.2.1 i.2.2
    have := reject_second p l hP.A hP.L _ (R0 i) (hR i)
    rw [hist_norm, ← Run.rej_ap, map_smul ((u i.1).rej _ _ _ _ _), nsmul, Real.sq_sqrt (w0 _)] at this
    exact this
  have tot := sum_le_sum fun i (_ : i ∈ univ) => each i
  rw [sum_add_distrib, ← sum_div, ← mul_sum, sum_add_distrib, ← mul_sum, wn] at tot
  have c0 : 0 ≤ tailc P.A / (4 * P.L ^ 2) := div_nonneg (tailc_le hP.A).1 (by positivity)
  have Φ : RealClock.Phi0 P.T P.q F.r F.ϖ b' ≤ RealClock.Phi0 P.T P.q F.r F.ϖ b := by
    have : 0 ≤ RealClock.QQ P.T P.q F.r F.ϖ := sq_nonneg _
    unfold RealClock.Phi0; gcongr
  have fin := mul_le_mul_of_nonneg_left (RS.trans (mul_le_mul_of_nonneg_right Φ b1.le)) c0
  have sp : ∑ κ, w κ * ∑ j, ev ((u κ).energy (V κ) out P j) ((u κ).begin out P (V κ) (start F ψ))
      = ∑ i : K × Fin F.r × F.Pt, w i.1 * ‖(u i.1).rej (V i.1) out P i.2.1 i.2.2 ((u i.1).upto P.T0 (start F ψ))‖ ^ 2
        + ∑ j, ∑ κ, w κ * Game.diff ((u κ).digestGame out P (V κ) j) (start F ψ) := by
    rw [sum_comm (s := (univ : Finset (Fin F.r))), Fintype.sum_prod_type, ← sum_add_distrib]
    refine sum_congr rfl fun κ _ => ?_
    rw [Fintype.sum_prod_type (α₁ := Fin F.r), ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by rw [Run.energy_split, mul_add, mul_sum]
  rw [sp, Par.Φ]
  refine add_le_add (tot.trans ?_) le_rfl
  have e : b' * (F.r / Real.cosh P.A ^ 2 + tailc P.A * (RealClock.Phi0 P.T P.q F.r F.ϖ b + 1000 * F.r) / (4 * P.L ^ 2))
    = F.r * b' / Real.cosh P.A ^ 2 + (tailc P.A / (4 * P.L ^ 2) * (RealClock.Phi0 P.T P.q F.r F.ϖ b * b')
      + tailc P.A / (4 * P.L ^ 2) * (1000 * (F.r * b'))) := by ring
  rw [e, mul_add]
  linarith

end TableFilling
