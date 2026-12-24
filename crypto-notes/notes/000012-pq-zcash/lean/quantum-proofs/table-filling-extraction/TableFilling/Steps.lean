import TableFilling.PassGates
import TableFilling.RestartCounts
/-! Passes made of clock steps. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical Fmt

variable {F : Fmt} {A N : Type} [Fintype A] [Fintype N]
theorem Run.upto_run (u : Run F A) : ∀ t, run u.step 0 t = u.upto t
  | 0 => rfl
  | t + 1 => by rw [Run.upto, run, zero_add, upto_run u t]
/-- A tail for the predicates Π_b. -/
abbrev Tails (V : Iop F) (out : A → F.Prf) (P : Par) (N : Type) [Fintype N] :=
  Tail P.T0 P.T (fun (u : Run F A) (b : Fin F.r × F.Pt) => u.won V out b.1 b.2) N
variable {V : Iop F} {out : A → F.Prf} {P : Par}
theorem tails_ex (h : P.T0 < P.T) : Nonempty (Tails V out P Bool) := tail_ex h fun _ _ => pj_proj _
/-- A clock step: the prover's or the tail's step τ, or its inverse, for b, τ and the direction in superposition. -/
@[reducible] def clockStep (Y : Tails V out P N) : Gates (Run F A) (Reg N (Sp F A)) := stepGate (Y.steps Run.step)
abbrev Anc (F : Fmt) (P : Par) (N : Type) := Regs P.T P.L ((Fin F.r × F.Pt) × F.Mu) N
/-- Choose a round j of s in superposition, and copy (j, y_j) and μ_j. -/
def copies (out : A → F.Prf) (s : Finset (Fin F.r)) (c : (Fin F.r × F.Pt) × F.Mu) : Sp F A →ₗ[ℂ] Sp F A :=
  if c.1.1 ∈ s then (((√(#s : ℕ))⁻¹ : ℝ) : ℂ) • on out (fun τ => name c.1.1 τ.1 = c.1.2 ∧ mu c.1.1 τ = c.2) else 0
theorem copies_norm {s : Finset (Fin F.r)} (hs : s.Nonempty) (x : Sp F A) : ∑ c, ‖copies out s c x‖ ^ 2 = ‖x‖ ^ 2 := by
  have c0 : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have : ∀ j, ∑ z, ∑ μ, ‖copies out s ((j, z), μ) x‖ ^ 2 = if j ∈ s then (#s : ℝ)⁻¹ * ‖x‖ ^ 2 else 0 := fun j => by
    simp only [copies]
    split_ifs
    · have o := pj_orth (B := Bas A F.Y F.Ans) (p := fun (c : F.Pt × F.Mu) b => name j (tr out b).1 = c.1 ∧ mu j (tr out b) = c.2)
        fun _ _ _ a b => Prod.ext (a.1.symm.trans b.1) (a.2.symm.trans b.2)
      have s := o.norm_sum univ x
      rw [pj_sum _ fun _ _ _ _ _ a b => Prod.ext (a.1.symm.trans b.1) (a.2.symm.trans b.2),
        pj_true fun b => ⟨(_, _), mem_univ _, rfl, rfl⟩, Fintype.sum_prod_type] at s
      simp only [LinearMap.smul_apply, nsmul, inv_sqrt_sq, ← mul_sum]
      exact congrArg _ s.symm
    · simp
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [this]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_inv_cancel_left₀ c0]
theorem copies_flag (s : Finset (Fin F.r)) (u : Run F A) (x f) (c : (Fin F.r × F.Pt) × F.Mu) :
    (if f = true then u.won V out c.1.1 c.1.2 else 1 - u.won V out c.1.1 c.1.2) (copies out s c x)
      = copies out s c (u.flag V out x f) := by
  rw [copies]
  by_cases p : c.1.1 ∈ s
  swap; · rw [if_neg p, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.map_zero]
  rw [if_pos p, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.map_smul]
  refine congrArg _ ?_
  ext b
  cases f <;> by_cases e : name c.1.1 (tr out b).1 = c.1.2 <;> by_cases k : u.acc V (tr out b) <;>
    simp [Run.flag, Run.won, on, pj_ap, e, k]
theorem copies_energy (u : Run F A) (j : Fin F.r) (x) :
    P.ν F j * ∑ c : (Fin F.r × F.Pt) × F.Mu, ‖u.rej V out P c.1.1 c.1.2 (copies out (Ici j) c x)‖ ^ 2 = ev (u.H V out P j) x := by
  have rj : (F.r - j : ℝ) ≠ 0 := (sub_pos.2 (by exact_mod_cast j.2)).ne'
  rw [Run.H, ev_smul, ev_sum, Par.ν, mul_assoc, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  simp only [u.energy_ev, copies, mem_Ici, Fin.le_def]
  split_ifs
  · simp only [LinearMap.smul_apply, LinearMap.map_smul, nsmul, inv_sqrt_sq, ← mul_sum]
    rw [Fin.card_Ici, Nat.cast_sub j.2.le, mul_inv_cancel_left₀ rj]
    refine sum_congr rfl fun z _ => sum_congr rfl fun μ _ => ?_
    rw [u.rej_ap, u.rej_ap]
    refine congrArg (fun y => ‖reject P.L P.A (u.clk V out P i z) (hist P.T y)‖ ^ 2) ?_
    ext b
    by_cases e : name i (tr out b).1 = z <;> simp [Run.won, on, pj_ap, e]
  · simp
theorem Run.rej_run (u : Run F A) (b : Fin F.r × F.Pt) (x) : reject P.L P.A (clock P.T P.T0 (RealClock.pg P.T P.q F.r F.ϖ)
    (u.won V out b.1 b.2) fun t => fr (run u.step 0 P.T0 * (run u.step 0 t)†) (cell (F.enc b) (avg F.valid)))
      (hist P.T (u.won V out b.1 b.2 x)) = u.rej V out P b.1 b.2 x := by
  simp only [u.upto_run]; rfl

theorem passes_of_steps (hF : F.Hyp) (hP : P.Ok F) (q0 : 0 ≤ P.q) (x0 : F.X) (Y : Tails V out P N) :
    ∃ U : Passes V out P (Anc F P N), Runs (clockStep Y) (2 * P.T) (U.W .start) ∧
      (∀ j, Runs (clockStep Y) (2 * P.T + P.L) (U.W (.pass j))) ∧
      ∀ j z, Runs (clockStep Y) (2 * P.T + P.L) (U.W (.single j z)) := by
  obtain ⟨g0, g1⟩ := pg_range hF hP q0
  have hL : 0 < P.L := by exact_mod_cast (show (0 : ℝ) < P.L by linarith [hP.A, hP.L])
  have hs : ∀ (u : Run F A) t, Uni (u.step t) := fun u t => u.uni t
  have hw : ∀ (u : Run F A) (b : Fin F.r × F.Pt), Proj (u.won V out b.1 b.2) := fun _ _ => pj_proj _
  have hQ : ∀ b : Fin F.r × F.Pt, Proj (cell (F.enc b) (avg F.valid) : Sp F A →ₗ[ℂ] _) := fun b => avg_proj _ valid_ne
  let a : Anc F P N := (((⟨0, hF.r1⟩, x0, fun _ => none), fun _ => none), 0, 0, 0, Y.zero)
  have k := fun j : Fin F.r => copies_norm (out := out) (s := Ici j) ⟨j, mem_Ici.2 le_rfl⟩
  obtain ⟨W1, a1, b1⟩ := Y.gate_start hs hP.T0 g0.le g1 hL a (k ⟨0, hF.r1⟩) (copies_flag _)
  choose W2 a2 b2 c2 d2 using fun j => Y.gate_pass P.A hs hP.T0 hw g0.le g1 hQ hL a (k j) (copies_flag _) (k j)
  choose W3 a3 b3 using fun (j : Fin F.r) (z : F.Pt) => Y.gate_single P.A hs hP.T0 hw g0.le g1 hQ hL a ((j, z), fun _ => none)
  simp only [Run.rej_run] at d2
  exact ⟨⟨fun o => match o with
    | .start => W1
    | .pass j => W2 j
    | .single j z => W3 j z, a, fun o u => by cases o; exacts [a1.1 _, (a2 _).1 _, (a3 _ _).1 _],
    fun u => LinearMap.ext fun x => (b1 u x).trans (by rw [u.upto_run]; rfl), fun j u => LinearMap.ext (b2 j u), c2,
    fun j u x => (congrArg (P.ν F j * ·) (d2 j u x)).trans (copies_energy u j x),
    fun j z u x => (b3 j z u x).trans (by rw [ev_sub, ev_gram', (hw u (j, z)).ev_eq, ← u.rej_run (j, z)])⟩,
    a1.2, fun j => (a2 j).2, fun j z => (a3 j z).2⟩
theorem Passes.digest_steps {X E' : Type} [Fintype X] [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (U : Passes V out P X) {𝒲 : Gates (Run F A) E'} {a b : ℕ} (j : Fin F.r) (ha : Runs 𝒲 a (U.W .start))
    (hb : ∀ z, Runs 𝒲 b (U.W (.single j z))) : Stages 𝒲 a b fun u => u.digestGame out P V j := by
  have c : ∀ x : Reg (Bool × Bool × X) (Sp F A), ‖(cmp (false, true, U.a) : _ →ₗ[ℂ] Sp F A) x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x => by
    rw [reg_norm x]; exact single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  have s : Runs 𝒲 a fun u => u.begin out P V :=
    ((ha.pre (Arg.ket (false, false, U.a)) fun x => (ket_norm _ x).le).post _ c).of fun u => by
      show _ = cmp _ ∘ₗ U.W .start u ∘ₗ _
      rw [U.start]
      ext1 x
      simp [clean, cmp_apply, Run.flag, Run.begin]
  refine ⟨F.Pt × F.Dd, fun u => Prog.meas (fun x => x) fun x => on out (fun τ => name j τ.1 = x.1 ∧ τ.1.2.2.2.1 j = x.2) ∘ₗ u.begin out P V,
    fun x => x.2, fun _ μ => on out (mu j · = μ), fun u x => u.won V out j x.1 - (u.rej V out P j x.1)† ∘ₗ u.rej V out P j x.1,
    PRuns.meas _ ((s.post (col fun x : F.Pt × F.Dd => on out fun τ => name j τ.1 = x.1 ∧ τ.1.2.2.2.1 j = x.2)
      fun x => (col_norm _ _).trans_le ((pj_orth (p := fun (v : F.Pt × F.Dd) b => name j (tr out b).1 = v.1 ∧ (tr out b).1.2.2.2.1 j = v.2)
        fun _ _ _ x y => Prod.ext (x.1.symm.trans y.1) (x.2.symm.trans y.2)).sum_le _ _)).of fun _ => rfl),
    fun x => ⟨_, _, _, _, _, ((hb x.1).pre (Arg.ket (true, false, U.a))
      fun x => (ket_norm _ x).le).post yes yes_proj.le, fun u => ?_⟩, fun u f _ ψ => ?_⟩
  · exact eq_of_ev ((pj_proj _).sym.sub (pos_gram' _).sym) (pos_gram' _).sym fun y => by
      rw [ev_gram', ← U.single]; exact (yes_norm _).symm
  · simp only [Run.digestGame, Prog.ex_bind, Prog.ex_meas, Prog.ex_one]; rfl
/-- The extractor and the games as circuits of clock steps. -/
theorem step_counts (hF : F.Hyp) (hP : P.Ok F) (q0 : 0 ≤ P.q) (x0 : F.X) (Y : Tails V out P N) {e : Fin F.r → ℝ} (hV : V.Hyp e) :
    (PRuns (clockStep Y) ((1 + ∑ i ∈ range F.r, P.J i * (2 * P.n i + 2 * P.C i)) * (2 * P.T + P.L))
      fun u => u.extractor out P hV) ∧
    (∀ j < F.r, ∀ i < P.J j, ∀ l, Stages (clockStep Y)
      ((2 + ∑ a ∈ range j, P.J a * (2 * P.n a + 2 * P.C a) + (i + 1) * (2 * P.n j + 2 * P.C j)) * (2 * P.T + P.L))
      (⌊4 + 252 * (P.ν F j + 3 / 2) * P.J j * #(F.pl j) / P.ζ j⌋₊ * (2 * P.T + P.L)) fun u => u.treeGame out P hV j i l) ∧
    ∀ j, Stages (clockStep Y) (2 * P.T) (2 * P.T + P.L) fun u => u.digestGame out P V j := by
  obtain ⟨U, a, b, c⟩ := passes_of_steps hF hP q0 x0 Y
  have k : ∀ o, Runs (clockStep Y) (2 * P.T + P.L) fun u => U.gates.W o (id u) := fun o => by
    cases o; exacts [a.more (Nat.le_add_right _ _), b _, c _ _]
  exact ⟨pruns_subst id k (U.extractor_runs hV hP), fun j hj i hi l => stages_subst id k (U.tree_runs hV hP hj hi l),
    fun j => U.digest_steps j a (c j)⟩
/-- The clock steps for all setup values. -/
@[reducible] def Exp.steps {K : Type} [Fintype K] {e : Fin F.r → ℝ} (X : Exp F A K e) (Y : ∀ κ, Tails (X.V κ) X.out P N) :
    Gates (K → Run F A) (Reg N (Sp F A)) :=
  { O := Σ κ, (clockStep (Y κ)).O, I := fun o => (clockStep (Y o.1)).I o.2, W := fun o u => (clockStep (Y o.1)).W o.2 (u o.1) }
theorem Exp.step_counts {K : Type} [Fintype K] {e : Fin F.r → ℝ} (X : Exp F A K e) (hF : F.Hyp) (hP : P.Ok F) (q0 : 0 ≤ P.q)
    (Y : ∀ κ, Tails (X.V κ) X.out P N) (n : ℕ) :
    (PRuns (X.steps Y) (n * (2 * P.T) + (∑ i ∈ range F.r, P.J i * (2 * P.n i + 2 * P.C i)) * (2 * P.T + P.L))
      fun u => (X.set u).again P n fun κ => (u κ).extractor X.out P (X.hV κ)) ∧
    (∀ j < F.r, ∀ i < P.J j, ∀ l, Stages (X.steps Y) (n * (2 * P.T)
        + (1 + ∑ a ∈ range j, P.J a * (2 * P.n a + 2 * P.C a) + (i + 1) * (2 * P.n j + 2 * P.C j)) * (2 * P.T + P.L))
      (⌊4 + 252 * (P.ν F j + 3 / 2) * P.J j * #(F.pl j) / P.ζ j⌋₊ * (2 * P.T + P.L)) fun u => (X.set u).treeF P n j i l) ∧
    ∀ j, Stages (X.steps Y) (n * (2 * P.T)) (2 * P.T + P.L) fun u => (X.set u).digestF P n j := by
  choose U a b c using fun κ => passes_of_steps hF hP q0 (X.out X.ne.some).1 (Y κ)
  have up : ∀ κ o, Runs (X.steps Y) 1 fun u => (clockStep (Y κ)).W o (u κ) := fun κ o => Runs.call (𝒲 := X.steps Y) ⟨κ, o⟩
  have s : ∀ κ, Runs (X.steps Y) (2 * P.T) fun u => (U κ).W .start (u κ) := fun κ =>
    (runs_subst (fun u : K → Run F A => u κ) (up κ) (a κ)).more (by omega)
  have k : ∀ κ o, Runs (X.steps Y) (2 * P.T + P.L) fun u => (U κ).gates.W o (u κ) := fun κ o => by
    cases o
    exacts [(s κ).more (Nat.le_add_right _ _), (runs_subst (fun u : K → Run F A => u κ) (up κ) (b κ _)).more (by omega),
      (runs_subst (fun u : K → Run F A => u κ) (up κ) (c κ _ _)).more (by omega)]
  refine ⟨X.again_cost U s (p := fun u κ => (u κ).extractor X.out P (X.hV κ))
      (q := fun u κ => ((u κ).post X.out P (X.hV κ) F.r).bind fun s => Prog.meas (fun τ => (s.1, τ)) fun τ => on X.out (· = τ))
      (fun κ => pruns_subst (fun u : K → Run F A => u κ) (k κ) (((U κ).post_runs (X.hV κ) hP _ le_rfl).bind fun s =>
        (U κ).read_runs (fun τ => τ) fun τ => (s.1, τ)))
      (fun u κ f x => by simp only [Run.extractor, Prog.ex_bind, Run.pre_post]) n, fun j hj i hi l => ?_, fun j => ?_⟩
  · have a := X.again_cost U s (p := fun u κ => (u κ).pre X.out P (X.hV κ) j) (q := fun u κ => (u κ).post X.out P (X.hV κ) j)
      (fun κ => pruns_subst (fun u : K → Run F A => u κ) (k κ) ((U κ).post_runs (X.hV κ) hP j hj.le))
      (fun u κ => (u κ).pre_post X.out P (X.hV κ) j) n
    have b := Stages.after a (g := fun u o => ((u o.1).fin X.out P (X.hV o.1) j o.2).ggame i l) fun o =>
      stages_subst (fun u : K → Run F A => u o.1) (k o.1) ((U o.1).epoch_game (X.hV o.1) hP hj hi l o.2)
    exact stages_same (b.more (le_of_eq (by ring)) le_rfl) fun u => (X.set u).againG_same n _ _
  · have a := X.again_cost U s (m := 0) (p := fun u κ => Prog.one () ((u κ).begin X.out P (X.V κ)))
      (q := fun _ _ => Prog.one () 1) (fun _ => PRuns.one _ (Runs.free 1 fun _ => le_rfl)) (fun _ _ _ _ => by simp) n
    have b := Stages.after a (g := fun u o => (u o.1).digestRest X.out P (X.V o.1) j) fun o =>
      stages_subst (fun u : K → Run F A => u o.1) (k o.1) ((U o.1).digest_rest j)
    exact stages_same (b.more (by omega) (by omega)) fun u => (X.set u).digestF_same n j
theorem clockStep_uni (Y : Tails V out P N) (o u) : Uni ((clockStep Y).W o u) :=
  uni_blk fun s => Y.act_uni (fun u t => u.uni t) u s

end TableFilling
