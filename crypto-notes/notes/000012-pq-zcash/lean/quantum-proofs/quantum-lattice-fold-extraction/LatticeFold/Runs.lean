import LatticeFold.RunRules
/-! The runs of the prover that the extractor and the reductions make. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets
variable {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ}
namespace Run
variable {A : Type} [Fintype A] (𝔯 : Run 𝕊 μ0 ε A)

/-- The provers with the same registers, number of queries and initial state: the unitaries and the queries. -/
structure Prover where
  u : ℕ → Matrix A A ℂ
  addr : ℕ → A → 𝕊.Pt
  o : ℕ → 𝕊.Val → Matrix A A ℂ
  uniU : ∀ t, Uni (ctrl fun _ : 𝕊.Pt → 𝕊.Val => u t)
  uniO : ∀ t, Uni (ctrl fun g : 𝕊.Pt → 𝕊.Val =>
    Matrix.of fun a a' => if addr t a = addr t a' then o t (g (addr t a)) a a' else 0)
/-- The same protocol, output map and parameters with the prover u. -/
abbrev use (u : Prover (𝕊 := 𝕊) (A := A)) : Run 𝕊 μ0 ε A :=
  { 𝔯 with 𝒜 := ⟨𝔯.𝒜.q, u.u, u.addr, u.o, u.uniU, u.uniO, 𝔯.𝒜.init, 𝔯.𝒜.unit, 𝔯.𝒜.unif⟩ }
/-- The prover of 𝔯. -/
def own : Prover (𝕊 := 𝕊) (A := A) := ⟨𝔯.𝒜.u, 𝔯.𝒜.addr, 𝔯.𝒜.o, 𝔯.𝒜.uniU, 𝔯.𝒜.uniO⟩
/-- A run: the whole prover, or the sum of |i⟩⟨i| ⊗ 𝒜_i with the register K' absent or idle. -/
def runGates : Gates (Prover (𝕊 := 𝕊) (A := A)) 𝔯.S0 where
  O := Option Bool
  I o := match o with | none => Unit | some false => Fin (𝔯.𝒜.q + 1) | some true => 𝔯.N
  fin o := match o with | none => inferInstance | some false => inferInstance | some true => inferInstance
  W o u := match o with
    | none => blk fun _ => (𝔯.use u).rest 0 * (𝔯.use u).𝒜.U 0
    | some false => blk fun i => (𝔯.use u).rest i
    | some true => (𝔯.use u).fwd
theorem runGates_uni : ∀ o u, Uni (𝔯.runGates.W o u)
  | none, u => blk_uni fun _ => ((𝔯.use u).rest_uni 0).mul (u.uniU 0)
  | some false, u => blk_uni fun _ => (𝔯.use u).rest_uni _
  | some true, u => (𝔯.use u).fwd_uni
/-- The number L of Lemma 4 for the forks and for the tests. -/
def L1 : ℕ := 2 * (angles 𝔯.τ1 𝔯.β1).length + 1
def L0 : ℕ := 2 * (angles 𝔯.τ0 𝔯.β0).length + 1

theorem runs_whole : Runs (X := Reg Unit 𝔯.S0) (Y := Reg Unit 𝔯.S0) 𝔯.runGates 1
    fun u => blk fun _ => (𝔯.use u).rest 0 * (𝔯.use u).𝒜.U 0 := Runs.call (𝒲 := 𝔯.runGates) none
theorem runs_start : Runs (X := ℂ) (Y := 𝔯.X) 𝔯.runGates 1 fun u => (𝔯.use u).start :=
  ((𝔯.runs_whole.pre (col (fun _ : Unit => LinearMap.toSpanSingleton ℂ _ 𝔯.𝒜.init)) fun x => by
    simp [col_norm, norm_smul, 𝔯.𝒜.unit]).post (𝔯.anc ∘ₗ row fun _ : Unit => 1) fun x => by
      rw [LinearMap.comp_apply, anc_norm, reg_norm x]; simp [row_ap]).of fun u => LinearMap.ext fun z => by
    show z • 𝔯.anc (𝔯.use u).𝒜.φ = 𝔯.anc (∑ _ : Unit, ((𝔯.use u).rest 0 * (𝔯.use u).𝒜.U 0) (z • 𝔯.𝒜.init))
    rw [Fintype.sum_unique, map_smul, map_smul]; rfl
section ctl
variable {ι : Type} [Fintype ι]
theorem blk_gates {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (D S : ι → F →ₗ[ℂ] F) :
    ∀ l, (blk fun a => gates (D a) (S a) l) = gates (blk D) (blk S) l
  | [] => rfl
  | a :: l => by rw [gates, ← blk_gates D S l]; rfl
theorem runs_fwd : Runs 𝔯.runGates 1 fun u => (blk fun _ => (𝔯.use u).fwd : Reg ι 𝔯.X →ₗ[ℂ] Reg ι 𝔯.X) :=
  Runs.amp ι (Runs.call (𝒲 := 𝔯.runGates) (some true))
theorem runs_fwd' (j) (y : ι → 𝕊.Head) :
    Runs 𝔯.runGates 1 fun u => (blk fun a => (𝔯.use u).fwd' j (y a) : Reg ι 𝔯.X →ₗ[ℂ] Reg ι 𝔯.X) :=
  runs_mul (runs_mul (runs_uni (blk_uni fun a => 𝔯.swap_uni j (y a))) 𝔯.runs_fwd) (runs_uni (blk_uni fun a => 𝔯.swap_uni j (y a)))
theorem runs_Amp (j) (y : ι → 𝕊.Head) :
    Runs 𝔯.runGates (2 * 𝔯.L1) fun u => (blk fun a => (𝔯.use u).Amp j (y a) : Reg ι 𝔯.X →ₗ[ℂ] Reg ι 𝔯.X) := by
  have d := runs_phase (𝔯.runs_fwd (ι := ι)) (fun u => blk_uni fun _ => (𝔯.use u).fwd_uni)
    (blk_proj fun a => proj_iso 𝔯.anc_iso (𝔯.accAt_proj (Fin.last _) (pt (Fin.last _) (y a))))
  have s := runs_phase (𝔯.runs_fwd' j y) (fun u => blk_uni fun _ => (𝔯.use u).fwd'_uni _ _) (blk_proj fun a => 𝔯.second_proj j (y a))
  refine (runs_mul (runs_mul (𝔯.runs_fwd' j y) (runs_gates d s (angles 𝔯.τ1 𝔯.β1))) (𝔯.runs_fwd (ι := ι)).adj).of
    (fun u => ?_) (by unfold L1; omega)
  simp only [adj_blk, blk_mul, ← blk_gates]; rfl
theorem runs_forks {α Z : Type} [Fintype Z] (j) (y : ι → 𝕊.Head) (o : Z → α) (K : Z → ι → 𝔯.X →ₗ[ℂ] 𝔯.X)
    (h : ∀ a x, ∑ z, ‖K z a x‖ ^ 2 ≤ ‖x‖ ^ 2) : PRuns 𝔯.runGates (4 * 𝔯.L1) fun u => Prog.meas o fun z =>
      (blk fun a => ((𝔯.use u).Amp j (y a))† * K z a * (𝔯.use u).Amp j (y a) : Reg ι 𝔯.X →ₗ[ℂ] Reg ι 𝔯.X) := by
  have := framed (𝔯.runs_Amp j y) o (fun z => blk (K z)) fun x => by
    simp only [reg_norm, blk_ap]; rw [sum_comm]; exact sum_le_sum fun a _ => by simpa only [reg_norm] using h a (x a)
  simp only [adj_blk, blk_mul] at this
  exact this.more (by omega)
end ctl
theorem runs_Amp1 (j y) : Runs (X := 𝔯.X) (Y := 𝔯.X) 𝔯.runGates (2 * 𝔯.L1) fun u => (𝔯.use u).Amp j y :=
  (((𝔯.runs_Amp j fun _ : Unit => y).pre (col fun _ => 1) fun x => by simp [col_norm]).post (row fun _ => 1) fun x => by
    rw [reg_norm x]; simp [row_ap]).of fun u => LinearMap.ext fun x => (Fintype.sum_unique (ι := Unit) fun _ => _).symm
theorem split_le (j y) {Z : Type} [Fintype Z] {p : Z → 𝕊.O × 𝕊.Ω → 𝔯.Bs → Prop} (h : ∀ z z' s b, p z s b → p z' s b → z = z')
    (x : 𝔯.X) : ∑ z, ‖(𝔯.second j y * 𝔯.diag (p z)) x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  (sum_le_sum fun z _ => (𝔯.second_proj j y).le _).trans ((𝔯.diag_orth h).sum_le _ x)

theorem tests_rejects (y) : Tests (F := 𝔯.X) 𝔯.runGates (𝕊.k * (4 * 𝔯.L1)) fun u => (𝔯.use u).rejects y := by
  have q := fun j => (𝔯.second_proj j y).mul (𝔯.diag_proj fun _ _ => True) (𝔯.second_diag j y _)
  obtain ⟨p, a, b⟩ := tests_reject (F := 𝔯.X) (𝒲 := 𝔯.runGates) (m := 4 * 𝔯.L1)
    (R := fun j u => ((𝔯.use u).fork j y fun _ _ => True : 𝔯.X →ₗ[ℂ] 𝔯.X)) (fun j u => (𝔯.use u).fork_proj _ _ _) fun j => by
      refine (framed (𝔯.runs_Amp1 j y) id (fun b : Bool => if b then 𝔯.second j y * 𝔯.diag fun _ _ => True
        else 1 - 𝔯.second j y * 𝔯.diag fun _ _ => True) fun x => by simpa using ((q j).pyth x).le).same (by omega)
        fun u f _ ψ => sum_congr rfl fun b _ => congrArg (f _) (LinearMap.congr_fun ?_ ψ)
      cases b
      · show 1 - _ = _ * (1 - _) * _
        rw [mul_sub, sub_mul, mul_one, ((𝔯.use u).Amp_uni j y).left]; rfl
      · rfl
  exact ⟨_, _, _, _, p, a, b⟩
/-- The run controlled by the index register alone. -/
def fwdI (u : Prover (𝕊 := 𝕊) (A := A)) : Reg (Fin (𝔯.𝒜.q + 1)) 𝔯.S0 →ₗ[ℂ] Reg (Fin (𝔯.𝒜.q + 1)) 𝔯.S0 :=
  blk fun i => (𝔯.use u).rest i
def flatI (y : 𝕊.Pt) : Reg (Fin (𝔯.𝒜.q + 1)) 𝔯.S0 →ₗ[ℂ] Reg (Fin (𝔯.𝒜.q + 1)) 𝔯.S0 := blk fun _ => cell y (avg univ)
theorem flat_eq (u y) : (𝔯.fwdI u)†† * 𝔯.flatI y * (𝔯.fwdI u)† = (𝔯.use u).flatAt y := by
  rw [LinearMap.adjoint_adjoint, fwdI, adj_blk]; rfl
theorem tests_stale {ι : Type} [Fintype ι] (j : ι → Fin 𝕊.r) {c : ℝ} (c0 : 0 ≤ c) (c1 : c * Fintype.card ι ≤ 1) :
    Tests (F := 𝔯.X) 𝔯.runGates 𝔯.L0 fun u => (blk fun _ => (c : ℂ) • ∑ i, (𝔯.use u).stale (j i) : 𝔯.X →ₗ[ℂ] 𝔯.X) :=
  tests_lifted (F := 𝔯.S0) (N := 𝔯.N) 𝔯.idx_iso (fun i => 𝔯.accAt_orth (j i).castSucc) (V := 𝔯.fwdI)
    (Runs.call (𝒲 := 𝔯.runGates) (some false)) (𝔯.runGates_uni (some false)) (Q := 𝔯.flatI)
    (fun y => blk_proj fun _ => avg_proj y univ_nonempty) 𝔯.flat_eq (angles 𝔯.τ0 𝔯.β0) c0 c1
theorem use_fork (u j y p) : @Eq (𝔯.X →ₗ[ℂ] 𝔯.X) ((𝔯.use u).fork j y p)
    (((𝔯.use u).Amp j y)† * (𝔯.second j y * 𝔯.diag p) * (𝔯.use u).Amp j y) := rfl
theorem blk_seq {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] :
    ∀ {k} (f : Fin k → ι → F →ₗ[ℂ] F), (seq fun j => blk (f j)) = blk fun a => seq fun j => f j a
  | 0, _ => rfl
  | _ + 1, f => congrArg (· * blk (f 0)) (blk_seq (Fin.tail f))
theorem runs_forkEq (j) : Runs (X := Reg 𝕊.Prf 𝔯.X) (Y := Reg 𝕊.Prf 𝔯.X) 𝔯.runGates (4 * 𝔯.L1)
    fun u => blk fun a : 𝕊.Prf => (𝔯.use u).forkEq a j :=
  (runs_conj (F := 𝔯.X) (𝔯.runs_Amp j fun a : 𝕊.Prf => a.1)
    fun a => (𝔯.second_proj j a.1).mul (𝔯.diag_proj fun _ => 𝔯.Same a) (𝔯.second_diag _ _ _)).of
    (fun u => congrArg blk (funext fun a => 𝔯.use_fork u j a.1 _)) (by omega)
theorem runs_views {Z : Type} [Fintype Z] (j) (p : 𝕊.Prf → Z → 𝕊.O × 𝕊.Ω → 𝔯.Bs → Prop)
    (h : ∀ a z z' s b, p a z s b → p a z' s b → z = z') :
    PRuns (X := Reg 𝕊.Prf 𝔯.X) (Y := Reg 𝕊.Prf 𝔯.X) 𝔯.runGates (4 * 𝔯.L1)
      fun u => Prog.meas id fun z => blk fun a : 𝕊.Prf => (𝔯.use u).fork j a.1 (p a z) := by
  simp only [use_fork]
  exact 𝔯.runs_forks j (fun a : 𝕊.Prf => a.1) id (fun z a => 𝔯.second j a.1 * 𝔯.diag (p a z)) fun a => 𝔯.split_le j a.1 (h a)
theorem forkEq_absorb (j a) (p : 𝕊.O × 𝕊.Ω → 𝔯.Bs → Prop) : (𝔯.forkEq a j)† * (𝔯.fork j a.1 fun s b => 𝔯.Same a b ∧ p s b)
    = 𝔯.fork j a.1 fun s b => 𝔯.Same a b ∧ p s b := by
  rw [forkEq, sym_adj (𝔯.fork_proj _ _ _).sym, fork_mul]; simp only [and_self_left]
theorem uncopy_le (G : 𝕊.Prf → Prop) (x : Reg 𝕊.Prf 𝔯.X) : ‖row (fun a => if G a then 0 else 𝔯.holds a) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have := adj_bound (T := col fun a => if G a then 0 else 𝔯.holds a) zero_le_one (fun x => by
    rw [one_mul, col_norm]
    exact (sum_le_sum fun a _ => by split_ifs <;> simp).trans (𝔯.holds_orth.sum_le _ x)) x
  rw [adj_col, one_mul] at this
  rwa [show (fun a => (if G a then 0 else 𝔯.holds a)†) = fun a => if G a then 0 else 𝔯.holds a from funext fun a => by
    split_ifs; exacts [map_zero _, sym_adj (𝔯.holds_orth.proj a).sym]] at this
end Run
section loop
variable {E F P ι Z : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Fintype ι] [Fintype Z] {𝒲 : Gates P E}
/-- Copy by J, apply the V j and then the R j backward, and erase the copy where G fails. -/
def copied {k} (J : ι → F →ₗ[ℂ] F) (G : ι → (Fin k → Z) → Prop) (R : Fin k → ι → F →ₗ[ℂ] F) (V : Fin k → Z → ι → F →ₗ[ℂ] F)
    (W : Fin k → Z) : F →ₗ[ℂ] F := ∑ a, if G a W then 0 else J a * (seq fun j => R j a)† * (seq fun j => V j (W j) a) * J a
theorem ev_sum_conj (K : Z → F →ₗ[ℂ] F) (T : F →ₗ[ℂ] F) (x : F) : ev (∑ W, (K W)† * T * K W) x = ∑ W, ev T (K W x) :=
  (ev_sum _ _ _).trans (sum_congr rfl fun W _ => ev_conj (K W) T x)
theorem runs_copied {m k} {V : Fin k → P → Z → ι → F →ₗ[ℂ] F} {R : Fin k → P → ι → F →ₗ[ℂ] F} {J : ι → F →ₗ[ℂ] F}
    (hJ : Orth J) (G : ι → (Fin k → Z) → Prop) (hG : ∀ W x, ‖row (fun a => if G a W then 0 else J a) x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (v : ∀ j, PRuns 𝒲 m fun u => Prog.meas id fun z => blk (V j u z)) (r : ∀ j, Runs 𝒲 m fun u => blk (R j u))
    (e : ∀ j u z a, (R j u a)† * V j u z a = V j u z a) :
    PRuns 𝒲 ((2 * k - 1) * m) fun u => Prog.meas id (copied J G (fun j => R j u) fun j => V j u) := by
  have tb := runs_there_back (V := fun j u z => blk (V j u z)) (R := fun j u => blk (R j u)) v r fun j u z => by
    simp only [adj_blk, blk_mul, e]
  refine ((PRuns.one () (Runs.free (col J) fun x => (col_norm _ _).trans_le (hJ.sum_le _ x))).bind fun _ =>
    tb.bind fun W => PRuns.one W (Runs.free _ (hG W))).same (by omega) fun u f _ ψ => ?_
  simp only [Prog.ex_bind, Prog.ex_one, Prog.ex_meas, id, Run.blk_seq, adj_blk, blk_mul, row_ap, blk_ap, col_ap,
    LinearMap.sum_apply, copied]
  refine sum_congr rfl fun W _ => congrArg _ (sum_congr rfl fun a _ => ?_)
  split_ifs <;> rfl
end loop
namespace Run
variable {A : Type} [Fintype A] (𝔯 : Run 𝕊 μ0 ε A)
/-- A fork of the prover u, as an operator on the common space. -/
def forkU (u : Prover (𝕊 := 𝕊) (A := A)) (j : Fin 𝕊.k) (y : 𝕊.Head) (p : 𝕊.O × 𝕊.Ω → 𝔯.Bs → Prop) : 𝔯.X →ₗ[ℂ] 𝔯.X :=
  (𝔯.use u).fork j y p
theorem forkU_absorb (u j a) (p : 𝕊.O × 𝕊.Ω → 𝔯.Bs → Prop) : (𝔯.forkU u j a.1 fun _ => 𝔯.Same a)† * (𝔯.forkU u j a.1 fun s b => 𝔯.Same a b ∧ p s b)
    = 𝔯.forkU u j a.1 fun s b => 𝔯.Same a b ∧ p s b := (𝔯.use u).forkEq_absorb j a p
theorem runs_forkU (j) : Runs 𝔯.runGates (4 * 𝔯.L1) fun u => blk fun a : 𝕊.Prf => 𝔯.forkU u j a.1 fun _ => 𝔯.Same a :=
  𝔯.runs_forkEq j
theorem runs_viewsU {Z : Type} [Fintype Z] (j) (p : 𝕊.Prf → Z → 𝕊.O × 𝕊.Ω → 𝔯.Bs → Prop)
    (h : ∀ a z z' s b, p a z s b → p a z' s b → z = z') : PRuns 𝔯.runGates (4 * 𝔯.L1)
      fun u => Prog.meas id fun z => blk fun a : 𝕊.Prf => 𝔯.forkU u j a.1 (p a z) := 𝔯.runs_views j p h
/-- Copy the outputs, fork with the measurements p, return, and erase the copy where G fails. -/
def loopU {Z : Type} (p : Fin 𝕊.k → 𝕊.Prf → Z → 𝕊.O × 𝕊.Ω → 𝔯.Bs → Prop) (G : 𝕊.Prf → (Fin 𝕊.k → Z) → Prop)
    (u : Prover (𝕊 := 𝕊) (A := A)) (W : Fin 𝕊.k → Z) : 𝔯.X →ₗ[ℂ] 𝔯.X :=
  copied 𝔯.holds G (fun j a => 𝔯.forkU u j a.1 fun _ => 𝔯.Same a)
    (fun j z a => 𝔯.forkU u j a.1 fun s b => 𝔯.Same a b ∧ p j a z s b) W
section
attribute [local irreducible] forkU
theorem runs_loop {Z : Type} [Fintype Z] (p : Fin 𝕊.k → 𝕊.Prf → Z → 𝕊.O × 𝕊.Ω → 𝔯.Bs → Prop)
    (h : ∀ j a z z' s b, p j a z s b → p j a z' s b → z = z') (G : 𝕊.Prf → (Fin 𝕊.k → Z) → Prop) :
    PRuns 𝔯.runGates ((2 * 𝕊.k - 1) * (4 * 𝔯.L1)) fun u => Prog.meas id (𝔯.loopU p G u) := by
  have v := fun j => 𝔯.runs_viewsU j (fun a z s b => 𝔯.Same a b ∧ p j a z s b) fun _ _ _ _ _ x y => h _ _ _ _ _ _ x.2 y.2
  have e := fun j u z a => 𝔯.forkU_absorb u j a (p j a z)
  have g := fun W => 𝔯.uncopy_le fun a => G a W
  have := runs_copied (𝒲 := 𝔯.runGates) (m := 4 * 𝔯.L1) (F := 𝔯.X) (V := fun j u z a => 𝔯.forkU u j a.1 fun s b => 𝔯.Same a b ∧ p j a z s b)
    (R := fun j u a => 𝔯.forkU u j a.1 fun _ => 𝔯.Same a) 𝔯.holds_orth G g
    (fun j => by have := v j; beta_reduce at this ⊢; convert this using 5) 𝔯.runs_forkU
    fun j u z a => by have := e j u z a; convert this using 3
  exact this
end
theorem lost_eq (u W) : @Eq (𝔯.X →ₗ[ℂ] 𝔯.X) ((𝔯.use u).lost W)
    (𝔯.loopU (fun j a z s b => viewOf (𝔯.pair a j s b) = z) (fun a W => 𝔯.P.Wit a.1.1 (a.2.1 0) W) u W) := by
  unfold lost loopU copied extract forkEq forkU; rfl
theorem loop_eq (u W) : @Eq (𝔯.X →ₗ[ℂ] 𝔯.X) (𝔯.use u).loop
    (𝔯.loopU (fun _ _ (_ : Unit) _ _ => True) (fun _ _ => False) u W) := by
  unfold loop loopU copied forkEq forkU; simp only [if_false, and_true]; rfl
theorem tests_first (r0 : 0 < 𝕊.r) : Tests (F := 𝔯.X) 𝔯.runGates ((2 * 𝕊.k - 1) * (4 * 𝔯.L1) + 𝔯.L0)
    fun u => (𝔯.use u).loop† * (𝔯.use u).staleAny * (𝔯.use u).loop :=
  Tests.after (𝔯.runs_loop (fun _ _ (_ : Unit) _ _ => True) (fun _ _ _ _ _ _ _ _ => rfl) fun _ _ => False)
    (𝔯.tests_stale id (c := (𝕊.r : ℝ)⁻¹) (by positivity) (by rw [Fintype.card_fin, inv_mul_cancel₀ (by positivity)]))
    fun u x => by
      rw [Prog.ex_meas, Fintype.sum_unique, ← loop_eq]; exact ev_conj (𝔯.use u).loop (𝔯.use u).staleAny x
theorem tests_late (j) : Tests (F := 𝔯.X) 𝔯.runGates ((2 * 𝕊.k - 1) * (4 * 𝔯.L1) + 𝔯.L0)
    fun u => ∑ W, ((𝔯.use u).lost W)† * (blk fun _ => (𝔯.use u).stale j) * (𝔯.use u).lost W :=
  Tests.after (𝔯.runs_loop (fun j a z s b => viewOf (𝔯.pair a j s b) = z) (fun _ _ _ _ _ _ x y => x.symm.trans y)
    fun a W => 𝔯.P.Wit a.1.1 (a.2.1 0) W) (𝔯.tests_stale (fun _ : Unit => j) (c := 1) zero_le_one (by simp))
    fun u x => by
      rw [Prog.ex_meas, Fintype.sum_unique (ι := Unit), Complex.ofReal_one, one_smul]
      simp only [← lost_eq]
      exact ev_sum_conj (fun W => (𝔯.use u).lost W) (blk fun _ => (𝔯.use u).stale j) x
theorem runs_Amp_finder (a : 𝕊.Prf) : PRuns 𝔯.runGates (𝕊.k * (4 * 𝔯.L1)) fun u =>
    finder (fun j => 𝔯.forkU u j a.1 fun _ => 𝔯.Same a) fun j m => 𝔯.forkU u j a.1 fun _ b => ¬ 𝔯.Same a b ∧ 𝔯.ends b = m :=
  runs_finder (R := fun j u => 𝔯.forkU u j a.1 fun _ => 𝔯.Same a)
    (C := fun j u m => 𝔯.forkU u j a.1 fun _ b => ¬ 𝔯.Same a b ∧ 𝔯.ends b = m) fun j =>
    (framed (𝔯.runs_Amp1 j a.1) id (fun o : Option (𝕊.Msg × 𝕊.Msg) => 𝔯.second j a.1 * 𝔯.diag fun _ b =>
      o.elim (𝔯.Same a b) fun m => ¬ 𝔯.Same a b ∧ 𝔯.ends b = m) (𝔯.split_le j a.1 fun o o' _ _ x y => by
        cases o <;> cases o'
        exacts [rfl, (y.1 x).elim, (x.1 y).elim, congrArg _ (x.2.symm.trans y.2)])).same (by omega) fun u f _ ψ =>
      sum_congr rfl fun o _ => congrArg (f _) (LinearMap.congr_fun (by cases o <;> exact 𝔯.use_fork u j a.1 _) ψ)
theorem staged_game {L Lb Y : Type} [Fintype L] (f : 𝔯.Bs → L) (lab : L → Lb) (h : 𝔯.Bs → Y) {n}
    {T : Prover (𝕊 := 𝕊) (A := A) → L → 𝔯.X →ₗ[ℂ] 𝔯.X} (k : ∀ l, Tests 𝔯.runGates n fun u => T u l) :
    Staged (F := ℂ) (G := 𝔯.X) 𝔯.runGates 1 n fun u => (𝔯.use u).game f lab h (T u) :=
  ⟨L, _, lab, fun _ m => 𝔯.diag fun _ b => h b = m, T, (PRuns.one () 𝔯.runs_start).bind fun _ =>
    PRuns.free id (fun l => 𝔯.diag fun _ b => 𝔯.good b ∧ f b = l)
      ((𝔯.diag_orth fun _ _ _ _ x y => x.2.symm.trans y.2).sum_le _), k, fun u g _ ψ => by
    simp only [Prog.ex_bind, Prog.ex_one, Prog.ex_meas, game, id]; rfl⟩
end Run
end LatticeFold
