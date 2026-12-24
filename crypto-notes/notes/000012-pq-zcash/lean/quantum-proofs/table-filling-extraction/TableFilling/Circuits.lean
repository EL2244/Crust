import TableFilling.Walk
import TableFilling.Counted
/-! Circuits whose only counted gate applies a step or its inverse, chosen by a register. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical

variable {E G H P S : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype S]

theorem uni_of_norm {A : G →ₗ[ℂ] G} (h : ∀ x, ‖A x‖ ^ 2 = ‖x‖ ^ 2) : Uni A :=
  have l : A† * A = 1 := gram_eq Proj.one h
  ⟨l, mul_eq_one_comm.1 l⟩
theorem uni_blk {ι : Type} [Fintype ι] {A : ι → G →ₗ[ℂ] G} (h : ∀ i, Uni (A i)) : Uni (blk A) :=
  uni_of_norm fun x => by simp only [reg_norm, blk_ap, fun i => (h i).norm]
theorem con_blk {ι : Type} [Fintype ι] {A : ι → G →ₗ[ℂ] G} (h : ∀ i x, ‖A i x‖ ^ 2 ≤ ‖x‖ ^ 2) (x) : ‖blk A x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [reg_norm, reg_norm]; exact sum_le_sum fun i _ => h i _
theorem con_adj {A : G →ₗ[ℂ] H} (h : ∀ x, ‖A x‖ ^ 2 ≤ ‖x‖ ^ 2) (y) : ‖A† y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  simpa using adj_bound (T := A) zero_le_one (fun x => by rw [one_mul]; exact h x) y
theorem adj_blk {ι : Type} [Fintype ι] (A : ι → G →ₗ[ℂ] G) : (blk A)† = blk fun i => (A i)† := by
  symm; rw [eq_adjoint_iff]; intro x y
  simp only [PiLp.inner_apply, blk_ap, adjoint_inner_left]
theorem amp_norm {ι : Type} [Fintype ι] {A : G →ₗ[ℂ] H} (h : ∀ x, ‖A x‖ ^ 2 = ‖x‖ ^ 2) (x : Reg ι G) : ‖amp A x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [reg_norm, amp_ap, h]
theorem finrank_reg (ι : Type) [Fintype ι] : Module.finrank ℂ (Reg ι G) = Fintype.card ι * Module.finrank ℂ G := by
  rw [(WithLp.linearEquiv 2 ℂ (ι → G)).finrank_eq, Module.finrank_pi_fintype]; simp
theorem extend (h : Module.finrank ℂ G = Module.finrank ℂ H) {a : E →ₗ[ℂ] G} {b : E →ₗ[ℂ] H} (ha : ∀ x, ‖a x‖ ^ 2 = ‖x‖ ^ 2)
    (hb : ∀ x, ‖b x‖ ^ 2 = ‖x‖ ^ 2) : ∃ I : G →ₗ[ℂ] H, (∀ x, ‖I x‖ ^ 2 = ‖x‖ ^ 2) ∧ ∀ x, I (a x) = b x := by
  let e := (stdOrthonormalBasis ℂ G).equiv (stdOrthonormalBasis ℂ H) (finCongr h)
  obtain ⟨W, w, k⟩ := Arg.dilate (a := e.toLinearEquiv.toLinearMap ∘ₗ a) hb
    (gram_eq Proj.one fun x => (congrArg (· ^ 2) (e.norm_map (a x))).trans (ha x))
  exact ⟨W ∘ₗ e.toLinearEquiv.toLinearMap, fun x => (w.norm _).trans (congrArg (· ^ 2) (e.norm_map x)),
    LinearMap.congr_fun k⟩
/-- Flip a bit where Q holds. -/
def cflip (Q : G →ₗ[ℂ] G) : Reg Bool G →ₗ[ℂ] Reg Bool G := col fun c => (1 - Q) ∘ₗ cmp c + Q ∘ₗ cmp (!c)
theorem cflip_ap (Q : G →ₗ[ℂ] G) (y : Reg Bool G) (c) : cflip Q y c = (y c - Q (y c)) + Q (y (!c)) := rfl
theorem cflip_uni {Q : G →ₗ[ℂ] G} (h : Proj Q) : Uni (cflip Q) := uni_of_norm fun y => by
  have k : ∀ c, ‖cflip Q y c‖ ^ 2 = ‖Q (y (!c))‖ ^ 2 + ‖(1 - Q) (y c)‖ ^ 2 := fun c => by
    rw [← h.split, add_comm]; rfl
  simp only [reg_norm (cflip Q y), reg_norm y, Fintype.sum_bool, k, Bool.not_true, Bool.not_false]
  linarith [h.pyth (y true), h.pyth (y false)]
/-- Permute a register. -/
def perm {ι : Type} [Fintype ι] (σ : ι → ι) : Reg ι G →ₗ[ℂ] Reg ι G := col fun i => cmp (σ i)
theorem perm_uni {ι : Type} [Fintype ι] {σ : ι → ι} (h : Function.Involutive σ) : Uni (perm σ : Reg ι G →ₗ[ℂ] _) :=
  uni_of_norm fun x => by rw [reg_norm, reg_norm x]; exact Equiv.sum_comp h.toPerm fun i => ‖x i‖ ^ 2
/-- n steps from time a. -/
def run (U : ℕ → G →ₗ[ℂ] G) (a : ℕ) : ℕ → G →ₗ[ℂ] G
  | 0 => 1
  | n + 1 => U (a + n) * run U a n
theorem run_uni' {U : ℕ → G →ₗ[ℂ] G} (h : ∀ t, Uni (U t)) (a : ℕ) : ∀ n, Uni (run U a n)
  | 0 => Uni.one
  | n + 1 => (h _).mul (run_uni' h a n)
theorem run_congr {U U' : ℕ → G →ₗ[ℂ] G} (a : ℕ) : ∀ n, (∀ i < n, U (a + i) = U' (a + i)) → run U a n = run U' a n
  | 0, _ => rfl
  | n + 1, h => by rw [run, run, h n (Nat.lt_succ_self n), run_congr a n fun i hi => h i (by omega)]
theorem run_add (U : ℕ → G →ₗ[ℂ] G) (a : ℕ) : ∀ n, run U 0 (a + n) = run U a n * run U 0 a
  | 0 => (one_mul _).symm
  | n + 1 => by rw [← add_assoc, run, run, run_add U a n, zero_add, mul_assoc]

variable (U : P → S → E →ₗ[ℂ] E)
/-- Apply nothing, the step s, or its inverse. -/
def act (u : P) : Option (S × Bool) → E →ₗ[ℂ] E
  | none => 1
  | some (s, true) => U u s
  | some (s, false) => (U u s)†
/-- The gate: a register in superposition chooses the step and the direction. -/
@[reducible] def stepGate : Gates P E := { O := Unit, I := fun _ => Option (S × Bool), W := fun _ u => blk (act U u) }
/-- A is one use of the gate between two operators that do not depend on u. -/
def One (A : P → G →ₗ[ℂ] G) : Prop := ∃ (κ : Type) (_ : Fintype κ) (p : G →ₗ[ℂ] Reg κ E) (q : Reg κ E →ₗ[ℂ] G)
  (s : κ → Option (S × Bool)), (∀ x, ‖p x‖ ^ 2 ≤ ‖x‖ ^ 2) ∧ (∀ x, ‖q x‖ ^ 2 ≤ ‖x‖ ^ 2) ∧
    ∀ u, A u = q ∘ₗ blk (fun k => act U u (s k)) ∘ₗ p
def Many : ℕ → (P → G →ₗ[ℂ] G) → Prop
  | 0, A => ∃ B : G →ₗ[ℂ] G, (∀ x, ‖B x‖ ^ 2 ≤ ‖x‖ ^ 2) ∧ ∀ u, A u = B
  | n + 1, A => ∃ B C, One U B ∧ Many n C ∧ ∀ u, A u = B u * C u
variable {U}
theorem One.of {A B : P → G →ₗ[ℂ] G} (h : One U A) (e : ∀ u, B u = A u) : One U B := (funext e : B = A) ▸ h
theorem Many.of {n} {A B : P → G →ₗ[ℂ] G} (h : Many U n A) (e : ∀ u, B u = A u) : Many U n B := (funext e : B = A) ▸ h
theorem One.base (s : Option (S × Bool)) : One U fun u => act U u s :=
  ⟨Unit, inferInstance, col fun _ => 1, cmp (), fun _ => s, fun x => by simp [col_norm], fun x => by simp [reg_norm x, cmp_apply],
    fun _ => rfl⟩
theorem One.post {A : P → G →ₗ[ℂ] G} (h : One U A) {B : G →ₗ[ℂ] G} (b : ∀ x, ‖B x‖ ^ 2 ≤ ‖x‖ ^ 2) : One U fun u => B * A u := by
  obtain ⟨κ, i, p, q, s, x, y, z⟩ := h
  exact ⟨κ, i, p, B ∘ₗ q, s, x, fun v => (b _).trans (y v), fun u => congrArg (B * ·) (z u)⟩
theorem One.pre {A : P → G →ₗ[ℂ] G} (h : One U A) {B : G →ₗ[ℂ] G} (b : ∀ x, ‖B x‖ ^ 2 ≤ ‖x‖ ^ 2) : One U fun u => A u * B := by
  obtain ⟨κ, i, p, q, s, x, y, z⟩ := h
  exact ⟨κ, i, p ∘ₗ B, q, s, fun v => (x _).trans (b v), y, fun u => congrArg (· * B) (z u)⟩
theorem One.adj {A : P → G →ₗ[ℂ] G} (h : One U A) : One U fun u => (A u)† := by
  obtain ⟨κ, i, p, q, s, x, y, z⟩ := h
  refine ⟨κ, i, q†, p†, fun k => (s k).map fun d => (d.1, !d.2), con_adj y, con_adj x, fun u => ?_⟩
  dsimp only
  rw [z, adjoint_comp, adjoint_comp, adj_blk, comp_assoc]
  congr 3; funext k
  rcases s k with _ | ⟨d, _ | _⟩
  exacts [adj_one, adjoint_adjoint _, rfl]
theorem One.blk {ι : Type} [Fintype ι] {A : ι → P → G →ₗ[ℂ] G} (h : ∀ i, One U (A i)) : One U fun u => blk fun i => A i u := by
  choose κ i p q s x y z using h
  refine ⟨Σ j, κ j, inferInstance, col fun k => cmp k.2 ∘ₗ p k.1 ∘ₗ cmp k.1, col fun j => q j ∘ₗ col fun k => cmp ⟨j, k⟩,
    fun k => s k.1 k.2, fun v => ?_, fun v => ?_, fun u => ?_⟩
  · rw [col_norm, Fintype.sum_sigma, reg_norm v]
    exact sum_le_sum fun j _ => (reg_norm (p j (v j))).ge.trans (x j _)
  · rw [col_norm, reg_norm v, Fintype.sum_sigma]
    exact sum_le_sum fun j _ => (y j _).trans_eq (col_norm _ _)
  · ext1 v; ext1 j; exact LinearMap.congr_fun (z j u) (v j)
theorem One.runs {A : P → G →ₗ[ℂ] G} (h : One U A) : Runs (stepGate U) 1 A := by
  obtain ⟨κ, i, p, q, s, x, y, z⟩ := h
  let e : Reg κ E →ₗ[ℂ] Reg κ (Reg (Option (S × Bool)) E) := col fun k => Arg.ket (s k) ∘ₗ cmp k
  let d : Reg κ (Reg (Option (S × Bool)) E) →ₗ[ℂ] Reg κ E := col fun k => cmp (s k) ∘ₗ cmp k
  refine ((((Runs.call (𝒲 := stepGate U) ()).amp κ).pre (e ∘ₗ p) fun v => le_trans (le_of_eq ?_) (x v)).post (q ∘ₗ d)
    fun v => (y _).trans ?_).of fun u => ?_
  · rw [comp_apply, col_norm, reg_norm (p v)]
    exact sum_congr rfl fun k _ => iso_norm (Arg.ket_iso _) _
  · rw [col_norm, reg_norm v]
    exact sum_le_sum fun k _ => (single_le_sum (f := fun i => ‖v k i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)).trans_eq
      (reg_norm _).symm
  · rw [z]; ext1 v
    refine congrArg q ?_
    ext1 k
    simp [d, e, cmp_apply, Arg.ket]
theorem Many.runs : ∀ {n} {A : P → G →ₗ[ℂ] G}, Many U n A → Runs (stepGate U) n A
  | 0, _, ⟨B, b, e⟩ => (Runs.free B b).of e
  | _ + 1, _, ⟨_, _, b, c, e⟩ => (c.runs.comp b.runs).of e
theorem Many.free {B : G →ₗ[ℂ] G} (b : ∀ x, ‖B x‖ ^ 2 ≤ ‖x‖ ^ 2) : Many U 0 fun _ => B := ⟨B, b, fun _ => rfl⟩
theorem One.many {A : P → G →ₗ[ℂ] G} (h : One U A) : Many U 1 A :=
  ⟨A, fun _ => 1, h, Many.free fun _ => le_rfl, fun _ => (mul_one _).symm⟩
theorem Many.mul : ∀ {m n} {A B : P → G →ₗ[ℂ] G}, Many U m A → Many U n B → Many U (n + m) fun u => A u * B u
  | 0, 0, _, _, ⟨A, a, e⟩, ⟨B, b, f⟩ => ⟨A * B, fun x => (a _).trans (b x), fun u => by dsimp only; rw [e, f]⟩
  | 0, _ + 1, _, _, ⟨A, a, e⟩, ⟨B, C, b, c, f⟩ => ⟨_, C, b.post a, c, fun u => by dsimp only; rw [e, f, mul_assoc]⟩
  | _ + 1, _, _, _, ⟨B, C, b, c, f⟩, k => ⟨B, _, b, c.mul k, fun u => by dsimp only; rw [f, mul_assoc]⟩
theorem Many.more (o : One U fun _ => (1 : G →ₗ[ℂ] G)) {m n} {A : P → G →ₗ[ℂ] G} (h : Many U m A) (k : m ≤ n) : Many U n A := by
  induction n, k using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ⟨_, A, o, ih, fun _ => (one_mul _).symm⟩
theorem Many.blk {ι : Type} [Fintype ι] : ∀ {n} {A : ι → P → G →ₗ[ℂ] G}, (∀ i, Many U n (A i)) →
    Many U n fun u => blk fun i => A i u
  | 0, _, h => by
    choose B b e using h
    exact ⟨_, con_blk b, fun u => congrArg _ (funext fun i => e i u)⟩
  | _ + 1, _, h => by
    choose B C b c e using h
    exact ⟨_, _, One.blk b, Many.blk c, fun u => congrArg _ (funext fun i => e i u)⟩
theorem Many.adj : ∀ {n} {A : P → G →ₗ[ℂ] G}, Many U n A → Many U n fun u => (A u)†
  | 0, _, ⟨B, b, e⟩ => ⟨B†, con_adj b, fun u => congrArg adjoint (e u)⟩
  | n + 1, _, ⟨_, _, b, c, e⟩ => Nat.add_comm 1 n ▸ (c.adj.mul b.adj.many).of fun u => by rw [e, adj_mul]
theorem One.pow {A : P → G →ₗ[ℂ] G} (h : One U A) : ∀ n, Many U n fun u => A u ^ n
  | 0 => (Many.free fun _ => le_rfl).of fun _ => pow_zero _
  | n + 1 => ⟨A, _, h, h.pow n, fun _ => pow_succ' _ _⟩
theorem Many.run {W : P → ℕ → G →ₗ[ℂ] G} (a : ℕ) : ∀ n, (∀ i < n, One U fun u => W u (a + i)) → Many U n fun u => run (W u) a n
  | 0, _ => Many.free fun _ => le_rfl
  | n + 1, h => ⟨_, _, h n (Nat.lt_succ_self n), Many.run a n fun i hi => h i (by omega), fun _ => rfl⟩

variable {T T0 : ℕ} {Pi : E →ₗ[ℂ] E} {Q : ℕ → E →ₗ[ℂ] E}
/-- The other end of the edge of parity c at time t. -/
def mate (T c : ℕ) (t : Fin (T + 1)) : Fin (T + 1) :=
  Fin.ofNat (T + 1) (if t.1 % 2 = c then (if t.1 < T then t + 1 else t) else t - 1)
theorem mate_val {c : ℕ} (t : Fin (T + 1)) :
    (mate T c t).1 = if t.1 % 2 = c then (if t.1 < T then t.1 + 1 else t) else t - 1 :=
  Nat.mod_eq_of_lt (by have := t.2; split_ifs <;> omega)
theorem mate_inv {c : ℕ} (hc : c < 2) : Function.Involutive (mate T c) := fun t => Fin.ext (by
  have := t.2; rw [mate_val, mate_val]; split_ifs <;> omega)
theorem bra_self (t : Fin (T + 1)) (x : Reg (Fin (T + 1)) E) : bra T t x = x t := by
  rw [bra, cmp_apply, Fin.ofNat_val_eq_self]
theorem edges_ap (hPi : Proj Pi) {c : ℕ} (hc : c < 2) (x : Reg (Fin (T + 1)) E) (s : Fin (T + 1)) :
    (1 - 2 * edges T Pi c) x s = (if s.1 = T ∧ T % 2 = c then 2 * Pi - 1 else 1) (x (mate T c s)) := by
  have r : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt two_pos.le]; norm_num
  have s1 := Nat.lt_succ_iff.1 s.2
  have k : ∀ t ≤ T, bra T s ((edge T Pi t)† (edge T Pi t x)) = if t < T then (1 / 2 : ℂ) •
      ((if s.1 = t + 1 then bra T (t + 1) x - bra T t x else 0) - if s.1 = t then bra T (t + 1) x - bra T t x else 0)
      else if s.1 = T then (1 - Pi) (bra T T x) else 0 := fun t ht => by
    rw [edge]; by_cases a : t < T
    · simp only [if_pos a, map_smulₛₗ, map_sub, Complex.conj_ofReal, LinearMap.smul_apply, LinearMap.sub_apply,
        RingHom.id_apply, bra_adj s1 a, bra_adj s1 ht, ← r]
      split_ifs <;> module
    · simp only [if_neg a, adjoint_comp, sym_adj hPi.compl.sym, comp_apply, hPi.compl.ap, bra_adj s1 le_rfl]
  have e : edges T Pi c x s = ∑ t ∈ (range (T + 1)).filter (· % 2 = c), bra T s ((edge T Pi t)† (edge T Pi t x)) := by
    rw [← bra_self, edges, LinearMap.sum_apply, map_sum]; rfl
  rw [sum_congr rfl fun t ht => k t (Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 ht).1))] at e
  rw [two_mul, LinearMap.sub_apply, LinearMap.add_apply, PiLp.sub_apply, PiLp.add_apply, e, Module.End.one_apply,
    ← bra_self s, ← bra_self (mate T c s), mate_val]
  generalize s.1 = s at *
  by_cases a : s % 2 = c
  · rw [sum_eq_single_of_mem s (mem_filter.2 ⟨mem_range.2 (by omega), a⟩) fun t ht ne => by
      have := (mem_filter.1 ht).2; have := mem_range.1 (mem_filter.1 ht).1
      split_ifs <;> first | omega | contradiction | simp, if_pos a]
    by_cases b : s < T
    · rw [if_pos b, if_pos b, if_neg (by omega), if_pos rfl, if_neg (by omega), Module.End.one_apply]; module
    · obtain rfl : s = T := by omega
      rw [if_neg b, if_neg b, if_pos rfl, if_pos ⟨rfl, a⟩, two_mul]
      simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply]; abel
  · rw [if_neg a, if_neg (show ¬ (s = T ∧ T % 2 = c) by omega), Module.End.one_apply]
    cases s with
    | zero =>
      rw [sum_eq_zero fun t ht => by
        have := (mem_filter.1 ht).2; have := mem_range.1 (mem_filter.1 ht).1
        split_ifs <;> first | omega | contradiction | simp]
      simp
    | succ s =>
      rw [sum_eq_single_of_mem s (mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩) fun t ht ne => by
        have := (mem_filter.1 ht).2; have := mem_range.1 (mem_filter.1 ht).1
        split_ifs <;> first | omega | contradiction | simp, if_pos (by omega), if_pos rfl, if_neg (by omega), Nat.add_sub_cancel]
      module
theorem marks_ap (hQ : ∀ t, Proj (Q t)) (hT : T0 ≤ T) (x : Reg (Fin (T + 1)) E) (s : Fin (T + 1)) :
    marks T T0 Q x s = if s.1 ≤ T0 then Q s (x s) else 0 := by
  rw [← bra_self, marks, LinearMap.sum_apply, map_sum, sum_congr rfl (g := fun t => if s.1 = t then Q t (bra T t x) else 0)
    fun t ht => by
      rw [comp_apply, adjoint_comp, sym_adj (hQ t).sym, comp_apply, comp_apply, (hQ t).ap,
        bra_adj (Nat.lt_succ_iff.1 s.2) ((Nat.lt_succ_iff.1 (mem_range.1 ht)).trans hT)], sum_ite_eq, bra_self]
  simp only [mem_range, Nat.lt_succ_iff]

end TableFilling
