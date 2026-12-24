import TableFilling.Circuits
/-! The clock test in real time: the tail, the reflections as clock steps, and the circuit of one pass. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical

variable {E G P B N : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] [Fintype B] [Fintype N]

/-- The flag among the ancillas is set. -/
def lamp (fl : N → Prop) : Reg N E →ₗ[ℂ] Reg N E := blk fun a => if fl a then 1 else 0
/-- The tail: steps T₀, …, T − 1 on ancillas N, controlled on a copy of b, after which the flag shows won b. -/
structure Tail (T0 T : ℕ) (won : P → B → E →ₗ[ℂ] E) (N : Type) [Fintype N] where
  zero : N
  fl : N → Prop
  R : P → B → ℕ → Reg N E →ₗ[ℂ] Reg N E
  uni : ∀ u b t, Uni (R u b t)
  shows : ∀ u b x, lamp fl (run (R u b) T0 (T - T0) (Arg.ket zero x)) = run (R u b) T0 (T - T0) (Arg.ket zero (won u b x))
theorem ket_ap (a i : N) (x : E) : Arg.ket a x i = if i = a then x else 0 := by
  rw [Arg.ket, col_ap]; split_ifs <;> rfl
theorem ket_amp (a : N) (X : E →ₗ[ℂ] E) (x : E) : amp X (Arg.ket a x) = Arg.ket a (X x) := by
  ext1 i; rw [amp_ap, ket_ap, ket_ap]; split_ifs; exacts [rfl, map_zero _]
theorem ket_norm (a : N) (x : E) : ‖Arg.ket a x‖ ^ 2 = ‖x‖ ^ 2 := iso_norm (Arg.ket_iso a) x
theorem tail_ex {T0 T : ℕ} (h : T0 < T) {won : P → B → E →ₗ[ℂ] E} (hw : ∀ u b, Proj (won u b)) : Nonempty (Tail T0 T won Bool) := by
  refine ⟨⟨false, (· = true), fun u b t => if t = T0 then cflip (won u b) else 1,
    fun u b t => by split_ifs; exacts [cflip_uni (hw u b), Uni.one], fun u b x => ?_⟩⟩
  have : ∀ n, run (fun t => if t = T0 then cflip (won u b) else 1) T0 (n + 1) = cflip (won u b) := fun n => by
    induction n with
    | zero => simp [run]
    | succ n ih => rw [run, ih, if_neg (by omega), one_mul]
  rw [show T - T0 = T - T0 - 1 + 1 by omega, this]
  ext1 c; cases c <;> simp [lamp, cflip_ap, ket_ap, (hw u b).ap]

theorem prep_iso {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 0.001) : (prep g : G →ₗ[ℂ] _)† ∘ₗ prep g = 1 := gram_eq Proj.one fun x => by
  rw [prep, col_norm, Fin.sum_univ_four]
  simp only [LinearMap.smul_apply, nsmul, Matrix.cons_val, Module.End.one_apply]
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt g0, Real.sq_sqrt (by linarith)]; ring
theorem prep_refl {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 0.001) : Uni (2 * ((prep g : G →ₗ[ℂ] _) ∘ₗ (prep g)†) - 1) := by
  simpa only [neg_sub] using (Uni.refl (piso_of (prep_iso (G := G) g0 g1) rfl).tgt).neg
theorem col_amp {ι : Type} [Fintype ι] (c : ι → ℝ) (K : E →ₗ[ℂ] G) (x : E) :
    amp K (col (fun i => (c i : ℂ) • (1 : E →ₗ[ℂ] E)) x) = col (fun i => (c i : ℂ) • (1 : G →ₗ[ℂ] G)) (K x) := by
  ext1 i; exact map_smul K _ x
theorem col_amp' {ι : Type} [Fintype ι] (c : ι → ℝ) (K : E →ₗ[ℂ] G) (y : Reg ι E) :
    (col fun i => (c i : ℂ) • (1 : G →ₗ[ℂ] G))† (amp K y) = K ((col fun i => (c i : ℂ) • (1 : E →ₗ[ℂ] E))† y) := by
  simp only [adj_col, row_ap, sym_adj (sym_rsmul sym_one _), LinearMap.smul_apply, Module.End.one_apply, amp_ap, map_sum,
    map_smul]
theorem pull_adj {W : E →ₗ[ℂ] E} {W' : G →ₗ[ℂ] G} (a : Uni W) (b : Uni W') {Ψ : E →ₗ[ℂ] G} (h : ∀ x, W' (Ψ x) = Ψ (W x)) (x) :
    W'† (Ψ x) = Ψ (W† x) := by
  have := h (W† x)
  rw [show W (W† x) = x from LinearMap.congr_fun a.right x] at this
  rw [← this]; exact LinearMap.congr_fun b.left _
theorem pull_pow {W : E →ₗ[ℂ] E} {W' : G →ₗ[ℂ] G} {Ψ : E →ₗ[ℂ] G} (h : ∀ x, W' (Ψ x) = Ψ (W x)) (n : ℕ) :
    ∀ x, (W' ^ n) (Ψ x) = Ψ ((W ^ n) x) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, h]
/-- The state Σ √(weight n) |n⟩ of the counter. -/
def counter (L : ℕ) (A : ℝ) : G →ₗ[ℂ] Reg (Fin (L + 1)) G := col fun n => ((√(weight L A n) : ℝ) : ℂ) • 1
theorem counter_iso {L : ℕ} (hL : 0 < L) (A : ℝ) : (counter L A : G →ₗ[ℂ] _)† ∘ₗ counter L A = 1 := gram_eq Proj.one fun x => by
  simp only [counter, col_norm, LinearMap.smul_apply, nsmul, Real.sq_sqrt ((weight_spec hL A).1 _), ← sum_mul,
    Module.End.one_apply]
  rw [← sum_range (weight L A), (weight_spec hL A).2, one_mul]
theorem counter_mean {L : ℕ} (hL : 0 < L) (A : ℝ) (X : ℕ → G →ₗ[ℂ] G) (z : G) :
    (counter L A)† (blk (fun n : Fin (L + 1) => X n) (counter L A z)) = (∑ n ∈ range (L + 1), (weight L A n : ℂ) • X n) z := by
  simp only [counter, adj_col, row_ap, sym_adj (sym_rsmul sym_one _), LinearMap.smul_apply, Module.End.one_apply, blk_ap,
    col_ap, map_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt ((weight_spec hL A).1 _), LinearMap.sum_apply,
    sum_range]

namespace Tail
variable {T0 T : ℕ} {won : P → B → E →ₗ[ℂ] E} (Y : Tail T0 T won N) (step : P → ℕ → E →ₗ[ℂ] E)
/-- Step t: the prover's before T₀, the tail's from then on. -/
def U (u : P) (b : B) (t : ℕ) : Reg N E →ₗ[ℂ] Reg N E := if t < T0 then amp (step u t) else Y.R u b t
/-- The steps among which a clock step chooses. -/
def steps (u : P) (s : B × Fin T) : Reg N E →ₗ[ℂ] Reg N E := Y.U step u s.1 s.2
/-- From the frame of time T₀ to time t. -/
def at' (u : P) (b : B) (t : ℕ) : E →ₗ[ℂ] Reg N E := run (Y.U step u b) 0 t ∘ₗ Arg.ket Y.zero ∘ₗ (run (step u) 0 T0)†
def frame (u : P) (b : B) : Reg (Fin (T + 1)) E →ₗ[ℂ] Reg (Fin (T + 1)) (Reg N E) := col fun t => Y.at' step u b t ∘ₗ cmp t
/-- Exchange the ends of the edges of parity c, and reflect about the flag at time T. -/
def swap (c : ℕ) : Reg (Fin (T + 1)) (Reg N E) →ₗ[ℂ] Reg (Fin (T + 1)) (Reg N E) :=
  blk (fun t : Fin (T + 1) => if t.1 = T ∧ T % 2 = c then 2 * (lamp Y.fl : Reg N E →ₗ[ℂ] Reg N E) - 1 else 1) * perm (mate T c)
/-- The reflections 1 − 2Π⁰, 1 − 2Π¹ and 1 − 2Π^g in real time. -/
def reflE (u : P) (b : B) (c : ℕ) : Reg (Fin (T + 1)) (Reg N E) →ₗ[ℂ] Reg (Fin (T + 1)) (Reg N E) :=
  blk (fun t : Fin (T + 1) => act (Y.steps step) u (if h : t.1 % 2 = c then (if k : t.1 < T then some ((b, ⟨t, k⟩), false) else none)
    else if k : 0 < t.1 then some ((b, ⟨t.1 - 1, by have := t.2; omega⟩), true) else none)) * Y.swap c
def reflM (T0 T : ℕ) (Q : E →ₗ[ℂ] E) : Reg (Fin (T + 1)) (Reg N E) →ₗ[ℂ] Reg (Fin (T + 1)) (Reg N E) :=
  blk fun t => if t.1 ≤ T0 then amp (1 - 2 * Q) else 1
def turn (g : ℝ) (Q : E →ₗ[ℂ] E) (u : P) (b : B) :
    Reg (Fin 4) (Reg (Fin (T + 1)) (Reg N E)) →ₗ[ℂ] Reg (Fin 4) (Reg (Fin (T + 1)) (Reg N E)) :=
  (2 * (prep g ∘ₗ (prep g)†) - 1) * blk ![Y.reflE step u b 0, Y.reflE step u b 1, reflM T0 T Q, 1]
variable {step} (hs : ∀ u t, Uni (step u t)) (hT : T0 ≤ T) (hw : ∀ u b, Proj (won u b))
theorem lamp_proj : Proj (lamp Y.fl : Reg N E →ₗ[ℂ] _) := blk_proj fun _ => Proj.one.ite _
theorem early (u b) : ∀ t ≤ T0, ∀ x, run (Y.U step u b) 0 t (Arg.ket Y.zero x) = Arg.ket Y.zero (run (step u) 0 t x)
  | 0, _, _ => rfl
  | t + 1, h, x => by
    rw [run, run, Module.End.mul_apply, Module.End.mul_apply, early u b t (by omega), zero_add, U, if_pos (by omega), ket_amp]
theorem at_succ (u b t x) : Y.at' step u b (t + 1) x = Y.U step u b t (Y.at' step u b t x) := by
  rw [at', run, zero_add]; rfl
theorem at_add (u b t n x) : Y.at' step u b (t + n) x = run (Y.U step u b) t n (Y.at' step u b t x) := by
  rw [at', run_add]; rfl
theorem one_U (b : B) {t : ℕ} (h : t < T) : One (Y.steps step) fun u => Y.U step u b t :=
  One.base (U := Y.steps step) (some ((b, ⟨t, h⟩), true))
theorem swap_uni {c} (hc : c < 2) : Uni (Y.swap c) := (uni_blk fun _ => by
  split_ifs; exacts [by simpa only [neg_sub] using (Uni.refl Y.lamp_proj).neg, Uni.one]).mul (perm_uni (mate_inv hc))
theorem idle : One (Y.steps step) fun _ => (1 : Reg N E →ₗ[ℂ] Reg N E) := One.base none
include hs
theorem U_uni (u b t) : Uni (Y.U step u b t) := by
  rw [U]; split_ifs; exacts [uni_blk fun _ => hs u t, Y.uni u b t]
theorem act_uni (u) : ∀ s, Uni (act (Y.steps step) u s)
  | none => Uni.one
  | some (_, true) => Y.U_uni hs _ _ _
  | some (_, false) => (Y.U_uni hs _ _ _).adj
theorem at_norm (u b t x) : ‖Y.at' step u b t x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [at', comp_apply, comp_apply, (run_uni' (Y.U_uni hs u b) _ _).norm, ket_norm, (run_uni' (hs u) _ _).adj.norm]
theorem frame_norm (u b x) : ‖Y.frame step u b x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [frame, col_norm, reg_norm x]; exact sum_congr rfl fun t _ => Y.at_norm hs u b t _
theorem at_mid (u b x) : Y.at' step u b T0 x = Arg.ket Y.zero x := by
  rw [at', comp_apply, comp_apply, Y.early u b T0 le_rfl]
  exact congrArg _ (LinearMap.congr_fun (run_uni' (hs u) 0 T0).right x)
theorem reflE_uni (u b) {c} (hc : c < 2) : Uni (Y.reflE step u b c) :=
  (uni_blk fun _ => Y.act_uni hs u _).mul (Y.swap_uni hc)
omit hs in
theorem reflM_uni {Q : E →ₗ[ℂ] E} (hQ : Proj Q) : Uni (reflM (N := N) T0 T Q) :=
  uni_blk fun _ => by split_ifs; exacts [uni_blk fun _ => Uni.refl hQ, Uni.one]
theorem reflM_frame {Q : E →ₗ[ℂ] E} (hQ : Proj Q) (hT : T0 ≤ T) (u b x) : reflM T0 T Q (Y.frame step u b x) = Y.frame step u b
    ((1 - 2 * marks T T0 fun t => fr (run (step u) 0 T0 * (run (step u) 0 t)†) Q) x) := by
  have w := fun t => (run_uni' (hs u) 0 T0).mul (run_uni' (hs u) 0 t).adj
  ext1 t
  show (if _ then _ else _ : _ →ₗ[ℂ] _) (Y.at' step u b t (x t)) = Y.at' step u b t (x t - (2 * marks T T0 _) x t)
  rw [two_mul (marks _ _ _), LinearMap.add_apply, PiLp.add_apply, marks_ap (fun t => fr_proj (w t) hQ) hT]
  split_ifs with h
  · have k : ∀ y, Y.at' step u b t y = Arg.ket Y.zero ((run (step u) 0 T0 * (run (step u) 0 t)†)† y) := fun y => by
      rw [at', comp_apply, comp_apply, Y.early u b t h, adj_mul, adjoint_adjoint]; rfl
    rw [k, k, ket_amp, map_sub, map_add, two_mul, fr, Module.End.mul_apply, Module.End.mul_apply,
      show ∀ y, (run (step u) 0 T0 * (run (step u) 0 t)†)† ((run (step u) 0 T0 * (run (step u) 0 t)†) y) = y from
        LinearMap.congr_fun (w t).left]
    rfl
  · simp
include hT
theorem at_top (u b x) : Y.at' step u b T x = run (Y.U step u b) T0 (T - T0) (Arg.ket Y.zero x) := by
  rw [← Y.at_mid hs u b, ← at_add, Nat.add_sub_cancel' hT]
theorem lamp_top (u b x) : lamp Y.fl (Y.at' step u b T x) = Y.at' step u b T (won u b x) := by
  rw [Y.at_top hs hT, Y.at_top hs hT, run_congr (U' := Y.R u b) T0 _ fun i _ => if_neg (by omega), Y.shows]
theorem back (u b) (t : Fin (T + 1)) (x) : (run (Y.U step u b) t (T - t))† (Y.at' step u b T x) = Y.at' step u b t x := by
  have e : T = t.1 + (T - t.1) := by have := t.2; omega
  have := (congrArg (fun s => Y.at' step u b s x) e).trans (Y.at_add (step := step) u b t (T - t) x)
  exact (congrArg _ this).trans (LinearMap.congr_fun (run_uni' (Y.U_uni hs u b) t (T - t)).left _)
include hw
theorem reflE_frame (u b) {c} (hc : c < 2) (x) :
    Y.reflE step u b c (Y.frame step u b x) = Y.frame step u b ((1 - 2 * edges T (won u b) c) x) := by
  ext1 t
  show act (Y.steps step) u _ ((if _ then _ else _ : _ →ₗ[ℂ] _) (Y.at' step u b (mate T c t) (x (mate T c t))))
    = Y.at' step u b t ((1 - 2 * edges T (won u b) c) x t)
  rw [edges_ap (hw u b) hc, mate_val]
  generalize x (mate T c t) = y
  have := t.2
  by_cases a : t.1 % 2 = c
  · by_cases k : t.1 < T
    · rw [dif_pos a, dif_pos k, if_pos a, if_pos k, if_neg (by omega), if_neg (by omega), at_succ]
      exact LinearMap.congr_fun (Y.U_uni hs u b t).left _
    · have e : t.1 = T := by omega
      rw [dif_pos a, dif_neg k, if_pos a, if_neg k, if_pos ⟨e, e ▸ a⟩, if_pos ⟨e, e ▸ a⟩, e, two_mul, two_mul]
      simp only [act, Module.End.one_apply, LinearMap.sub_apply, LinearMap.add_apply, Y.lamp_top hs hT, map_sub, map_add]
  · rw [dif_neg a, if_neg a, if_neg (by omega), if_neg (by omega)]
    by_cases k : 0 < t.1
    · rw [dif_pos k]
      exact (Y.at_succ u b (t - 1) y).symm.trans (by rw [Nat.sub_add_cancel k]; rfl)
    · rw [dif_neg k, show t.1 - 1 = t.1 by omega]; rfl
variable {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 0.001) {Q : E →ₗ[ℂ] E} (hQ : Proj Q)
include g0 g1 hQ
omit hT hw in
theorem turn_uni (u b) : Uni (Y.turn step g Q u b) :=
  Uni.mul (prep_refl g0 g1) (uni_blk fun c => by
    fin_cases c; exacts [Y.reflE_uni hs u b two_pos, Y.reflE_uni hs u b one_lt_two, reflM_uni hQ, Uni.one])
omit hs hT hw in
theorem turn_one (b) : One (Y.steps step) fun u => Y.turn step g Q u b := by
  have e : ∀ c < 2, One (Y.steps step) fun u => Y.reflE step u b c := fun c hc => (One.blk fun _ => One.base _).pre fun x =>
    ((Y.swap_uni hc).norm x).le
  have i : One (Y.steps step) fun _ => (1 : Reg (Fin (T + 1)) (Reg N E) →ₗ[ℂ] _) := One.blk fun _ => Y.idle
  refine (One.blk (A := fun c u => ![Y.reflE step u b 0, Y.reflE step u b 1, reflM T0 T Q, 1] c) fun c => ?_).post fun x =>
    ((prep_refl g0 g1).norm x).le
  fin_cases c
  exacts [e 0 two_pos, e 1 one_lt_two, (i.post fun x => ((reflM_uni hQ).norm x).le).of fun _ => (mul_one _).symm, i]
omit g0 g1 in
theorem turn_frame (u b x) : Y.turn step g Q u b (amp (Y.frame step u b) x) = amp (Y.frame step u b)
    (Rot (prep g) (accept T T0 (won u b) fun t => fr (run (step u) 0 T0 * (run (step u) 0 t)†) Q) x) := by
  have a : blk ![Y.reflE step u b 0, Y.reflE step u b 1, reflM T0 T Q, 1] (amp (Y.frame step u b) x) = amp (Y.frame step u b)
      ((1 - 2 * accept T T0 (won u b) fun t => fr (run (step u) 0 T0 * (run (step u) 0 t)†) Q) x) := by
    have k0 := Y.reflE_frame hs hT hw u b two_pos (x 0)
    have k1 := Y.reflE_frame hs hT hw u b one_lt_two (x 1)
    have k2 := Y.reflM_frame hs hQ hT u b (x 2)
    rw [two_mul] at k0 k1 k2 ⊢
    ext1 c; fin_cases c
    exacts [k0, k1, k2, congrArg (Y.frame step u b) (show x 3 = x 3 - (0 + 0) by simp)]
  rw [turn, Rot, Module.End.mul_apply, a, Module.End.mul_apply, two_mul (prep g ∘ₗ _), two_mul (prep g ∘ₗ _)]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, comp_apply, Module.End.one_apply, map_sub, map_add, prep, col_amp,
    col_amp']
/-- The walk of the test in real time. -/
theorem walk_frame {L : ℕ} (hL : 0 < L) (A : ℝ) (u b x) : (counter L A)†
    (blk (fun n : Fin (L + 1) => Y.turn step g Q u b ^ n.1 * (Y.turn step g Q u b)† ^ (L - n)) (counter L A (prep g (Y.frame step u b x))))
      = prep g (Y.frame step u b (reject L A (clock T T0 g (won u b)
        fun t => fr (run (step u) 0 T0 * (run (step u) 0 t)†) Q) x)) := by
  obtain ⟨-, -, a, -, -, d⟩ := reject_walk (hw u b) (fun t => fr_proj
    ((run_uni' (hs u) 0 T0).mul (run_uni' (hs u) 0 t).adj) hQ) hT g0 g1 hL A
  have h := Y.turn_frame hs hT hw (g := g) hQ u b
  have h' := pull_adj a (Y.turn_uni hs g0 g1 hQ u b) h
  have p : ∀ y, prep g (Y.frame step u b y) = amp (Y.frame step u b) (prep g y) := fun y => (col_amp _ _ y).symm
  have d := LinearMap.congr_fun d x
  rw [counter_mean hL A fun n => Y.turn step g Q u b ^ n * (Y.turn step g Q u b)† ^ (L - n), p, p]
  rw [comp_apply, comp_apply] at d
  rw [← d]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, pull_pow h, pull_pow h', map_sum, map_smul]
end Tail

end TableFilling
