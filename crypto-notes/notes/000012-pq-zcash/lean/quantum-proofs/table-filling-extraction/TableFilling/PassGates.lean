import TableFilling.PassCircuit
import TableFilling.Passes
/-! The unitaries of the start, the pass and the single test. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical Fmt

section
variable {E E' G X P : Type} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E'] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] [Fintype X]
  (d : Module.finrank ℂ G = Fintype.card X * Module.finrank ℂ E) (a : X)
  {z z' : E →ₗ[ℂ] G} (hz : ∀ x, ‖z x‖ ^ 2 = ‖x‖ ^ 2) (hz' : ∀ x, ‖z' x‖ ^ 2 = ‖x‖ ^ 2)
include d hz
theorem leave : ∃ O : Reg Bool (Reg Bool G) →ₗ[ℂ] Reg (Bool × Bool × X) E, (∀ y, ‖O y‖ ^ 2 = ‖y‖ ^ 2) ∧
    (∀ y c f, ∑ b, ‖O y (c, f, b)‖ ^ 2 = ‖y c f‖ ^ 2) ∧
    ∀ y (x : Reg Bool E), (∀ f, y false f = z (x f)) → (∀ f, y true f = 0) → O y = clean a x := by
  obtain ⟨φ, n, e⟩ := extend (d.trans (finrank_reg X).symm) hz (ket_norm a)
  have k : ∀ (y : Reg Bool (Reg Bool G)) c f, ∑ b, ‖φ (y c f) b‖ ^ 2 = ‖y c f‖ ^ 2 := fun y c f => (reg_norm _).symm.trans (n _)
  refine ⟨col fun i => cmp i.2.2 ∘ₗ φ ∘ₗ cmp i.2.1 ∘ₗ cmp i.1, fun y => ?_, k, fun y x h h' => ?_⟩
  · rw [col_norm, reg_norm y, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [reg_norm, Fintype.sum_prod_type]
    exact sum_congr rfl fun f _ => k y c f
  · ext1 ⟨c, f, b⟩
    show φ (y c f) b = _
    cases c
    · rw [h, e, ket_ap, clean, col_ap]; by_cases q : b = a <;> simp [q, cmp_apply]
    · rw [h', map_zero]; simp [clean]
include hz'
theorem enter : ∃ I : Reg (Bool × Bool × X) E →ₗ[ℂ] Reg Bool (Reg Bool G), (∀ y, ‖I y‖ ^ 2 = ‖y‖ ^ 2) ∧
    (∀ x, I (Arg.ket (false, false, a) x) = Arg.ket false (Arg.ket false (z x))) ∧
    ∀ x, I (Arg.ket (true, false, a) x) = Arg.ket true (Arg.ket false (z' x)) := by
  obtain ⟨I, n, e⟩ := extend (E := Reg Bool E) (G := Reg (Bool × Bool × X) E) (H := Reg Bool (Reg Bool G))
    (by simp only [finrank_reg, d, Fintype.card_prod]; ring)
    (a := col fun i => if i.2 = (false, a) then cmp i.1 else 0)
    (b := col fun c => Arg.ket false ∘ₗ (if c = true then z' else z) ∘ₗ cmp c) (fun y => by
      rw [col_norm, reg_norm y, Fintype.sum_prod_type]
      refine sum_congr rfl fun c _ => ?_
      rw [sum_eq_single (false, a) (fun i _ ne => by simp [ne]) (by simp)]
      simp [cmp_apply]) fun y => by
      rw [col_norm, reg_norm y]
      refine sum_congr rfl fun c _ => ?_
      rw [comp_apply, ket_norm, comp_apply]
      split_ifs; exacts [hz' _, hz _]
  have k : ∀ c x, I (Arg.ket (c, false, a) x) = Arg.ket c (Arg.ket false ((if c = true then z' else z) x)) := fun c x => by
    refine (congrArg I ?_).trans ((e (Arg.ket c x)).trans ?_)
    · ext1 ⟨c', i⟩
      by_cases p : c' = c <;> by_cases q : i = (false, a) <;> simp [ket_ap, p, q, cmp_apply]
    · ext1 c'
      by_cases p : c' = c <;> simp [ket_ap, p, cmp_apply]
  exact ⟨I, n, k false, k true⟩
omit d hz hz'
theorem sandwich {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {𝒲 : Gates P E'} {n}
    {M : P → G →ₗ[ℂ] G} (r : Runs 𝒲 n M) (m : ∀ u, Uni (M u)) {I : H →ₗ[ℂ] G} {O : G →ₗ[ℂ] H} (i : ∀ y, ‖I y‖ ^ 2 = ‖y‖ ^ 2)
    (o : ∀ y, ‖O y‖ ^ 2 = ‖y‖ ^ 2) : (∀ u, Uni (O ∘ₗ M u ∘ₗ I)) ∧ Runs 𝒲 n fun u => O ∘ₗ M u ∘ₗ I :=
  ⟨fun u => uni_of_norm fun x => (o _).trans (((m u).norm _).trans (i x)),
    (r.pre I fun x => (i x).le).post O fun x => (o x).le⟩
theorem flip_on {Q : G →ₗ[ℂ] G} (y : Reg Bool (Reg Bool G)) (h : Q (y true false) = y true false) :
    (blk (fun c => if c = true then cflip (1 - Q) else 1) y true true = Q (y true true)) ∧
      ∀ f, blk (fun c => if c = true then cflip (1 - Q) else 1) y false f = y false f :=
  ⟨by simp [cflip_ap, h], fun _ => by simp⟩
theorem flip_off {Q : G →ₗ[ℂ] G} (y : Reg Bool (Reg Bool G)) (h : y false true = 0) :
    cflip (amp Q) y true true = (1 - Q) (y true true) := by simp [cflip_ap, h]
theorem reg_zero {y : Reg X G} (h : ∀ c, y c = 0) : y = 0 := by ext1 c; exact h c
theorem reg_ext {y y' : Reg X G} (h : ∀ c, y c = y' c) : y = y' := by ext1 c; exact h c
theorem norm_at {y : Reg X G} (c0 : X) (h : ∀ c, c ≠ c0 → y c = 0) (K : G →ₗ[ℂ] G) :
    ‖y‖ ^ 2 - ‖amp K y‖ ^ 2 = ‖y c0‖ ^ 2 - ‖K (y c0)‖ ^ 2 := by
  rw [reg_norm, reg_norm, sum_eq_single c0 (fun c _ ne => by simp [h c ne]) (by simp),
    sum_eq_single c0 (fun c _ ne => by simp [h c ne]) (by simp), amp_ap]
variable {𝒲 : Gates P E'} {n : ℕ} {M : P → Reg Bool (Reg Bool G) →ₗ[ℂ] Reg Bool (Reg Bool G)} (r : Runs 𝒲 n M) (m : ∀ u, Uni (M u))
  {R : G →ₗ[ℂ] G} (hR : Proj R) (h1 : ∀ u x f, M u (Arg.ket true (Arg.ket false (z' x))) false f = 0)
include d hz hz' r m hR h1 in
theorem wrap_pass {flag : P → E →ₗ[ℂ] Reg Bool E}
    (h0 : ∀ u x f, M u (Arg.ket false (Arg.ket false (z x))) false f = z (flag u x f))
    (h0' : ∀ u x f, M u (Arg.ket false (Arg.ket false (z x))) true f = 0)
    (h2 : ∀ u x, R (M u (Arg.ket true (Arg.ket false (z' x))) true false) = M u (Arg.ket true (Arg.ket false (z' x))) true false) :
    ∃ W : P → Reg (Bool × Bool × X) E →ₗ[ℂ] Reg (Bool × Bool × X) E, ((∀ u, Uni (W u)) ∧ Runs 𝒲 n W) ∧
      (∀ u x, W u (Arg.ket (false, false, a) x) = clean a (flag u x)) ∧
      (∀ u x c b, W u (Arg.ket (true, false, a) x) (false, c, b) = 0) ∧
      ∀ u x, ∑ b, ‖W u (Arg.ket (true, false, a) x) (true, true, b)‖ ^ 2
        = ‖R (M u (Arg.ket true (Arg.ket false (z' x))) true true)‖ ^ 2 := by
  obtain ⟨O, o1, o2, o3⟩ := leave d a hz
  obtain ⟨I, i1, i2, i3⟩ := enter d a hz hz'
  have fu : Uni (blk fun c : Bool => if c = true then cflip (1 - R) else 1) :=
    uni_blk fun _ => by split_ifs; exacts [cflip_uni hR.compl, Uni.one]
  refine ⟨_, sandwich r m i1 (O := O ∘ₗ _) fun y => (o1 _).trans (fu.norm y), fun u x => ?_, fun u x c b => ?_, fun u x => ?_⟩
  · rw [comp_apply, comp_apply, comp_apply, i2]
    refine o3 _ _ (fun f => by simpa using h0 u x f) fun f => ?_
    rw [blk_ap, reg_zero (h0' u x), map_zero]; rfl
  · have k := o2 (blk (fun c : Bool => if c = true then cflip (1 - R) else 1) (M u (Arg.ket true (Arg.ket false (z' x))))) false c
    rw [(flip_on _ (h2 u x)).2, h1, norm_zero, zero_pow two_ne_zero, sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at k
    rw [comp_apply, comp_apply, comp_apply, i3]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (k b (mem_univ _)))
  · rw [comp_apply, comp_apply, comp_apply, i3, o2, (flip_on _ (h2 u x)).1]
include d hz' r m hR h1 in
theorem wrap_single : ∃ W : P → Reg (Bool × Bool × X) E →ₗ[ℂ] Reg (Bool × Bool × X) E, ((∀ u, Uni (W u)) ∧ Runs 𝒲 n W) ∧
      ∀ u x, ∑ b, ‖W u (Arg.ket (true, false, a) x) (true, true, b)‖ ^ 2 = ‖M u (Arg.ket true (Arg.ket false (z' x))) true true‖ ^ 2
        - ‖R (M u (Arg.ket true (Arg.ket false (z' x))) true true)‖ ^ 2 := by
  obtain ⟨O, o1, o2, -⟩ := leave d a hz'
  obtain ⟨I, i1, -, i3⟩ := enter d a hz' hz'
  have fu : Uni (cflip (amp R : Reg Bool G →ₗ[ℂ] Reg Bool G)) := cflip_uni (blk_proj fun _ => hR)
  refine ⟨_, sandwich r m i1 (O := O ∘ₗ _) fun y => (o1 _).trans (fu.norm y), fun u x => ?_⟩
  rw [comp_apply, comp_apply, comp_apply, i3, o2, flip_off _ (h1 u x true), eq_sub_of_add_eq' (hR.pyth _)]
theorem range_norm {w : E →ₗ[ℂ] G} (h : w† ∘ₗ w = 1) (y : G) : ‖(w ∘ₗ w†) y‖ ^ 2 = ‖w† y‖ ^ 2 := iso_norm h _
end

section
variable {E P B M N : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [Fintype B] [Fintype M] [Fintype N]
theorem hist_amp {T : ℕ} (X : E →ₗ[ℂ] E) (x) : amp X (hist T x) = hist T (X x) := col_amp (fun _ => (√(T + 1))⁻¹) X x
/-- The registers of a pass: copies, counter, four-valued register, clock and the tail's ancillas. -/
abbrev Regs (T L : ℕ) (C N : Type) := C × Fin (L + 1) × Fin 4 × Fin (T + 1) × N
theorem work_rank (T L : ℕ) : Module.finrank ℂ (Work T L B N E) = Fintype.card (Regs T L B N) * Module.finrank ℂ E := by
  rw [finrank_reg, finrank_reg, finrank_reg, finrank_reg, finrank_reg N]
  simp only [Fintype.card_prod, mul_assoc]
theorem counter_proj {T L : ℕ} (hL : 0 < L) (A : ℝ) :
    Proj (amp (counter L A ∘ₗ (counter L A)†) : Work T L B N E →ₗ[ℂ] Work T L B N E) :=
  have q := (piso_of (counter_iso (G := Inner T N E) hL A) rfl).tgt
  blk_proj fun _ => q
namespace Tail
variable {T0 T L : ℕ} {won : P → B → E →ₗ[ℂ] E} (Y : Tail T0 T won N) {step : P → ℕ → E →ₗ[ℂ] E} (A : ℝ) {g : ℝ}
  {Q : B → E →ₗ[ℂ] E} (hs : ∀ u t, Uni (step u t)) (hT : T0 ≤ T) (hw : ∀ u b, Proj (won u b)) (g0 : 0 ≤ g) (g1 : g ≤ 0.001)
  (hQ : ∀ b, Proj (Q b)) (hL : 0 < L) (a : Regs T L (B × M) N) {k : B × M → E →ₗ[ℂ] E} (hk : ∀ x, ∑ c, ‖k c x‖ ^ 2 = ‖x‖ ^ 2)
  {flag : P → E →ₗ[ℂ] Reg Bool E}
  (hf : ∀ u x f c, (if f = true then won u c.1 else 1 - won u c.1) (k c x) = k c (flag u x f))
include g0 g1 hL
include hk in
theorem n0 (t : Fin (T + 1)) (x) : ‖Y.load L A g (fun c => Arg.ket t ∘ₗ k c) x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [Y.load_norm g0 g1 hL, comp_apply, ket_norm, hk]
include hk in
theorem n1 (x) : ‖Y.load L A g (fun c => hist T ∘ₗ k c) x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [Y.load_norm g0 g1 hL, comp_apply, hist_norm, hk]
theorem n2 (c0 : B × M) (x) : ‖Y.load L A g (fun c => if c = c0 then hist T else 0) x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [Y.load_norm g0 g1 hL, sum_eq_single c0 (fun c _ ne => by simp [ne]) (by simp), if_pos rfl, hist_norm]
include hs hT hk hf in
theorem gate_start : ∃ W : P → Reg (Bool × Bool × Regs T L (B × M) N) E →ₗ[ℂ] _,
    ((∀ u, Uni (W u)) ∧ Runs (stepGate (Y.steps step)) (2 * T) W) ∧
      ∀ u x, W u (Arg.ket (false, false, a) x) = clean a (flag u (run (step u) 0 T0 x)) := by
  obtain ⟨O, o1, -, o3⟩ := leave (work_rank T L) a (Y.n0 0 g0 g1 hL hk 0)
  obtain ⟨I, i1, i2, -⟩ := enter (work_rank T L) a (Y.n2 0 g0 g1 hL a.1) (Y.n2 0 g0 g1 hL a.1)
  obtain ⟨C, c1, c2⟩ := extend rfl (Y.n2 0 g0 g1 hL a.1) (Y.n0 0 g0 g1 hL hk 0)
  refine ⟨_, sandwich (M := fun u => amp (Y.first step L C u)) (Many.blk (ι := Bool) fun _ => Y.first_many hT fun x => (c1 x).le).runs
    (fun u => uni_blk fun _ => Y.first_uni hs (uni_of_norm c1) u) i1 o1, fun u x => ?_⟩
  rw [comp_apply, comp_apply, i2, ket_amp]
  refine o3 _ _ (fun f => ?_) fun f => ?_
  · ext1 c
    rw [ket_ap, if_pos rfl, Y.first_load hs hT _ u ((congrArg C (Y.fwd_load a.1 _ hist_amp u x)).trans (c2 _)),
      comp_apply, ket_amp, hf]
    rfl
  · rw [ket_ap, if_neg (by simp)]; rfl
include hs hT hw hQ
theorem walked (u b x) : ‖(counter L A)† (blk (fun n : Fin (L + 1) => Y.turn step g (Q b) u b ^ n.1 *
    (Y.turn step g (Q b) u b)† ^ (L - n)) (counter L A (prep g (Y.frame step u b (amp (won u b) (hist T x))))))‖ ^ 2
      = ‖reject L A (clock T T0 g (won u b) fun t => fr (run (step u) 0 T0 * (run (step u) 0 t)†) (Q b)) (hist T (won u b x))‖ ^ 2 := by
  rw [Y.walk_frame hs hT hw g0 g1 (hQ b) hL, iso_norm (prep_iso g0 g1), Y.frame_norm hs, hist_amp]
include hk hf in
theorem gate_pass {k' : B × M → E →ₗ[ℂ] E} (hk' : ∀ x, ∑ c, ‖k' c x‖ ^ 2 = ‖x‖ ^ 2) :
    ∃ W : P → Reg (Bool × Bool × Regs T L (B × M) N) E →ₗ[ℂ] _,
      ((∀ u, Uni (W u)) ∧ Runs (stepGate (Y.steps step)) (2 * T + L) W) ∧
      (∀ u x, W u (Arg.ket (false, false, a) x) = clean a (flag u x)) ∧
      (∀ u x c b, W u (Arg.ket (true, false, a) x) (false, c, b) = 0) ∧
      ∀ u x, ∑ b, ‖W u (Arg.ket (true, false, a) x) (true, true, b)‖ ^ 2 = ∑ c, ‖reject L A (clock T T0 g (won u c.1)
        fun t => fr (run (step u) 0 T0 * (run (step u) 0 t)†) (Q c.1)) (hist T (won u c.1 (k' c x)))‖ ^ 2 := by
  let t0 : Fin (T + 1) := ⟨T0, Nat.lt_succ_of_le hT⟩
  have l := Y.pass_load (M := M) (L := L) (A := A) (g := g) (Q := Q) hs hT
  obtain ⟨W, w1, w2, w3, w4⟩ := wrap_pass (work_rank T L) a (Y.n0 A g0 g1 hL hk t0) (Y.n1 A g0 g1 hL hk')
    (Y.pass_many hT g0 g1 hQ).runs (Y.pass_uni hs g0 g1 hQ) (counter_proj (B := B × M) hL A)
    (fun u x f => reg_zero fun c => (l _ u x true false f c).trans (if_neg (by simp))) (flag := flag)
    (fun u x f => reg_ext fun c => (l _ u x false false f c).trans (by
      rw [if_pos rfl, if_neg (by simp), Module.End.one_apply, comp_apply, ket_amp, hf]
      refine congrArg (fun z => counter L A (prep g z)) (reg_ext fun t => ?_)
      show Y.at' step u c.1 t (Arg.ket t0 (k c (flag u x f)) t) = Arg.ket Y.zero (Arg.ket t0 (k c (flag u x f)) t)
      rw [ket_ap]; split_ifs with e
      · rw [e]; exact Y.at_mid hs u c.1 _
      · rw [map_zero, map_zero]))
    (fun u x f => reg_zero fun c => (l _ u x false true f c).trans (if_neg (by simp)))
    fun u x => reg_ext fun c => by
      rw [amp_ap, l, if_pos rfl, if_neg (by simp)]
      exact congrArg (counter L A) (LinearMap.congr_fun (counter_iso (G := Inner T N E) hL A) _)
  refine ⟨W, w1, w2, w3, fun u x => (w4 u x).trans ((reg_norm _).trans (sum_congr rfl fun c _ => ?_))⟩
  rw [amp_ap, range_norm (counter_iso hL A), l, if_pos rfl, if_pos ⟨rfl, rfl⟩, if_pos rfl, comp_apply,
    Y.walked A hs hT hw g0 g1 hQ hL]
theorem gate_single (c0 : B × M) : ∃ W : P → Reg (Bool × Bool × Regs T L (B × M) N) E →ₗ[ℂ] _,
      ((∀ u, Uni (W u)) ∧ Runs (stepGate (Y.steps step)) (2 * T + L) W) ∧
      ∀ u x, ∑ b, ‖W u (Arg.ket (true, false, a) x) (true, true, b)‖ ^ 2 = ‖won u c0.1 x‖ ^ 2 - ‖reject L A (clock T T0 g
        (won u c0.1) fun t => fr (run (step u) 0 T0 * (run (step u) 0 t)†) (Q c0.1)) (hist T (won u c0.1 x))‖ ^ 2 := by
  have l := Y.pass_load (L := L) (A := A) (g := g) (Q := Q) hs hT (fun c => if c = c0 then hist T else 0)
  obtain ⟨W, w1, w2⟩ := wrap_single (work_rank T L) a (Y.n2 A g0 g1 hL c0)
    (Y.pass_many hT g0 g1 hQ).runs (Y.pass_uni hs g0 g1 hQ) (counter_proj (B := B × M) hL A)
    fun u x f => reg_zero fun c => (l u x true false f c).trans (if_neg (by simp))
  refine ⟨W, w1, fun u x => (w2 u x).trans ((norm_at c0 (fun c ne => (l u x true true true c).trans ?_) _).trans ?_)⟩
  · rw [if_pos rfl, if_neg ne, LinearMap.zero_apply]
    simp only [LinearMap.map_zero]
  rw [range_norm (counter_iso hL A), l, if_pos rfl, if_pos ⟨rfl, rfl⟩, if_pos rfl, if_pos rfl,
    Y.walked A hs hT hw g0 g1 hQ hL, (uni_blk fun _ => ((Y.turn_uni hs g0 g1 (hQ _) u _).pow _).mul
      ((Y.turn_uni hs g0 g1 (hQ _) u _).adj.pow _)).norm, iso_norm (counter_iso hL A), iso_norm (prep_iso g0 g1),
    Y.frame_norm hs, hist_amp, hist_norm]
end Tail
end

end TableFilling
