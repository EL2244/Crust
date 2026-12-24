import ClassicalCalls.Simulation
/-! The bound of Theorem 14 for any format. -/
open Finset Classical Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {F Cu Y C Pt ι L Ω T : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  [Fintype Ω] [Fintype T] {cl : Cu → ι} {π : Pic F Cu Y C Pt} {n : ℕ} {ε η η1 η2 : ℝ}
lemma runs_cs {ε l r β : ℝ} {s t : ℕ} (ε0 : 0 ≤ ε) (l0 : 0 ≤ l) (r0 : 0 ≤ r) (β0 : 0 ≤ β) (a : s ≤ t) (b : s < t ∨ r + β ≤ 0) :
    ∃ s' ≤ t, √(ε * s * l) + √(ε * r) ≤ √(ε * (s' : ℕ) * (l + r)) := by
  rcases b with b | b
  · refine ⟨s + 1, b, Real.le_sqrt_of_sq_le ?_⟩
    have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have : √(ε * s * l) * √(ε * r) = √(ε * l) * √(ε * s * r) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
    have a1 := Real.sq_sqrt (show 0 ≤ ε * s * l by positivity)
    have a2 := Real.sq_sqrt (show 0 ≤ ε * r by positivity)
    have a3 := Real.sq_sqrt (show 0 ≤ ε * l by positivity)
    have a4 := Real.sq_sqrt (show 0 ≤ ε * s * r by positivity)
    push_cast
    nlinarith [sq_nonneg (√(ε * l) - √(ε * s * r))]
  · obtain rfl : r = 0 := by linarith
    exact ⟨s, a, by simp⟩
namespace Ana
variable (A : Ana π cl L T n ε η η2) (Λ : Second π)
/-- both invariants -/
def Both {M : Type} [Fintype M] (μ : Mem M L Pt Cu) (j : ℕ) (tq : ℝ) (N t n' T' : ℕ) (χ : Ix C cl Y M → ℂ) : Prop :=
  (∃ a, A.Inv μ.log j a (2 * j * √(2 * η2)) χ) ∧ ∃ (jq jc s : ℕ) (Lr β l : ℝ), ∃ r b1 b2, jq + jc ≤ j ∧ 0 ≤ l ∧ 0 ≤ Lr ∧ l + Lr + β ≤ n' ∧
    s ≤ t ∧ (s < t ∨ Lr + β ≤ 0) ∧ A.Inv2 Λ μ j jq jc T' (2 * tq * √ε + √(ε * s * l) + j * (4.2 * √η * √n) +
      N * √(n * (π.iota * A.u + 1 : ℕ) * η)) Lr β (π.comp (A.o μ.log) *ᵥ χ) r b1 b2
variable {A Λ}
lemma Inv2.mono {M : Type} [Fintype M] {μ : Mem M L Pt Cu} {j jq jc T' X X' Lr β v r b1 b2}
    (h : A.Inv2 Λ μ j jq jc T' X Lr β v r b1 b2) (x : X ≤ X') : A.Inv2 Λ μ j jq jc T' X' Lr β v r b1 b2 := { h with main := h.main.trans x }
lemma Inv2.β0 {M : Type} [Fintype M] {μ : Mem M L Pt Cu} {j jq jc T' X Lr β v r b1 b2}
    (h : A.Inv2 Λ μ j jq jc T' X Lr β v r b1 b2) : 0 ≤ β := le_trans (sum_nonneg fun _ _ => by positivity) h.tied
lemma Inv.mono {M : Type} [Fintype M] {log : M → L} {j a b b' χ} (h : A.Inv log j a b χ) (q : b ≤ b') : A.Inv log j a b' χ :=
  { h with unc := h.unc.trans q }
lemma Both.start {M : Type} [Fintype M] (m0 : M) : A.Both Λ ⟨fun _ : M => A.l0, fun _ => ∅, fun _ => ∅⟩ 0 0 0 0 0 0
    (π.comp (A.o fun _ => A.l0) *ᵥ π.plain fun x => if x.2 = m0 then ((√(Fintype.card F))⁻¹ : ℝ) else 0) := by
  have g := A.start m0
  generalize hχ : π.comp (A.o fun _ : M => A.l0) *ᵥ π.plain (cl := cl) (fun x => if x.2 = m0 then ((√(Fintype.card F))⁻¹ : ℝ) else 0) = χ at *
  have c0 : ∀ y, (π.comp (A.o fun _ : M => A.l0) *ᵥ χ) y ≠ 0 → y.1 = π.c0 := fun y z => by
    rw [← hχ, π.comp_comp, π.plain_start] at z
    by_contra n; simp [n] at z
  have R0 : Λ.R ∅ = ∅ := card_eq_zero.1 (Nat.le_zero.1 (Λ.R_card ∅ (by simp)))
  have z : ∀ ξ, A.chi Λ ⟨fun _ : M => A.l0, fun _ => ∅, fun _ => ∅⟩ (π.comp (A.o fun _ : M => A.l0) *ᵥ χ) (fun _ => 0) ξ = 0 := fun ξ => by
    rw [chi, Fq, Fq, proj_zero, add_zero, proj_congr (E' := fun c m => ξ ∈ π.free cl (A.o (fun _ : M => A.l0) m) c) (z' := fun _ _ => 0)
      fun c m ⟨D, h⟩ => by
        obtain rfl : c = π.c0 := c0 _ h
        exact ⟨by simp [EF, locs, R0, (Λ.start _).1, π.mem_free, π.B0], fun _ => AddChar.ext _ _ fun a => by simp [Second.z, (Λ.start _).2]⟩,
      ← til_empty, til, π.comp_comp, In, cut_comp _ fun _ _ => ξ ∉ A.out A.l0, cut_congr fun y h => ?_, sub_self]
    refine ⟨fun o => ?_, fun f => (π.mem_free.1 f.1).1⟩
    have d : y.2.1 ξ = none := by_contra fun n => filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.le_zero.1 (g.sup y h).2.1)) (mem_univ ξ)
      ⟨fun e => o (by simp [e, A.out0]), n⟩
    exact ⟨by_contra fun n => g.real.fil y h ξ n d, d⟩
  refine ⟨⟨0, g.mono (by simp)⟩, 0, 0, 0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, le_rfl, le_rfl, le_rfl, by simp, le_rfl,
    .inr (by simp), g.ok, (π.nn_comp _ _).trans_le g.norm, ?_, fun _ _ z => absurd rfl z, fun _ _ z => absurd rfl z, ?_, by simp [nn],
    fun _ _ z => absurd rfl z, fun _ _ z => absurd rfl z, ?_, ?_, by simp⟩
  · have : ∀ E : Ix C cl Y M → Prop, cut E 0 = 0 := fun E => funext fun _ => by simp [cut]
    simp [z, WP, til, this, nf, nn]
  · simp [nn, wt, locs, R0]
  · exact (wt_mono (g' := fun _ => 0) fun y h => by simp [c0 y h, (Λ.start _).1]).trans_eq (by simp [wt])
  · simp [z, nn, cut]
variable (room : n + A.u ≤ π.n0) (ε0 : 0 ≤ ε) (η0 : 0 ≤ η) (η20 : 0 ≤ η2) (s : η ≤ 1 / 1000)
include room ε0 s in
lemma Both.call {M M' : Type} [Fintype M] [Fintype M'] {μ : Mem M L Pt Cu} {μ' : Mem M' L Pt Cu} {j tq N t n' T' χ}
    (h : A.Both Λ μ j tq N t n' T' χ) {O : F → Matrix M' M ℂ} {J S J' S'} {k p : ℕ} (rd : π.Reads O J S J' S') (iso : ∀ f, (O f)ᴴ * O f = 1)
    (keep : ∀ f m' m, O f m' m ≠ 0 → μ'.log m' = μ.log m ∧ μ'.Q m' = μ.Q m ∪ J m ∧ μ'.S m' = μ.S m ∪ S m)
    (w : ∀ m, π.weight cl (A.out (μ.log m)) (J m) (S m) ≤ k) (hp : ∀ m, #(J m) + #(S m) ≤ p) (hn : j + k ≤ n) (h0 : T' + p ≤ Λ.T0) :
    A.Both Λ μ' (j + k) tq N t n' (T' + p) (π.cmp O (A.o μ.log) (A.o μ'.log) χ) := by
  obtain ⟨⟨a, g⟩, jq, jc, s', Lr, β, l, r, b1, b2, a1, a2, a3, a4, a5, a6, h⟩ := h
  obtain ⟨r', b1', b2', ω, ω0, h⟩ := h.locate ε0 hp w
  have h' := h.blind (μ := more μ J S) rd iso keep w ε0 s (by omega) h0 (by omega) fun m => ⟨subset_union_right, subset_union_right⟩
  rw [← π.comp_comp (A.o μ'.log) (π.hat O *ᵥ (π.comp _ *ᵥ χ))] at h'
  exact ⟨⟨_, (g.step ε0 s rd iso (fun f m' m z => (keep f m' m z).1) w hn (by omega)).mono (le_of_eq (by push_cast; ring))⟩,
    jq, jc + k, s', Lr + ω, β - ω, l, _, _, _, by omega, a2, by linarith, by linarith, a5, a6.imp id fun _ => by linarith,
    h'.mono (le_of_eq (by push_cast; ring))⟩
include room ε0 η0 η20 s in
lemma both {ok : L → Req cl Y L Ω → ℕ → Prop} (hok : ∀ l q k, ok l q k → A.OK l q k) {M : Type} [Fintype M] {μ : Mem M L Pt Cu}
    {j tq N t n' T' v} (run : CallRun π cl A.out A.l0 ok M μ j tq N t n' T' v) (hn : j ≤ n) (h0 : T' ≤ Λ.T0) :
    ∃ χ, A.Both Λ μ j tq N t n' T' χ ∧ nr (v - π.comp (A.o μ.log) *ᵥ χ) ≤ N * √(n * η) := by
  induction run with
  | start m0 => exact ⟨_, Both.start m0, by rw [π.comp_comp]; simp [nr, nn]⟩
  | @query M M' _ _ μ μ' j tq N t n' T' v O J S J' S' k o _ rd iso keep w ho ih =>
    obtain ⟨χ, ⟨⟨a, g⟩, jq, jc, s', Lr, β, l, r, b1, b2, a1, a2, a3, a4, a5, a6, h⟩, d⟩ := ih (by omega) h0
    obtain ⟨s2, c1, c2⟩ := runs_cs ε0 a2 a3 h.β0 a5 a6
    have h' := (h.flush ε0).query rd iso keep w ε0 s (by omega) h0 (by omega) ho
    rw [← π.comp_comp (A.o μ'.log) (π.hat O *ᵥ (π.comp _ *ᵥ χ))] at h'
    refine ⟨_, ⟨⟨_, (g.step ε0 s rd iso (fun f m' m z => (keep f m' m z).1) w hn (by omega)).mono (le_of_eq (by push_cast; ring))⟩,
      jq + k, jc, s2, 0, β + o, l + Lr, _, _, _, by omega, by linarith, le_rfl, by push_cast; linarith, by omega, .inl (by omega),
      h'.mono ?_⟩, ?_⟩
    · rw [Real.sqrt_mul ε0 k]; push_cast at *; linarith
    · rw [Pic.cmp, π.comp_comp, ← mulVec_sub, nr, π.nn_hat iso]; exact d
  | call O k p _ rd iso keep w hp ih =>
    obtain ⟨χ, h, d⟩ := ih (by omega) (by omega)
    refine ⟨_, h.call room ε0 s rd iso keep w hp hn h0, ?_⟩
    rw [Pic.cmp, π.comp_comp, ← mulVec_sub, nr, π.nn_hat iso]; exact d
  | @sim M _ μ j tq N t n' T' v q k _ ok ih =>
    obtain ⟨χ, ⟨⟨a, g⟩, jq, jc, s', Lr, β, l, r, b1, b2, a1, a2, a3, a4, a5, a6, h⟩, d⟩ := ih (by omega) h0
    replace ok := fun m => hok _ _ _ (ok m)
    have k1 : √(k : ℝ) ≤ k := Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast Nat.le_self_pow two_ne_zero k⟩
    obtain ⟨r', b1', b2', h⟩ := h.sim ε0 η0 ok (by omega) h0 (by omega)
    rw [SP, π.comp_comp] at h
    refine ⟨_, ⟨⟨_, (g.sim ok hn room η0 η20).mono ?_⟩, jq, jc, s', Lr, β, l, r', b1', b2', by omega, a2, a3, a4, a5, a6, h.mono ?_⟩,
      (nr_tri _ (prog q v - prog q (π.comp (A.o μ.log) *ᵥ χ))).trans ?_⟩
    · rw [Real.sqrt_mul (Nat.cast_nonneg k)]
      have : √(k : ℝ) * √η2 ≤ k * √(2 * η2) := by gcongr; linarith
      have : 0 ≤ k * √(2 * η2) := by positivity
      push_cast; linarith
    · rw [Real.sqrt_mul' (n * k : ℝ) η0, Real.sqrt_mul (Nat.cast_nonneg n) k]
      have : √(n : ℝ) * √k * √η ≤ √n * k * √η := by gcongr
      have : 0 ≤ √(n : ℝ) * k * √η := by positivity
      push_cast; linarith
    · have e : prog q v - prog q (π.comp (A.o μ.log) *ᵥ χ) = prog q (v - π.comp (A.o μ.log) *ᵥ χ) := by
        funext ⟨c, D, m, ω, z⟩; simp only [prog, Pi.sub_apply]; split_ifs <;> ring
      rw [sub_sub_sub_cancel_left, e, nr, Ana.nn_prog ok, nr]
      push_cast; rw [add_mul, one_mul]
      exact add_le_add d (Real.sqrt_le_sqrt (g.near ok (by omega) η0))
end Ana
lemma CallRun.nonneg {out l0} {ok : L → Req cl Y L Ω → ℕ → Prop} {M : Type} [Fintype M] {μ : Mem M L Pt Cu} {j tq N t n' T' v}
    (run : CallRun π cl out l0 ok M μ j tq N t n' T' v) : 0 ≤ tq := by
  induction run with
  | start => exact le_rfl
  | query _ _ _ _ _ _ _ _ _ ih => positivity
  | call _ _ _ _ _ _ _ _ _ ih => exact ih
  | sim _ _ _ _ ih => exact ih
theorem core_calls (A : Ana π cl L T n ε η η2) (Λ : Second π) {ok : L → Req cl Y L Ω → ℕ → Prop} (hok : ∀ l q k, ok l q k → A.OK l q k)
    {M M' R : Type} [Fintype M] [Fintype M'] [Fintype R] {μ : Mem M L Pt Cu} {μ' : Mem M' L Pt Cu} {j N k0 t n' T' p : ℕ} {tq : ℝ} {v}
    (run : CallRun π cl A.out A.l0 ok M μ j tq N t n' T' v) (O : F → Matrix M' M ℂ) {J S J' S'} (rd : π.Reads O J S J' S')
    (iso : ∀ f, (O f)ᴴ * O f = 1)
    (keep : ∀ f m' m, O f m' m ≠ 0 → μ'.log m' = μ.log m ∧ μ'.Q m' = μ.Q m ∪ J m ∧ μ'.S m' = μ.S m ∪ S m)
    (wt : ∀ m, π.weight cl (A.out (μ.log m)) (J m) (S m) ≤ k0) (hp : ∀ m, #(J m) + #(S m) ≤ p) (hn : j + k0 ≤ n)
    (room : n + A.u ≤ π.n0) (room0 : n + k0 ≤ π.n0) (h0 : T' + p ≤ Λ.T0)
    (Top : M' → F → Prop) (top : ∀ f m' m, O f m' m ≠ 0 → Top m' f)
    (topr : ∀ m f g, g ∈ π.van (J' m) → (∀ p ∈ S' m, π.r g p = 0) → Top m f → Top m (f + g))
    (ρ : A.Record μ'.log Top R η1) (ε0 : 0 ≤ ε) (η0 : 0 ≤ η) (η20 : 0 ≤ η2) (h1 : η ≤ η1) (h2 : η1 ≤ 1 / 1000) :
    nn (cut (fun x => ρ.fail (ρ.ϖ x.2.2 x.2.1) ∨ n < #(dom A.app x.2.1)) (π.comp (fun m => A.out (μ'.log m)) *ᵥ (π.hat O *ᵥ v))) ≤
      (N * √(n * η) + √(kappa (tq + √(t * n') / 2 + √(T' + p : ℕ) / 2 + √n) n N k0 (π.iota * A.u + 1) ε η η1 η2)) ^ 2 := by
  obtain ⟨χ, h, d⟩ := Ana.both (Λ := Λ) room ε0 η0 η20 (h1.trans h2) hok run (by omega) (by omega)
  obtain ⟨⟨a, g⟩, jq, jc, s', Lr, β, l, r, b1, b2, a1, a2, a3, a4, a5, a6, h'⟩ := h.call room ε0 (h1.trans h2) rd iso keep wt hp hn h0
  obtain ⟨⟨a0, g0⟩, -⟩ := h
  obtain ⟨s2, c1, c2⟩ := runs_cs ε0 a2 a3 h'.β0 a5 a6
  have ps := h'.psi ε0 h0 (by omega) hn (by rwa [π.comp_comp])
  rw [π.comp_comp] at ps
  have β0 := h'.β0
  have c3 : √(ε * s2 * (l + Lr)) ≤ √(t * n') * √ε := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have : (s2 : ℝ) * (l + Lr) ≤ t * n' := by gcongr; linarith
    nlinarith [mul_le_mul_of_nonneg_left this ε0]
  have t0 := run.nonneg
  refine finish A ρ g0 (t := tq + √(t * n') / 2 + √(T' + p : ℕ) / 2 + √n) { g with psi := ps.trans ?_ } d rd iso
    (fun f m' m z => (keep f m' m z).1) wt hn room room0 top topr (by positivity) ε0 η0 η20 h1 h2
  rw [Real.sqrt_mul ε0 (T' + p : ℕ), Real.sqrt_mul ε0 n]
  linarith
end QueryPcd
