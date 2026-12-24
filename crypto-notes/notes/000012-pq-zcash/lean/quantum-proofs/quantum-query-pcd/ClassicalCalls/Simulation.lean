import ClassicalCalls.QueryAndCall
/-! Programming, and the end of the run. -/
open Finset Classical Matrix LowDegreeOracle
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd.Ana
variable {F Cu Y C Pt ι L T Ω : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  [Fintype T] [Fintype Ω] {cl : Cu → ι} {π : Pic F Cu Y C Pt} {n : ℕ} {ε η η2 : ℝ} {M : Type} [Fintype M]
  {A : Ana π cl L T n ε η η2} {Λ : Second π} {μ : Mem M L Pt Cu} {k j jq jc T' : ℕ} {X Lr β : ℝ}
  {v u : Ix C cl Y M → ℂ} {r : ι → Ix C cl Y M → ℂ} {b1 b2 : ι × T → Ix C cl Y M → ℂ} {q : M → Req cl Y L Ω} {log : M → L}
def after (μ : Mem M L Pt Cu) (q : M → Req cl Y L Ω) : Mem (M × Ω × DB cl Y) L Pt Cu := ⟨nlog q, fun m => μ.Q m.1, fun m => μ.S m.1⟩
def SP (A : Ana π cl L T n ε η η2) (log : M → L) (q : M → Req cl Y L Ω) (E : Ω → C → M → Prop) (u : Ix C cl Y M → ℂ) :=
  π.comp (A.o (nlog q)) *ᵥ pl q (fun ω y => E ω y.1 y.2.2) (π.comp (A.o log) *ᵥ u)
lemma cut_comp {M : Type} [Fintype M] (out : M → Finset ι) (E : C → M → Prop) (u : Ix C cl Y M → ℂ) :
    cut (fun y => E y.1 y.2.2) (π.comp out *ᵥ u) = π.comp out *ᵥ cut (fun y => E y.1 y.2.2) u :=
  cut_mulVec fun x y a _ => by rw [(ctl_ne a).1, (ctl_ne a).2.1]
lemma Fq_cut {M : Type} [Fintype M] {μ : Mem M L Pt Cu} {ξ} {P : Ix C cl Y M → Prop} {u} (h : ∀ x o, P (upd x ξ o) ↔ P x) :
    A.Fq Λ μ ξ (cut P u) = cut P (A.Fq Λ μ ξ u) := proj_cut h
lemma pl_sub (E) (u v : Ix C cl Y M → ℂ) : pl q E (u - v) = pl q E u - pl q E v := by
  funext ⟨c, D, m, ω, z⟩
  simp only [pl_eq, putf, cut, Pi.sub_apply]; split_ifs <;> ring
lemma SP_sub (E) : A.SP log q E (u - v) = A.SP log q E u - A.SP log q E v := by simp only [SP, mulVec_sub, pl_sub]
lemma cut_SP (E G : Ω → C → M → Prop) : cut (fun y => G y.2.2.2.1 y.1 y.2.2.1) (A.SP log q E u) =
    A.SP log q (fun ω c m => G ω c m ∧ E ω c m) u := by
  rw [SP, cut_comp _ fun c (m : M × Ω × DB cl Y) => G m.2.1 c m.1, cut_pl q _ _ (fun ω y => G ω y.1 y.2.2) fun _ _ _ _ _ _ => Iff.rfl]; rfl
lemma SP_cut (E : Ω → C → M → Prop) (G : C → M → Prop) : A.SP log q E (cut (fun y => G y.1 y.2.2) u) =
    A.SP log q (fun ω c m => E ω c m ∧ G c m) u := by rw [SP, ← cut_comp, pl_cut]; rfl
lemma SP_ne {E y} (h : A.SP log q E u y ≠ 0) : ∃ D, u (y.1, D, y.2.2.1) ≠ 0 := by
  obtain ⟨⟨c, D, m, ω, z⟩, p, h⟩ := mulVec_ne h
  obtain ⟨D0, -, -, -, h⟩ := pl_ne q h
  obtain ⟨⟨c', D', m'⟩, p', h⟩ := mulVec_ne h
  obtain ⟨rfl, rfl, -⟩ := ctl_ne p'
  exact ⟨D', by rw [(ctl_ne p).1, (ctl_ne p).2.1]; exact h⟩
variable (ok : ∀ m, A.OK (log m) (q m) k)
include ok
lemma pl_con (E) (u : Ix C cl Y M → ℂ) : nn (pl q E u) ≤ nn u :=
  (pl_le q (fun m => (ok m).nonneg) fun _ _ => (ok _).pr_le _).trans_eq (one_mul _)
lemma SP_le (E) : nn (A.SP log q E u) ≤ nn u := by rw [SP, π.nn_comp, ← π.nn_comp (A.o log) u]; exact pl_con ok _ _
lemma SP_wt (E) (g : C → M → ℝ) (h0 : ∀ y, u y ≠ 0 → 0 ≤ g y.1 y.2.2) :
    wt (fun y => g y.1 y.2.2.1) (A.SP log q E u) ≤ wt (fun y => g y.1 y.2.2) u := by
  have h1 : ∀ y, (π.comp (A.o log) *ᵥ u) y ≠ 0 → 0 ≤ g y.1 y.2.2 := fun y z => by
    obtain ⟨y', a, b⟩ := mulVec_ne z
    rw [(ctl_ne a).1, (ctl_ne a).2.1]; exact h0 y' b
  have h2 : ∀ y, pl q (fun ω y => E ω y.1 y.2.2) (π.comp (A.o log) *ᵥ u) y ≠ 0 → 0 ≤ g y.1 y.2.2.1 := fun ⟨c, D, m, ω, z⟩ x => by
    obtain ⟨D0, -, -, -, x⟩ := pl_ne q x
    exact h1 _ x
  refine (wt_lin (fun u => (π.nn_comp _ u).le) h2 fun x y a _ => by rw [(ctl_ne a).1, (ctl_ne a).2.1]).trans (le_trans ?_
    (wt_lin (g' := fun y => g y.1 y.2.2) (fun u => (π.nn_comp (A.o log) u).le) h0 fun x y a _ => by rw [(ctl_ne a).1, (ctl_ne a).2.1]))
  rw [wt_nn h2, wt_nn h1]
  refine le_trans (le_of_eq (congrArg nn (funext fun ⟨c, D, m, ω, z⟩ => ?_))) (pl_con ok (fun ω y => E ω y.1 y.2.2) _)
  simp only [pl_eq, putf, cut]; split_ifs <;> ring
lemma Ok.sim (a : A.Ok log j u) (E) : A.Ok (nlog q) (j + k) (A.SP log q E u) := fun y z => by
  obtain ⟨D, h⟩ := SP_ne z
  have := cut_SP (A := A) (log := log) (q := q) (u := u) (fun _ _ _ => True) E
  simp only [and_true] at this
  rw [← this] at z
  exact ⟨real_pl a.real ok y (cut_ne z).2, π.uses_mono _ _ _ (Nat.le_add_right _ _) (a _ h).2.1, by
    rw [nlog, (ok _).out]; exact mem_union_left _ (a _ h).2.2⟩
omit ok in
lemma Fq_SP (ok : ∀ m, A.OK (μ.log m) (q m) k) (a : A.Ok μ.log j u) (ξ) : A.Fq Λ (after μ q) ξ (A.SP μ.log q (fun _ _ _ => True) u) =
    A.SP μ.log q (fun ω _ m => ξ ∉ (q m).X ω) (A.Fq Λ μ ξ u) := by
  have e : ∀ u : Ix C cl Y M → ℂ, A.Ok μ.log j u → A.SP μ.log q (fun _ _ _ => True) u =
      progω q fun ω => til π (A.o μ.log) (Emp q ω) u := fun u a => comp_pl ok a.real.fil
  have e2 := cut_SP (A := A) (log := μ.log) (q := q) (u := A.Fq Λ μ ξ u) (fun _ _ _ => True) fun ω _ m => ξ ∉ (q m).X ω
  simp only [and_true] at e2
  have t : ∀ ω (u : Ix C cl Y M → ℂ), cut (fun y => ξ ∉ (q y.2.2).X ω) (til π (A.o μ.log) (Emp q ω) u) =
      til π (A.o μ.log) (fun y => ξ ∉ (q y.2.2).X ω ∧ Emp q ω y) u := fun ω u => by
    rw [til, cut_comp _ fun _ m => ξ ∉ (q m).X ω, cut_cut]; rfl
  have c : ∀ ω, cut (fun y => ξ ∉ (q y.2.2).X ω) (til π (A.o μ.log) (Emp q ω) (A.Fq Λ μ ξ u)) =
      cut (fun y => ξ ∉ (q y.2.2).X ω) (A.Fq Λ μ ξ (til π (A.o μ.log) (Emp q ω) u)) := fun ω => by
    rw [t, Fq, Fq, ← proj_cut fun _ _ => Iff.rfl, t, proj_til]
    exact fun x o => and_congr_right fun h => forall₂_congr fun i hi => by
      simp only [upd]; rw [Function.update_of_ne fun e : i = ξ => h (e ▸ hi)]
  rw [← e2, e u a, e (A.Fq Λ μ ξ u) (a.proj _ _ _)]
  funext ⟨c', D, m, ω, z⟩
  by_cases x : ξ ∈ (q m).X ω
  · simp [Fq, proj, cut, EF, after, (ok m).out, x]
  have c2 : ∀ D, til π (A.o μ.log) (Emp q ω) (A.Fq Λ μ ξ u) (c', D, m) = A.Fq Λ μ ξ (til π (A.o μ.log) (Emp q ω) u) (c', D, m) :=
    fun D => by simpa [cut, x] using congrFun (c ω) (c', D, m)
  have m1 : ∀ o, (fun i => if i ∈ (q m).X ω then z i else Function.update D ξ o i) =
      Function.update (fun i => if i ∈ (q m).X ω then z i else D i) ξ o := fun o => funext fun i => by
    by_cases e : i = ξ
    · subst e; simp [x]
    · simp [e]
  have m2 : ∀ o, (∀ i ∈ (q m).X ω, Function.update D ξ o i = some ((q m).y ω i)) ↔ ∀ i ∈ (q m).X ω, D i = some ((q m).y ω i) :=
    fun o => forall₂_congr fun i hi => by rw [Function.update_of_ne fun e : i = ξ => x (e ▸ hi)]
  have ef : A.EF Λ (after μ q) ξ c' (m, ω, z) ↔ A.EF Λ μ ξ c' m := by simp [EF, after, (ok m).out, x, locs]
  have pg : ∀ (w : Ω → Ix C cl Y M → ℂ) o, progω q w (c', Function.update D ξ o, m, ω, z) =
      if (∀ i ∈ (q m).X ω, D i = some ((q m).y ω i)) ∧ ∀ i ∉ (q m).X ω, z i = none then
        (√((q m).μ ω) : ℝ) * w ω (c', Function.update (fun i => if i ∈ (q m).X ω then z i else D i) ξ o, m) else 0 := fun w o => by
    simp only [progω, prog]
    refine if_congr (and_congr_left' (m2 o)) ?_ rfl
    rw [← m1 o]
  rw [cut, if_pos x, ← Function.update_eq_self ξ D, pg, c2]
  cases D ξ with
  | none => simp [Fq, proj]
  | some a =>
    simp only [Fq, proj_upd, ef, pg]
    split_ifs
    · simp only [mul_sum]; exact sum_congr rfl fun _ _ => by simp only [after]; ring
    all_goals simp
omit ok in
lemma Inv2.sim (ε0 : 0 ≤ ε) (η0 : 0 ≤ η) (ok : ∀ m, A.OK (μ.log m) (q m) k) (room : j + A.u ≤ π.n0) (h0 : T' ≤ Λ.T0) (hn : jq + jc ≤ n)
    (h : A.Inv2 Λ μ j jq jc T' X Lr β v r b1 b2) :
    ∃ r' b1' b2', A.Inv2 Λ (after μ q) (j + k) jq jc T' (X + √(n * (π.iota * A.u + 1 : ℕ) * η) + 2 * √(n * k * η)) Lr β
      (A.SP μ.log q (fun _ _ _ => True) v) r' b1' b2' := by
  have n0 := fun m => (ok m).nonneg
  let N : ι → Ω → C → M → Prop := fun ξ ω _ m => ξ ∉ (q m).X ω
  let V : ι × T → Ω → C → M → Prop := fun x ω c m => ∀ p ∈ π.Bp (A.J x.1 x.2) c ∪ univ.filter (cl · = x.1), cl p ∉ (q m).X ω
  have e : ∀ ξ, A.chi Λ (after μ q) (A.SP μ.log q (fun _ _ _ => True) v) (fun ξ => A.SP μ.log q (N ξ) (r ξ)) ξ =
      A.SP μ.log q (N ξ) (A.chi Λ μ v r ξ) := fun ξ => by
    have a1 := cut_SP (A := A) (log := μ.log) (q := q) (u := r ξ) (fun _ _ _ => True) (N ξ)
    have a2 := cut_SP (A := A) (log := μ.log) (q := q) (u := A.Fq Λ μ ξ (r ξ)) (N ξ) (N ξ)
    have a3 := cut_SP (A := A) (log := μ.log) (q := q) (u := v) (fun _ _ _ => True) fun ω _ m => ξ ∉ A.out ((q m).nl ω)
    simp only [and_true, and_self] at a1 a2 a3
    rw [chi, chi, sub_add, sub_add, SP_sub, SP_sub, Fq_SP ok h.ok, ← a1, Fq_cut fun _ _ => Iff.rfl, Fq_SP ok (h.rok ξ), a2,
      In, In, SP_cut _ fun _ m => ξ ∉ A.out (μ.log m)]
    congr 1
    refine a3.trans ?_
    simp only [(ok _).out, mem_union, not_or, N, and_comm]
  have nu := (norms h0 h.norm h.cnt h.unl).trans (show (jq : ℝ) + jc ≤ n by exact_mod_cast hn)
  have uo := h.ok.chi (Λ := Λ) h.rok
  refine ⟨fun ξ => A.SP μ.log q (N ξ) (r ξ), fun x => A.SP μ.log q (fun ω c m => N x.1 ω c m ∧ V x ω c m) (b1 x),
    fun x => A.SP μ.log q (fun ω c m => N x.1 ω c m ∧ V x ω c m) (b2 x), h.ok.sim ok _, (SP_le ok _).trans h.norm, ?_,
    fun x y z => let ⟨_, a⟩ := SP_ne z; h.s1 x _ a, fun x y z => let ⟨_, a⟩ := SP_ne z; h.s2 x _ a,
    le_trans (add_le_add (sum_le_sum fun x _ => SP_le ok _) (mul_le_mul_of_nonneg_left (SP_wt ok _
      (fun _ m => (T' : ℝ) - #(A.locs Λ μ m)) fun y z => sub_nonneg.2 (Nat.cast_le.2 (locs_card h0 (h.cnt y z)).1)) ε0)) h.n1,
    le_trans (add_le_add (sum_le_sum fun x _ => SP_le ok _) (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => SP_le ok _) ε0)) h.n2,
    fun ξ => (h.rok ξ).sim ok _, fun ξ y z => let ⟨_, a⟩ := SP_ne z; h.rs ξ _ a,
    (SP_wt ok _ (fun c m => (#(Λ.B (μ.Q m) c) : ℝ)) fun _ _ => Nat.cast_nonneg _).trans h.tied,
    le_trans (sum_le_sum fun ξ _ => ?_) h.unl, fun y z => ?_⟩
  · simp only [e]
    set u := A.chi Λ μ v r
    let U : ι → Ix C cl Y M → ℂ := fun ξ => π.comp (A.o μ.log) *ᵥ u ξ
    let P : ι × T → Ix C cl Y M → Prop := fun x y => A.tr x.1 y.2.1 = x.2
    let P' : ι × T → Ω → Ix C cl Y M → Prop := fun x ω y => A.tr x.1 ((q y.2.2).put ω y.2.1) = x.2
    let N' : ι → Ω → Ix C cl Y M → Prop := fun ξ ω y => ξ ∉ (q y.2.2).X ω
    have nU : ∑ ξ, nn (U ξ) ≤ n := by simpa only [U, π.nn_comp] using nu
    have d : ∀ x, cut (fun y => A.tr x.1 y.2.1 = x.2) (pl q (N' x.1) (U x.1)) =
        pl q (fun ω y => N' x.1 ω y ∧ V x ω y.1 y.2.2) (cut (P x) (U x.1)) + pl q (fun ω y => ¬ V x ω y.1 y.2.2 ∧ N' x.1 ω y) (cut (P x) (U x.1)) +
          (pl q (fun ω y => ¬ P x y ∧ P' x ω y ∧ N' x.1 ω y) (U x.1) - pl q (fun ω y => ¬ P' x ω y ∧ N' x.1 ω y ∧ P x y) (U x.1)) := fun x => by
      have a1 := pl_split q (N' x.1) (fun ω y => V x ω y.1 y.2.2) (cut (P x) (U x.1))
      have a2 := pl_split q (fun ω y => P' x ω y ∧ N' x.1 ω y) (fun _ y => P x y) (U x.1)
      have a3 := pl_split q (fun ω y => N' x.1 ω y ∧ P x y) (P' x) (U x.1)
      simp only [and_comm (a := V x _ _ _)] at a1
      rw [cut_pl q _ _ (P' x) fun _ _ _ _ _ _ => Iff.rfl, ← a1, pl_cut, a2, a3]
      simp only [and_comm (a := P x _), and_assoc]; abel
    have c1 : ∀ x w, A.cW (nlog q) x (pl q (fun ω y => N' x.1 ω y ∧ V x ω y.1 y.2.2) w) =
        pl q (fun ω y => N' x.1 ω y ∧ V x ω y.1 y.2.2) (A.cW μ.log x w) := fun x w => by
      have := fun w => cut_pl q (fun ω y => V x ω y.1 y.2.2) (fun y => x.1 ∉ (q y.2.2.1).X y.2.2.2.1) (N' x.1) (fun _ _ _ _ _ _ => Iff.rfl) w
      rw [← this, ← this, ← cW_pl ok, cW, cW, Pic.cmp, Pic.cmp, cut_comp _ fun _ (m : M × Ω × DB cl Y) => x.1 ∉ (q m.1).X m.2.1,
        ← cut_comp _ fun _ (m : M × Ω × DB cl Y) => x.1 ∉ (q m.1).X m.2.1, cut_mulVec (A := π.hat (A.Wm x))
        (E := fun y => x.1 ∉ (q y.2.2.1).X y.2.2.2.1) fun a b p _ => by
          obtain ⟨-, -, f, g⟩ := π.hat_ne (W_reads (nlog q) x) p
          rw [Pic.dg_ne g]]
    have u1 : nf (fun x => pl q (fun ω y => N' x.1 ω y ∧ V x ω y.1 y.2.2)
        (π.comp (A.o μ.log) *ᵥ (A.WP μ.log x (u x.1) - b1 x - b2 x))) ≤ X :=
      (nf_le fun x => (pl_con ok _ _).trans_eq (π.nn_comp _ _)).trans h.main
    have u2 : nf (fun x => A.cW (nlog q) x (pl q (fun ω y => ¬ V x ω y.1 y.2.2 ∧ N' x.1 ω y) (cut (P x) (U x.1)))) ≤
        √(n * (π.iota * A.u + 1 : ℕ) * η) := by
      refine Real.sqrt_le_sqrt ((sum_le_sum fun x _ => (A.cW_le _ x _).trans (pl_le q n0 (δ := (π.iota * A.u + 1 : ℕ) * η)
        fun y z => ?_)).trans ?_)
      · have s := (uo x.1).comp (cut_ne z).2
        have := A.J_card x.1 x.2
        refine ((q _).pr_mono (n0 _) fun ω c => ?_).trans (((q _).pr_hit (n0 _) (ok _).hit
          (π.K cl (A.out (μ.log y.2.2)) (A.J x.1 x.2) (univ.filter (cl · = x.1)) y.1)).trans (mul_le_mul_of_nonneg_right
          (Nat.cast_le.2 ((Pic.K_card s.2.1 (by omega) fun _ _ _ => rfl).trans (W_weight _ x))) η0))
        obtain ⟨c1, c2, -⟩ := c
        simp only [V, not_forall, not_not] at c2
        obtain ⟨p, hp, c2⟩ := c2
        exact ⟨_, π.mem_K.2 ⟨by_contra fun n => s.1 _ n (c1 _ c2), p, hp, rfl⟩, c2⟩
      · rw [← mul_sum, mul_assoc (n : ℝ), mul_comm (n : ℝ), Fintype.sum_prod_type]
        simp only [P, cut_fibres]
        exact mul_le_mul_of_nonneg_left nU (by positivity)
    have key : ∀ G : ι × T → Ω → Ix C cl Y M → Prop, (∀ x ω y, G x ω y →
        x.1 ∉ (q y.2.2).X ω ∧ A.tr x.1 ((q y.2.2).put ω y.2.1) ≠ A.tr x.1 y.2.1) →
        (∀ ξ t t' ω y, G (ξ, t) ω y → G (ξ, t') ω y → t = t') → nf (fun x => pl q (G x) (U x.1)) ≤ √(n * k * η) := fun G g1 g2 => by
      refine Real.sqrt_le_sqrt (le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right nU (by positivity : (0:ℝ) ≤ k * η)) (le_of_eq (by ring))))
      rw [Fintype.sum_prod_type, sum_mul]
      refine sum_le_sum fun ξ _ => ?_
      simp only [nn_pl q n0]
      rw [sum_comm, nn, sum_mul]
      refine sum_le_sum fun y _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (((q _).pr_disj (n0 _) (fun t ω c => ⟨c.1, g1 _ _ _ c.2⟩)
        fun t t' ω c c' => g2 _ _ _ _ _ c.2 c'.2).trans ((ok y.2.2).tr y.2.1 ξ)) (by positivity)
    have u3 := key (fun x ω y => ¬ P x y ∧ P' x ω y ∧ N' x.1 ω y) (fun x ω y c => ⟨c.2.2, fun e => c.1 (e.symm.trans c.2.1)⟩)
      fun _ _ _ _ _ c c' => c.2.1.symm.trans c'.2.1
    have u4 := key (fun x ω y => ¬ P' x ω y ∧ N' x.1 ω y ∧ P x y) (fun x ω y c => ⟨c.2.1, fun e => c.1 (e.trans c.2.2)⟩)
      fun _ _ _ _ _ c c' => c.2.2.symm.trans c'.2.2
    have u5 := (nf_le fun x => A.cW_le (nlog q) x _).trans ((nf_sub _ _).trans (add_le_add u3 u4))
    refine le_trans (nf_le fun x => le_of_eq ?_) ((nf_add _ _).trans ((add_le_add ((nf_add _ _).trans (add_le_add u1 u2)) u5).trans_eq (by ring)))
    rw [← π.nn_comp (A.o (nlog q)), mulVec_sub, mulVec_sub, show (after μ q).log = nlog q from rfl, WP_cW]
    simp only [SP, π.comp_comp]
    rw [d, mulVec_sub, mulVec_sub, pl_sub, pl_sub, WP_cW, ← c1]
    congr 1; simp only [cW, Pic.cmp, mulVec_add]; abel
  · rw [e]
    refine (le_of_eq (congrArg nn ((cut_SP _ fun _ _ m => ξ ∉ A.locs Λ μ m).trans ?_))).trans (SP_le ok (N ξ))
    rw [SP_cut _ fun _ m => ξ ∉ A.locs Λ μ m]; simp only [and_comm]
  · obtain ⟨_, a⟩ := SP_ne z
    refine ⟨(h.cnt _ a).1, le_trans (add_le_add le_rfl (card_le_card (sdiff_subset_sdiff subset_rfl ?_))) (h.cnt _ a).2⟩
    simp only [after, nlog, (ok _).out]; exact subset_union_left
omit ok in
/-- the return to the first locator -/
lemma Inv2.psi (ε0 : 0 ≤ ε) (h0 : T' ≤ Λ.T0) (hn : jq + jc ≤ n) (h : A.Inv2 Λ μ j jq jc T' X Lr β v r b1 b2) {a b} (hj : j ≤ n)
    (g : A.Inv μ.log j a b (π.comp (A.o μ.log) *ᵥ v)) :
    A.Psi μ.log (π.comp (A.o μ.log) *ᵥ v) ≤ X + √(ε * Lr) + √(ε * T') + 2 * √(ε * n) := by
  replace h := h.flush ε0
  let F1 : ι → (Ix C cl Y M → ℂ) → Ix C cl Y M → ℂ := fun ξ => proj ξ (fun c m => ξ ∈ π.free cl (A.o μ.log m) c) fun _ _ => 0
  let e : ι → Ix C cl Y M → ℂ := fun ξ => til π (A.o μ.log) (fun y => ξ ∉ A.out (μ.log y.2.2) ∧ y.2.1 ξ ≠ none) v
  let u := A.chi Λ μ v fun _ => 0
  have e1 : ∀ ξ, e ξ = A.In μ.log ξ v - F1 ξ v := fun ξ => by
    rw [show F1 ξ v = _ from (til_empty _).symm, ← π.comp_comp (A.o μ.log) v, In, cut_comp _ fun _ m => ξ ∉ A.out (μ.log m)]
    simp only [e, til, π.comp_comp]
    rw [← mulVec_sub]; congr 1; funext y
    simp only [cut, Pi.sub_apply]
    by_cases z : (π.comp (A.o μ.log) *ᵥ v) y = 0
    · simp [z]
    by_cases d : y.2.1 ξ = none
    · have f : ξ ∈ π.free cl (A.o μ.log y.2.2) y.1 := by_contra fun n => g.real.fil y z ξ n d
      simp [d, f, (π.mem_free.1 f).1]
    · simp [d]
  have i1 : ∀ ξ, F1 ξ (A.In μ.log ξ v) = F1 ξ v := fun ξ => by
    simp only [F1]
    rw [In, proj_cut fun _ _ => Iff.rfl, cut_proj (E' := fun _ m => ξ ∉ A.out (μ.log m))]
    exact proj_congr fun _ _ _ => ⟨⟨fun h => h.2, fun h => ⟨(π.mem_free.1 h).1, h⟩⟩, fun _ => rfl⟩
  have i2 : ∀ ξ, A.Fq Λ μ ξ (A.In μ.log ξ v) = A.Fq Λ μ ξ v := fun ξ => by
    rw [In, Fq, proj_cut fun _ _ => Iff.rfl, cut_proj (E' := fun _ m => ξ ∉ A.out (μ.log m))]
    exact proj_congr fun _ _ _ => ⟨⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩, fun _ => rfl⟩
  have e2 : ∀ ξ, e ξ = u ξ + A.Fq Λ μ ξ (e ξ) - F1 ξ (u ξ) := fun ξ => by
    have := i1 ξ; have := i2 ξ
    conv_rhs => rw [e1]
    simp only [e1, u, chi, F1, Fq, proj_zero, add_zero, proj_sub] at *
    rw [proj_comm (E := A.EF Λ μ ξ)]; simp only [*]; abel
  have ne : ∑ ξ, nn (e ξ) ≤ n := by
    simp only [e, til, π.nn_comp]
    exact (cut_sum' (b := n) id (fun y => dom A.app y.2.1) fun y z => ⟨(g.sup y z).2.1.trans hj, fun ξ k => mem_filter.2 ⟨mem_univ _,
      fun e => k.1 (by rw [show ξ = A.app from e]; exact (g.sup y z).2.2), k.2⟩, fun _ _ _ _ e => e⟩).trans
      (mul_le_of_le_one_right (by positivity) g.norm)
  have nu : ∑ ξ, nn (u ξ) ≤ n := (norms h0 h.norm h.cnt h.unl).trans (show (jq : ℝ) + jc ≤ n by exact_mod_cast hn)
  have c1 : nf (fun x => A.WP μ.log x (A.Fq Λ μ x.1 (e x.1))) ≤ √(ε * n) :=
    Real.sqrt_le_sqrt ((WP_proj ε0 μ.Q (fun ξ c m e => e.far) e).trans (mul_le_mul_of_nonneg_left
      ((sum_le_sum fun ξ _ => proj_le.trans (cut_le _ _)).trans ne) ε0))
  have c2 : nf (fun x => A.WP μ.log x (F1 x.1 (u x.1))) ≤ √(ε * n) := by
    refine Real.sqrt_le_sqrt (le_trans ?_ (mul_le_mul_of_nonneg_left nu ε0))
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun ξ _ => ?_
    have : ∀ t, nn (A.WP μ.log (ξ, t) (F1 ξ (u ξ))) ≤ ε * nn (cut (fun y => A.tr ξ y.2.1 = t) (π.comp (A.o μ.log) *ᵥ u ξ)) := fun t => by
      rw [← π.nn_comp (A.o μ.log), WP_cW, show F1 ξ (u ξ) = _ from (til_empty _).symm, til, π.comp_comp, cut_cut]
      exact (A.cW_empty _ _ _ fun y z => (cut_ne z).1.2).trans (mul_le_mul_of_nonneg_left (cut_mono fun _ _ k => k.1) ε0)
    refine (sum_le_sum fun t _ => this t).trans_eq ?_
    rw [← mul_sum, cut_fibres, π.nn_comp]
  have c3 : nf b1 ≤ √(ε * T') := Real.sqrt_le_sqrt (le_trans (le_add_of_nonneg_right (mul_nonneg ε0 (by
    rw [wt_nn fun y z => sub_nonneg.2 (Nat.cast_le.2 (locs_card h0 (h.cnt y z)).1)]; exact nn0 _))) h.n1)
  refine le_trans (nf_le fun x => le_of_eq ?_) ((nf_sub _ _).trans ((add_le_add ((nf_add _ _).trans (add_le_add
    ((nf_add _ _).trans (add_le_add h.main c3)) c1)) c2).trans_eq (by ring)))
  rw [sub_zero, sub_add_cancel, ← WP_add, ← WP_sub, ← e2, ← π.nn_comp (A.o μ.log) (A.WP _ _ _), WP_cW]
  simp only [e, til, π.comp_comp, cut_cut, Pb, and_comm (a := A.tr _ _ = _), and_assoc]
end QueryPcd.Ana
