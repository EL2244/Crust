import CompressedOracle.Steps
/-! Step (5) of the proof of Theorem 13. -/
open Finset Classical Matrix LowDegreeOracle
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {F Cu Y C Pt ι L T Ω : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  [Fintype T] [Fintype Ω] {cl : Cu → ι} {π : Pic F Cu Y C Pt} {n : ℕ} {ε η η2 : ℝ} {M : Type} [Fintype M]
def mix (X : Finset ι) (z D : DB cl Y) : DB cl Y := fun i => if i ∈ X then z i else D i
def putf (X : Finset ι) (y : ∀ i, Val cl Y i) (z : DB cl Y) (u : DB cl Y → ℂ) : DB cl Y → ℂ :=
  fun D => if ∀ i ∈ X, D i = some (y i) then u (mix X z D) else 0
lemma putf_swS {X S : Finset ι} (d : Disjoint S X) (y z) (u : DB cl Y → ℂ) : swS S *ᵥ putf X y z u = putf X y z (swS S *ᵥ u) := by
  induction S using Finset.induction_on with
  | empty => simp [swS_empty]
  | insert i S hi ih =>
    have iX : i ∉ X := disjoint_left.1 d (mem_insert_self _ _)
    rw [swS_erase (mem_insert_self i S), swS_erase (mem_insert_self i S) u, erase_insert hi, ih (disjoint_insert_left.1 d).2]
    generalize swS S *ᵥ u = w
    funext D
    have m : ∀ o, mix X z (Function.update D i o) = Function.update (mix X z D) i o := fun o => funext fun j => by
      by_cases e : j = i
      · subst e; simp [mix, iX]
      · simp [mix, e]
    have c : ∀ o, (∀ j ∈ X, Function.update D i o j = some (y j)) ↔ ∀ j ∈ X, D j = some (y j) := fun o =>
      forall₂_congr fun j hj => by rw [Function.update_of_ne fun e : j = i => iX (e ▸ hj)]
    conv_lhs => rw [← Function.update_eq_self i D, swS_one]
    simp only [putf, m, c]
    split_ifs
    · rw [← swS_one, ← m, Function.update_eq_self]
    · simp [mulVec, dotProduct]
lemma nn_putf (X : Finset ι) (y) (u : DB cl Y → ℂ) : ∑ z ∈ univ.filter (fun z : DB cl Y => ∀ i ∉ X, z i = none), nn (putf X y z u) = nn u := by
  have : ∀ z D, ‖putf X y z u D‖ ^ 2 = if ∀ i ∈ X, D i = some (y i) then ‖u (mix X z D)‖ ^ 2 else 0 := fun z D => by
    unfold putf; split_ifs <;> simp
  simp only [nn, this, ← sum_filter]
  rw [← sum_product']
  refine sum_nbij' (fun x => mix X x.1 x.2) (fun D => (mix X D fun _ => none, mix X (fun i => some (y i)) D)) (by simp) ?_ ?_ ?_ (by simp)
  · intro D _; simp +contextual [mix]
  · rintro ⟨z, D⟩ h
    obtain ⟨a, b⟩ : (∀ i ∉ X, z i = none) ∧ ∀ i ∈ X, D i = some (y i) := by simpa using h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> by_cases e : i ∈ X <;> simp [mix, e, a, b]
  · intro D _; funext i; by_cases e : i ∈ X <;> simp [mix, e]
def plus (X : Finset ι) (z : DB cl Y) : ℂ := ∏ i ∈ X, (z i).elim 0 fun _ => (((√(Fintype.card (Val cl Y i)))⁻¹ : ℝ) : ℂ)
lemma swS_none (X : Finset ι) (u : DB cl Y → ℂ) (D) :
    (swS X *ᵥ cut (fun D => ∀ i ∈ X, D i = none) u) D = plus X D * u (mix X (fun _ => none) D) := by
  simp only [mulVec, dotProduct]
  rw [sum_eq_single (mix X (fun _ => none) D)]
  · rw [cut, if_pos fun i hi => by simp [mix, hi], swS, plus, ← prod_subset (subset_univ X) fun i _ hi => by simp [mix, hi]]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    cases D i <;> simp [mix, hi, sw, chi0]
  · intro D' _ n
    by_contra x
    obtain ⟨a, b⟩ := mul_ne_zero_iff.1 x
    exact n (funext fun i => by
      by_cases e : i ∈ X
      · simp [mix, e, (cut_ne b).1 i e]
      · simp [mix, e, swS_ne a i e])
  · simp
lemma ctl_erase' (S X : C → M → Finset ι) (v : Ix C cl Y M → ℂ) :
    ctl S *ᵥ v = ctl (fun c m => S c m \ X c m) *ᵥ (ctl (fun c m => S c m ∩ X c m) *ᵥ v) ∧
    ctl S *ᵥ v = ctl (fun c m => S c m ∩ X c m) *ᵥ (ctl (fun c m => S c m \ X c m) *ᵥ v) := by
  constructor <;> rw [ctl_ctl] <;> congr 2 <;> funext c m <;> ext j <;>
    simp only [mem_symmDiff, mem_sdiff, mem_inter] <;> by_cases j ∈ X c m <;> simp [*]
variable (q : M → Req cl Y L Ω)
/-- programming a state that may depend on the draw -/
def progω (v : Ω → Ix C cl Y M → ℂ) : Ix C cl Y (M × Ω × DB cl Y) → ℂ := fun x => prog q (v x.2.2.2.1) x
lemma prog_eq (v : Ix C cl Y M → ℂ) (c D m ω z) : prog q v (c, D, m, ω, z) = if ∀ i ∉ (q m).X ω, z i = none then
    (√((q m).μ ω) : ℝ) * putf ((q m).X ω) ((q m).y ω) z (fun D => v (c, D, m)) D else 0 := by
  simp only [prog, putf]
  by_cases a : (∀ i ∈ (q m).X ω, D i = some ((q m).y ω i)) <;> by_cases b : (∀ i ∉ (q m).X ω, z i = none)
  · rw [if_pos ⟨a, b⟩, if_pos a, if_pos b]; rfl
  · rw [if_neg fun h => b h.2, if_neg b]
  · rw [if_neg fun h => a h.1, if_neg a, if_pos b, mul_zero]
  · rw [if_neg fun h => b h.2, if_neg b]
lemma nn_progω (h0 : ∀ m ω, 0 ≤ (q m).μ ω) (v : Ω → Ix C cl Y M → ℂ) :
    nn (progω q v) = ∑ c, ∑ m, ∑ ω, (q m).μ ω * nn fun D => v ω (c, D, m) := by
  rw [nn_split]
  refine sum_congr rfl fun c _ => ?_
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => sum_congr rfl fun ω _ => ?_
  rw [← nn_putf ((q m).X ω) ((q m).y ω), mul_sum, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  simp only [progω, prog_eq]
  split_ifs
  · simp only [nn, norm_mul, mul_pow, mul_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (h0 m ω)]
  · simp [nn]
def Emp (ω : Ω) (x : Ix C cl Y M) : Prop := ∀ i ∈ (q x.2.2).X ω, x.2.1 i = none
/-- Pl, on the draws and states in E -/
def pl (E : Ω → Ix C cl Y M → Prop) (u : Ix C cl Y M → ℂ) : Ix C cl Y (M × Ω × DB cl Y) → ℂ :=
  progω q fun ω => ctl (fun _ m => (q m).X ω) *ᵥ cut (Emp q ω) (cut (E ω) u)
def amp (m : M) (ω : Ω) (z : DB cl Y) : ℂ := if ∀ i ∉ (q m).X ω, z i = none then (√((q m).μ ω) : ℝ) * plus ((q m).X ω) z else 0
lemma pl_eq (E) (u : Ix C cl Y M → ℂ) (c D m ω z) : pl q E u (c, D, m, ω, z) =
    amp q m ω z * putf ((q m).X ω) ((q m).y ω) (fun _ => none) (fun D => cut (E ω) u (c, D, m)) D := by
  simp only [pl, progω, prog_eq, amp, putf, ctl_apply]
  split_ifs
  · have := swS_none ((q m).X ω) (fun D => cut (E ω) u (c, D, m)) (mix ((q m).X ω) z D)
    rw [mul_assoc]; congr 1
    refine this.trans ?_
    congr 1
    · exact prod_congr rfl fun i hi => by simp [mix, hi]
    · congr 3; funext i; by_cases e : i ∈ (q m).X ω <;> simp [mix, e]
  all_goals simp
lemma nn_pl (h0 : ∀ m ω, 0 ≤ (q m).μ ω) (E) (u : Ix C cl Y M → ℂ) :
    nn (pl q E u) = ∑ x, ‖u x‖ ^ 2 * (q x.2.2).pr fun ω => Emp q ω x ∧ E ω x := by
  rw [pl, nn_progω q h0]
  have : ∀ c m ω (w : Ix C cl Y M → ℂ), (nn fun D => (ctl (fun _ m => (q m).X ω) *ᵥ w) (c, D, m)) = nn fun D => w (c, D, m) :=
    fun c m ω w => by simp only [ctl_apply]; exact nn_swS _ _
  simp only [this]
  simp only [Fintype.sum_prod_type, Req.pr, mul_sum, nn, cut]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm (s := (univ : Finset (DB cl Y)))]
  refine sum_congr rfl fun m _ => sum_comm.trans (sum_congr rfl fun D _ => sum_congr rfl fun ω _ => ?_)
  by_cases Emp q ω (c, D, m) <;> by_cases E ω (c, D, m) <;> simp [*, mul_comm]
lemma pl_le (h0 : ∀ m ω, 0 ≤ (q m).μ ω) {E} {u : Ix C cl Y M → ℂ} {δ : ℝ}
    (h : ∀ x, u x ≠ 0 → (q x.2.2).pr (fun ω => Emp q ω x ∧ E ω x) ≤ δ) : nn (pl q E u) ≤ δ * nn u := by
  rw [nn_pl q h0, nn, mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases z : u x = 0
  · simp [z]
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (h x z) (by positivity)
lemma pl_ne {E} {u : Ix C cl Y M → ℂ} {c D m ω z} (h : pl q E u (c, D, m, ω, z) ≠ 0) :
    ∃ D0, D = (q m).put ω D0 ∧ Emp q ω (c, D0, m) ∧ E ω (c, D0, m) ∧ u (c, D0, m) ≠ 0 := by
  rw [pl_eq, putf] at h
  have := (mul_ne_zero_iff.1 h).2
  split_ifs at this with a
  · refine ⟨_, funext fun i => ?_, fun i hi => ?_, cut_ne this⟩
    · by_cases e : i ∈ (q m).X ω <;> simp [Req.put, mix, e, a]
    · simp [mix, hi]
  · exact absurd rfl this
lemma cut_pl (E) (E' : Ix C cl Y (M × Ω × DB cl Y) → Prop) (G : Ω → Ix C cl Y M → Prop)
    (h : ∀ c D m ω z, Emp q ω (c, D, m) → (E' (c, (q m).put ω D, m, ω, z) ↔ G ω (c, D, m))) (u : Ix C cl Y M → ℂ) :
    cut E' (pl q E u) = pl q (fun ω x => G ω x ∧ E ω x) u := by
  funext ⟨c, D, m, ω, z⟩
  simp only [cut, pl_eq, putf]
  by_cases a : ∀ i ∈ (q m).X ω, D i = some ((q m).y ω i)
  · have e : (q m).put ω (mix ((q m).X ω) (fun _ => none) D) = D := funext fun i => by
      by_cases e : i ∈ (q m).X ω <;> simp [Req.put, mix, e, a]
    have := h c (mix ((q m).X ω) (fun _ => none) D) m ω z fun i hi => by simp [mix, hi]
    rw [e] at this
    simp only [this, if_pos a]
    by_cases G ω (c, mix ((q m).X ω) (fun _ => none) D, m) <;> simp [*]
  · simp [if_neg a]
lemma pl_split (E G : Ω → Ix C cl Y M → Prop) (u : Ix C cl Y M → ℂ) :
    pl q E u = pl q (fun ω x => G ω x ∧ E ω x) u + pl q (fun ω x => ¬ G ω x ∧ E ω x) u := by
  funext ⟨c, D, m, ω, z⟩
  simp only [cut, pl_eq, putf, Pi.add_apply]
  by_cases G ω (c, mix ((q m).X ω) (fun _ => none) D, m) <;> simp [*]
lemma pl_cut (E) (G : Ix C cl Y M → Prop) (u : Ix C cl Y M → ℂ) : pl q E (cut G u) = pl q (fun ω x => E ω x ∧ G x) u := by
  simp only [pl, cut_cut]
lemma pl_congr {E G} {u : Ix C cl Y M → ℂ} (h : ∀ ω x, u x ≠ 0 → Emp q ω x → (E ω x ↔ G ω x)) : pl q E u = pl q G u := by
  simp only [pl, cut_cut]; congr 1; funext ω; congr 1
  exact cut_congr fun x z => and_congr_right (h ω x z)
/-- swaps that avoid the programmed cells -/
lemma ctl_pl (S : C → M → Finset ι) (S' : C → M × Ω × DB cl Y → Finset ι) (E : Ω → C → M → Prop)
    (h : ∀ c m ω z, E ω c m → S' c (m, ω, z) = S c m ∧ Disjoint (S c m) ((q m).X ω)) (u : Ix C cl Y M → ℂ) :
    ctl S' *ᵥ pl q (fun ω x => E ω x.1 x.2.2) u = pl q (fun ω x => E ω x.1 x.2.2) (ctl S *ᵥ u) := by
  funext ⟨c, D, m, ω, z⟩
  simp only [ctl_apply, pl_eq, cut]
  by_cases e : E ω c m
  · simp only [e, if_true, (h c m ω z e).1]
    rw [← putf_swS (h c m ω z e).2]
    simp only [mulVec, dotProduct, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  · simp [e, putf, mulVec, dotProduct]
lemma hat_scalar {M : Type} [Fintype M] (W : F → Prop) (v : Ix C cl Y M → ℂ) (c' D m) : (π.hat (Pic.dg fun _ => W) *ᵥ v) (c', D, m) =
    ∑ c, π.hat (Pic.dg fun _ : Unit => W) (c', D, ()) (c, D, ()) * v (c, D, m) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_eq_single D (fun D' _ n => by simp [Pic.hat, n.symm]) (by simp),
    sum_eq_single m (fun m' _ n => by simp [Pic.hat, Pic.dg, diagonal_apply_ne _ n.symm]) (by simp)]
  simp [Pic.hat, Pic.dg]
lemma hat_pl {W : F → Prop} {J S} (rd : π.Reads (Pic.dg fun _ : Unit => W) (fun _ => J) (fun _ => S) (fun _ => J) fun _ => S)
    (u : Ix C cl Y M → ℂ) :
    π.hat (Pic.dg fun _ => W) *ᵥ pl q (fun ω x => ∀ p ∈ π.Bp J x.1 ∪ S, cl p ∉ (q x.2.2).X ω) u =
      pl q (fun ω x => ∀ p ∈ π.Bp J x.1 ∪ S, cl p ∉ (q x.2.2).X ω) (π.hat (Pic.dg fun _ => W) *ᵥ u) := by
  funext ⟨c', D, m, ω, z⟩
  simp only [hat_scalar, pl_eq, putf, cut]
  split_ifs with a b
  · rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    have lc : (∀ p ∈ π.Bp J c ∪ S, cl p ∉ (q m).X ω) → π.hat (Pic.dg fun _ : Unit => W) (c', D, ()) (c, D, ()) =
        π.hat (Pic.dg fun _ : Unit => W) (c', mix ((q m).X ω) (fun _ => none) D, ()) (c, mix ((q m).X ω) (fun _ => none) D, ()) :=
      fun h => π.hat_local rd c' c () () fun p hp => by simp [tab, mix, h p hp]
    split_ifs with d
    · rw [lc d]; ring
    · have : π.hat (Pic.dg fun _ : Unit => W) (c', mix ((q m).X ω) (fun _ => none) D, ())
          (c, mix ((q m).X ω) (fun _ => none) D, ()) = 0 := by_contra fun x => d (π.Bp_eq _ _ _ (π.hat_ne rd x).2.1 ▸ b)
      simp [this]
  · rw [mul_zero]
    refine sum_eq_zero fun c _ => ?_
    split_ifs with d
    · have : π.hat (Pic.dg fun _ : Unit => W) (c', D, ()) (c, D, ()) = 0 :=
        by_contra fun x => b (π.Bp_eq _ _ _ (π.hat_ne rd x).2.1 ▸ d)
      rw [this, zero_mul]
    · simp
  · simp
lemma Req.pr_mono (r : Req cl Y L Ω) (h0 : ∀ ω, 0 ≤ r.μ ω) {E G : Ω → Prop} (h : ∀ ω, E ω → G ω) : r.pr E ≤ r.pr G :=
  sum_le_sum fun ω _ => by
    have := h0 ω
    split_ifs with a b
    exacts [le_rfl, absurd (h ω a) b, this, le_rfl]
lemma Req.pr_disj (r : Req cl Y L Ω) (h0 : ∀ ω, 0 ≤ r.μ ω) {E : T → Ω → Prop} {G : Ω → Prop} (h : ∀ t ω, E t ω → G ω)
    (d : ∀ t t' ω, E t ω → E t' ω → t = t') : ∑ t, r.pr (E t) ≤ r.pr G := by
  unfold Req.pr
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  by_cases c : ∃ t, E t ω
  · obtain ⟨t, c⟩ := c
    rw [sum_eq_single t (fun t' _ n => if_neg fun c' => n (d _ _ _ c' c)) (by simp), if_pos c, if_pos (h _ _ c)]
  · rw [sum_eq_zero fun t _ => if_neg fun c' => c ⟨t, c'⟩]
    split_ifs; exacts [h0 _, le_rfl]
lemma Req.pr_hit (r : Req cl Y L Ω) (h0 : ∀ ω, 0 ≤ r.μ ω) (hit : ∀ i, r.pr (fun ω => i ∈ r.X ω) ≤ η) (S : Finset ι) :
    r.pr (fun ω => ∃ i ∈ S, i ∈ r.X ω) ≤ #S * η := by
  refine le_trans ?_ ((sum_le_card_nsmul S _ η fun i _ => hit i).trans_eq (nsmul_eq_mul _ _))
  unfold Req.pr
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  have k : ∀ i ∈ S, 0 ≤ if i ∈ r.X ω then r.μ ω else 0 := fun i _ => by split_ifs; exacts [h0 ω, le_rfl]
  split_ifs with a
  · obtain ⟨i, hi, a⟩ := a
    exact le_trans (le_of_eq (if_pos a).symm) (by convert single_le_sum k hi)
  · exact sum_nonneg fun i _ => by split_ifs; exacts [h0 ω, le_rfl]
namespace Ana
variable {A : Ana π cl L T n ε η η2} {log : M → L} {χ : Ix C cl Y M → ℂ} {j k : ℕ} {a b : ℝ}
abbrev nlog : M × Ω × DB cl Y → L := fun x => (q x.1).nl x.2.1
variable {q}
lemma comp_pl (ok : ∀ m, A.OK (log m) (q m) k) (fil : ∀ x, χ x ≠ 0 → π.Fil (A.o log) x) :
    π.comp (A.o (nlog q)) *ᵥ pl q (fun _ _ => True) χ = progω q fun ω => π.comp (A.o log) *ᵥ cut (Emp q ω) χ := by
  funext ⟨c, D, m, ω, z⟩
  have e : π.free cl (A.out ((q m).nl ω)) c = π.free cl (A.out (log m)) c \ (q m).X ω := by
    ext i; simp only [(ok m).out, π.mem_free, mem_sdiff, mem_union, not_or]; tauto
  simp only [Pic.comp, ctl_apply, pl, progω, prog_eq, cut_true, e]
  split_ifs
  swap; · simp [mulVec, dotProduct]
  have w : swS (π.free cl (A.out (log m)) c) *ᵥ (fun D => cut (Emp q ω) χ (c, D, m)) =
      swS (π.free cl (A.out (log m)) c \ (q m).X ω) *ᵥ (swS ((q m).X ω) *ᵥ fun D => cut (Emp q ω) χ (c, D, m)) := by
    by_cases x : ∀ D, cut (Emp q ω) χ (c, D, m) = 0
    · simp only [x]; funext D; simp [mulVec, dotProduct]
    push Not at x; obtain ⟨D, x⟩ := x
    have : (q m).X ω ⊆ π.free cl (A.out (log m)) c := fun i hi => by_contra fun n => fil _ (cut_ne x).2 i n ((cut_ne x).1 i hi)
    rw [mulVec_mulVec, swS_mul, symmDiff_comm, disjoint_sdiff.symmDiff_eq_sup, sup_eq_union, union_sdiff_of_subset this]
  have := congrFun (putf_swS (S := π.free cl (A.out (log m)) c \ (q m).X ω) sdiff_disjoint ((q m).y ω) z
    (swS ((q m).X ω) *ᵥ fun D => cut (Emp q ω) χ (c, D, m))) D
  rw [← w] at this
  refine Eq.trans ?_ (congrArg _ this)
  generalize putf ((q m).X ω) ((q m).y ω) z _ = w
  simp only [mulVec, dotProduct, mul_sum]; exact sum_congr rfl fun _ _ => by ring
lemma OK.pr_le {l} {r : Req cl Y L Ω} (ok : A.OK l r k) (E) : r.pr E ≤ 1 :=
  (r.pr_mono ok.nonneg fun _ _ => trivial).trans_eq (by simp [Req.pr, ok.total])
lemma nn_prog (ok : ∀ m, A.OK (log m) (q m) k) (v : Ix C cl Y M → ℂ) : nn (prog q v) = nn v := by
  rw [show prog q v = progω q fun _ => v from rfl, nn_progω q fun m => (ok m).nonneg, nn_split]
  simp only [← sum_mul, (ok _).total, one_mul]
lemma Inv.near (h : A.Inv log j a b χ) (ok : ∀ m, A.OK (log m) (q m) k) (hn : j ≤ n) (η0 : 0 ≤ η) :
    nn (prog q (π.comp (A.o log) *ᵥ χ) - π.comp (A.o (nlog q)) *ᵥ pl q (fun _ _ => True) χ) ≤ n * η := by
  have : prog q (π.comp (A.o log) *ᵥ χ) - π.comp (A.o (nlog q)) *ᵥ pl q (fun _ _ => True) χ =
      progω q fun ω => π.comp (A.o log) *ᵥ cut (fun x => ¬ Emp q ω x) χ := by
    rw [comp_pl ok h.real.fil]
    funext ⟨c, D, m, ω, z⟩
    simp only [eq_sub_of_add_eq' (cut_add_not _ χ), mulVec_sub, progω, prog, Pi.sub_apply]
    split_ifs <;> ring
  rw [this, nn_progω q fun m => (ok m).nonneg]
  have e : ∀ c m (w : Ix C cl Y M → ℂ), (nn fun D => (π.comp (A.o log) *ᵥ w) (c, D, m)) = nn fun D => w (c, D, m) :=
    fun c m w => by simp only [Pic.comp, ctl_apply]; exact nn_swS _ _
  simp only [e]
  refine le_trans ?_ (mul_le_of_le_one_right (by positivity) h.norm)
  rw [nn_split, mul_sum]
  refine sum_le_sum fun c _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun m _ => ?_
  simp only [nn, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun D _ => ?_
  by_cases z : χ (c, D, m) = 0
  · simp [cut, z]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (((q m).pr_mono (ok m).nonneg (E := fun ω => ¬ Emp q ω (c, D, m))
    fun ω x => ?_).trans (((q m).pr_hit (ok m).nonneg (ok m).hit (dom A.app D)).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((h.sup _ z).2.1.trans hn)) η0))) (by positivity))
  · rw [Req.pr, sum_mul]; refine sum_congr rfl fun ω _ => ?_
    unfold cut; split_ifs <;> simp
  · simp only [Emp, not_forall] at x
    obtain ⟨i, hi, x⟩ := x
    exact ⟨i, mem_filter.2 ⟨mem_univ _, fun e => (ok m).app ω (e ▸ hi), x⟩, hi⟩
lemma W_reads (log : M → L) (x : ι × T) : π.Reads (A.Wm (M := M) x) (fun _ => A.J x.1 x.2) (fun _ => univ.filter (cl · = x.1))
    (fun _ => A.J x.1 x.2) fun _ => univ.filter (cl · = x.1) := π.dg_reads fun m f g p q t => by
  have : cellOf cl (π.r (f + g)) x.1 = cellOf cl (π.r f) x.1 := funext fun p => by simp [cellOf, q p.1 (by simp [p.2])]
  unfold W; rw [this]; exact A.Bad_inv _ _ _ _ _ p t
lemma W_weight (out : Finset ι) (x : ι × T) : π.weight cl out (A.J x.1 x.2) (univ.filter (cl · = x.1)) ≤ π.iota * A.u + 1 :=
  add_le_add (Nat.mul_le_mul_left _ (A.J_card _ _)) ((card_le_card (t := {x.1}) fun i hi => by
    obtain ⟨p, hp, e⟩ := mem_image.1 (mem_sdiff.1 hi).1
    rw [← e, (mem_filter.1 hp).2]; simp).trans (by simp))
lemma cW_pl (ok : ∀ m, A.OK (log m) (q m) k) (x : ι × T) (u : Ix C cl Y M → ℂ) :
    A.cW (nlog q) x (pl q (fun ω y => ∀ p ∈ π.Bp (A.J x.1 x.2) y.1 ∪ univ.filter (cl · = x.1), cl p ∉ (q y.2.2).X ω) u) =
      pl q (fun ω y => ∀ p ∈ π.Bp (A.J x.1 x.2) y.1 ∪ univ.filter (cl · = x.1), cl p ∉ (q y.2.2).X ω) (A.cW log x u) := by
  have c := ctl_pl q (fun c m => π.K cl (A.o log m) (A.J x.1 x.2) (univ.filter (cl · = x.1)) c)
    (fun c m => π.K cl (A.o (nlog q) m) (A.J x.1 x.2) (univ.filter (cl · = x.1)) c)
    (fun ω c m => ∀ p ∈ π.Bp (A.J x.1 x.2) c ∪ univ.filter (cl · = x.1), cl p ∉ (q m).X ω) fun c m ω z h => ⟨by
      ext i
      simp only [π.mem_K, π.mem_free, o, (ok m).out, mem_union (s := A.out _), not_or]
      exact and_congr_left fun ⟨p, hp, e⟩ => by simp [← e, h p hp], disjoint_left.2 fun i hi => by
      obtain ⟨-, p, hp, rfl⟩ := π.mem_K.1 hi
      exact h p hp⟩
  rw [cW, cW, π.cmp_eq (W_reads (nlog q) x) fun f m' m z => by rw [Pic.dg_ne z], π.cmp_eq (W_reads log x) fun f m' m z => by rw [Pic.dg_ne z]]
  simp only [Pic.lam, Wm]
  rw [c, hat_pl q (W_reads (fun _ : Unit => A.l0) x), c]
lemma Inv.cnt (h : A.Inv log j a b χ) (hj : j ≤ n) : ∑ x : ι × T, nn (cut (fun y => A.Pb log x y.2.2 y.2.1) χ) ≤ n :=
  (cut_sum' (b := n) Prod.fst (fun y => dom A.app y.2.1) fun y z => ⟨(h.sup y z).2.1.trans hj, fun x k => mem_filter.2 ⟨mem_univ _,
    fun e => k.1 (by rw [e]; exact (h.sup y z).2.2), k.2.1⟩, fun x x' k k' e => Prod.ext e (by rw [← k.2.2, ← k'.2.2, e])⟩).trans
    (mul_le_of_le_one_right (by positivity) h.norm)
lemma Inv.sim_psi (h : A.Inv log j a b χ) (ok : ∀ m, A.OK (log m) (q m) k) (hn : j ≤ n) (room : n + A.u ≤ π.n0) (η0 : 0 ≤ η) :
    A.Psi (nlog q) (pl q (fun _ _ => True) χ) ≤ a + √(n * (π.iota * A.u + 1 : ℕ) * η) + 2 * √(n * k * η) := by
  have h0 := fun m => (ok m).nonneg
  let P : ι × T → Ix C cl Y M → Prop := fun x y => A.Pb log x y.2.2 y.2.1
  let P' : ι × T → Ω → Ix C cl Y M → Prop := fun x ω y => A.Pb (nlog q) x (y.2.2, ω, fun _ => none) ((q y.2.2).put ω y.2.1)
  let V : ι × T → Ω → Ix C cl Y M → Prop := fun x ω y => ∀ p ∈ π.Bp (A.J x.1 x.2) y.1 ∪ univ.filter (cl · = x.1), cl p ∉ (q y.2.2).X ω
  have e : ∀ x, cut (fun y => A.Pb (nlog q) x y.2.2 y.2.1) (pl q (fun _ _ => True) χ) =
      pl q (V x) (cut (P x) χ) + pl q (fun ω y => ¬ V x ω y) (cut (P x) χ) +
        (pl q (fun ω y => ¬ P x y ∧ P' x ω y) χ - pl q (fun ω y => ¬ P' x ω y ∧ P x y) χ) := fun x => by
    have a1 := pl_split q (fun _ _ => True) (V x) (cut (P x) χ)
    have a2 := pl_split q (P' x) (fun _ y => P x y) χ
    have a3 := pl_split q (fun _ y => P x y) (P' x) χ
    simp only [and_true] at a1
    rw [cut_pl q _ _ (P' x) fun _ _ _ _ _ _ => Iff.rfl, ← a1, pl_cut]
    simp only [and_true, true_and]
    rw [a2, a3]; simp only [and_comm (a := P x _)]; abel
  have u1 : nf (fun x => A.cW (nlog q) x (pl q (V x) (cut (P x) χ))) ≤ a := le_trans (nf_le fun x => by
    rw [cW_pl ok]; exact (pl_le q h0 fun y _ => (ok _).pr_le _).trans_eq (one_mul _)) h.psi
  have u2 : nf (fun x => A.cW (nlog q) x (pl q (fun ω y => ¬ V x ω y) (cut (P x) χ))) ≤ √(n * (π.iota * A.u + 1 : ℕ) * η) := by
    refine Real.sqrt_le_sqrt ((sum_le_sum fun x _ => (A.cW_le _ x _).trans (pl_le q h0 (δ := (π.iota * A.u + 1 : ℕ) * η)
      fun y z => ?_)).trans ?_)
    · have s := h.sup y (cut_ne z).2
      have := A.J_card x.1 x.2
      refine ((q _).pr_mono (h0 _) fun ω c => ?_).trans (((q _).pr_hit (h0 _) (ok _).hit
        (π.K cl (A.out (log y.2.2)) (A.J x.1 x.2) (univ.filter (cl · = x.1)) y.1)).trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 ((Pic.K_card s.1 (by omega) fun _ _ _ => rfl).trans (W_weight _ x))) η0))
      obtain ⟨c1, c2⟩ := c
      simp only [V, not_forall, not_not] at c2
      obtain ⟨p, hp, c2⟩ := c2
      exact ⟨_, π.mem_K.2 ⟨by_contra fun n => h.real.fil y (cut_ne z).2 _ n (c1 _ c2), p, hp, rfl⟩, c2⟩
    · rw [← mul_sum, mul_assoc (n : ℝ), mul_comm (n : ℝ)]; exact mul_le_mul_of_nonneg_left (h.cnt hn) (by positivity)
  have key : ∀ G : ι × T → Ω → Ix C cl Y M → Prop, (∀ x ω y, Emp q ω y → G x ω y → x.1 ∉ A.out (log y.2.2) ∧ y.2.1 x.1 ≠ none ∧
      x.1 ∉ (q y.2.2).X ω ∧ A.tr x.1 ((q y.2.2).put ω y.2.1) ≠ A.tr x.1 y.2.1) →
      (∀ ξ t t' ω y, G (ξ, t) ω y → G (ξ, t') ω y → t = t') → nf (fun x => pl q (G x) χ) ≤ √(n * k * η) := fun G g1 g2 => by
    refine Real.sqrt_le_sqrt (le_trans ?_ (mul_le_of_le_one_right (by positivity) h.norm))
    simp only [nn_pl q h0]
    rw [sum_comm, nn, mul_sum]
    refine sum_le_sum fun y _ => ?_
    by_cases z : χ y = 0
    · simp [z]
    rw [← mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Fintype.sum_prod_type, ← sum_subset (subset_univ (dom A.app y.2.1)) fun ξ _ n => sum_eq_zero fun t _ => by
      unfold Req.pr
      refine sum_eq_zero fun ω _ => ?_
      rw [if_neg]
      exact fun c => n (mem_filter.2 ⟨mem_univ _, fun e => (g1 _ _ _ c.1 c.2).1 (by
        rw [show ξ = A.app from e]; exact (h.sup y z).2.2), (g1 _ _ _ c.1 c.2).2.1⟩)]
    refine (sum_le_card_nsmul _ _ (k * η) fun ξ _ => le_trans ?_ ((ok y.2.2).tr y.2.1 ξ)).trans ?_
    · exact (q _).pr_disj (h0 _) (fun t ω c => ⟨c.1, (g1 _ _ _ c.1 c.2).2.2⟩) fun t t' ω c c' => g2 _ _ _ _ _ c.2 c'.2
    · rw [nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((h.sup y z).2.1.trans hn)) (by positivity)
  have u3 := key (fun x ω y => ¬ P x y ∧ P' x ω y) (fun x ω y _ ⟨c, d1, d2, d3⟩ => by
    simp only [nlog, (ok _).out, mem_union, not_or] at d1
    simp only [Req.put, if_neg d1.2] at d2
    exact ⟨d1.1, d2, d1.2, fun e => c ⟨d1.1, d2, e ▸ d3⟩⟩) fun _ _ _ _ _ c c' => c.2.2.2.symm.trans c'.2.2.2
  have u4 := key (fun x ω y => ¬ P' x ω y ∧ P x y) (fun x ω y em ⟨c, d1, d2, d3⟩ => by
    have nx : x.1 ∉ (q y.2.2).X ω := fun m => d2 (em _ m)
    refine ⟨d1, d2, nx, fun e => c ⟨?_, ?_, e.trans d3⟩⟩
    · simp only [nlog, (ok _).out, mem_union, not_or]; exact ⟨d1, nx⟩
    · simpa only [Req.put, if_neg nx] using d2) fun _ _ _ _ _ c c' => c.2.2.2.symm.trans c'.2.2.2
  have u5 := (nf_le fun x => A.cW_le (nlog q) x _).trans ((nf_sub _ _).trans (add_le_add u3 u4))
  refine le_trans (le_of_eq ?_) ((nf_add _ _).trans ((add_le_add ((nf_add _ _).trans (add_le_add u1 u2)) u5).trans_eq (by ring)))
  unfold Psi; congr 1; funext x
  rw [e]; simp only [cW, Pic.cmp, mulVec_add]
lemma real_pl (re : π.Real (A.o log) χ) (ok : ∀ m, A.OK (log m) (q m) k) : π.Real (A.o (nlog q)) (pl q (fun _ _ => True) χ) := by
  rintro ⟨c, D, m, ω, z⟩ x i
  rw [comp_pl ok re.fil, progω, prog_eq] at x
  split_ifs at x
  swap; · exact absurd rfl x
  replace x := (mul_ne_zero_iff.1 x).2
  unfold putf at x
  split_ifs at x with c1
  swap; · exact absurd rfl x
  by_cases hi : i ∈ (q m).X ω
  · simp [show D i = _ from c1 i hi]
  rw [Pic.comp, (ctl_erase' _ (fun _ m => (q m).X ω) _).2] at x
  obtain ⟨y, p, x⟩ := mulVec_ne x
  rw [← cut_mulVec (E' := Emp q ω) fun y y' p _ => by
    obtain ⟨-, e2, e3⟩ := ctl_ne p
    simp only [Emp, ← e2]
    exact forall₂_congr fun i hi => by rw [e3 i fun m => (mem_sdiff.1 m).2 hi]] at x
  replace x := (cut_ne x).2
  rw [← ctl_self (fun c m => π.free cl (A.o log m) c ∩ (q m).X ω) (ctl _ *ᵥ χ), ← (ctl_erase' _ _ χ).2] at x
  obtain ⟨y', p', x⟩ := mulVec_ne x
  obtain ⟨-, e2, e3⟩ := ctl_ne p
  have := e3 i fun m => hi (mem_inter.1 m).2
  simp only [mix, if_neg hi] at this
  show D i ≠ none
  rw [this, (ctl_ne p').2.2 i fun m => hi (by have := (mem_inter.1 m).2; rwa [← e2] at this)]
  exact re y' x i
theorem Inv.sim (h : A.Inv log j a b χ) (ok : ∀ m, A.OK (log m) (q m) k) (hn : j + k ≤ n) (room : n + A.u ≤ π.n0)
    (η0 : 0 ≤ η) (η20 : 0 ≤ η2) : A.Inv (nlog q) (j + k) (a + √(n * (π.iota * A.u + 1 : ℕ) * η) + 2 * √(n * k * η))
      (b + √(k * η2)) (pl q (fun _ _ => True) χ) := by
  have h0 := fun m => (ok m).nonneg
  refine ⟨real_pl h.real ok, ?_, ((pl_le q h0 fun y _ => (ok _).pr_le _).trans_eq (one_mul _)).trans h.norm, h.sim_psi ok (by omega) room η0, ?_⟩
  · rintro ⟨c, D, m, ω, z⟩ x
    obtain ⟨D0, rfl, -, -, x⟩ := pl_ne q x
    have s := h.sup _ x
    refine ⟨π.uses_mono _ _ _ (Nat.le_add_right _ _) s.1, (card_le_card (t := dom A.app D0 ∪ (q m).X ω) fun i hi => ?_).trans
      ((card_union_le _ _).trans (add_le_add s.2.1 ((ok m).card ω))), by rw [nlog, (ok m).out]; exact mem_union_left _ s.2.2⟩
    by_cases e : i ∈ (q m).X ω
    · exact mem_union_right _ e
    · exact mem_union_left _ (mem_filter.2 (by simpa only [Req.put, if_neg e] using mem_filter.1 hi))
  · rw [cut_pl q _ _ (fun ω y => A.Unc ((q y.2.2).nl ω) ((q y.2.2).put ω y.2.1)) fun _ _ _ _ _ _ => Iff.rfl,
      pl_split q _ fun _ y => A.Unc (log y.2.2) y.2.1]
    refine (nr_add _ _).trans (add_le_add (le_trans (nr_le ?_) h.unc) (Real.sqrt_le_sqrt ?_))
    · simp only [and_comm (a := A.Unc (log _) _)]
      rw [← pl_cut]; exact (pl_le q h0 fun y _ => (ok _).pr_le _).trans_eq (one_mul _)
    · refine (pl_le q h0 fun y z => ((q _).pr_mono (h0 _) fun ω c => ⟨c.1, c.2.1, c.2.2.1⟩).trans ((ok _).unc y.2.1
        (by have := (h.sup y z).2.1; omega) fun i hi => h.real.fil y z i fun m => (π.mem_free.1 m).1 hi)).trans
        (mul_le_of_le_one_right (by positivity) h.norm)
end Ana
end QueryPcd
