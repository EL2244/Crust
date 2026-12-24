import LatticeFold.Forking
import LatticeFold.Sequences
/-! Steps (i) to (iv) of the extraction theorem, under one key. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets
variable {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ}
namespace Run
variable {A : Type} [Fintype A] (𝔯 : Run 𝕊 μ0 ε A)

/-- World 1 minus world 0. -/
def _root_.LatticeFold.rise {F X Lb : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Fintype X]
    (V : Lb → X → Prop) (g : Game ℂ F X Lb) : ℝ := world1 V g 1 - world0 V g 1
/-- The weight of f-measured accepted states under the effects T. -/
def seen {L : Type} [Fintype L] (f : 𝔯.Bs → L) (T : L → 𝔯.X →ₗ[ℂ] 𝔯.X) : ℝ :=
  ∑ l, ev (T l) ((𝔯.diag fun _ b => 𝔯.good b ∧ f b = l) (𝔯.start 1))
theorem diag_zero {p : 𝕊.O × 𝕊.Ω → 𝔯.Bs → Prop} (h : ∀ s b, ¬ p s b) : 𝔯.diag p = 0 :=
  (𝔯.diag_congr fun s b => iff_false_intro (h s b)).trans 𝔯.diag_false
theorem diag_diag (p q) (x : 𝔯.X) : 𝔯.diag p (𝔯.diag q x) = 𝔯.diag (fun s b => p s b ∧ q s b) x := by
  rw [← 𝔯.diag_mul]; rfl
theorem diag_orth {ι : Type} {p : ι → 𝕊.O × 𝕊.Ω → 𝔯.Bs → Prop} (h : ∀ i j s b, p i s b → p j s b → i = j) :
    Orth fun i => 𝔯.diag (p i) :=
  ⟨fun _ => 𝔯.diag_proj _, fun i j ne => by rw [𝔯.diag_mul]; exact 𝔯.diag_zero fun s b k => ne (h i j s b k.1 k.2)⟩
theorem holds_orth : Orth 𝔯.holds := 𝔯.diag_orth fun _ _ _ _ x y => x.2.symm.trans y.2
theorem start_one : 𝔯.start 1 = 𝔯.anc 𝔯.𝒜.φ := LinearMap.toSpanSingleton_apply_one _ _ _
theorem anc_ev (T : 𝔯.S0 →ₗ[ℂ] 𝔯.S0) (u : 𝔯.S0) : ev (blk fun _ => T : 𝔯.X →ₗ[ℂ] 𝔯.X) (𝔯.anc u) = ev T u := by
  have e : (blk fun _ => T : 𝔯.X →ₗ[ℂ] 𝔯.X) (𝔯.anc u) = 𝔯.anc (T u) := by
    ext1 n; simp only [anc, blk_ap, col_ap, LinearMap.smul_apply, Module.End.one_apply, map_smul]
  rw [ev, ev, e, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, 𝔯.anc_iso, Module.End.one_apply]
theorem diag_start (p : 𝔯.Bs → Prop) : (𝔯.diag fun _ => p) (𝔯.start 1) = 𝔯.anc (pj p 𝔯.𝒜.φ) := by
  rw [start_one, ← LinearMap.comp_apply, 𝔯.diag_anc]; rfl
theorem seen_congr {L L' : Type} [Fintype L] [Fintype L'] {f : 𝔯.Bs → L} {f' : 𝔯.Bs → L'} {T T'}
    (h : ∀ b b', 𝔯.good b → 𝔯.good b' → (f b = f b' ↔ f' b = f' b')) (k : ∀ b, T (f b) = T' (f' b)) :
    𝔯.seen f T = 𝔯.seen f' T' := by
  have z : ∀ {L : Type} (f : 𝔯.Bs → L) (T : 𝔯.X →ₗ[ℂ] 𝔯.X) l,
      ev T ((𝔯.diag fun _ b => 𝔯.good b ∧ f b = l) (𝔯.start 1)) ≠ 0 → ∃ b, 𝔯.good b ∧ f b = l := fun f T l ne => by
    by_contra c
    rw [𝔯.diag_zero fun _ b k => c ⟨b, k⟩, LinearMap.zero_apply, ev_zero'] at ne
    exact ne rfl
  refine sum_classes (fun l => z f _ l) (fun l => z f' _ l) h fun b g => ?_
  rw [k, 𝔯.diag_congr fun _ b' => and_congr_right fun g' => h b' b g' g]
/-- Reading cells of the table changes nothing for effects that are diagonal in the table. -/
theorem seen_tab {L V : Type} [Fintype L] [Fintype V] (f : 𝔯.Bs → L) (t : L → (𝕊.Pt → 𝕊.Val) → V) (T : L → 𝔯.X →ₗ[ℂ] 𝔯.X)
    (c : ∀ l v, (𝔯.diag fun _ b => t l b.2 = v) * T l = T l * 𝔯.diag fun _ b => t l b.2 = v) :
    𝔯.seen f T = 𝔯.seen (fun b => (f b, t (f b) b.2)) fun l => T l.1 := by
  rw [seen, seen, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  rw [ev_split (fun v => 𝔯.diag_proj _) (by
    rw [𝔯.diag_sum _ fun _ _ _ _ _ _ x y => x.symm.trans y, ← 𝔯.diag_true]
    exact 𝔯.diag_congr fun _ b => by simp) (c l)]
  refine sum_congr rfl fun v _ => ?_
  rw [diag_diag, 𝔯.diag_congr (q := fun _ b => 𝔯.good b ∧ (f b, t (f b) b.2) = (l, v)) fun _ b => by
    rw [Prod.mk.injEq]; constructor
    · rintro ⟨a, g, rfl⟩; exact ⟨g, rfl, a⟩
    · rintro ⟨g, rfl, a⟩; exact ⟨a, g, rfl⟩]
theorem game_worlds {L Lb Y : Type} [Fintype L] [Fintype Y] (f : 𝔯.Bs → L) (lab : L → Lb) (h : 𝔯.Bs → Y) (T)
    {V : Lb → Y → Prop} (hV : ∀ b, 𝔯.good b → V (lab (f b)) (h b)) :
    world0 V (𝔯.game f lab h T) 1 = 𝔯.seen f T ∧
      world1 V (𝔯.game f lab h T) 1 = 𝔯.seen (fun b => (f b, h b)) fun l => T l.1 := by
  constructor
  · refine sum_congr rfl fun l _ => congrArg (ev (T l)) ?_
    show ∑ m ∈ univ.filter (V (lab l)), (1 : ℂ) • (𝔯.diag fun _ b => h b = m)
      ((𝔯.diag fun _ b => 𝔯.good b ∧ f b = l) (𝔯.start 1)) = _
    simp only [one_smul]
    rw [← LinearMap.sum_apply, 𝔯.diag_sum _ fun _ _ _ _ _ _ x y => x.symm.trans y, diag_diag]
    refine congrArg (· (𝔯.start 1)) (congrArg DFunLike.coe (𝔯.diag_congr fun _ b => and_iff_right_of_imp fun k => ?_))
    exact ⟨h b, mem_filter.2 ⟨mem_univ _, k.2 ▸ hV b k.1⟩, rfl⟩
  · rw [seen, Fintype.sum_prod_type]
    refine sum_congr rfl fun (l : L) _ => ?_
    show ∑ m ∈ univ.filter (V (lab l)), ev (T l) ((𝔯.diag fun _ b => h b = m)
      ((𝔯.diag fun _ b => 𝔯.good b ∧ f b = l) (𝔯.start 1)))
      = ∑ m, ev (T l) ((𝔯.diag fun _ b => 𝔯.good b ∧ (f b, h b) = (l, m)) (𝔯.start 1))
    rw [sum_filter]
    refine sum_congr rfl fun m _ => ?_
    split_ifs with v
    · rw [diag_diag, 𝔯.diag_congr (q := fun _ b => 𝔯.good b ∧ (f b, h b) = (l, m)) fun _ b => by
        rw [Prod.mk.injEq]; tauto]
    · rw [𝔯.diag_zero fun _ b k => v (by
        obtain ⟨g, e⟩ := k
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact hV b g), LinearMap.zero_apply, ev_zero']
theorem game_fair {L Lb Y : Type} [Fintype L] [Fintype Y] (f : 𝔯.Bs → L) (lab : L → Lb) (h : 𝔯.Bs → Y) {T}
    (p : ∀ l, Pos (T l)) (le : ∀ l, T l ≼ 1) : Fair (𝔯.game f lab h T) := by
  refine ⟨fun z => ?_, fun _ => 𝔯.diag_orth (p := fun m _ b => h b = m) fun _ _ _ _ x y => x.symm.trans y, p, le⟩
  refine ((𝔯.diag_orth (p := fun l _ b => 𝔯.good b ∧ f b = l) fun _ _ _ _ x y => x.2.symm.trans y.2).sum_le univ
    (𝔯.start z)).trans_eq ?_
  rw [start, LinearMap.toSpanSingleton_apply, norm_smul, mul_pow, anc_norm, 𝔯.𝒜.φ_norm, mul_one]
/-- w₀, the weight of rejection with collisions ignored, and w₀ − s. -/
def w0 : ℝ := ‖pj 𝔯.good 𝔯.𝒜.φ‖ ^ 2
def rej0 : ℝ := ∑ a, ev (𝔯.rejects a.1) (𝔯.holds a (𝔯.start 1))
def lossEq : ℝ := 𝔯.w0 - ∑ a, ‖seq (𝔯.forkEq a) (𝔯.holds a (𝔯.start 1))‖ ^ 2
theorem w0_eq : 𝔯.w0 = ∑ a, ‖𝔯.holds a (𝔯.start 1)‖ ^ 2 := by
  rw [← 𝔯.holds_orth.norm_sum, w0, ← anc_norm, ← diag_start]
  unfold holds
  rw [𝔯.diag_sum _ fun _ _ _ _ _ _ x y => x.2.symm.trans y.2,
    𝔯.diag_congr (p := fun _ b => ∃ i ∈ univ, 𝔯.good b ∧ 𝔯.out b.1 = i) (q := fun _ => 𝔯.good) fun _ b => by simp]
theorem rejects_tab (y) (t : (𝕊.Pt → 𝕊.Val) → Prop) :
    (𝔯.diag fun _ b => t b.2) * 𝔯.rejects y = 𝔯.rejects y * 𝔯.diag fun _ b => t b.2 := by
  have c := seq_comm fun j => 𝔯.fork_tab j y (fun _ _ => True) t
  exact (Commute.one_right _).sub_right (Commute.mul_right (comm_adj (𝔯.diag_proj _).sym c) c)
theorem holds_loop (a) (x : 𝔯.X) :
    𝔯.holds a (𝔯.loop x) = (𝔯.holds a * (seq (𝔯.forkEq a))† * seq (𝔯.forkEq a) * 𝔯.holds a) x := by
  rw [loop, LinearMap.sum_apply, map_sum, sum_eq_single a (fun a' _ ne => ?_) (fun e => (e (mem_univ _)).elim)]
  · exact (𝔯.holds_orth.proj a).ap _
  · exact LinearMap.congr_fun (𝔯.holds_orth.orth a a' ne.symm) (((seq (𝔯.forkEq a'))† * seq (𝔯.forkEq a') * 𝔯.holds a') x)
theorem loop_in (x : 𝔯.X) : (∑ a, 𝔯.holds a) (𝔯.loop x) = 𝔯.loop x := by
  rw [LinearMap.sum_apply]; simp only [holds_loop]; rw [loop, LinearMap.sum_apply]
theorem loop_le (x : 𝔯.X) : ‖𝔯.loop x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [← loop_in, 𝔯.holds_orth.norm_sum]
  refine (sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans (𝔯.holds_orth.sum_le univ x)
  rw [holds_loop]
  exact ((𝔯.holds_orth.proj a).le' _).trans ((seq_adj_le (fun j => 𝔯.fork_proj _ _ _) _).trans
    (seq_le (fun j => 𝔯.fork_proj _ _ _) _))
variable {𝔯}
theorem step_i {c : ℝ} (h : ∀ j, ∑ y : 𝕊.Head, ‖(𝔯.diag fun _ b => 𝔯.good b ∧ (𝔯.out b.1).1 = y) (𝔯.start 1)
      - 𝔯.fork j y (fun _ _ => True) ((𝔯.diag fun _ b => 𝔯.good b ∧ (𝔯.out b.1).1 = y) (𝔯.start 1))‖ ^ 2 ≤ c) :
    𝔯.rej0 ≤ 4 * 𝕊.k * c + rise 𝔯.P.validZ 𝔯.gameResp + ∑ t, rise (𝔯.P.valid t) (𝔯.gameFork t) := by
  set S : ℕ → ℝ := fun t => 𝔯.seen (fun b => ((𝔯.out b.1).1, chal (𝔯.out b.1).1 b.2, 𝔯.before t b)) fun l => 𝔯.rejects l.1
    with hS
  have bf : ∀ t b b', 𝔯.before t b = 𝔯.before t b' ↔ ∀ i : Fin (𝕊.r + 1), (i : ℕ) < t → (𝔯.out b.1).2.1 i = (𝔯.out b'.1).2.1 i :=
    fun t b b' => funext_iff.trans (forall_congr' fun i => by unfold before; split_ifs with k <;> simp [k])
  have a : ∀ t : Fin (𝕊.r + 1), rise (𝔯.P.valid t) (𝔯.gameFork t) = S (t + 1) - S t := fun t => by
    have := 𝔯.game_worlds (fun b => ((𝔯.out b.1).1, chal (𝔯.out b.1).1 b.2, 𝔯.before t b)) (fun l => l.1.2 t)
      (fun b => (𝔯.out b.1).2.1 t) (fun l => 𝔯.rejects l.1) (V := 𝔯.P.valid t) fun b g => g.1.1 t
    refine congrArg₂ (· - ·) (this.2.trans (𝔯.seen_congr (f' := fun b => ((𝔯.out b.1).1, chal (𝔯.out b.1).1 b.2,
      𝔯.before (t + 1) b)) (T' := fun l => 𝔯.rejects l.1) (fun b b' _ _ => ?_) fun _ => rfl)) this.1
    simp only [Prod.mk.injEq, bf, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun k i hi => ?_, fun k => ⟨fun i hi => k i (by omega), k t (by omega)⟩⟩
    rcases (Nat.lt_succ_iff_lt_or_eq).1 hi with c | c
    · exact k.1 i c
    · rw [Fin.ext c]; exact k.2
  have z := 𝔯.game_worlds (fun b => ((𝔯.out b.1).1, chal (𝔯.out b.1).1 b.2, (𝔯.out b.1).2.1))
    (fun l => (𝔯.P.star l.2.2 (l.2.1 (Fin.last _)), 𝔯.P.c (l.2.1 (Fin.last _)))) (fun b => (𝔯.out b.1).2.2)
    (fun l => 𝔯.rejects l.1) (V := 𝔯.P.validZ) fun b g => ⟨g.1.2.2.2.2.1, g.1.2.2.2.2.2.1⟩
  have e : rise 𝔯.P.validZ 𝔯.gameResp = 𝔯.rej0 - S (𝕊.r + 1) := by
    refine congrArg₂ _ (z.2.trans (Eq.symm ((𝔯.seen_tab (fun b => 𝔯.out b.1) (fun a => chal a.1) (fun a => 𝔯.rejects a.1)
      fun a v => 𝔯.rejects_tab a.1 fun g => chal a.1 g = v).trans (𝔯.seen_congr (fun b b' _ _ => ?_) fun _ => rfl))))
      (z.1.trans (𝔯.seen_congr (fun b b' _ _ => ?_) fun _ => rfl))
    · simp only [Prod.ext_iff]; tauto
    · simp only [Prod.mk.injEq, bf, Fin.is_lt, forall_true_left, funext_iff (f := (𝔯.out b.1).2.1)]
  have s0 : S 0 ≤ 4 * 𝕊.k * c := by
    refine le_of_eq_of_le (Eq.symm ((𝔯.seen_tab (fun b => (𝔯.out b.1).1) chal 𝔯.rejects
      fun y v => 𝔯.rejects_tab y fun g => chal y g = v).trans (𝔯.seen_congr (fun b b' _ _ => ?_) fun _ => rfl))) ?_
    · simp only [Prod.mk.injEq, bf, Nat.not_lt_zero, false_imp_iff, implies_true, and_true]
    · refine (sum_le_sum fun y _ => (ev_rej _ _).trans_le (seq_union (fun j => 𝔯.fork_proj j y _) _)).trans ?_
      rw [← mul_sum, sum_comm, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((sum_le_sum fun j _ => h j).trans_eq ?_) (by norm_num)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [a]
  rw [Fin.sum_univ_eq_sum_range (fun t => S (t + 1) - S t), sum_range_sub, e]
  linarith
theorem step_ii {c : ℝ} (c0 : 0 < c) :
    𝔯.lossEq ≤ (1 + c) * 𝔯.rej0 + (1 + 1 / c) * ((𝕊.k - 1 : ℕ) * 𝔯.collide) + 𝔯.collide := by
  rw [lossEq, w0_eq, rej0, collide, ← sum_sub_distrib, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  by_cases v : ∀ j, 𝔯.P.valid j (a.1.2 j) (a.2.1 j); swap
  · have : 𝔯.holds a = 0 := 𝔯.diag_zero fun _ b k => v (k.2 ▸ k.1.1.1)
    have p : 0 ≤ (finder (𝔯.forkEq a) fun j m => 𝔯.fork j a.1 fun _ b => ¬ 𝔯.Same a b ∧ 𝔯.ends b = m).pr
        (𝔯.P.Collide a) 0 := Prog.ex_nonneg _ _ fun _ _ => by split_ifs <;> positivity
    rw [this, LinearMap.zero_apply, map_zero, sub_self, ev_zero']; positivity
  have q : ∀ j, ∑ m, (𝔯.fork j a.1 fun _ b => ¬ 𝔯.Same a b ∧ 𝔯.ends b = m) = 𝔯.fork j a.1 fun _ b => ¬ 𝔯.Same a b := fun j => by
    rw [𝔯.fork_sum _ _ _ fun _ _ _ _ _ _ x y => x.2.symm.trans y.2]; congr; ext; simp
  rw [finder_pr _ _ _ fun j m k => ?_]
  · have := finder_bound (fun j => 𝔯.fork j a.1 fun _ _ => True) (𝔯.forkEq a)
      (fun j m => 𝔯.fork j a.1 fun _ b => ¬ 𝔯.Same a b ∧ 𝔯.ends b = m) (fun _ => 𝔯.fork_proj _ _ _)
      (fun _ => 𝔯.fork_proj _ _ _) (fun _ _ => 𝔯.fork_proj _ _ _) (fun j => q j ▸ 𝔯.fork_proj _ _ _) (fun j => by
        have := 𝔯.fork_sum univ j a.1 (p := fun (i : Bool) _ b => if i then 𝔯.Same a b else ¬ 𝔯.Same a b)
          fun i _ i' _ _ b x y => by cases i <;> cases i' <;> simp_all
        rw [Fintype.sum_bool] at this
        rw [q]; refine Eq.trans ?_ this.symm
        congr; ext s b; simp [em']) (𝔯.holds a (𝔯.start 1))
    exact sub_le_iff_le_add.1 (this.trans (sqrt_add_sq ((rej_pos (seq_le fun _ => 𝔯.fork_proj _ _ _)).nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Prog.ex_nonneg _ _ fun _ _ => sq_nonneg _)) c0))
  · have := 𝔯.fork_congr j a.1 (p := fun _ b => ¬ 𝔯.Same a b ∧ 𝔯.ends b = m) (q := fun _ _ => False) (fun _ => True)
      fun s b f _ => iff_false_intro fun ⟨n, e⟩ => k (by
        have g := f.2.2.1.1
        simp only [f.2.1] at g
        subst e
        by_cases c : (𝔯.ends b).1 = a.2.1 0
        · exact .inr ⟨v _, g _, fun d => n (Prod.ext c d)⟩
        · exact .inl ⟨v _, g _, c⟩)
    rw [diag_true, mul_one, mul_one] at this
    rw [this, fork, diag_false, mul_zero, mul_zero, zero_mul]
theorem step_iii_stop : 𝔯.w0 - ∑ a, ‖(𝔯.holds a * (seq (𝔯.forkEq a))† * seq (𝔯.forkEq a) * 𝔯.holds a) (𝔯.start 1)‖ ^ 2
    ≤ 2 * 𝔯.lossEq := by
  rw [lossEq, w0_eq, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  exact sum_le_sum fun a _ => (seq_back (fun _ => 𝔯.fork_proj _ _ _) (𝔯.holds_orth.proj a) _).2
theorem staleAny_ev (x : 𝔯.X) : ev 𝔯.staleAny x = ∑ n, (𝕊.r : ℝ)⁻¹ * ∑ j, ev (𝔯.stale j) (x n) := by
  rw [staleAny, ev_blk]; simp only [ev_smul, ev_sum]
theorem staleAny_pos (h : 𝔯.Sane) : Pos 𝔯.staleAny :=
  have p := (Pos.sum univ fun j _ => stale_pos h j).smul (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) 𝕊.r))
  ⟨blk_sym fun _ => p.sym, fun x => by rw [staleAny, ev_blk]; exact sum_nonneg fun _ _ => p.nonneg _⟩
theorem staleAny_le (h : 𝔯.Sane) : 𝔯.staleAny ≼ 1 := fun x => by
  rw [staleAny_ev, ev_one, reg_norm]
  refine sum_le_sum fun n _ => (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => (stale_le h j _).trans_eq (ev_one _))
    (by positivity)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) inv_mul_le_one
theorem step_iii_from (h : 𝔯.Sane) (r0 : 0 < 𝕊.r) {c S : ℝ} (c0 : 0 < c) (hS : ∑ j, ev (𝔯.stale j) 𝔯.𝒜.φ ≤ S) :
    world0 (𝔯.P.valid 0) 𝔯.gameFirst 1 ≤ ((1 + c) * S + (1 + 1 / c) * (𝕊.r * 𝔯.lossEq)) / 𝕊.r := by
  have r1 : (0 : ℝ) < 𝕊.r := Nat.cast_pos.2 r0
  set f : 𝔯.Bs → 𝕊.St × 𝕊.Dg := fun b => ((𝔯.out b.1).1.1, (𝔯.out b.1).1.2 0) with hf
  set v : 𝕊.St × 𝕊.Dg → 𝔯.X := fun l => (𝔯.diag fun _ b => 𝔯.good b ∧ f b = l) (𝔯.start 1) with hv
  have w : world0 (𝔯.P.valid 0) 𝔯.gameFirst 1 = ∑ l, ev 𝔯.staleAny (𝔯.loop (v l)) :=
    (𝔯.game_worlds f (fun l => l.2) (fun b => (𝔯.out b.1).2.1 0) _ (V := 𝔯.P.valid 0) fun b g => g.1.1 0).1.trans
      (sum_congr rfl fun l _ => ev_conj 𝔯.loop 𝔯.staleAny (v l))
  have a : ∑ l, ev 𝔯.staleAny (v l) ≤ S / 𝕊.r := by
    simp only [hv, diag_start, staleAny, anc_ev, ev_smul, ev_sum, ← mul_sum]
    rw [sum_comm, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left (le_of_eq_of_le (sum_congr rfl fun j _ => ?_) hS) (by positivity)
    have g : ev (𝔯.stale j) (pj 𝔯.good 𝔯.𝒜.φ) = ev (𝔯.stale j) 𝔯.𝒜.φ := by
      have e : 𝔯.stale j (pj 𝔯.good 𝔯.𝒜.φ) = 𝔯.stale j 𝔯.𝒜.φ := LinearMap.congr_fun (stale_good j) _
      rw [ev, e, ← (stale_pos h j).sym, e, (stale_pos h j).sym]; rfl
    rw [← g, ev_split (D := fun l => pj fun b => f b = l) (fun _ => pj_proj _) (by
      rw [pj_sum _ fun _ _ _ _ _ x y => x.symm.trans y]; exact pj_true fun b => by simp) fun l => ?_]
    · refine sum_congr rfl fun l _ => ?_
      rw [← Module.End.mul_apply, pj_mul, pj_congr fun b => and_comm]
    · have := stale_comm h j (fun y _ => y.2.1 = l.1 ∧ y.2.2 0 = some l.2) fun _ _ _ => Iff.rfl
      rw [pj_congr (q := fun b => f b = l) fun b => by simp [pt, hf, Prod.ext_iff]] at this
      exact this.symm
  have d : ∑ l, ‖𝔯.loop (v l) - v l‖ ^ 2 ≤ 𝔯.lossEq := by
    have hl : ∀ l a, 𝔯.holds a (v l) = if (a.1.1, a.1.2 0) = l then 𝔯.holds a (𝔯.start 1) else 0 := fun l a => by
      rw [hv, holds, diag_diag]; split_ifs with e
      · rw [𝔯.diag_congr fun _ b => and_iff_left_of_imp fun k => ⟨k.1, by rw [← e, ← k.2]⟩]
      · rw [𝔯.diag_zero fun _ b k => e (by rw [← k.2.2, ← k.1.2]), LinearMap.zero_apply]
    have vin : ∀ l, (∑ a, 𝔯.holds a) (v l) = v l := fun l => by
      unfold holds
      rw [𝔯.diag_sum _ fun _ _ _ _ _ _ x y => x.2.symm.trans y.2, hv, diag_diag,
        𝔯.diag_congr fun _ b => and_iff_right_of_imp fun k => ⟨_, mem_univ _, k.1, rfl⟩]
    have one : ∀ l, ‖𝔯.loop (v l) - v l‖ ^ 2
        ≤ ∑ a, (‖𝔯.holds a (v l)‖ ^ 2 - ‖seq (𝔯.forkEq a) (𝔯.holds a (v l))‖ ^ 2) := fun l => by
      rw [norm_sub_rev, ← vin l, ← loop_in, vin l]
      nth_rw 1 [← vin l]
      rw [← map_sub, 𝔯.holds_orth.norm_sum]
      refine sum_le_sum fun a _ => ?_
      rw [map_sub, holds_loop]
      exact (seq_back (fun _ => 𝔯.fork_proj _ _ _) (𝔯.holds_orth.proj a) _).1
    refine (sum_le_sum fun l _ => one l).trans_eq ?_
    rw [sum_comm, lossEq, w0_eq, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single (a.1.1, a.1.2 0) (fun l _ ne => by rw [hl, if_neg ne.symm, map_zero, sub_self])
      (fun e => (e (mem_univ _)).elim), hl, if_pos rfl]
  have t : ∀ l, ev 𝔯.staleAny (𝔯.loop (v l)) ≤ (1 + c) * ev 𝔯.staleAny (v l) + (1 + 1 / c) * ‖𝔯.loop (v l) - v l‖ ^ 2 :=
    fun l => by
      have := (ev_tri (staleAny_pos h) (v l) (𝔯.loop (v l) - v l)).trans
        (sqrt_add_sq ((staleAny_pos h).nonneg _) ((staleAny_pos h).nonneg _) c0)
      rw [add_sub_cancel] at this
      exact this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((staleAny_le h _).trans_eq (ev_one _)) (by positivity)))
  rw [w, add_div, mul_div_assoc, mul_div_assoc (1 + 1 / c), mul_div_cancel_left₀ _ r1.ne']
  refine (sum_le_sum fun l _ => t l).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left a (by positivity)) (mul_le_mul_of_nonneg_left d (by positivity))
theorem step_iii_stale (h : 𝔯.Sane) (r0 : 0 < 𝕊.r) {c : ℝ} (c0 : 0 < c) : world0 (𝔯.P.valid 0) 𝔯.gameFirst 1
    ≤ ((1 + c) * (𝔯.a * 𝔯.τ0 + 𝕊.r * 𝔯.β0) + (1 + 1 / c) * (𝕊.r * 𝔯.lossEq)) / 𝕊.r := step_iii_from h r0 c0 (stale_sum h)
theorem early_fair (h : 𝔯.Sane) : Fair 𝔯.gameResp ∧ (∀ t, Fair (𝔯.gameFork t)) ∧ Fair 𝔯.gameFirst :=
  ⟨𝔯.game_fair _ _ _ (fun _ => rej_pos (seq_le fun _ => 𝔯.fork_proj _ _ _)) fun _ => rej_le _,
    fun _ => 𝔯.game_fair _ _ _ (fun _ => rej_pos (seq_le fun _ => 𝔯.fork_proj _ _ _)) fun _ => rej_le _,
    𝔯.game_fair _ _ _ (fun _ => (staleAny_pos h).conj 𝔯.loop) fun _ x =>
      (ev_conj 𝔯.loop 𝔯.staleAny x).trans_le ((staleAny_le h _).trans ((ev_one _).trans_le
        ((𝔯.loop_le x).trans_eq (ev_one x).symm)))⟩
end Run
end LatticeFold
