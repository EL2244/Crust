import HelpedWhiteout.Proof.SetStep
/-! # The step Sets: the value of `H` at the point of each complete request is set anew -/
noncomputable section
namespace HelpedWhiteout.Sessions
open Common Common.Hop Classical Finset Function
open scoped ENNReal
attribute [local irreducible] Points.Good
namespace Points
variable {G : Setting} {w : ℕ}

/-- A host on a larger state, whose further part is a function of each result, has the same value. -/
theorem val_tie {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ × τ → PMF (R x × σ × τ)}
    {fin : α → σ → ℝ≥0∞} {fin' : α → σ × τ → ℝ≥0∞} {o : Q → Bool} (Rel : ℕ → σ → τ → Prop)
    (last : ∀ n a s t, Rel n s t → fin' a (s, t) = fin a s)
    (step : ∀ n x s t, (o x).toNat ≤ n → Rel n s t → ∃ φ : R x × σ → τ, h' x (s, t) = (h x s).map (fun r => (r.1, r.2, φ r)) ∧
      ∀ r ∈ (h x s).support, Rel (n - (o x).toNat) r.2 (φ r))
    (p : Prog Q R α) : ∀ n s t, Law.Calls o p n → Rel n s t → val h' fin' p (s, t) = val h fin p s := by
  induction p with
  | ret a => intro n s t _ r; rw [val_ret, val_ret]; exact last n a s t r
  | draw q k ih => intro n s t c r; rw [val_draw, val_draw]; exact mean_congr _ fun b hb => ih b n s t (c b hb) r
  | ask x k ih =>
    intro n s t c r
    obtain ⟨φ, e, keep⟩ := step n x s t c.1 r
    rw [val_ask, val_ask, e, avg_map]
    exact mean_congr _ fun y hy => ih y.1 _ y.2 _ (c.2 y.1) (keep y hy)

/-! ## The two games from a start, at a fixed table -/
variable (g : (z : Pt G ⊕ Bytes) → Both G z) (new : Bool) (n : ℕ) (B : Caller G w) (x : Given G × Pair)
def plain : ℝ≥0∞ :=
  val (fun y (s : State G) => fixed (pull g) ((fun r => (r.1, s.1, r.2)) <$> step (ahead new s.1.1 s.1.2) y s.2))
    (fun f s => fixed (pull g) ((fun r => decide (unset f r.1 r.2 s.1.1 s.2.1 s.2.2)) <$>
      verified (aheadH new · s.2.2.1) (.of s.1.1.a s.1.1.t) f) true) (B x.1) (x, .empty, .empty, 0)
def inBox : ℝ≥0∞ :=
  val (fun y (s : State G × ℕ × Written) => (run g new n ((layer G w).host y s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
    (fun f s => (run g new n ((layer G w).last f s.1) s.2).map Prod.fst true) (B x.1) ((x, .empty, .empty, 0), 0, fun _ => none)
theorem plain_le_one : plain g new B x ≤ 1 :=
  val_le_falls (fun _ => 1) (fun _ _ => PMF.coe_le_one ..) (fun _ _ => (avg_const ..).le) ..
theorem run_last (f : Output w) (s : State G) (t) : (run g new n ((layer G w).last f s) t).map Prod.fst =
    (fixed (laid (pull g) t.2) (verified onH (.of s.1.1.a s.1.1.t) f)).map fun r =>
      decide (Good G s.1.1.a.2 ∧ unset f r.1 r.2 s.1.1 s.2.1 s.2.2) := by
  dsimp only
  rw [run_map, run_route, PMF.map_comp, PMF.map_comp]; rfl
theorem run_host (y : Call G) (s : State G) (t) : run g new n ((layer G w).host y s) t =
    (run g new n (step (code s.1.1 s.1.2) y s.2) t).map fun r => ((r.1.1, s.1, r.1.2), r.2) := run_map ..
variable {n B x}
theorem inBox_good (hb : 7 ≤ G.b) (h : Sends Call.isAsk B n) (good : Good G x.1.a.2) : inBox g new n B x = plain g new B x := by
  refine val_tie (o := (!Call.isAsk ·)) (fun j s t => Good G s.1.1.a.2 ∧ s.2.1.Inv ∧ Long s.2.2 ∧ t.1 + j ≤ n ∧ t.2 = wrote new s.2.2)
    ?_ ?_ _ n _ _ (h x.1) ⟨good, .empty, fun _ _ => rfl, (zero_add n).le, by cases new <;> rfl⟩
  · rintro j f s ⟨k, _⟩ ⟨a, -, -, -, rfl⟩
    dsimp only
    rw [run_last, fixed_verified, fixed_map]
    simp only [a, true_and]
  · rintro j y ⟨u, L, K⟩ ⟨k, _⟩ le ⟨a, inv, long, room, rfl⟩
    dsimp only at le room a inv long
    obtain ⟨k', lk, tie, keep⟩ := tie_step (g := g) (new := new) (m := n) u.1 u.2 hb a long inv y (k := k) (by omega)
    refine ⟨fun r => (k', wrote new r.2.2.2), ?_, fun r hr => ?_⟩
    · dsimp only
      rw [run_map, tie, fixed_map, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
    · rw [fixed_map] at hr
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨a, leaves_fixed (step_inv _ y (L, K) inv) _ v hv, leaves_fixed keep _ v hv, by dsimp only; omega, rfl⟩
theorem inBox_bad (bad : ¬ Good G x.1.a.2) : inBox g new n B x = 0 := by
  refine le_antisymm ((val_le_falls (fun s : State G × ℕ × Written => ind (Good G s.1.1.1.a.2)) ?_ ?_ ..).trans (ind_neg bad).le) zero_le
  · intro f s
    by_cases a : Good G s.1.1.1.a.2
    · rw [ind_pos a]; exact PMF.coe_le_one ..
    · rw [run_last, map_true]
      exact ((avg_le_avg fun r _ => by simp [a, indB]).trans (avg_const _ 0).le).trans zero_le
  · intro y s
    rw [avg_map, run_host, avg_map]; exact le_of_eq_of_le (by rfl) (avg_const ..).le

/-! ## The chances -/
instance countPt (z : Pt G) : Countable z.Ans := by rcases z with (z | z) | z <;> infer_instance
instance countBoth (z : Pt G ⊕ Bytes) : Countable (Both G z) := by cases z <;> infer_instance
abbrev Both.law (G : Setting) : (z : Pt G ⊕ Bytes) → PMF (Both G z) := laws Pt.law fun _ => unif Out
theorem fixed_place {α : Type} (p : On G α) : fixed g (p.via fun z => value z <$> call (place z)) = fixed (pull g) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => exact ih _
theorem lazy_place (p : On G Bool) :
    lazy (Both.law G) (p.via fun z => value z <$> call (place z)) (fun _ => none) = lazy Pt.law p fun _ => none := by
  refine tables.1 _ _ _ _ _ _ _ place value p ?_ ?_
  · rintro ((a | a) | a) ((b | b) | b) e <;> cases e <;> rfl
  · rintro ((a | a) | a) <;> exact PMF.map_id _
theorem start_rare (h : 64 ≤ G.σ1) (key : PMF Pair) : mean (keyed (G := G) key) (fun x => ind (¬ Good G x.1.a.2)) ≤ 2⁻¹ ^ 500 := by
  simp only [keyed, mean_bind', mean_pure', mean_const, mean_unif_prod]
  exact bad_rare h
variable (n B)
theorem ahead_eq : ∃ p : Prog _ (Both G) Bool, (aheadGame G w new).chance B = (lazy (Both.law G) p (fun _ => none) true).toReal ∧
    ∀ g, fixed g p true = mean (keyed (gauss₂ G.π1 G.π2)) (plain g new B) := by
  refine ⟨_, (chance_on ..).trans (congrArg (fun q : PMF Bool => (q true).toReal) (lazy_place _).symm), fun g => ?_⟩
  rw [fixed_place]
  refine ((fixes _ _ _ _ _ _ _ Pt.law _ _ _ _).1 _).trans ?_
  rw [fixed_map, avg_map, show fixed (pull g) (sample _) = _ from PMF.bind_pure _]; rfl
theorem around_eq : ∃ p : Prog _ (Both G) Bool, around new n B = (lazy (Both.law G) p (fun _ => none) true).toReal ∧
    ∀ g, fixed g p true = mean (keyed (gauss₂ G.π1 G.π2)) (inBox g new n B) := by
  rw [around, game_eq, comp_on, chance_on]
  refine ⟨_, rfl, fun g => ?_⟩
  refine ((fixes _ _ _ _ _ _ _ (Both.law G) _ _ _ _).1 g).trans ((avg_bind ..).trans (mean_congr _ fun x _ => (avg_pure ..).trans ?_))
  unfold inBox run
  simp only [← fixed_map]; rfl
end Points

theorem Plan.sets : Plan.Sets := by
  intro G _ hb hσ w n B v h g
  obtain ⟨p₀, a₀, b₀⟩ := Points.ahead_eq false B
  obtain ⟨p₁, a₁, b₁⟩ := Points.ahead_eq true B
  obtain ⟨q₀, c₀, d₀⟩ := Points.around_eq false n B
  obtain ⟨q₁, c₁, d₁⟩ := Points.around_eq true n B
  have near := Points.near h g
  have left : (aheadGame G w false).chance B ≤ Points.around false n B + 1 / 2 ^ 500 := by
    have := lazy_le (Points.Both.law G) p₀ q₀ (pure false) 1 (2⁻¹ ^ 500) fun t => by
      rw [b₀, d₀, one_mul, fixed_pure, PMF.pure_apply_of_ne _ _ (by simp), add_zero]
      exact (mean_le_add_bad (B := fun x => ¬ Points.Good G x.1.a.2) _ (Points.plain_le_one t false B) fun x _ c =>
        (Points.inBox_good t false hb h (not_not.1 c)).ge).trans (add_le_add le_rfl (Points.start_rare hσ _))
    rw [one_mul, lazy_pure, PMF.pure_apply_of_ne _ _ (by simp), add_zero] at this
    rw [a₀, c₀]
    simpa using toReal_le_add (PMF.apply_ne_top _ _) (by simp) this
  have right : Points.around true n B ≤ (aheadGame G w true).chance B := by
    have := lazy_le (Points.Both.law G) q₁ p₁ (pure false) 1 0 fun t => by
      rw [b₁, d₁, one_mul, add_zero]
      refine le_trans (mean_mono _ fun x _ => ?_) le_self_add
      by_cases c : Points.Good G x.1.a.2
      exacts [(Points.inBox_good t true hb h c).le, (Points.inBox_bad t true c).le.trans zero_le]
    rw [one_mul, lazy_pure, PMF.pure_apply_of_ne _ _ (by simp), add_zero, add_zero] at this
    rw [a₁, c₁]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) this
  have root := near.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add right le_rfl)) le_rfl)
  refine ⟨left.trans ?_, (Real.sqrt_nonneg _).trans root⟩
  rw [add_comm, ← Real.sq_sqrt (show 0 ≤ Points.around false n B from chance_nonneg ..)]
  exact add_le_add le_rfl (pow_le_pow_left₀ (Real.sqrt_nonneg _) root 2)
end HelpedWhiteout.Sessions
