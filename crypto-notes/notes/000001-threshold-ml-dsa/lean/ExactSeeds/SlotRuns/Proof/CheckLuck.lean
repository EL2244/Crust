import ExactSeeds.SlotRuns.Proof.CheckMoves
import ExactSeeds.SlotRuns.Proof.Plan
/-! Uniform coins are rarely lucky. In one call a ring meets weights or a level, and never both. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Checks
open Classical Finset Function Common Engine Setup
open scoped ENNReal
variable {X : Setup} {V : X.Vals} {u : X.G.Sight} {e : X.G.Msg} {y y₀ : X.G.Dg × X.G.Coins} {a m n : ℕ} {c : Rg} {k : Check}
  {short : Bool}

theorem mean_coins (c : Rg) (F : X.G.Wt c × X.G.K c → ℝ≥0∞) :
    mean (unif X.G.Coins) (fun y => F (y c)) = mean (unif (X.G.Wt c × X.G.K c)) F := by
  rw [← mean_unif_congr (Equiv.piSplitAt c fun c => X.G.Wt c × X.G.K c).symm, mean_unif_prod]
  simp [Equiv.piSplitAt]
theorem mean_wt (F : X.G.Wt c → ℝ≥0∞) : mean (unif X.G.Coins) (fun y => F (y c).1) = mean (unif (X.G.Wt c)) F := by
  rw [mean_coins c fun p => F p.1, mean_unif_prod]; simp only [mean_const]
theorem mean_z (F : X.G.K c → ℝ≥0∞) : mean (unif X.G.Coins) (fun y => F (y c).2) = mean (unif (X.G.K c)) F := by
  rw [mean_coins c fun p => F p.2, mean_unif_prod]; simp only [mean_const]

/-- Rows read no coins. -/
theorem row_coins (s : X.G.Seen) (H : X.G.Hands) (wt z) (x t) :
    ({ s with wt := wt, z := z } : X.G.Seen).row X.A H c x t = s.row X.A H c x t := by cases c <;> cases x <;> rfl
theorem row_next (y₀) (x) : ∑ t, ((X.next u e y).seen a).row X.A (V.hand ((X.next u e y).seen a)) c x t =
    ∑ t, ((X.next u e y₀).seen a).row X.A (V.hand ((X.next u e y₀).seen a)) c x t :=
  sum_congr rfl fun t _ => row_coins ((X.next u e y₀).seen a) _ ((X.next u e y).seen a).wt ((X.next u e y).seen a).z x t
theorem rows_next (y) (r : V.Rows ((X.next u e y₀).seen a) short k c) : V.Rows ((X.next u e y).seen a) short k c :=
  fun x p => (row_next y₀ x).trans (r x p)

variable (V u e c) in
/-- The weights of a check that folds hide a false row. -/
def LuckStart (y : X.G.Dg × X.G.Coins) : Prop := ∃ a, (X.next u e y).level X.t c = some (a, 0) ∧
  ¬ V.Rows ((X.next u e y).seen a) false .first c ∧ V.error ((X.next u e y).seen a) (X.next u e y).one c 0 = 0
variable (V u e c) in
/-- The weights of a check with no fold hide a false row. -/
def LuckPlain (y : X.G.Dg × X.G.Coins) : Prop := ∃ k a, (X.next u e y).check X.t = some (k, a) ∧ ¬ Folds X.Γ k c ∧
  ¬ V.Rows ((X.next u e y).seen a) (X.Γ.short (X.next u e y).req) k c ∧ V.tested (X.next u e y) k a c none = 0
variable (V u e c) in
/-- The coin of a level hides an error or a false kept value. -/
def LuckLevel (y : X.G.Dg × X.G.Coins) : Prop := ∃ a n, u.level X.t c = some (a, n) ∧
  V.error ((X.next u e y).seen a) (X.next u e y).one c (n + 1) = 0 ∧
  ¬ (V.error ((X.next u e y).seen a) (X.next u e y).one c n = 0 ∧ (V.Kept ((X.next u e y).seen a) (X.next u e y).one c n →
    V.Kept ((X.next u e y).seen a) (X.next u e y).one c (n + 1)))

theorem mean_never {α : Type} (p : PMF α) {E : α → Prop} {b : ℝ≥0∞} (h : ∀ x, ¬ E x) : mean p (fun x => ind (E x)) ≤ b :=
  mean_le p fun x _ => (ind_neg (h x)).le.trans zero_le
theorem start_rare (h : X.Grown u) (t : X.Takes u e y₀) (g : X.G.Dg) :
    mean (unif X.G.Coins) (fun y => ind (LuckStart V u e c (g, y))) ≤ 2 / Fintype.card (X.G.K c) := by
  by_cases p : ∃ a, (X.next u e y₀).level X.t c = some (a, 0) ∧ ¬ V.Rows ((X.next u e y₀).seen a) false .first c
  · obtain ⟨a, p, r⟩ := p
    obtain ⟨m, q, l, -⟩ := level_iff.1 p
    have f := clock_fast (grown_next h t) q
    refine le_trans (mean_ind_mono _ fun y _ ⟨a', p', _, z⟩ => ?_) ((mean_wt _).trans_le (weights_rare V _ r))
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (p.symm.trans p'))
    rw [error_zero V _ f _ l, next_wt, if_pos p'] at z
    simpa only [row_next (y := (g, y)) y₀] using z
  · exact mean_never _ fun y ⟨a, p', r, _⟩ => p ⟨a, p', fun r' => r (rows_next _ r')⟩
theorem plain_rare (g : X.G.Dg) (y₀ : X.G.Dg × X.G.Coins) :
    mean (unif X.G.Coins) (fun y => ind (LuckPlain V u e c (g, y))) ≤ 2 / Fintype.card (X.G.K c) := by
  by_cases p : ∃ k a, (X.next u e y₀).check X.t = some (k, a) ∧ ¬ V.Rows ((X.next u e y₀).seen a) (X.Γ.short u.req) k c
  · obtain ⟨k, a, p, r⟩ := p
    refine le_trans (mean_ind_mono _ fun y _ ⟨k', a', p', f, _, z⟩ => ?_) ((mean_wt _).trans_le (weights_rare V _ r))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (p.symm.trans p'))
    rw [Vals.tested, tested_plain _ _ _ f] at z
    simp only [row_next (y := (g, y)) y₀] at z
    exact z
  · exact mean_never _ fun y ⟨k, a, p', _, r, _⟩ => p ⟨k, a, p', fun r' => r (rows_next _ r')⟩
/-- The round after a level takes no weights in its ring. -/
theorem after_level (h : X.Grown u) (q : u.level X.t c = some (a, n)) (y) :
    (X.next u e y).check X.t = none ∧ ∀ b, (X.next u e y).level X.t c ≠ some (b, 0) := by
  obtain ⟨m, p, -, l, l', -⟩ := level_iff.1 q
  obtain ⟨k, p'⟩ := clock_next (e := e) (y := y) h p l'
  refine ⟨k, fun b r => ?_⟩
  obtain ⟨m', r, -, -, -, s⟩ := level_iff.1 r
  change 0 = m' + (X.G.blocks u.one c).length - (X.G.levels u.one + 1) at s
  rcases p' with p' | p' <;> rw [p'] at r
  · cases r
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj r)
    omega
theorem same_coins (h : X.Grown u) (q : u.level X.t c = some (a, n)) (y y₀) :
    Same c n (n + 1) ((X.next u e y).seen a) ((X.next u e y₀).seen a) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, ?_, fun i l => ?_, fun _ _ _ => rfl⟩
  · rw [next_wt, next_wt, if_neg ((after_level h q y).2 a), if_neg ((after_level h q y₀).2 a)]
  · have : u.level X.t c ≠ some (a, i) := by rw [q]; simpa using l.ne'
    rw [next_z, next_z, if_neg this, if_neg this]
theorem level_luck (h : X.Grown u) (q : u.level X.t c = some (a, n)) (g : X.G.Dg) :
    mean (unif X.G.Coins) (fun y => ind (LuckLevel V u e c (g, y))) ≤ 14 / Fintype.card (X.G.K c) := by
  obtain ⟨m, p, l, b, b', s⟩ := level_iff.1 q
  have f := clock_fast h p
  by_cases w : ∃ y, LuckLevel V u e c y
  · obtain ⟨y₀, a', n', q', -, w⟩ := w
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (q.symm.trans q'))
    refine le_trans (mean_ind_mono _ fun y _ ⟨a', n', q', z, _⟩ => ?_)
      ((mean_z _).trans_le (level_rare (one := u.one) f l (by omega) w))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (q.symm.trans q'))
    have same := same_coins (e := e) h q (g, y) y₀
    rw [Vals.error, Seen.folded, same.folded _ _ _ l le_rfl (Nat.le_succ _), same.levelWire _ (Nat.lt_succ_self _), hand_same same,
      next_z, if_pos q] at z
    exact z
  · exact mean_never _ fun y r => w ⟨_, r⟩
theorem ring_rare (h : X.Grown u) (t : X.Takes u e y₀) (g : X.G.Dg) (c : Rg) : mean (unif X.G.Coins)
    (fun y => ind (LuckStart V u e c (g, y) ∨ LuckPlain V u e c (g, y) ∨ LuckLevel V u e c (g, y))) ≤
      (if c = .long then 2 else 14) / Fintype.card (X.G.K c) := by
  split_ifs with l
  · refine le_trans (mean_ind_mono _ fun y _ r => ?_) (plain_rare (V := V) (u := u) (e := e) g y₀)
    rcases r with ⟨a, p, -⟩ | r | ⟨a, n, p, -⟩
    · obtain ⟨_, -, l', -⟩ := level_iff.1 p; exact absurd l l'
    · exact r
    · obtain ⟨_, -, l', -⟩ := level_iff.1 p; exact absurd l l'
  rcases q : u.level X.t c with _ | ⟨a, n⟩
  · refine le_trans (mean_ind_mono _ (E' := fun y => LuckStart V u e c (g, y) ∨ LuckPlain V u e c (g, y)) fun y _ r => ?_)
      ((mean_ind_or_le ..).trans ((add_le_add (start_rare h t g) (plain_rare g y₀)).trans ?_))
    · rcases r with r | r | ⟨a, n, p, -⟩
      exacts [.inl r, .inr r, by rw [q] at p; cases p]
    · rw [← ENNReal.add_div]; gcongr; norm_num
  · refine le_trans (mean_ind_mono _ fun y _ r => ?_) (level_luck (V := V) (e := e) h q g)
    rcases r with ⟨b, p, -⟩ | ⟨k, b, p, -⟩ | r
    · exact absurd p ((after_level h q _).2 b)
    · rw [(after_level h q _).1] at p; cases p
    · exact r
theorem rare : LuckRare := by
  rintro X V u e g h ⟨y₀, t⟩
  refine le_trans (mean_ind_mono _ (E' := fun y => ∃ c ∈ univ,
    LuckStart V u e c (g, y) ∨ LuckPlain V u e c (g, y) ∨ LuckLevel V u e c (g, y)) fun y _ ⟨_, c, r⟩ => ⟨c, mem_univ c, r⟩) ?_
  refine (mean_ind_exists_le ..).trans ((sum_le_sum fun c _ => ring_rare h t g c).trans (le_of_eq ?_))
  have pos (c) : (0 : ℝ) < Fintype.card (X.G.K c) := Nat.cast_pos.2 Fintype.card_pos
  rw [show (univ : Finset Rg) = {.two, .short, .long} from rfl, sum_insert (by simp), sum_pair (by simp), Engine.perCall,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  simp [ENNReal.ofReal_div_of_pos (pos _), add_assoc]
end ExactSeeds.SlotRuns.Proof.Checks
