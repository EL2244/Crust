import MoulinMajority.Sealed.Identify.Proof.OpensEnd
import MoulinMajority.Sealed.Identify.Proof.Carry
import MoulinMajority.Sealed.Identify.Proof.Top
import MoulinMajority.Proof.Correct.Top
/-! # The chain carries a false response to a broken key in the game over ideal channels -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Mch
open MoulinMajority.Sessions (Room types mine)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V}

/-- A verdict may assume that each kept key was reported. -/
theorem reported_by (rep : Reported D) {ver ver' : List KeyInfo → State G → X Bool}
    (h : ∀ o y s, (∀ key ∈ y, ∃ j, (j, key) ∈ s.reports) → fixed o (ver y s) true ≤ fixed o (ver' y s) true) (A : Threshold.Adversary (layered D) α) :
    (game ver).chance ((unlayerBy D (keptKeys D)).run A) ≤ (game ver').chance ((unlayerBy D (keptKeys D)).run A) := by
  have : ∀ z : (unlayerBy D (keptKeys (α := α) D)).Z ⊕ Ora, Countable (Two (unlayerBy D (keptKeys (α := α) D)).V Ora.Ans z) := Core.countable_below (G := G)
  have := Core.countable_below (G := G)
  rw [game, game, comp_on, comp_on]
  refine on_le _ (fun _ s s' => s = s' ∧ Told s) (fun g F F' h => avg_le_avg fun y m => h _ _ _ ⟨rfl, told_start rep g y m⟩)
    (fun g x s s' F F' ⟨e, t⟩ h => e ▸ avg_le_avg fun y m => h _ _ _ ⟨rfl, told_host g x s t y m⟩) (fun g a s s' ⟨e, t⟩ => ?_) A
  subst e
  show fixed g (second (ver s.1.1.log.pub.1 s.2.2)) true ≤ fixed g (second (ver' s.1.1.log.pub.1 s.2.2)) true
  rw [fixed_second', fixed_second']
  exact h _ _ _ t
/-- A key of the list meets P, and its stored shares are not intact. -/
def broken (P : KeyInfo → State G → Prop) (l : List KeyInfo) (s : State G) : X Bool :=
  (fun m => decide (∃ y ∈ m, P y.1 s ∧ ¬ Intact s y.2 y.1)) <$> l.mapM fun key => (key, ·) <$> call (Ora.a key.rho)
theorem fixed_keys (g : Oracles) (l : List KeyInfo) :
    fixed g (l.mapM fun x => (x, ·) <$> call (Ora.a x.rho) : X _) = PMF.pure (l.map fun x => (x, g (.a x.rho))) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons, Hop.fixed_bind, Hop.fixed_map, show fixed g (call (Ora.a x.rho) : X _) = PMF.pure (g (.a x.rho)) from rfl]
    simp only [PMF.pure_map, PMF.pure_bind, Hop.fixed_bind, ih, Hop.fixed_pure]
    rfl
variable {P : KeyInfo → State G → Prop} {o : Oracles} {l : List KeyInfo} {s : State G} in
theorem broken_at : fixed o (broken P l s) true = if ∃ key ∈ l, P key s ∧ ¬ Intact s (o (.a key.rho)) key then 1 else 0 := by
  rw [broken, Hop.fixed_map, fixed_keys, PMF.pure_map, PMF.pure_apply]
  simp only [List.mem_map, exists_exists_and_eq_and, true_eq_decide_iff]
theorem broken_le (hG : G.Ok) (A : Adversary G (List KeyInfo)) : (game (broken fun key s => ∃ j, (j, key) ∈ s.reports)).chance A ≤ blameError G := by
  refine (Correct.chance_le hG (fun y z => broken (fun key s => ∃ j, (j, key) ∈ s.reports) y z.2) A true fun g y z hz _ whole => ?_).trans_eq
    (by simp only [if_true, blameError]; ring)
  refine broken_at.trans (if_neg fun ⟨key, _, ⟨j, hj⟩, bad⟩ => ?_)
  obtain ⟨k, hk⟩ : ∃ k, ∀ x ∈ z.2.1.reports, x.2.keyNo = key.keyNo → z.2.1.Consistent (g (.a x.2.rho)) x.2 k := by_contra fun e => whole rfl ⟨_, e⟩
  exact bad ⟨⟨k, hk _ hj rfl⟩, fun i => (glob hG (planned G hG) hz).single i _⟩
def misledAt (J : Namer D α) : α → Seats D → X Bool := fun a s =>
  (fun l => decide (true ∈ l)) <$> (J a s.log s.desk).mapM fun x => misled x s.log (mine s.recs) s.desk
theorem some_of {o : Oracles} {f : β → X Bool} {l : List β} : ∀ r ∈ (fixed o (l.mapM f)).support, true ∈ r → ∃ x ∈ l, fixed o (f x) true ≠ 0 := by
  induction l with
  | nil => intro r m u; cases (PMF.mem_support_pure_iff ..).1 m; cases u
  | cons x l ih =>
    intro r m u
    rw [List.mapM_cons, Hop.fixed_bind, PMF.mem_support_bind_iff] at m
    obtain ⟨a, ma, m⟩ := m
    rw [Hop.fixed_bind, PMF.mem_support_bind_iff] at m
    obtain ⟨r', mr, m⟩ := m
    cases (PMF.mem_support_pure_iff ..).1 m
    rcases List.mem_cons.1 u with rfl | u
    · exact ⟨x, List.mem_cons_self, ma⟩
    · exact (ih r' mr u).imp fun _ v => ⟨List.mem_cons_of_mem _ v.1, v.2⟩
theorem misled_some {J : Namer D α} {o : Oracles} {a s} (u : fixed o (misledAt J a s) true ≠ 0) : ∃ x, fixed o (misled x s.log (mine s.recs) s.desk) true ≠ 0 := by
  rw [misledAt, Hop.fixed_map] at u
  obtain ⟨r, m, e⟩ := (PMF.mem_support_map_iff ..).1 u
  exact (some_of r m (of_decide_eq_true e)).imp fun _ v => v.2
theorem misled_opens (J : Namer D α) (A : Threshold.Adversary (layered D) α) : misleads J A ≤ (keyed G).chance ((worldBy D (misledAt J)).run A) := by
  refine opens_by _ (fun g x c s e st => le_of_eq ?_) A
  have e₁ : (fun i => (c.state i).1.1) = mine s.recs := funext fun i => (st i).1
  have e₂ : (fun i => (c.state i).2) = s.desk := funext fun i => (st i).2
  dsimp only
  rw [e, e₁, e₂, Functor.map_map, misledAt, lifted, Hop.via_map]
  exact congrArg (fun f => fixed g (f <$> _) true) (funext fun _ => decide_eq_decide.2 Iff.rfl)
theorem misled_lost (J : Namer D α) (o : Oracles) (a : α) (s : Seats D) (b : ¬ Budget s.log) : fixed o (misledAt J a s) true = 0 := by_contra fun u => by
  obtain ⟨x, u⟩ := misled_some u
  obtain ⟨_, _, _, -, -, -, -, _, _, h, -⟩ := Correct.fails_spec u
  exact b h.2
theorem misled_ends (hG : G.Ok) (J : Namer D α) (a : α) {w : Core.Both D} {m} (h : w.Inv m) (ap : Core.Apart w.s.seen) :
    fixed (Core.ora w.g) (misledAt J a w.S) true ≤ fixed (Core.ora w.g) (broken (fun _ _ => True) w.B.log.pub.1 w.z.2) true := by
  by_cases u : fixed (Core.ora w.g) (misledAt J a w.S) true = 0
  · rw [u]; exact zero_le
  · obtain ⟨x, u⟩ := misled_some u
    have := broken_of hG h ap x u
    rw [broken_at, if_pos ⟨_, this.1, trivial, this.2⟩]; exact PMF.coe_le_one _ _
theorem opens : Opens := fun G V α D J A n₀ M₀ S₀ M v hG room rep grows hv hM => by
  intro c
  have k : Ends (misleads J A) (misledAt J) (keptKeys D) (broken fun _ _ => True) A :=
    ⟨misled_opens J A, guarded_by _ A, Core.books_by (misled_lost J) (fun o x w m h ap e => e ▸ misled_ends hG J x h ap)
      Core.all_steps (fun _ _ h => h.mono (Nat.le_succ _)) hG room hM, Naming.names_by G _, game_by _ _ A⟩
  refine near_up (near_by (eight Core.toBooks) hG room ⟨grows.1, grows.2.1, fun n n' μ l p => (grows.2.2 n n' μ l p).1⟩
    (grows.2.2 _ _ _ le_rfl (by positivity)).2 hv hM k) le_rfl (add_le_add ((reported_by rep (fun o y s t => ?_) A).trans (broken_le hG _)) le_rfl)
  rw [broken_at, broken_at]
  split_ifs with u v
  exacts [le_rfl, (v (u.imp fun _ z => ⟨z.1, t _ z.1, z.2.2⟩)).elim, zero_le, le_rfl]
theorem opensClassical : OpensClassical := fun G V α D J A n₀ M₀ S₀ M q hG room rep a hM =>
  add_of_near (opens G V α D J A n₀ M₀ S₀ M (.counted q) hG room rep (gainsGrow.1 q) ((tools.meets _ _ _ _ _).1 A q a) hM) (by unfold blameError checkError; positivity)
theorem opensQuantum : OpensQuantum := fun G V α D J A n₀ M₀ S₀ M q d k hG room rep caps hM =>
  opens G V α D J A.shadow n₀ M₀ S₀ M (.quantum q d k) hG room rep (gainsGrow.2 q d k) ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A q d k caps) hM
theorem collide_floor (q d h n : ℕ) (μ : ℝ) (m : 0 ≤ μ) : 8 * ((d : ℝ) + h) * (q + h) ^ 2 * μ ≤ (Gains.quantum q d h).collide 1 n μ := by
  simp only [Gains.quantum]
  have i : max (2 * ((1 : ℕ) : ℝ) - 1) 0 = 1 := by norm_num
  rw [i]
  simp only [Nat.cast_one, one_mul]
  have u : (0 : ℝ) ≤ 2 * ((d : ℝ) + h) * (q + h) := by positivity
  have s := Real.sq_sqrt u
  have r := Real.sqrt_nonneg (2 * ((d : ℝ) + h) * (q + h))
  have n0 : (0 : ℝ) ≤ n := by positivity
  have c0 : (0 : ℝ) ≤ (q : ℝ) + h := by positivity
  calc 8 * ((d : ℝ) + h) * (q + h) ^ 2 * μ = (4 * (2 * ((d : ℝ) + h) * (q + h))) * ((q + h) * μ) := by ring
    _ ≤ _ := by
      apply mul_le_mul _ (mul_le_mul_of_nonneg_right (by linarith) m) (by positivity) (by positivity)
      nlinarith
set_option exponentiation.threshold 1100
theorem root_upto {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := Real.sqrt_le_iff.2 ⟨hy, h⟩
theorem upto_of_near {l r x e a b : ℝ} (n : Near l r x e) (h0 : 0 ≤ l) (ha : 0 ≤ a) (hx : x ≤ b) (he : r + e ≤ a ^ 2) : l ≤ (a + b) ^ 2 := by
  have : √l ≤ a + b := le_trans n (add_le_add (root_upto ha he) hx)
  calc l = √l ^ 2 := (Real.sq_sqrt h0).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
theorem collide_upto (q d h n : ℕ) (μ y : ℝ) (m : 0 ≤ μ) (hy : 0 ≤ y) (s : 2 * ((d : ℝ) + h) * (q + h) ≤ y ^ 2) :
    (Gains.quantum q d h).collide 1 n μ ≤ (2 * y + n) ^ 2 * ((q + h + n) * μ) := by
  simp only [Gains.quantum]
  have i : max (2 * ((1 : ℕ) : ℝ) - 1) 0 = 1 := by norm_num
  rw [i]
  simp only [Nat.cast_one, one_mul]
  have := root_upto hy s
  gcongr
/-- The whole quantum bound with one key: at most 1.001 times 2^-146 at 2^128 calls in 2^64 layers beside 2^64 classical calls. -/
theorem whole_shallow (G : Setup) (a : G.n = 128) (b : G.maxRuns = 2 ^ 64) (k : G.maxKeys = 1) (l : ℝ) (h0 : 0 ≤ l) :
    let v := Gains.quantum (2 ^ 128) (2 ^ 64) (2 ^ 64); let c := 2 ^ 40 + own G (2 ^ 56)
    Near l (blameError G) (rootTerm v G c (2 ^ 56)) (addedTerm v G c (2 ^ 56)) → l ≤ 1.001 / 2 ^ 146 := by
  intro v c n
  have cl := collide_upto (2 ^ 128) (2 ^ 64) (2 ^ 64) c (1 / 2 ^ 512) (2 ^ 98) (by positivity) (by positivity) (by norm_num)
  refine (upto_of_near (a := 1.0001 / 2 ^ 73) (b := 1 / 2 ^ 94) n h0 (by positivity) ?_ ?_).trans (by norm_num)
  · simp only [rootTerm, v, c, Gains.quantum, own, secrets, a]
    refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (root_upto (y := 1 / 2 ^ 124) (by positivity) (by norm_num))
      (by norm_num)) (by norm_num)) (root_upto (y := 1 / 2 ^ 99) (by positivity) (by norm_num)))
      (mul_le_mul_of_nonneg_left (root_upto (y := 1 / 2 ^ 96) (by positivity) (by norm_num)) (by norm_num))) (by norm_num)
  · unfold addedTerm
    refine le_trans (add_le_add le_rfl (add_le_add (add_le_add le_rfl cl) le_rfl)) ?_
    simp only [blameError, checkError, v, c, Gains.quantum, own, secrets, a, b, k]
    norm_num
/-- At full depth, 2^128 calls and no classical call, it is at most 2^-123. -/
theorem whole_deep (G : Setup) (a : G.n = 128) (b : G.maxRuns = 2 ^ 64) (k : G.maxKeys = 1) (l : ℝ) (h0 : 0 ≤ l) :
    let v := Gains.quantum (2 ^ 128) (2 ^ 128) 0; let c := 2 ^ 40 + own G (2 ^ 56)
    Near l (blameError G) (rootTerm v G c (2 ^ 56)) (addedTerm v G c (2 ^ 56)) → l ≤ 1 / 2 ^ 123 := by
  intro v c n
  have cl := collide_upto (2 ^ 128) (2 ^ 128) 0 c (1 / 2 ^ 512) (1.415 * 2 ^ 128) (by positivity) (by positivity) (by norm_num)
  refine (upto_of_near (a := 1.42 / 2 ^ 63) (b := 1.001 / 2 ^ 63) n h0 (by positivity) ?_ ?_).trans (by norm_num)
  · simp only [rootTerm, v, c, Gains.quantum, own, secrets, a]
    refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (root_upto (y := 1 / 2 ^ 92) (by positivity) (by norm_num))
      (by norm_num)) (by norm_num)) (root_upto (y := 1 / 2 ^ 99) (by positivity) (by norm_num)))
      (mul_le_mul_of_nonneg_left (root_upto (y := 1 / 2 ^ 64) (by positivity) (by norm_num)) (by norm_num))) (by norm_num)
  · unfold addedTerm
    refine le_trans (add_le_add le_rfl (add_le_add (add_le_add le_rfl cl) le_rfl)) ?_
    simp only [blameError, checkError, v, c, Gains.quantum, own, secrets, a, b, k]
    norm_num
theorem opensFigures : OpensFigures := fun G a b => by
  refine ⟨fun c => ?_, fun c => ?_, ?_, ?_, ?_, le_trans (by norm_num) (collide_floor _ _ _ _ _ (by positivity)),
    le_trans (by norm_num) (collide_floor _ _ _ _ _ (by positivity)), le_trans (by norm_num) (collide_floor _ _ _ _ _ (by positivity)),
    fun c l h0 => ⟨whole_shallow G a b c l h0, whole_deep G a b c l h0⟩⟩
  all_goals simp only [blameError, checkError, addedTerm, Gains.counted, own, secrets, *]
  all_goals norm_num
end MoulinMajority.Sealed.Identify
