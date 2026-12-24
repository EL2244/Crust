import HelpedWhiteout.Proof.PoolStep
/-! # All nonces go to the game on vectors -/
noncomputable section
namespace HelpedWhiteout.Sessions.Pool
open Common Common.Hop Classical Finset Function
open scoped ENNReal
variable {G : Setting} {w : ℕ} {Q α : Type} {R : Q → Type}

theorem calls_false (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem map_decide (p : PMF Prop) : p.map (fun a => decide a) true = p True := by
  rw [PMF.map_apply, tsum_eq_single True fun a n => by rw [if_neg fun e => n (eq_true (of_decide_eq_true e.symm))]]; simp
theorem countable_pt (z : Pt G) : Countable z.Ans := by rcases z with (y | x) | z <;> infer_instance
def simHost (x : Call G) (u : Given G × Log G × Kept G) : Low G (x.Reply × Given G × Log G × Kept G) :=
  (fun r => (r.1, u.1, r.2)) <$> step (sim u.1) x u.2
/-- The simulator's host and last step over the game on nonces with the secret `s`. -/
def hostOn (A : Mat) (s : Pair) (x : Call G) (u : (Given G × Log G × Kept G) × Nonces.Count Place × (Place → Pair)) :
    On G (x.Reply × (Given G × Log G × Kept G) × Nonces.Count Place × (Place → Pair)) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (simHost x u.1).serve (down (Nonces.real G.row A s)) u.2
def lastOn (f : Output w) (u : (Given G × Log G × Kept G) × Nonces.Count Place × (Place → Pair)) : On G Bool :=
  (fun r => decide (won f r.1 r.2 u.1.2.2)) <$> verified (aheadH true · u.1.2.2) (.of u.1.1.a u.1.1.t) f
def givenOf (a : Rho × Mat) (s : Pair) (v : Party G → Share G) : Given G := ⟨a, image a.2 s, fun i => if i ∈ G.C then v i else 0⟩
def pooled (B : Caller G w) : On G Bool := do
  let A ← sample (unif Mat); let s ← sample (gauss₂ G.π1 G.π2); let rho ← sample (unif Rho); let v ← sample (unif (Party G → Share G))
  let i := givenOf (rho, A) s v
  (B i).serve (hostOn A s) ((i, .empty, .empty), .empty, 0) >>= fun r => lastOn r.1 r.2
theorem chance_pooled (B : Caller G w) :
    Nonces.chance G.row G.π1 G.π2 (player won B) = (lazy Pt.law (pooled B) (fun _ => none) true).toReal := by
  rw [Nonces.chance, Pr, ← map_decide]
  refine congrArg (fun p : PMF Bool => (p true).toReal) ?_
  refine (PMF.map_bind ..).trans (congrArg (unif Mat).bind (funext fun A => ?_))
  refine (PMF.map_bind ..).trans (congrArg (gauss₂ G.π1 G.π2).bind (funext fun s => ?_))
  refine (congrArg _ (law_beside (G := G) _ _ _)).trans ((lazy_map ..).symm.trans (congrArg (lazy Pt.law · _) ?_))
  refine congrArg (Prog.draw _) (funext fun rho => congrArg (Prog.draw _) (funext fun v => ?_))
  have tw (f : Output w) (K : Kept G) (pk) := twin_verified (h := Nonces.real G.row A s) (twin_readH · K) pk f
  show (fun a => decide a) <$> Prod.fst <$> Prog.serve _ ((B (givenOf (rho, A) s v)).serve simHost
    (givenOf (rho, A) s v, .empty, .empty) >>= fun r => (fun x => won r.1 x.1 x.2 r.2.2.2) <$>
      verified (readH · r.2.2.2) (.of r.2.1.a r.2.1.t) r.1) _ = (B (givenOf (rho, A) s v)).serve (hostOn A s) _ >>= _
  simp only [serve_seq, serve_serve_pair, bind_map_left, _root_.map_bind, serve_map, tw _ _ _ _, Functor.map_map]
  rfl

/-- At a fixed table the run on true nonces is simulated until the charges pass the limit. -/
theorem run_le (hC : #G.C ≤ G.f) (hT : G.f < G.T) (g : (z : Pt G) → Pt.Ans z) (i₀ : Given G) (s : Pair) (ht : i₀.t = image i₀.a.2 s)
    (p : Prog (Call G) Call.Reply (Output w)) :
    val (fun x (u : (Given G × Pair) × Log G × Kept G × (Place → Pair)) =>
        fixed g ((fun r => (r.1, u.1, r.2)) <$> step (ahead true u.1.1 u.1.2) x u.2))
      (fun f u => fixed g ((fun r => decide (unset f r.1 r.2 u.1.1 u.2.1 u.2.2)) <$>
        verified ((ahead true u.1.1 u.1.2).h · u.2.2) (.of u.1.1.a u.1.1.t) f) true) p ((i₀, s), .empty, .empty, 0) ≤
    val (fun x u => fixed g (hostOn i₀.a.2 s x u)) (fun f u => fixed g (lastOn f u) true) p ((i₀, .empty, .empty), .empty, 0) := by
  have good (x) (u : (Given G × Pair) × Log G × Kept G × (Place → Pair)) (h : Good u.2.1 u.2.2.1) :=
    leaves_fixed (ahead_good true u.1.1 u.1.2 x u.2.2.2 h) g
  refine val_le_dead (o := fun _ => false) (fun _ u u' => ∃ L K k Y, u = ((i₀, s), L, K, Y) ∧ u' = ((i₀, L, K), k, Y) ∧
    Good L K ∧ Match i₀.a.2 L K k Y) (fun u => Good u.2.1 u.2.2.1 ∧ ¬ u.2.2.1.Spent) ?_ ?_ ?_ ?_ p 0 _ _
    (calls_false p) ⟨_, _, _, _, rfl, rfl, ⟨.empty, fun _ n => (n rfl).elim⟩, .empty⟩
  · intro x u d r m
    rw [fixed_map] at m
    obtain ⟨r', m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨(good x u d.1 r' m').1, mt (good x u d.1 r' m').2 d.2⟩
  · intro f u d
    rw [fixed_map, map_true]
    exact (congrArg _ (funext fun r => if_neg fun e => d.2 (of_decide_eq_true e).2.2)).trans (avg_const _ 0)
  · rintro - f _ _ ⟨L, K, k, Y, rfl, rfl, -, m⟩
    rw [lastOn, fixed_map, fixed_map, map_true, map_true]
    refine avg_le_avg fun r _ => ?_
    by_cases e : unset f r.1 r.2 i₀ L (K, Y)
    · rw [decide_eq_true e, decide_eq_true (show won f r.1 r.2 K from ⟨e.1, m.alive, e.2.1⟩)]
    · rw [decide_eq_false e]; exact zero_le
  · rintro - x _ _ F F' - ⟨L, K, k, Y, rfl, rfl, h, m⟩ dead le
    simp only [hostOn, simHost, serve_map, avg_fmap]
    refine (avg_le_avg (F' := fun r => if Good r.2.1 r.2.2.1 then F (r.1, (i₀, s), r.2) else 0) fun r a =>
      (if_pos (good x ((i₀, s), L, K, Y) h r a).1).ge).trans (step_le g hC hT ht x h m (fun r L K Y n => ?_) fun r L K k Y m => ?_)
    · dsimp only; split_ifs with c
      exacts [dead _ _ ⟨c, n⟩, rfl]
    · dsimp only; split_ifs with c
      exacts [le _ _ _ ⟨_, _, _, _, rfl, rfl, c, m⟩, zero_le]
theorem avg_keyed (key : PMF Pair) (F : Given G × Pair → ℝ≥0∞) : avg (keyed key) F = avg (unif Mat) fun A => avg key fun s =>
    avg (unif Rho) fun rho => avg (unif (Party G → Share G)) fun v => F (givenOf (rho, A) s v, s) := by
  refine (mean_bind ..).trans ((mean_unif_prod _).trans ((mean_comm ..).trans (congrArg _ (funext fun A => ?_))))
  refine Eq.trans ?_ (mean_comm ..)
  exact congrArg _ (funext fun rho => (mean_bind ..).trans (congrArg _ (funext fun s => (mean_bind ..).trans
    (congrArg _ (funext fun v => avg_pure ..)))))

theorem _root_.HelpedWhiteout.Sessions.Plan.pools : Plan.Pools := fun G hC hT w B => by
  have := countable_pt (G := G)
  rw [chance_pooled, aheadGame, gameOf, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine (lazy_le Pt.law _ (pooled B) (pure false) 1 0 fun g => le_add_right (le_add_right ?_)).trans_eq (by simp [lazy_pure])
  rw [one_mul, ← avg_true, ← avg_true]
  simp only [play, pooled, avg_seq g (sample _), avg_seq g (_ <$> _), avg_fmap, avg_sample, avg_true, fixed_run]
  rw [avg_keyed]
  refine avg_le_avg fun A _ => avg_le_avg fun s _ => avg_le_avg fun rho _ => avg_le_avg fun v _ => ?_
  refine le_of_eq_of_le ?_ (run_le hC hT g (givenOf (rho, A) s v) s rfl (B (givenOf (rho, A) s v)))
  exact fixed_run g (fun x (u : (Given G × Pair) × Log G × Kept G × (Place → Pair)) =>
    (fun r => (r.1, u.1, r.2)) <$> step (ahead true u.1.1 u.1.2) x u.2) (fun f u =>
    (fun r => decide (unset f r.1 r.2 u.1.1 u.2.1 u.2.2)) <$>
      verified ((ahead true u.1.1 u.1.2).h · u.2.2) (.of u.1.1.a u.1.1.t) f) _ _
end HelpedWhiteout.Sessions.Pool
