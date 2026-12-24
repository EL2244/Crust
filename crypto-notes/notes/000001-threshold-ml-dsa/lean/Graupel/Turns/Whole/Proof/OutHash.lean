import Graupel.Turns.Whole.Proof.Real
import Graupel.Turns.Whole.Proof.TopPlan
/-! # Graupel with tokens: random functions in place of the PRF, and collisions of the hash -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Function Common Common.Threshold Common.Hop Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (serve_kept serve_map map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed)
open Graupel.Out (serve_onto lazy_side)
open scoped ENNReal
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator}
variable (F : Primitives E) (Z : Sizes) (C : Finset Party) (win : Goal (scheme F Z) α)

def cell (z : Oracle) : Prog Cell Cell.Ans z.Ans := call (Sum.inl z)
def tabled (c : PairCall) : Prog Cell Cell.Ans c.Ans := call (Sum.inr c)
theorem pair_random (A : Adversary F Z α) : (pairPrf F false).chance (fun _ => (toPairPrf F Z C win).run A ()) =
    (lazy Cell.dist (run F Z C win cell (routed F C cell tabled (approving F tabled)) A) (fun _ => none) true).toReal := by
  rw [pairPrf, chance_on, play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure, toPairPrf,
    playing_run, lazy_side,
    ← Moment.tables.1 _ _ _ _ Cell.Ans _ Cell.dist Sum.swap (fun | .inl _ => id | .inr _ => id) _ Sum.swap_leftInverse.injective
      fun | .inl _ | .inr _ => PMF.map_id _]
  simp only [run_via, routed_via, approving_via]
  rfl

/-! ## The game with the list of hashed inputs -/
/-- A step on a command or a message. -/
def moved (s : State E) (r : ℕ) (x : Command types ⊕ Input) : Code E (Output × State E) :=
  (input Z s.secrets x).elim (pure (.refused, s)) (step Z s r)
section
variable (ora : (z : Oracle) → Prog Q R z.Ans) (hidden : (c : PairCall) → Prog Q R c.Ans)
/-- The game's answers, with the list of hashed inputs. -/
def listed := hosting F Z (fun z _ u => (·, u) <$> ora z) fun r x s _ u =>
  (step Z s r x).serve (listing F C ora hidden s.secrets) u
theorem listed_step (i r x g u) : listed F Z C ora hidden (.step i r x) (g, u) = if Allowed F Z g.log i r x then
      (fun y => (some (y.1.1, []), after F Z g i r x y.1, y.2)) <$>
        (moved Z (g.state i) r x).serve (listing F C ora hidden (g.state i : State E).secrets) u
    else pure (none, g, u) := by
  rw [listed, hosting_step]
  unfold moved
  cases input Z (g.state i : State E).secrets x <;> rfl
/-- The run with this list and the last step last. -/
def recorded (last : α → Conf F Z × Seen E → Prog Q R β) (A : Adversary F Z α) : Prog Q R β :=
  play ((fun y => (y.1, y.2, [])) <$> opening F Z C fun z => ora (.inl z)) (listed F Z C ora hidden) last A
/-- The verdict of a goal. -/
def verdict (a : α) (g : Conf F Z) : Prog Q R Bool := (fun b => decide b) <$> (win a g).via ora
variable (f : (x : Q) → Prog Q' R' (R x))
theorem listing_via (p x l) : (listing F C ora hidden p x l).via f =
    listing F C (fun z => (ora z).via f) (fun c => (hidden c).via f) p x l := by
  simp only [listing, Hop.via_map, routed_via, approving_via]
theorem recorded_via (last : α → Conf F Z × Seen E → Prog Q R β) (A) : (recorded F Z C ora hidden last A).via f =
    recorded F Z C (fun z => (ora z).via f) (fun c => (hidden c).via f) (fun a g => (last a g).via f) A := by
  simp only [recorded, listed, via_play, Hop.via_map, opening_via, hosting_via, Hop.via_serve, listing_via]
theorem verdict_via (a g) : (verdict F Z win ora a g).via f = verdict F Z win (fun z => (ora z).via f) a g := by
  simp only [verdict, Hop.via_map, Proof.Text.via_twice]
end
/-- The run up to the last step, with the list of hashed inputs. -/
def stage (hidden : (c : PairCall) → Prog Cell Cell.Ans c.Ans) (A : Adversary F Z α) :
    Prog Cell Cell.Ans (α × Conf F Z × Seen E) :=
  opening F Z C (fun z => cell (.inl z)) >>= fun y => (A y.1).serve (listed F Z C cell hidden) (y.2, [])
theorem recorded_stage (hidden) (last : α → Conf F Z × Seen E → Prog Cell Cell.Ans β) (A) :
    recorded F Z C cell hidden last A = stage F Z C hidden A >>= fun r => last r.1 r.2 := by
  simp only [recorded, play, stage, map_then, then_assoc]
theorem run_stage (hidden A) : run F Z C win cell (routed F C cell hidden (approving F hidden)) A =
    stage F Z C hidden A >>= fun r => verdict F Z win cell r.1 r.2.1 := by
  simp only [run, play, stage, map_then, then_assoc]
  refine congrArg _ (funext fun y => ?_)
  rw [← serve_onto (H := listed F Z C cell hidden) (fun s => (s.1, ())) ?_ (A y.1) (y.2, []), map_then]
  · rfl
  rintro (z | ⟨i, n, x⟩ | i | ⟨_, x⟩) ⟨g, l⟩
  · refine (map_twice ..).trans ((map_twice ..).trans (Eq.symm ?_))
    exact map_twice ..
  · rw [listed, hosting_step, hosting_step]
    split_ifs
    · cases input Z (g.state i : State E).secrets x
      · rfl
      simp only [Option.elim, stepping]
      rw [← serve_kept (h := fun x u => (·, u) <$> routed F C cell hidden (approving F hidden) _ x) fun _ => rfl,
        ← serve_onto (H := listing F C cell hidden (g.state i : State E).secrets) (fun _ => ()) ?_ _ l]
      · refine (map_twice ..).trans (Eq.symm ?_)
        exact map_twice ..
      exact fun _ _ => map_twice ..
    · rfl
  · rfl
  · exact x.elim
/-- The verdict, lost at a collision among the hashed inputs. -/
def checked (a : α) (g : Conf F Z × Seen E) : Prog Cell Cell.Ans Bool :=
  (· && decide (Apart F g.2)) <$> verdict F Z win cell a g.1
theorem hashes (A : Adversary F Z α) :
    (lazy Cell.dist (run F Z C win cell (routed F C cell tabled (approving F tabled)) A) (fun _ => none) true).toReal ≤
    (lazy Cell.dist (stage F Z C tabled A >>= fun r => checked F Z win r.1 r.2) (fun _ => none) true).toReal +
      advCollision F Z C A := by
  have e : raise (recorded F Z C (fun z => call (Sum.inr (Sum.inl z))) (fun c => call (Sum.inr (Sum.inr c)))
      (toCollision F Z C).last A) = stage F Z C tabled A >>= fun r =>
        pure ((r.2.2 ×ˢ r.2.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2) := by
    exact (recorded_via ..).trans (recorded_stage F Z C tabled _ A)
  rw [advCollision, collision, odds, fixed_map]
  erw [fixed_aside, e, ← lazy_map]
  rw [run_stage, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  have key {a b c : ℝ≥0∞} (h : a ≤ 1 * b + c + 0) : a ≤ b + c := by simpa using h
  erw [then_map _ (stage F Z C tabled A)]
  refine key (lazy_le Cell.dist _ _ _ 1 0 fun g => ?_)
  simp only [fixed_bind, bind_true, one_mul, add_zero, ← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  by_cases h : Apart F r.2.2
  · simp only [checked, h, decide_true, Bool.and_true]
    exact le_add_right (congrArg (fixed g · true) (id_map _).symm).le
  · refine le_add_left ((PMF.coe_le_one ..).trans (le_of_eq (Eq.symm ?_)))
    simp only [Apart, not_forall] at h
    obtain ⟨a, ha, b, hb, hit, ne⟩ := h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
      (p := fun x : Hashed E × Hashed E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))).2
      ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, decide_eq_true ⟨ne, hit⟩⟩)
    exact (congrArg (PMF.pure · true) (decide_eq_true ⟨p, hp, of_decide_eq_true (List.find?_some
      (p := fun x : Hashed E × Hashed E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) hp)⟩)).trans (PMF.pure_apply_self _)
/-- The game ideal for any goal on forgeries. -/
def idealFor (win : Goal (scheme F Z) (Forgery types)) (strict : Bool) : Game (Given E) (Moves F Z) (Forgery types) :=
  .on Cell.dist ((fun y => (y.1, y.2, [])) <$> opening F Z C fun z => cell (.inl z)) (listed F Z C cell freshly)
    fun f g => do
      let b ← verdict F Z win cell f g.1
      let μ (m : Bytes) := digest (fun x => cell (.inl (.H x))) g.1.log.pub.pk m
      let own ← μ f.msg
      let others ← ((named F Z g.1.log).filter (· ≠ f.msg)).mapM μ
      pure (b && decide (Apart F g.2 ∧ (strict → own ∉ others)))
theorem ideal_for (strict : Bool) : ideal F Z C strict = idealFor F Z C (clean F Z) strict := by
  unfold ideal idealFor listed verdict cell
  rfl
theorem checked_le (win : Goal (scheme F Z) (Forgery types)) (A : Adversary F Z (Forgery types)) :
    (lazy Cell.dist (stage F Z C freshly A >>= fun r => checked F Z win r.1 r.2) (fun _ => none) true).toReal ≤
      (idealFor F Z C win false).chance A := by
  erw [idealFor, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => le_of_eq ?_)
  refine Eq.trans ?_ (congrArg (fixed g · true) (recorded_stage F Z C freshly _ A)).symm
  simp only [fixed_bind, bind_true]
  refine congrArg _ (funext fun r => ?_)
  simp only [checked, Bool.false_eq_true, false_imp_iff, and_true, avg_const, fixed_map, map_true]
  refine congrArg _ (funext fun b => ?_)
  cases (b && decide (Apart F r.2.2)) <;> first | exact (PMF.pure_apply_self _).symm | exact (PMF.pure_apply_of_ne _ _ (by decide)).symm
end Graupel.Turns.Whole
