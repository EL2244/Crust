import Graupel.Turns.Crew.Proof.FollowJoinGrow
/-! # Graupel by turns: the last hop from its moves -/
noncomputable section
namespace Graupel.Turns.Crew.Follow
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (map_twice)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) (g : (c : Cells) → c.Ans)

/-- The verdict of Graupel's game on the wrapper's forgery. -/
def winLast (f : Forgery types) (t : Right F Z) : Here Bool := ((toGraupel F Z C).last f t.1).serve (lowHost F Z C) t.2 >>=
  fun y => Graupel.verdict F.toPrimitives (Z.f + 1) Z.N .answered oraCell y.1 y.2.1
/-- The search of the wrapper's list. -/
def hitLast (_ : Forgery types) (t : Right F Z) : Here Bool :=
  pure (hit F ((t.1.2.hashed ×ˢ t.1.2.hashed).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))
theorem win_eq (A : Adversary F Z (Forgery types)) :
    (prf F.toPrimitives false).chance (fun _ => (toPrf F.toPrimitives (Z.f + 1) Z.N .answered C).run (wrapped F Z C A) ()) =
      (lazy Cells.dist (play (rightFirst F Z C) (rightHost F Z C) (winLast F Z C) A) (fun _ => none) true).toReal := by
  refine (random_eq ..).trans ((around F Z C _ _ A).trans (congrArg (fun p => (lazy Cells.dist p (fun _ => none) true).toReal)
    (play_congr rfl rfl (funext fun f => funext fun t => congrArg _ (funext fun y => Out.verdict_via ..)) _)))
theorem hit_eq (A : Adversary F Z (Forgery types)) : advCollision F Z C A =
    (lazy Cells.dist (play (rightFirst F Z C) (rightHost F Z C) (hitLast F Z) A) (fun _ => none) true).toReal :=
  (collision_eq ..).trans (around F Z C _ _ A)
theorem hit_true {l : List (HashInput E)} (h : ¬ Apart F.toPrimitives l) :
    hit F ((l ×ˢ l).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2) = true := by
  simp only [Apart, not_forall] at h
  obtain ⟨a, ha, b, hb, same, ne⟩ := h
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
    (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))).2
    ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, decide_eq_true ⟨ne, same⟩⟩)
  exact decide_eq_true ⟨p, hp, of_decide_eq_true (List.find?_some
    (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) hp)⟩

variable (moment : Moment)
abbrev Run' := Prog (Move (scheme F Z)) (Moves F Z) (Forgery types)
def leftVal : Run' F Z → Left F Z → ℝ≥0∞ := val (fun x s => fixed g (leftHost F Z C x s))
  fun f s => fixed g (Ghost.last F Z call (forging F Z moment) f s) true
def rightVal : Run' F Z → Right F Z → ℝ≥0∞ := val (fun x t => fixed g (rightHost F Z C x t))
  fun f t => fixed g (winLast F Z C f t) true + fixed g (hitLast F Z f t) true
theorem left_le_one (p s) : leftVal F Z C g moment p s ≤ 1 :=
  (avg_le_avg fun _ _ => PMF.coe_le_one ..).trans (avg_const ..).le
/-- Once the list holds a collision, the search finds one. -/
theorem right_one (p : Run' F Z) : ∀ t : Right F Z, ¬ Apart F.toPrimitives t.1.2.hashed → 1 ≤ rightVal F Z C g p t := by
  induction p with
  | ret f =>
    intro t h
    rw [rightVal, val_ret]
    refine le_add_left ?_
    rw [hitLast, hit_true F h]
    exact (PMF.pure_apply_self _).ge
  | draw q k ih =>
    exact fun t h => le_of_le_of_eq ((avg_const q 1).ge.trans (avg_le_avg fun b _ => ih b t h)) (val_draw ..).symm
  | ask x k ih =>
    intro t h
    refine le_of_le_of_eq ((avg_const _ 1).ge.trans (avg_le_avg fun r m => ih r.1 r.2 fun a => h ?_)) (val_ask ..).symm
    have sub := mem_fixed (right_grows x t) g r m
    exact fun x hx y hy => a x (sub hx) y (sub hy)
variable {F Z C g} {table : Table} {handle : Digest}
theorem sim_all (h₁ : Oracles) (h₂ : Openings) (h₃ : Approvings) (h₄ : Others) (pure' : Pure) (keeps : Keeps) (one : OneSet)
    (x : Move (scheme F Z)) : Sim F Z C g table handle x := by
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact h₁ keeps one E F Z C g table handle z
  · have other (no : ∀ p, ∀ z ∈ input Z p x, ∃ y, z = .other y) := h₄ keeps one pure' E F Z C g table handle i r x no
    have ite {c : Prop} {_ : Decidable c} {a z : Input} (m : z ∈ (if c then some a else none)) : z = a := by
      split_ifs at m; exacts [(Option.some.inj m).symm, nomatch m]
    rcases x with (_ | _ | ⟨h, S, msg, _ | _ | _ | _⟩ | _ | (_ | _ | _ | _)) | y
    case inl.sign.opening => exact h₂ keeps one pure' E F Z C g table handle i r _ fun p z m => ⟨_, _, _, _, ite m⟩
    case inl.sign.approval => exact h₃ keeps one pure' E F Z C g table handle i r _ fun p z m => ⟨_, _, _, _, ite m⟩
    case inl.other.helping => exact h₂ keeps one pure' E F Z C g table handle i r _ fun p z m => ⟨_, _, _, _, ite m⟩
    case inl.other.start => exact other fun p z m => ⟨_, ite m⟩
    case inr => exact other fun p z m => by cases y <;> first | exact ⟨_, (Option.some.inj m).symm⟩ | exact nomatch m
    all_goals exact other fun p z m => nomatch m
  · intro s t X X' tied le _ _
    exact (avg_pure ..).trans_le ((le none s t tied).trans_eq (avg_pure ..).symm)
  · exact x.elim
theorem run_le (sim : ∀ x, Sim F Z C g table handle x) (ends : ∀ f s t, Tied F Z C g table handle s t →
      fixed g (verdict F Z (forging F Z moment) f s.1.log) true ≤ fixed g (winLast F Z C f t) true) (p : Run' F Z) :
    ∀ s t, Tied F Z C g table handle s t → leftVal F Z C g moment p s ≤ rightVal F Z C g p t := by
  induction p with
  | ret f =>
    intro s t h
    rw [leftVal, rightVal, val_ret, val_ret]
    refine le_add_right ?_
    have apart : Apart F.toPrimitives s.2.2.hashed := fun x hx y hy => h.hashed.2 x (h.hashed.1 hx) y (h.hashed.1 hy)
    rw [Ghost.last, if_pos apart, via_self]
    exact ends f s t h
  | draw q k ih => exact fun s t h => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b s t h).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    intro s t h
    rw [leftVal, rightVal, val_ask, val_ask]
    exact sim x s t (fun y => leftVal F Z C g moment (k y.1) y.2) (fun y => rightVal F Z C g (k y.1) y.2) h
      (fun r s' t' h' => ih r s' t' h') (fun _ => left_le_one ..) fun r t' no => right_one F Z C g (k r) t' no
theorem joined : Joined := fun h₁ h₂ h₃ h₄ ends pure' keeps one E F Z C moment A room => by
  refine le_of_le_of_eq ?_ (congrArg₂ (· + ·) (hit_eq F Z C A) (win_eq F Z C A)).symm
  rw [add_comm, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine (chance_on ..).trans_le (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_)
  have key {a b c : ℝ≥0∞} (h : a ≤ 1 * b + c + 0) : a ≤ b + c := by simpa using h
  refine key (lazy_le Cells.dist _ _ _ 1 0 fun g => ?_)
  let D := (deal F.toPrimitives (Z.f + 1) Z.N).via oraCell
  have run {σ : Type} (φ : Table × (Party → State E) → Given E × σ) (h : (x : Move (scheme F Z)) → σ → Here (x.Reply × σ))
      (l : Forgery types → σ → Here Bool) : fixed g (play (φ <$> D) h l A) true = avg (fixed g D) fun d =>
        val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) (A (φ d).1) (φ d).2 := by
    rw [play, fixed_bind, bind_true, fixed_map, avg_map]
    exact congrArg _ (funext fun d => fixed_run ..)
  rw [one_mul, add_zero]
  refine ((congrArg (fun p => fixed g (play p _ _ A) true) (map_twice ..)).trans (run _ _ _)).trans_le (le_of_le_of_eq ?_
    (congrArg₂ (· + ·) ((congrArg (fun p => fixed g (play p _ _ A) true) (map_twice ..)).trans (run _ _ _))
      ((congrArg (fun p => fixed g (play p _ _ A) true) (map_twice ..)).trans (run _ _ _))).symm)
  rw [← Key.avg_add]
  refine avg_le_avg fun d m => le_of_le_of_eq ?_ (Key.avg_add ..)
  have dealt : Leaves (fun d : Table × (Party → State E) => ∃ (share : Party → RQ) (K : Party × Party → Key), d.2 = fun i =>
      ⟨⟨i, Z.f + 1, Z.N, d.1, F.hash (.sharing d.1.toPublished (Z.f + 1) Z.N), share i, fun j => K (min i j, max i j)⟩,
        fun _ => .idle, fun _ => none⟩) D :=
    Proof.Text.leaves_via (leaves_bind (leaves_true _) fun _ _ _ _ => ⟨_, _, rfl⟩) _
  obtain ⟨table, s⟩ := d
  obtain ⟨share, K, e⟩ := mem_fixed dealt g _ m
  dsimp only at e
  subst e
  exact run_le moment (sim_all h₁ h₂ h₃ h₄ pure' keeps one) (fun f s t h => ends one E F Z C g _ _ moment f s t room h) _ _ _
    (tied_first g table share K [])
end Graupel.Turns.Crew.Follow
