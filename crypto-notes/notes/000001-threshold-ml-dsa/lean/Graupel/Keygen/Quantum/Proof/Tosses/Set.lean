import Graupel.Keygen.Quantum.Proof.Tosses.Tools
import Common.Tools.Law
/-! # The points of the total are set anew -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted
open Common Common.Hop Classical Function Finset
open scoped ENNReal
variable {P : Plan} (Φ : Strings P)

/-- The host of the box. -/
def resets (new : Bool) (n : ℕ) (ε : ℝ) : (x : Redraw.Call (Spot P) P.W) → ℕ × (Spot P → Option Φ.Y) →
    Prog (Spot P) (Strs Φ) (Redraw.Call.Reply Φ.Y x × ℕ × (Spot P → Option Φ.Y))
  | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
  | .set p, s => if s.1 < n ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ε then
      .draw p fun z => .draw (unif (Fin z.1.length → Φ.Y)) fun y => .ret (some z, s.1 + 1, if new then Redraw.write s.2 z.1 y else s.2)
    else .ret (none, s)
theorem game_eq (new : Bool) (n : ℕ) (ε : ℝ) : Redraw.game Φ.Y new n ε =
    box (fun _ => unif Φ.Y) (0, fun _ => none) (resets Φ new n ε) fun _ => True := by
  unfold Redraw.game
  congr 1
  funext x s
  cases x <;> rfl
theorem redrawn_served (new : Bool) (n : ℕ) (A : Player P) : redrawn Φ new n A = served (laws (facLaw P) fun _ => unif Φ.Y)
    (under (Fac.Ans P) (resets Φ new n (1 / Fintype.card P.M))) (0, fun _ => none) (setting Φ) True A := by
  rw [redrawn, game_eq, box_served]

/-! ## The two families of oracles in the other order -/
def turn : (z : Spot P ⊕ Fac P) → Two (Fac.Ans P) (Strs Φ) z.swap → Two (Strs Φ) (Fac.Ans P) z | .inl _, y => y | .inr _, y => y
def turned (z : Spot P ⊕ Fac P) : Prog (Fac P ⊕ Spot P) (Two (Fac.Ans P) (Strs Φ)) (Two (Strs Φ) (Fac.Ans P) z) := turn Φ z <$> call z.swap
theorem factored_served (A : Player P) : plain (factoredLaw Φ) (factored Φ) True A =
    served (laws (facLaw P) fun _ => unif Φ.Y) (fun z _ => (·, ()) <$> turned Φ z) () (factored Φ) True A :=
  plain_via (turned Φ) (fun p => tables.1 _ _ _ _ _ (factoredLaw Φ) (laws (facLaw P) fun _ => unif Φ.Y) Sum.swap (turn Φ) p
    Sum.swap_leftInverse.injective fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _) _
instance : (z : Fac P ⊕ Spot P) → Countable (Two (Fac.Ans P) (Strs Φ) z) | .inl (.inl _) | .inl (.inr _) | .inr _ => inferInstance

/-! ## In world false nothing is written -/
variable (g : (z : Fac P ⊕ Spot P) → Two (Fac.Ans P) (Strs Φ) z) {n : ℕ} {ε : ℝ}
abbrev leftHost := onFixed g fun z (_ : Unit) => (·, ()) <$> turned Φ z
abbrev rightHost (n : ℕ) (ε : ℝ) := onFixed g (under (Fac.Ans P) (resets Φ false n ε))
def setValues (z : State P) : (x : Hash P) → x.Ans
  | .commit s j r => (z.com (s, j, r)).getD (g (.inl (.inl ((s, j), r))), g (.inl (.inr ((s, j), g (.inl (.inl ((s, j), r)))))))
  | .toss s m => Φ.a (g (.inr (.inl (s, m))))
  | .crs m => Φ.b (g (.inr (.inr m)))
theorem gives_left (z : State P) : Gives (leftHost Φ g) () ((factored Φ).look z) (setValues Φ g z) := by
  rintro (⟨s, j, r⟩ | ⟨s, m⟩ | m)
  · simp only [Ops.look, setValues]
    cases z.com (s, j, r)
    · exact (PMF.pure_bind ..).trans (PMF.pure_bind ..)
    · rfl
  all_goals exact PMF.pure_bind ..
theorem gives_right (z : State P) (k : ℕ) : Gives (rightHost Φ g n ε) (k, fun _ => none) ((setting Φ).look z) (setValues Φ g z) := by
  rintro (⟨s, j, r⟩ | ⟨s, m⟩ | m)
  · simp only [Ops.look, setValues]
    cases z.com (s, j, r)
    · exact (PMF.pure_bind ..).trans (PMF.pure_bind ..)
    · rfl
  all_goals exact PMF.pure_bind ..
theorem others_right (z : State P) (s k) (t) (l : List P.Id) :
    ∃ v, lawWith (rightHost Φ g n ε) (l.mapM (other Φ z s k)) t = .pure (v, t) := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons i l ih =>
    obtain ⟨v, e⟩ := ih
    have : ∃ y, lawWith (rightHost Φ g n ε) (other Φ z s k i) t = .pure (y, t) := by
      unfold other; dsimp only; split_ifs
      exacts [⟨_, rfl⟩, ⟨_, PMF.pure_bind ..⟩]
    obtain ⟨y, e'⟩ := this
    exact ⟨y :: v, by rw [List.mapM_cons, lawWith_seq, e', PMF.pure_bind, lawWith_seq, e, PMF.pure_bind]; rfl⟩
theorem avg_seq {α β : Type} (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind p f φ
/-- The pad is uniform whether the box answers or refuses. -/
theorem pad_right (k : ℕ) (f : P.W → List (Spot P)) (F : P.W × ℕ × (Spot P → Option Φ.Y) → ℝ≥0∞) (φ : P.W → ℝ≥0∞)
    (l : ∀ y k, φ y ≤ F (y, k, fun _ => none)) : avg (unif P.W) φ ≤ avg (lawWith (rightHost Φ g n ε)
      (.ask (.inl (.set ((unif P.W).map fun y => (f y, y)))) fun a => a.elim (sample (unif P.W)) fun a => pure a.2) (k, fun _ => none)) F := by
  rw [lawWith, avg_seq]
  show _ ≤ avg (fixed g (second (resets Φ false n ε _ _))) _
  rw [resets]
  split
  · show _ ≤ avg (PMF.bind _ _) _
    rw [avg_seq]
    show _ ≤ avg _ _
    rw [avg_map]
    refine avg_le_avg fun y _ => ?_
    show _ ≤ avg (PMF.bind _ _) _
    rw [avg_seq]
    refine (avg_const _ _).ge.trans (avg_le_avg fun w _ => ?_)
    refine (l y (k + 1)).trans (le_of_eq (.symm ((avg_pure ..).trans ?_)))
    exact avg_pure ..
  · show _ ≤ avg (PMF.pure _) _
    rw [avg_pure]
    show _ ≤ avg (PMF.map _ _) _
    rw [avg_map]
    exact avg_le_avg fun y _ => l y k
theorem follows : Follows (factored Φ) (leftHost Φ g) (setting Φ) (rightHost Φ g n ε) fun _ _ t => t.2 = fun _ => none where
  look := by
    rintro z ⟨⟩ ⟨k, _⟩ rfl
    exact ⟨_, gives_left Φ g z, gives_right Φ g z k⟩
  early _ _ _ _ _ _ _ e _ _ := e
  first := by
    rintro z ⟨⟩ t s j F F' e - - l
    show avg (PMF.map _ _) _ ≤ avg (PMF.map _ _) _
    rw [avg_map, avg_map]
    exact avg_le_avg fun f _ => l f () t fun _ => e
  opens := by
    rintro z ⟨⟩ ⟨m, _⟩ s j k c F F' rfl - l
    show avg (PMF.bind _ _) _ ≤ avg (PMF.bind _ _) _
    rw [avg_seq, avg_seq]
    refine avg_le_avg fun r _ => ?_
    have left : avg (lawWith (leftHost Φ g) (.draw (unif P.W) fun y => .ret (r, y)) ()) F = avg (unif P.W) fun y => F ((r, y), ()) :=
      avg_map ..
    rw [left, lawWith_map, avg_map]
    split_ifs
    · obtain ⟨v, e⟩ := others_right Φ g (n := n) (ε := ε) z s k (m, fun _ => none) (((P.who s).erase j).sort (· ≤ ·))
      rw [lawWith_seq, e, PMF.pure_bind]
      exact pad_right Φ g m _ _ _ fun y k' => l (r, y) () (k', fun _ => none) rfl
    · rw [lawWith_sample, avg_map]
      exact avg_le_avg fun y _ => l (r, y) () _ rfl
theorem unset (A : Player P) (n : ℕ) : plain (factoredLaw Φ) (factored Φ) True A ≤ redrawn Φ false n A := by
  rw [factored_served, redrawn_served]
  exact served_le _ (fun _ _ _ t => t.2 = fun _ => none) (fun g => follows Φ g) fun _ => rfl

theorem quiet_setting (s j k c z) : Law.Calls (onBelow (· matches .ask _)) ((setting Φ).opens s j k c z) 0 := by
  refine fun r _ => Law.calls_map.2 (calls_ite (calls_add (n := 0) (m := 0) ?_ fun l => ⟨le_rfl, ?_⟩) (calls_sample _))
  · generalize ((P.who s).erase j).sort (· ≤ ·) = l
    induction l with
    | nil => trivial
    | cons i l ih =>
      rw [List.mapM_cons]
      refine calls_add (n := 0) (m := 0) ?_ fun _ => calls_add (n := 0) (m := 0) ih fun _ => trivial
      exact calls_ite trivial ⟨le_rfl, fun _ => trivial⟩
  · rintro (_ | a)
    exacts [calls_sample _, trivial]
theorem sets : Sets := fun P Φ A q d h n u few => by
  obtain ⟨B, gain, same⟩ := acts_layer (strict := True) (o' := (· matches .ask _)) (facLaw P) (setting Φ) u few
    (fun _ => ⟨two_pos, fun _ => ⟨one_pos, fun _ => trivial⟩⟩) (fun _ => ⟨rfl, fun _ => ⟨_, rfl⟩⟩) (fun _ => calls_sample _)
    (quiet_setting Φ)
  have near := redraws _ _ Φ.Y B _ n (1 / Fintype.card P.M) false (by positivity) (by convert gain using 2 with x; cases x <;> rfl)
  rw [← same, ← same] at near
  exact (Real.sqrt_le_sqrt (unset Φ A n)).trans near
end MoulinUnaided.EngineWire.Tosses.Lifted
