import Block.Plain.Proof.Game
import Block.Sizes.Main
/-! # The same on the engine -/
noncomputable section
namespace Block.Plain
open Common Common.Threshold Common.Channels Moulin Classical Function
open Common.Threshold.Refused.Proof
open MoulinBlock.Engine (After Face Rules Rest)
open Block.Joined
attribute [local irreducible] handed MoulinBlock.Engine.crs layout MoulinBlock.Engine.answer MoulinBlock.Engine.real

theorem kept {Z α β γ : Type} {V : Z → Type} {I : α → Prop} {T : β → γ → Prop} {p : Prog Z V α} (h : Leaves I p) {f : α → Prog Z V β}
    {g : α → Prog Z V γ} (k : ∀ a, I a → Paired T (f a) (g a)) : Paired T (p >>= f) (p >>= g) := by
  induction p with
  | ret a => exact k a h
  | draw d _ ih => exact .draw d fun b => ih b (h b)
  | ask x _ ih => exact .ask x fun b => ih b (h b)
/-- The game on the engine grows with its goal, on the states that it can reach. -/
theorem under_le {G : Engine.Setup} {F : Face G} {α β : Type} (K : After F α) {l : α → K.σ → Prog K.Z K.V Bool} {I : K.σ → Prop}
    (h₀ : Leaves (fun r => I r.2) K.init) (ha : ∀ x w, I w → Leaves (fun r => I r.2) (K.answer x w))
    (he : ∀ v e w, I w → Leaves (fun r => I r.2) (K.enter v e w))
    (h : ∀ a w, I w → Paired (fun a b : Bool => a → b) (K.last a w) (l a w)) (ρ) (pre : Unit → MoulinBlock.Engine.M β) (post accept A) :
    Game.chance (K.under ρ pre post accept) A ≤ Game.chance (After.under { K with last := l } ρ pre post accept) A := by
  have e : After.around { K with last := l } = K.around := funext fun x => by cases x <;> rfl
  have stay (x w) (q : I w) : Leaves (fun r => I r.2) (K.around x w) := by
    cases x
    exacts [ha _ _ q, fun _ => q, he _ _ _ q]
  rw [Hop.chance_law _ _ rfl, Hop.chance_law _ _ rfl]
  refine Paired.laws (p := Game.play (K.under ρ pre post accept) A) (p' := Game.play (After.under { K with last := l } ρ pre post accept) A) ?_ K.ν rfl rfl
  simp only [Game.play, Hop.play, After.under, (Hop.plays.1 _ _ _).1, e]
  refine kept (I := fun y : _ × _ × _ × K.σ => I y.2.2.2) ?_ fun y q => kept (I := fun r : _ × _ × _ × K.σ => I r.2.2.2)
      (Leaves.serve (B := fun t : _ × _ × K.σ => I t.2.2) _ (fun y t q => Leaves.map _ (Leaves.serve _ stay _ _ q)) _ _ q)
      fun r q => (h _ _ q).map fun a b t => ?_
  · refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun _ _ => Leaves.bind h₀ fun _ q => ?_
    refine Leaves.bind (Leaves.serve _ stay _ _ q) fun _ q => ?_
    exact q
  · simp only [Bool.and_eq_true]; exact And.imp_left t
variable [Params] {Z : Members} {C : Finset ℕ} {R : ℕ} {Q : Caps}
theorem gated {h : (x : Move (scheme Q)) → Config (scheme Q) → Prog _ IdealSigner.Oracle.Answer (x.Reply × _)}
    (k : ∀ x g, Inv (· ∈ C) g → Leaves (fun r => Inv (· ∈ C) r.2) (h x g)) (live x g) (q : Inv (· ∈ C) g) :
    Leaves (fun r => Inv (· ∈ C) r.2) (gate Q live h x g) := by
  cases x <;> simp only [gate] <;> (try split_ifs) <;> first | exact k _ _ q | exact q
theorem named_enrol {b : Prep} (h : Named (· ∈ C) b) (sid t) : Named (· ∈ C) (enrol Q false C b sid t) := by
  unfold enrol
  exact Named.name (by exact h) _ _ _
theorem handOver (v e) (w : (after Q Z C R).σ) (q : Inv (· ∈ C) w.1.1) : Leaves (fun r => Inv (· ∈ C) r.2.1.1) ((rest Q Z C R).handOver v e w) := by
  rw [show (rest Q Z C R).handOver v e w = _ from if_pos trivial]
  refine Leaves.map _ ?_
  dsimp only
  split_ifs
  · exact fun _ => ⟨q.corrupt, named_enrol q.named _ _, q.good, q.keys⟩
  · exact q
theorem functionality (x) (w : (after Q Z C R).σ) (q : Inv (· ∈ C) w.1.1) :
    Leaves (fun r => Inv (· ∈ C) r.2.1.1) ((rest Q Z C R).functionality layout x w) := by
  rcases x with x | ⟨_ | v, _ | _⟩ <;> simp only [Rest.functionality]
  · exact Leaves.map _ (Leaves.map _ (gated Inv.answer _ _ _ q))
  · split_ifs
    exacts [fun _ => q, q]
  · exact q
  · exact q
  · split_ifs
    exacts [fun _ => handOver _ _ _ q, q]
theorem late_answer (x) (g : Config (scheme Q)) (q : Inv (· ∈ C) g) : Leaves (fun r => Inv (· ∈ C) r.2) (Late.Joined.answer Q x g) := by
  cases x
  case step i n x =>
    refine Leaves.map _ ((q.step i n x).mono fun ⟨y, g'⟩ e => ?_)
    cases y with
    | none => exact (e : g' = g) ▸ q
    | some y => exact (e _ fun k m => by simpa [Late.notes] using m).1
  all_goals exact Inv.answer _ g q
omit [Params] in
theorem onEngine : OnEngine := fun Z C R Q n A => by
  constructor
  · exact under_le ((rest Q Z C R).afterWith layout fun f w => (decide ·) <$> early _ f w.1) (I := fun w : (after Q Z C R).σ => Inv (· ∈ C) w.1.1) (Inv.start C ..) functionality handOver (fun a w q => decided (q.early a)) ..
  · refine under_le { Late.Joined.later Q (after Q Z C R).answer with last := fun f w => (decide ·) <$> late _ f w.1.1 } (I := fun w : (after Q Z C R).σ => Inv (· ∈ C) w.1.1) (Inv.start C ..) (fun x w q => ?_) handOver (fun a w q => decided (q.late a)) ..
    rcases x with x | x
    exacts [Leaves.map _ (gated late_answer _ _ _ q), functionality (.inr x) w q]
theorem whole {κ e : ℝ} (h : Sizes.Whole κ e) : Whole κ e := fun Q Z C R n A k M r m a b c d e f g i j l o p q Y y =>
  (onEngine Z C R Q n A).1.trans (h Q Z C R n A k M r m a b c d e f g i j l o p q Y y)
omit [Params] in
theorem priced : Priced := ⟨@whole .small _ _ Sizes.priced.1, @whole .large _ _ Sizes.priced.2⟩
end Block.Plain
