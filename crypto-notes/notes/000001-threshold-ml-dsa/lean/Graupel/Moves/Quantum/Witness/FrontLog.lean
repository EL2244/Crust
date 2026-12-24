import Graupel.Moves.Quantum.Witness.Spec
import Graupel.Moves.Witness.Limit
import Quantum.Proof.BaseServe
/-! # With calls in superposition: the terms on the lattice problems are 0 for named programs -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Moves.Control Graupel.Reshare.Moves.Control.Paths
open Graupel.Adaptive.Control (Long Bad top)
open Graupel.Adaptive.After (leaves_through leaves_via')
open Graupel.Adaptive.After.Control (bad_none no_lower no_key no_dealt no_ideal)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source}

attribute [local irreducible] Leaves Adaptive.After.Dealt.table Adaptive.After.Ideal.table in
theorem reads : Sources fun S D table => ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (B : QuantumAdversary F S),
    (∀ i, Leaves Bad ((Steady.front F S).run B.shadow i)) → Reads F B D table := by
  have all {S : Source} (D : Adaptive.After.Drift S) (table : Bool → Adaptive.After.Caller S → ℝ)
      (zero : ∀ rel B, (∀ i, Leaves Bad (B i)) → table rel B = 0) (E L kem) (F : Prims E L (Kem.CT kem)) (B : QuantumAdversary F S)
      (h : ∀ i, Leaves Bad ((Steady.front F S).run B.shadow i)) : Reads F B D table := fun σ rel ε δ γ q d h' M n u => by
    have b (i) : Leaves Bad (Steady.central F B.shadow i) := leaves_through (fun _ h => h) bad_none (leaves_through (fun _ h => h) bad_none h) i
    unfold Steady.limit
    dsimp only
    generalize Steady.central F B.shadow = C at b ⊢
    rw [zero rel C b, (no_lower D b rel).1, (no_lower D b rel).2, no_key D b rel, add_zero, add_zero, mul_zero]
  exact ⟨all _ _ fun rel _ => no_dealt rel, all _ _ fun rel _ => no_ideal rel⟩

/-! ## The log of the layer front -/
variable (F S) in
/-- The stage of the layer, and its log. -/
def stage : (Moves.front F S).σ → ℕ × Log (scheme F) | .inl (false, g) => (0, g.log) | .inl (true, g) => (1, g.log) | .inr (_, g) => (2, g.log)
variable (F S) in
/-- How a choice, a change and a later move lead from one stage and log to the next. -/
def logging : Rule (Replies F S) (ℕ × Log (scheme F)) := ⟨fun _ _ => True, fun
  | .inl (.inl m) => fun a r a' => a.1 = 2 → a' = (2, noted a.2 m r)
  | .inl (.inr d) => fun a _ a' => a.1 = 1 → a' = (2, { a.2 with pub := (d.table a.2.pub.1, a.2.pub.2) })
  | .inr _ => fun a r a' => a.1 = 0 → ∃ b, r = some b ∧ a' = (1, { a.2 with pub := (fill b a.2.pub.1, a.2.pub.2) })⟩
attribute [local irreducible] Leaves fronting before in
theorem front_logs (x s) : Leaves (fun r => (logging F S).rel x (stage F S s) r.1 (stage F S r.2)) ((Moves.front F S).host x s) := by
  rcases x with (m | d) | c <;> rcases s with ⟨_ | _, g⟩ | ⟨b, g⟩
  any_goals (refine .of_forall (fun _ e => ?_) _; cases e; done)
  · exact Leaves.map _ (leaves_via' _ ((fronting_log id m g).mono fun _ e _ => congrArg (2, ·) e))
  · exact Leaves.map _ (leaves_skip fun _ => leaves_skip fun _ => leaves_pure fun _ => rfl)
  · exact Leaves.map _ (Leaves.map _ (.of_forall (fun _ _ => ⟨_, rfl, rfl⟩) _))
attribute [local irreducible] Leaves Moves.front in
theorem steady_logs (x s) : Leaves (fun r => (logging F S).rel x (stage F S s.1) r.1 (stage F S r.2.1)) ((Steady.front F S).host x s) := by
  rcases x with (((z | z) | _ | i | _) | d) | c
  · exact Leaves.map _ (front_logs _ s.1)
  · exact Leaves.map _ (.of_forall (P := fun _ => (stage F S s.1).1 = 2 → stage F S s.1 = (2, (stage F S s.1).2)) (fun _ e => Prod.ext e rfl) _)
  · exact Leaves.map _ (front_logs _ s.1)
  · exact (front_logs _ s.1).bind fun r e => Leaves.map _ (.of_forall (fun _ => e) _)
  all_goals exact Leaves.map _ (front_logs _ s.1)
attribute [local irreducible] Leaves Walk Bad Long Fit weight in
theorem steady_bad {A : Adversary F S} (h : ∀ y, Walk (logging F S) (A y) (0, ⟨y, []⟩) fun r => Fit r.2.2 → Long r.1.2) (i) :
    Leaves Bad ((Steady.front F S).run A i) := by
  have lift {β : Type} {P : β → Prop} {q : Prog _ (Two (Wide.Asked E L S) (Steady.front F S).V) β} (l : Leaves P q) :
      Walk ((free (Wide.Asked E L S)).beside (Steady.front F S).V) q () fun y => P y.1 := leaves_walk (by rintro (_ | _) <;> trivial) l
  refine walk_leaves (u := free _) (fun _ _ => trivial) (Walk.aside _ (Walk.bind
    (lift (P := fun y : Moves.Control.Given L kem × (Steady.front F S).σ => stage F S y.2.1 = (0, ⟨y.1, []⟩)) (Leaves.map _ (Leaves.map _ (leaves_via' _
      (leaves_skip fun _ => leaves_skip fun _ => leaves_skip fun _ => leaves_skip fun _ => leaves_pure rfl))))) fun y e => ?_))
  refine (Walk.serve' (Sim := fun a (s : (Steady.front F S).σ) _ => stage F S s.1 = a) (fun x a s _ e _ =>
    (lift (steady_logs x s)).mono fun z v => ⟨_, e ▸ v, rfl⟩) (h _) e).bind ?_
  rintro ⟨⟨f, ⟨_ | ⟨_ | _, g⟩, _⟩⟩, _⟩ ⟨_, a, rfl⟩
  exacts [walk_pure bad_none, walk_pure bad_none, walk_pure (bad_ite f (weight f.2.h ≤ 55 ∧ Fit g.log) fun u => a u.2)]
attribute [local irreducible] Leaves Walk Long Steady.front in
theorem long_bad {A : Adversary F S} (h : ∀ y, Leaves (fun f => Long f.2) (A y)) (i) : Leaves Bad ((Steady.front F S).run A i) :=
  steady_bad (fun y => ((walk_keeps (u := logging F S) (I := fun _ => True) (fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩) (A y) trivial).leaves
    (h y)).mono fun _ v _ => v.2) i

/-! ## The raider -/
attribute [local irreducible] wary in
theorem wary_logs {c d} {p : Moves.Control.Given L kem → Player F (Bytes × Sig)} (y) :
    Walk (logging F S) (around F S ∅ c d (fun y => wary F y (p y)) y) (0, ⟨y, []⟩) fun r => r.2.1 = 2 ∧ (Fit r.2.2 → Long r.1.2) := by
  have copy (y) : Walk ⟨fun _ _ => True, fun x w r w' => w' = noted w x r⟩ (wary F y (p y)) ⟨y, []⟩ fun r => Fit r.2 → Long r.1.2 := by
    unfold wary
    refine Walk.map ((Walk.serve' (u := free _) (s := ()) (P := fun _ => True) (Sim := fun _ a b => b = a) (fun x _ _ _ e _ =>
      Walk.map (walk_call trivial fun _ _ r => ⟨(), trivial, e ▸ r⟩)) (leaves_walk (fun _ => trivial) (top _)) rfl).mono fun z ⟨_, _, e⟩ fit => ?_)
    dsimp only at e fit ⊢
    rw [if_pos (e ▸ fit)]
    exact Adaptive.After.Control.void_long
  unfold around
  rw [toList_empty]
  refine walk_ask trivial fun _ _ e => ?_
  obtain ⟨b, rfl, rfl⟩ := e rfl
  refine walk_ask trivial fun _ _ e => ?_
  obtain rfl := e rfl
  refine (Walk.via (u' := logging F S) (Sim := fun w a => a = (2, w)) ?_ (copy _) rfl).mono ?_
  · rintro x w _ rfl -
    exact walk_call trivial fun r _ v => ⟨_, rfl, v rfl⟩
  · rintro ⟨_, _⟩ ⟨_, a, rfl⟩
    exact ⟨rfl, a⟩
theorem classical_shadow (A : Adversary F S) : (classical F A).shadow = A := funext fun y => (Quantum.shadow_after ..).trans (bind_pure (A y))
theorem walk_layer {Q α σ : Type} {R : Q → Type} {u : Rule R σ} {T : Quantum.Regs} {l} {f : T.X → Prog Q R T.V} {a : α} {ψ} {c : Q → Prop}
    {I : σ → Prop} {s} (o : ∀ x, Only c (f x)) (h : ∀ x s, c x → I s → u.pre x s ∧ ∀ r s', u.rel x s r s' → I s') (i : I s) :
    Walk u ((Quantum.Tree.layer l f (.ret a)).shadow ψ) s fun y => y.1 = a ∧ I y.2 :=
  Walk.bind (f := fun _ => .ret a) (Walk.map (P := fun y => I y.2) ((only_each fun _ => o _).keeps h i)) fun _ v => ⟨rfl, v⟩
attribute [local irreducible] Walk Long Fit Quantum.Tree.shadow in
theorem probing_logs {A : Adversary F S} {j y} (h : Walk (logging F S) (A y) (0, ⟨y, []⟩) fun r => r.2.1 = 2 ∧ (Fit r.2.2 → Long r.1.2)) :
    Walk (logging F S) ((probing F j A).shadow y) (0, ⟨y, []⟩) fun r => Fit r.2.2 → Long r.1.2 := by
  refine (congrArg (Walk _ · _ _) (Quantum.shadow_after ..)).mpr (Walk.bind (Walk.serve' (Sim := fun a _ b => b = a) ?_ h rfl) ?_)
  · rintro _ _ _ _ rfl c
    exact Walk.map (walk_call c fun _ s' r => ⟨s', r, rfl⟩)
  rintro ⟨⟨f, k⟩, a⟩ ⟨_, ⟨two, v⟩, rfl⟩
  refine (walk_layer (c := fun x => ∃ z, x = .inl (.inl (.oracle z))) (I := (· = a)) (fun _ => only_call ⟨_, rfl⟩) ?_ rfl).mono fun z e => ?_
  · rintro _ _ ⟨z, rfl⟩ rfl
    exact ⟨trivial, fun _ _ e => (e two).trans (Prod.ext two.symm rfl)⟩
  · rw [e.1, e.2]; exact v
attribute [local irreducible] Leaves Reads Steady.front around probing in
theorem mute : Mute := by
  have raid {S E L kem} {F : Prims E L (Kem.CT kem)} {c d l P msg j} : (∀ i, Leaves Bad ((Steady.front F S).run (classical F (raider F S c d l P msg)).shadow i)) ∧
      ∀ i, Leaves Bad ((Steady.front F S).run (probing F j (raider F S c d l P msg)).shadow i) :=
    ⟨by rw [classical_shadow]; exact steady_bad fun y => (wary_logs y).mono fun _ v => v.2, steady_bad fun y => probing_logs (wary_logs y)⟩
  exact ⟨fun _ _ _ _ => ⟨fun _ h => reads.1 _ _ _ _ _ (long_bad (by unfold Long; exact h)), fun _ _ _ _ _ _ => ⟨reads.1 _ _ _ _ _ (raid (j := 0)).1, reads.1 _ _ _ _ _ raid.2⟩⟩,
    fun _ _ _ _ => ⟨fun _ h => reads.2 _ _ _ _ _ (long_bad (by unfold Long; exact h)), fun _ _ _ _ _ _ => ⟨reads.2 _ _ _ _ _ (raid (j := 0)).1, reads.2 _ _ _ _ _ raid.2⟩⟩⟩
end Graupel.Reshare.Moves.Steady.Control
