import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Plan
import Refine.MoulinSealedBound.Keys.Proof.TransferStep
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Still
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.WorldSteps
/-! # A step on bytes draws nothing and only adds to the purse -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden downTable upHandle upRing upRecord upPurse upState Fills SameStep)
open MoulinMajority (Fun Vals fixedPoint collision)
open MoulinMajority.Adaptive (Setup Party KeyInfo lossFalls forgerFallsLate)
open MoulinMajority.Adaptive.Sessions (types)
open MoulinMajority.Adaptive.Sealed (oldTypes upRequest)
open Refine.Moulin (Tables Rest upper part)
open Moulin.Proof.Box (Ora)
open Aeneas.Std moulin_majority
open scoped ENNReal
open MoulinMajority.Sessions (Still)
open MoulinMajority.Adaptive.Sealed.OnBytes (bytesOf hashIn)
variable {G : Setup} {α β : Type}

theorem quiet_list {Z ι : Type} {V : Z → Type} {f : ι → Prog Z V β} (h : ∀ a, Still (f a)) (l : List ι) : Still (l.mapM f) := by
  induction l with
  | nil => exact .ret _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .ret _
theorem quiet_fn (f : Fun) : Still (fn (G := G) f) := ⟨fun _ => trivial⟩
theorem quiet_drawn (f h) : Still (drawnAt (G := G) f h) := by cases f; exacts [.ret _, (quiet_fn _).map _]
theorem quiet_ask (z : Octet G) {k : Octet.Ans G z → Octets G β} (h : ∀ v, Still (k v)) : Still (.ask z k : Octets G β) := ⟨fun v => (h v).1⟩
theorem quiet_value (T : Site) (pk) (x : Spot G) : Still (T.value pk x) := by
  have other : Still ((T.input pk x).elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => cutSpot x (bytesOf f y)) <$> fn f : Octets G x.Ans) := by
    cases T.input pk x
    exacts [⟨fun _ => trivial⟩, (quiet_fn _).map _]
  cases x with
  | streams => exact quiet_ask _ fun _ => (quiet_list (fun u => ((quiet_drawn ..).map _).bind fun _ => (quiet_drawn ..).map _) _).bind fun _ => .ret _
  | dither =>
    rw [Site.value]; split_ifs
    exacts [.each fun _ => quiet_fn _, ⟨fun _ => trivial⟩]
  | _ => exact other
theorem quiet_more (pk : Party G → Bytes) (cx) (x : More G) : Still (valueMore pk cx x) := by
  have other : Still ((further pk cx x).elim (.ask (.inr (.inr (.inr x))) .ret) fun f => (fun y => cutMore x (bytesOf f y)) <$> fn f : Octets G x.Ans) := by
    cases further pk cx x
    exacts [⟨fun _ => trivial⟩, (quiet_fn _).map _]
  cases x with
  | wide => exact .each fun _ => quiet_fn _
  | pad => exact quiet_ask _ fun _ => (quiet_drawn ..).bind fun _ => (quiet_drawn ..).bind fun _ => .ret _
  | _ => exact other
theorem quiet_oracle (T : Site) (pk cx) (z : Oracle G) : Still (T.oracle pk cx z) := by
  rcases z with (z | x) | x
  exacts [⟨fun _ => trivial⟩, quiet_value .., quiet_more ..]
theorem quiet_key (i : Party G) (spare j h) : Still (keyOf i spare j h) := by
  cases h
  exacts [.ret _, ⟨fun _ _ _ _ => trivial⟩]
theorem quiet_real (i : Party G) (spare hedge) (x : Wish G) : Still (x.real i spare hedge) := by
  cases x with
  | old κ x =>
    exact (quiet_list (fun _ => (quiet_key ..).map _) _).bind fun _ => Still.via ⟨MoulinMajority.Adaptive.Sealed.OnBytes.noDraw_real ..⟩ fun z => by cases z <;> exact ⟨fun _ => trivial⟩
  | cts | context => exact ⟨fun _ => trivial⟩
  | send => exact ⟨fun _ _ _ _ => trivial⟩
  | flow _ _ _ out => exact (quiet_key ..).bind fun _ => ⟨fun _ => by cases out <;> exact fun _ _ => trivial⟩
  | wide => exact ⟨fun _ _ _ _ _ => trivial⟩
theorem quiet_use (W : Gear G) (i : Party G) (x b) : Still (Purse.use W i x b) := by
  rcases x with _ | _ | _
  exacts [⟨fun _ => trivial⟩, .ret _, .ret _]
theorem quiet_running (W : Gear G) (i : Party G) (s x) : Still (running W i s x) :=
  (Keys.still_serve ((still_desk ..).via (quiet_real _ _ _)) (quiet_use W i) _).map _
theorem quiet_order (pk : Party G → Bytes) (cx i l b) : Still (order pk cx i l b) := by
  cases b with
  | «open» p task period seed joins =>
    have key (k) : Still (keyHash (G := G) k) := Still.bind (p := (.ask (.inl (.a _)) .ret : Octets G Mat)) ⟨fun _ => trivial⟩ fun _ =>
      (quiet_fn _).bind fun _ => (quiet_fn _).map _
    rw [order]; unfold startOn
    repeat' first | exact .ret _ | exact (key _).map _ | split
  | feed p y => cases y <;> exact .ret _
  | file => exact (quiet_fn _).map _
  | _ => exact .ret _
theorem quiet_cohorts (T : Site) (pk : Party G → Bytes) : Still (T.cohorts pk) :=
  (Still.each (α := Dig) fun j => by exact quiet_fn (hashIn "cohort" [T.bytes pk (G.committee j)])).map _
/-- The calls of one step on bytes. -/
def body (T : Site) (K : MoulinMajority.Kem) (i : Party G) (x : Command (types G Unit) ⊕ Bid) (s : Store G × Desk G) :
    Octets G ((Said G × List (Note (types G Unit))) × Store G × Desk G) := do
  let cx ← T.cohorts s.1.2.pk
  let o ← x.elim (pure ∘ .inl) fun b => .inr <$> order s.1.2.pk cx i (s.2.named.map fun y => (y.1, y.2.1)) b
  (fun y => ((y.1, []), y.2)) <$> (running (gear K G) i s o).via (T.oracle s.1.2.pk cx)
theorem serve_body (T : Site) (K : MoulinMajority.Kem) (i : Party G) (n x s bad u) :
    ((onBytes T K G).step i n x () s).serve ((onBytes T K G).link bad i) u = (·, u) <$> body T K i x s := by
  have plain {β : Type} (p : Octets G β) : (onOracles p).serve ((onBytes T K G).link bad i) u = (·, u) <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
  exact plain _
theorem quiet_body (T : Site) (K : MoulinMajority.Kem) (i : Party G) (x s) : Still (body T K i x s) :=
  (quiet_cohorts ..).bind fun cx => Still.bind (by cases x; exacts [.ret _, (quiet_order ..).map _]) fun _ => ((quiet_running ..).via (quiet_oracle T _ cx)).map _
theorem purse_grows (W : Gear G) (i : Party G) (g) (p : Real G α) (b : Purse G) : let b' := (Hop.eval g (p.serve (Purse.use W i) b)).2
    b'.seed = b.seed ∧ b'.pk = b.pk ∧ b.made <+: b'.made := by
  induction p generalizing b with
  | ret a => exact ⟨rfl, rfl, List.prefix_rfl⟩
  | draw q k ih => exact ih _ b
  | ask x k ih =>
    rcases x with z | ⟨j, m⟩ | ⟨j, c⟩
    · exact ih _ b
    · obtain ⟨u, v, w⟩ := ih (encaps W (b.pk j) m).1 { b with made := b.made ++ [((j, (encaps W (b.pk j) m).1), (encaps W (b.pk j) m).2)] }
      exact ⟨u, v, (List.prefix_append ..).trans w⟩
    · exact ih _ b
theorem stillPart : StillPart := fun G T K o i x m => by
  have e : stepAt T K o i x m = ((Hop.eval o (body T K i x m)).1.1, (Hop.eval o (body T K i x m)).2) := by rw [stepAt, serve_body, Hop.eval_map]
  have shape : ∃ g y, Hop.eval o (body T K i x m) = (fun y => ((y.1, []), y.2)) (Hop.eval g (running (gear K G) i m y)) := by
    simp only [body, Hop.eval_bind, Hop.eval_map, Hop.eval_via]; exact ⟨_, _, rfl⟩
  obtain ⟨g, y, s⟩ := shape
  intro z
  refine ⟨fun n bad u => ?_, ?_⟩
  · rw [serve_body, Hop.fixed_eval _ ((quiet_body ..).map _).1, Hop.eval_map, show z = _ from e, s]
  · rw [show z = _ from e, s, running, Hop.eval_map]
    exact ⟨rfl, purse_grows ..⟩
end Refine.MoulinSealedBound.AdaptiveMoves
