import Refine.RimeStamped.Statement.Bound
import Refine.RimeStamped.Proof.GameTop
import Refine.RimeStamped.Proof.Outer.Top
import Refine.Rime87.Proof.GameQuantum
/-! # The front keeps the gains and lifts quantum adversaries -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm someShown
open Classical Common Shared.Games Rime.Model.Hosted Rime.Model.Small
open MaskedForm.Tie (widened strip_widened calls_widened)
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α : Type}

/-- The front with the keys in its state. -/
def keeping (x : (face φ κ).O ⊕ Call φ κ) (s : Model.Keys ρ (φ.world87 κ) × Front φ κ) :
    Below φ κ (Replies φ κ x × (Model.Keys ρ (φ.world87 κ) × Front φ κ)) := (front s.1 x s.2).bind fun r => .ret (r.1, s.1, r.2)
variable (φ κ α) in
def layer : Layer (Model.Keys ρ (φ.world87 κ)) (Replies φ κ) α (Model.Keys ρ (φ.world87 κ)) (Model.Replies (face φ κ)) α where
  σ := Model.Keys ρ (φ.world87 κ) × Front φ κ
  Z := Empty
  V := Nothing
  ν e := e.elim
  first vk := .ret (vk, vk, Front.start)
  host x s := widened (keeping x s)
  last a _ := .ret a
theorem serve_keeping (vk) : ∀ (p : Prog _ (Replies φ κ) α) (f : Front φ κ),
    (p.serve keeping (vk, f)).bind (fun r => .ret r.1) = Prod.fst <$> p.serve (front vk) f
  | .ret _, _ => rfl
  | .draw p k, f => congrArg (Prog.draw p) (funext fun b => serve_keeping vk (k b) f)
  | .ask x k, f => by
    show Prog.bind (Prog.bind (Prog.bind (front vk x f) _) _) _ = Prog.bind (Prog.bind (front vk x f) _) _
    rw [assoc, assoc, assoc]
    exact congrArg (Prog.bind _) (funext fun r : _ × Front φ κ => serve_keeping vk (k r.1) r.2)
theorem run_layer (A : Player φ κ α) : (layer φ κ α).run A = toModel A := funext fun vk => by
  refine (aside_strip _ _).trans ((Rime.Model.Hosted.via_bind _ ((A vk).serve (layer φ κ α).host (vk, Front.start)) _).trans ?_)
  have e : ((A vk).serve (layer φ κ α).host (vk, Front.start)).via strip = (A vk).serve keeping (vk, Front.start) :=
    (Rime.Model.Hosted.via_serve (layer φ κ α).host strip (A vk) _).trans
      (congrArg (fun h => (A vk).serve h (vk, Front.start)) (funext fun x => funext fun s => strip_widened (keeping x s)))
  exact (congrArg (· >>= _) e).trans (serve_keeping vk (A vk) Front.start)

theorem lifts : Lifts := fun φ ρ κ => by
  refine ⟨fun α A => ?_, fun o => ?_, (fun vk => by
    rintro (o | y) s h
    exacts [⟨call (Sum.inl o), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, by cases h]), fun F q d n => ?_⟩
  · rw [← run_layer]
    have pro : (layer φ κ α).Profile Sum.isLeft Sum.isLeft id := by
      rintro (o | y) s hx
      · exact ⟨.ask (.inl (.inl o)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
      · cases hx
    have msg : ∀ x s, ¬ Sum.isLeft x → Law.Calls (onBelow Sum.isLeft) ((layer φ κ α).host x s) 0 := by
      rintro (o | y) s hx
      · exact absurd rfl hx
      · exact calls_widened _ _ _ (Hop.calls_le (front_moves s.1 y s.2).1 (fun _ => Hop.calls_pure _) (m := 0) le_rfl)
    exact ⟨fun v h => bounds_run (layer φ κ α) (fun _ => none, Front.start) _ _ pro (fun _ => trivial) msg (fun _ _ => trivial) h,
      fun g => Model.more_run (layer φ κ α) (fun _ => none, Front.start) pro (fun _ => trivial) msg fun _ _ => trivial⟩
  · rcases o with p | y
    · exact ⟨.inl p, id, fun _ _ _ => PMF.pure_map _ _⟩
    · exact ⟨.inr (.o y), Whole.shown _ true y, fun _ _ _ => PMF.pure_map _ _⟩
  · have one (vk) : ∀ (x : (face φ κ).O ⊕ Call φ κ) s, Sum.isLeft x → ∃ z, ∃ m : Model.Replies (face φ κ) z → Replies φ κ x,
        Sum.isLeft z ∧ front vk x s = .ask z fun r => .ret (m r, s) := by
      rintro (z | y) s c
      exacts [⟨.inl z, id, rfl, rfl⟩, by cases c]
    have msg (vk) : ∀ (x : (face φ κ).O ⊕ Call φ κ) s, ¬ Sum.isLeft x → Law.Calls Sum.isLeft (front vk x s) 0 := by
      rintro (z | y) s c
      exacts [(c rfl).elim, (front_moves vk y s).1]
    have last : ∀ (a : Model.Output ρ (φ.world87 κ)) (_ : Front φ κ), Law.Calls Sum.isLeft (.ret a : Below φ κ _) 0 := fun _ _ => trivial
    refine ⟨funext fun vk => tree_shadow .., fun c => ⟨c.1, fun vk =>
      tree_caps _ _ (one vk) (msg vk) last (fun f s k => plain_kept _ (one vk) f s 1 k) _ _ _ _ _ (c.2 _)⟩,
      fun enc enc' same c => ⟨c.1, fun vk => tree_caps _ _ (one vk) (msg vk) last (fun f s k => ?_) _ _ _ _ _ (c.2 _)⟩⟩
    obtain ⟨z | y, hx, rfl⟩ := k
    · exact ⟨rfl, .inl z, rfl, congrArg (Prog.ask _) (funext fun r => congrArg Prog.ret (same z r).symm)⟩
    · cases hx
end Rime.Mldsa87.StampedTie
