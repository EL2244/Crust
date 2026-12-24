import Common.Hops.Proof.LawVia
import Rime.BoundSessions.Proof.Game.KeyA
import Rime.Witness.Live.Base
namespace Rime.BoundSessions.Live
export Rime.Live (Sound fixed_bind fixed_of_noDraw)
end Rime.BoundSessions.Live
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (setting Sound)
end Rime.BoundSessions.Model
noncomputable section
namespace Rime
namespace BoundSessions
section
namespace Model
namespace Key
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Live Rime.BoundSessions.Control
open Common.Hop (fixed_map)
variable {ρ : Row} {W : World ρ.n} {α β : Type} (g : Table ρ W) (p : Description (setting ρ W)) (seed : Key) (i : Party (setting ρ W))

theorem step_val (h : Sound W) (hk : p.keys i = hostKey g seed) (a r) (ha : Signed g seed i a) :
    (Live.val g (round strict p seed i a r)).map up = (Live.val g (Run.step p seed i a r)).map dn := by
  cases a <;> cases r <;> first
    | exact step_one g p seed i h .. | exact step_two g p seed i _ _ _ _ _ _ hk ha | exact step_three g p seed i ..
    | exact step_four g p seed i h .. | rfl
theorem agree_of_val {u : Y (signer ρ W) (_root_.Rime.BoundSessions.Model.Message ρ W × β)} {l : Y (signer ρ W) (BoundSessions.Message (setting ρ W) × β)} (hu : Sure u) (hl : Sure l)
    (h : (Live.val g u).map up = (Live.val g l).map dn) : Agree g u l := by
  unfold Agree
  rw [fixed_of_noDraw g hu, fixed_of_noDraw g hl, PMF.pure_map, PMF.pure_map]; exact congrArg _ h
theorem agree_of_eq {u : Y (signer ρ W) (_root_.Rime.BoundSessions.Model.Message ρ W × β)} {l : Y (signer ρ W) (BoundSessions.Message (setting ρ W) × β)} (h : up <$> u = dn <$> l) :
    Agree g u l := by
  unfold Agree
  rw [← fixed_map, ← fixed_map, ← OptionT.run_map, ← OptionT.run_map]; exact congrArg (fun y => fixed g (OptionT.run y)) h

def Post (u : Y (signer ρ W) α) (P : α → Prop) : Prop := ∀ o ∈ (fixed g u.run).support, ∀ y ∈ o, P y
section
variable {g} {P : β → Prop}
theorem Post.pure {b : β} (h : P b) : Post g (Pure.pure b) P := fun o ho y hy => by
  cases (PMF.mem_support_pure_iff _ _).1 ho; cases hy; exact h
theorem Post.failure : Post g Alternative.failure P := fun o ho y hy => by cases (PMF.mem_support_pure_iff _ _).1 ho; cases hy
theorem Post.after {u : Y (signer ρ W) α} {f : α → Y (signer ρ W) β} {Q : α → Prop} (hu : Post g u Q) (h : ∀ a, Q a → Post g (f a) P) :
    Post g (u >>= f) P := fun o ho => by
  rw [OptionT.run_bind, Option.elimM, fixed_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨_ | a, ha, ho⟩ := ho
  · exact Post.failure o ho
  · exact h a (hu _ ha a rfl) o ho
theorem Post.bind {u : Y (signer ρ W) α} {f : α → Y (signer ρ W) β} (h : ∀ a, Post g (f a) P) : Post g (u >>= f) P :=
  Post.after (Q := fun _ => True) (fun _ _ _ _ => trivial) fun a _ => h a
theorem Post.H {x} {f : x.Ans → Y (signer ρ W) β} (h : Post g (f (g (.h x))) P) : Post g (BoundSessions.H x >>= f) P := h
theorem Post.ite {c : Prop} [Decidable c] {u u' : Y (signer ρ W) β} (h : Post g u P) (h' : Post g u' P) :
    Post g (if c then u else u') P := by split <;> assumption
theorem Post.sign (h : Sound W) (c m r) :
    Post g (identitySign seed c m r) fun s => W.identity.verify (hostKey g seed) (context c) m.bytes s := fun o ho y hy => by
  rw [fixed_of_noDraw g (sure_sign seed c m r), PMF.mem_support_pure_iff] at ho
  exact h _ _ _ _ _ ((val_sign g seed c m r).symm.trans (ho.symm.trans hy))
end
attribute [local irreducible] Post
theorem signed_round1 : Post g (round1 p seed i) fun y => Signed g seed i y.2 := by
  unfold round1
  repeat' first | exact .pure trivial | apply Post.bind | intro _
theorem signed_round (h : Sound W) (x a r) : Post g (round x p seed i a r) fun y => ∀ a' ∈ y.2, Signed g seed i a' := by
  cases a <;> cases r <;> unfold round <;>
  repeat' first
    | exact .failure | exact .pure fun _ e => by cases e <;> trivial
    | exact (Post.sign seed h ..).after fun _ v => .pure fun _ e => by cases e; exact v
    | (with_reducible_and_instances apply Post.H) | apply Post.bind | apply Post.ite | intro _
theorem steps (h : Sound W) (r) : Steps g r := fun p seed i a hk ha =>
  ⟨agree_of_val g (sure_round ..) (sure_step ..) (step_val g p seed i h hk a r ha), by
    have := signed_round g p seed i h strict a r; rwa [Post] at this⟩
end Key
namespace Plan
theorem round1 : Round1 := fun _ _ _ g _ _ _ p seed i =>
  ⟨Key.agree_of_eq g (Key.round1_eq p seed i), Key.signed_round1 g p seed i⟩
end Plan
end Model
end
end BoundSessions
end Rime
