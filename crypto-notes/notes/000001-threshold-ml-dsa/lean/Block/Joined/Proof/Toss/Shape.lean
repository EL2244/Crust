import Block.Engine.Proof.FormEnds
import Block.Engine.Proof.RunShape
import Block.Joined.Proof.Toss.Defs
/-! # The party's code has the shape that the step to a trusted coin needs -/
open Common
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine.Toss
open Classical Finset
open Hiding (ends_bind ends_true ends_pure ends_failure ends_products)
variable {G : Setup} {α β : Type} {D : Scene G} {j : Party G} {n : ℕ} {g : β → Steps G (Kept G)}

theorem Second.quiet {q : PartyProg G α} (hq : Quiet q) {p : α → PartyProg G (Option (Kept G))} (hp : ∀ a, Second (p a)) :
    Second (q >>= p) := by
  induction q with
  | ret a => exact hp a
  | coin m k ih => exact .coin fun i => ih i (hq i)
  | ask x k ih =>
    cases x with
    | draw l => exact .draw fun z => ih z (hq.2 z)
    | send m => exact absurd hq.1 (by simp)
theorem first_fly {m : Sent G} {f : Got G × Scene G → Steps G β} (hm : m.echo = none)
    (hf : ∀ r, Second (f (r, D.took n r) >>= g).run) : First ((D.exchange j n m >>= f) >>= g).run := by
  rw [bind_assoc, fly_bind_run]
  refine .send hm fun r => ?_
  unfold guard
  split
  · simpa only [pure_bind] using hf r
  · exact .stop
theorem second_lift {q : PartyProg G α} (hq : Quiet q) {f : α → Steps G β} (hf : ∀ a, Second (f a >>= g).run) :
    Second ((OptionT.lift q >>= f) >>= g).run := by
  rw [bind_assoc, run_lift_bind]; exact .quiet hq hf
theorem second_toss {M : Coins G → Sent G} (c₀ : Coins G) (hM : ∀ v, M v = { M c₀ with coin := some v })
    (he : (M c₀).echo = some .one) {f : Got G × Scene G → Steps G β}
    (hf : ∀ r : Got G, Hiding.Ends (fun κ => κ.signs = r.coin.1.2) (f (r, D.took n r) >>= g).run) :
    Second ((toss >>= fun v => D.exchange j n (M v) >>= f) >>= g).run := by
  have e : (fun v => ((D.exchange j n (M v) >>= f) >>= g).run) = fun v => Coin.Prog.ask (Port.send { M c₀ with coin := some v })
      fun r => ((guard (Replied j n (M c₀) r) >>= fun _ => pure (r, D.took n r)) >>= fun y => f y >>= g).run :=
    funext fun v => by rw [bind_assoc, hM v]; exact fly_bind_run D j n _ _
  rw [toss, bind_assoc, run_lift_bind, e]
  refine Second.toss (k := fun r => ((guard (Replied j n (M c₀) r) >>= fun _ => pure (r, D.took n r)) >>= fun y => f y >>= g).run)
    he fun r => ?_
  unfold guard
  split
  · simpa only [pure_bind] using hf r
  · exact ends_failure
attribute [local irreducible] family elt Scene.exchange Scene.finish Scene.shows Scene.products opening Coin.unif Hiding.Ends
  interval draw co pos cen tau challenge Scene.weigh Scene.Ξ Scene.map Scene.proj Scene.J Scene.dot uncell cell near cut
theorem ends_middle (σ : Var → Fp) (given : Dealt) (lo : Inputs) (r : Got G) :
    Hiding.Ends (fun y => y.1.signs = D.c1.2) (D.middle j σ given lo r).run := by
  unfold Scene.middle
  refine ends_bind (ends_true _) ?_
  rintro ⟨_ | out, h, seen⟩ -
  · exact ends_failure
  · exact ends_bind (ends_true _) fun _ _ => ends_bind (ends_true _) fun _ _ => ends_pure rfl
attribute [local irreducible] Scene.middle
theorem ends_back (F : Front G) (x : FirstDraws G) (m mw me c) : Hiding.Ends (fun κ => κ = F.kept) (F.back j x m mw me c).run := by
  unfold Front.back
  refine ends_bind (ends_true _) fun _ _ => ?_
  refine ends_bind (ends_true _) fun _ _ => ?_
  refine ends_bind (ends_true _) fun _ _ => ?_
  refine ends_bind (ends_true _) ?_
  rintro ⟨r, D'⟩ -
  refine ends_bind (ends_true _) fun _ _ => ?_
  refine ends_bind (ends_true _) fun _ _ => ?_
  refine ends_bind (ends_true _) fun _ _ => ?_
  refine ends_bind (ends_true _) fun _ _ => ?_
  exact ends_pure rfl
theorem first_front (x : FirstDraws G) (m : Field G → O) {g : Front G → Steps G (Kept G)}
    (hg : ∀ F, Hiding.Ends (fun κ => κ = F.kept) (g F).run) : First (D.front j x m >>= g).run := by
  unfold Scene.front
  refine first_fly rfl fun r1 => ?_
  refine second_lift (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt _ (Quiet.draw _)) fun ga => ?_
  refine second_toss (0, 0, 1, 0) (fun v => rfl) rfl fun r2 => ?_
  refine ends_bind (mid := fun F => F.kept.signs = r2.coin.1.2) ?_ fun F hF =>
    Hiding.ends_iff.2 fun κ hκ => Hiding.ends_iff.1 (hg F) κ hκ ▸ hF
  refine ends_bind (ends_true _) fun _ _ => ?_
  refine ends_bind (ends_true _) fun u _ => ?_
  refine ends_bind (ends_true _) fun pm _ => ?_
  refine ends_bind (ends_products _ j _ _) ?_
  rintro ⟨r3, D3⟩ h
  dsimp only at h
  subst h
  refine ends_bind (ends_middle _ _ _ _) ?_
  rintro ⟨kept, D4⟩ h
  exact ends_pure h
theorem first_party (D : Scene G) (j : Party G) (x : FirstDraws G) : First (D.party j x).run :=
  first_front x _ fun F => ends_bind (ends_true _) fun ⟨_, _⟩ _ => ends_back F x _ _ _ _
end MoulinBlock.Engine.Toss
