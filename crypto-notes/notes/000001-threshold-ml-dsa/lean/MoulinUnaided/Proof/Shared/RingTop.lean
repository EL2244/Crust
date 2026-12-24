import Moulin.Proof.Engine.WholeJoin
import MoulinUnaided.Proof.Join.Boxed
import MoulinUnaided.Proof.Placing.A5
import MoulinUnaided.Proof.Placing.Run
import MoulinUnaided.Proof.Shared.FullLaw
import MoulinUnaided.Proof.Shared.RingTies
import MoulinUnaided.Proof.Whole.Channels.LateRingServe
open Common.Hop MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Pairwise
noncomputable section
namespace MoulinUnaided.Whole.Parts.Ring
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.BaseView (Can)
open MoulinUnaided.Whole.DigestLayer (View)
open MoulinUnaided.Whole.DigestLayer.Ring (eye host_safe)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type} (k : Kit G) (last : α → State G → X Bool)

theorem stack_lawful (ok : G.Ok) : ∃ Good view Has, (stack k last).Lawful (under last k) Good view Has :=
  ProtocolLayer.lawful G α k.D last (rules G k.nb) k.pk ((serves G).2.2.2 ok) (Moulin.Engine.Rules.Ok.numbered
    (Proof.Names.layoutFits Layout.placing G.cls (fun _ ht => Proof.Placing.placingOk _ (Layouts.valid ht)) k.nb))
variable {k last} {Good Has} {view : (under last k).σ → View (eng G) (Item G)}
variable (view) in
def Safe (s : (game k last).σ) : Prop :=
  (eye (Λ := below k last true) Unit k.A k.nb (stack k last) view (tied last k)).Safe s.2.1 s.2.2.2
theorem safe_first (y) (h : Can (game k last).ν (raise ((game k last).first ())) y) : Safe view y.2 := by
  refine h.leaves (P := fun y => Safe view y.2)
    (Ring.leaves_via (leaves_bind (leaves_true _) fun _ _ => ?_) _)
  change Safe view _
  refine .inr ⟨⟨?_, sound_empty, nofun, rfl, nofun, nofun⟩, rfl, nofun, fun _ _ => Iff.intro nofun fun ⟨_, _, h, _⟩ => (nomatch h),
    fun _ _ _ _ h => (nomatch h.1), nofun, fun _ _ _ => rfl⟩
  rintro (h | ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩)
  exacts [h .nil, (nomatch h), (nomatch h), (nomatch h)]
theorem can_host {x s y} (h : Can (game k last).ν (raise ((game k last).host x s)) y) :
    ∃ ora, Can (game k last).ν (raise (atopHost k.K k.nb (k.A.through k.f) (digests k last)
      (sight k.A (stack k last)) 0 ora x s)) y :=
  ⟨_, atop_host k.K k.nb (k.A.through k.f) (digests k last) (sight k.A (stack k last)) 0 _ _ ▸ h⟩
theorem safe_host (ok : G.Ok) (hB : (stack k last).Lawful (under last k) Good view Has) (x s y) (hs : Safe view s)
    (h : Can (game k last).ν (raise ((game k last).host x s)) y) : Safe view y.2 :=
  let ⟨_, h⟩ := can_host h
  host_safe (Λ := below k last true) ((serves G).2.2.2 ok) hB (ties last k hB) x s y hs h
end MoulinUnaided.Whole.Parts.Ring
