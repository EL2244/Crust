import Refine.Seed.Proof.BatchTop.Rare
import Refine.Seed.Proof.BatchTop.Carries.Host
import Refine.Seed.Proof.BatchTop.Carries.Forge

/-! # BatchTop: Carries and Seldom

Until two inputs of the digests meet or a signature is forged, the code answers as the machine on bytes does
(CodeIsMachine), and so does the wrapper under the game with real digests. A forgery gives the reduction a win. -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Wrap

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Block ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Wrap (ev Plain ev_bind ev_map ev_call ev_ite ev_pure)
open _root_.Refine.Seed.Session (Wide parties present)
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Host Scene Act active nameOf runOf frameOf countedOf
  context view catchUp recorded seedsIn joinsIn keyPair seedOf lift)
open _root_.Seed.Phase.Real (In DCall Peek serveD)
open _root_.Seed.Tree (prob prob_ne_top prob_mono)
open _root_.Seed.Phase.Real (dPlay)
open _root_.Seed.Session.Real (toReal_or)

variable {st : setup.Setup} {G : Given st} {α : Type} (z : CDraws G)

/-- The wrapper's answers and state under the game with real digests, with the state of that game. -/
def joined (c : CCall G) (s : ShadowOf (Y G) (τ G) × Scene F (τ G)) : c.Reply × ShadowOf (Y G) (τ G) × Scene F (τ G) :=
  let r := ev (dS z.1) (hosted z.2.2.1 z.2.2.2 z.2.1 c s.1) s.2
  (r.1.1, r.1.2, r.2)
variable (G) in
def firstShadow : ShadowOf (Y G) (τ G) := { y := Classical.arbitrary _, σ := .start G.first }
abbrev joinedAfter (cs : List (CCall G)) := _root_.Seed.Tree.run (joined z) (firstShadow G, .start G.first) cs

theorem wrap_eq (𝒜 : Adversary G α) (E : α → Host F (τ G) → Scene F (τ G) → Prop) : dPlay (kem G) (wrap 𝒜) E =
    (prob (fun (z : CDraws G) cs c => (joined z c (joinedAfter z cs)).1) 𝒜 fun a z cs =>
      E a (host z.1) (joinedAfter z cs).2).toReal := by
  unfold dPlay
  refine _root_.Seed.Tree.chance_joined (σ := fun _ => ShadowOf (Y G) (τ G)) _ dS (.start G.first)
    (fun _ d => hosted d.2.1 d.2.2 d.1) (fun _ => firstShadow G) (fun _ r => r.1) joined (fun z c s σ => ?_) 𝒜 (wrap 𝒜)
    (fun _ => ?_) _
  · exact SessionTop.Proof.Wrap.law_ev _ (plain_hosted _ _ _ c s) σ
  · unfold wrap
    rw [lawWith_sample_seq]
    rfl

variable {z} {c : CCall G} {cs : List (CCall G)}
theorem joined_step (ok : Ok G) (h : Good z (c :: cs)) (h1 : (joinedAfter z cs).2 = (gOn z cs).σ)
    (h2 : Follows z.1 (joinedAfter z cs).1 (gOn z cs)) :
    (joined z c (joinedAfter z cs)).1 = mReply z (gOn z cs) c ∧ (joinedAfter z (c :: cs)).2 = (gOn z (c :: cs)).σ ∧
      Follows z.1 (joinedAfter z (c :: cs)).1 (gOn z (c :: cs)) := by
  obtain ⟨s, e, f⟩ := host_step ok h2 (fun a => h.2 a c cs List.suffix_rfl)
    ((h.tail (List.suffix_cons _ _)).unforged ok) h.1
  have p : joined z c (joinedAfter z cs) = (mReply z (gOn z cs) c, s, (gOn z (c :: cs)).σ) := by
    unfold joined
    dsimp only
    rw [h1, e]
    rfl
  rw [show joinedAfter z (c :: cs) = (joined z c (joinedAfter z cs)).2 from rfl, p]
  exact ⟨rfl, rfl, f⟩
theorem joined_follows (ok : Ok G) (h : Good z cs) :
    (joinedAfter z cs).2 = (gOn z cs).σ ∧ Follows z.1 (joinedAfter z cs).1 (gOn z cs) := by
  induction cs with
  | nil => exact ⟨rfl, follows_start _ _⟩
  | cons c cs ih =>
    have := ih (h.tail (List.suffix_cons _ _))
    exact (joined_step ok h this.1 this.2).2

theorem code_good (ok : Ok G) (z : CDraws G) (cs c) (h : Good z (c :: cs)) :
    reply z (worldOf z cs) c = mReply z (gOn z cs) c := by
  rw [(code_is_machine st G ok z cs).1 c (by rw [ghost_eq ok]; exact h.1) (by rw [ghost_eq ok]; exact h.unforged ok),
    machine_eq, ghost_eq ok]
theorem play_eq (𝒜 : Adversary G α) (D : α → CDraws G → World G → Prop) :
    cPlay 𝒜 D = (prob (fun z cs c => reply z (worldOf z cs) c) 𝒜 fun a z cs => D a z (worldOf z cs)).toReal :=
  _root_.Seed.Tree.chance_list _ _ _
/-- A path of the code's game is bad with a chance of Forge and that of a meeting at most. -/
theorem bad_le (ok : Ok G) (𝒜 : Adversary G α) :
    (prob (fun z cs c => reply z (worldOf z cs) c) 𝒜 fun _ z cs => ¬ Good z cs).toReal ≤ forge 𝒜 + cPlay 𝒜 Met := by
  rw [play_eq]
  refine le_trans (ENNReal.toReal_mono (prob_ne_top _ _ _) (prob_mono _ _ fun a z cs h => ?_))
    ((toReal_or ..).trans (add_le_add (hit_le 𝒜 (code_good ok)) le_rfl))
  exact (bad_cases h).symm.imp_right fun m => by rwa [Met, ghost_eq ok]

end Refine.Seed.BatchTop.Proof.Wrap

namespace Refine.Seed.BatchTop.Proof
open Refine.Seed.BatchTop Wrap

theorem carries : Carries := by
  intro α st G ok 𝒜 E
  rw [play_eq, wrap_eq]
  refine (_root_.Seed.Tree.close_along (good := Good) (fun xs z h c ys hx => ?_) (fun a xs z h => ?_) 𝒜).trans
    (bad_le ok 𝒜)
  · have h' := h.tail hx
    have := joined_follows ok (h'.tail (List.suffix_cons _ _))
    exact (joined_step ok h' this.1 this.2).1.trans (code_good ok z ys c h').symm
  · rw [(joined_follows ok h).1, onGhost, ghost_eq ok]

theorem seldom : Seldom := by
  intro α st G δ ok hδ 𝒜 q c D hc
  have r := rare_bound α st G δ ok hδ 𝒜 q c D hc
  have b := bad_le ok 𝒜
  rw [play_eq]
  refine (ENNReal.toReal_mono (_root_.Seed.Tree.prob_ne_top _ _ _) (_root_.Seed.Tree.prob_mono _ _
    (E' := fun _ z cs => ¬ Good z cs) fun a z cs h g => ?_)).trans (by linarith)
  rw [ghost_eq ok] at h
  exact h.elim g.1 (g.unforged ok)

end Refine.Seed.BatchTop.Proof
