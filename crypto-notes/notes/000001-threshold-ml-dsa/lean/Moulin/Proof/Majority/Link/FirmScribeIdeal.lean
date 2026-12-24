import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Majority.Link.FirmScribeSideGate
import Moulin.Proof.Majority.Link.FirmScribeSideShown
import Moulin.Proof.Majority.Link.FirmScribeTurn
import MoulinUnaided.Proof.Box.BaseRows
open MoulinUnaided MoulinUnaided.Box MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof
namespace Real
namespace Firm
namespace Scribe
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (M draws)
open Moulin.Proof.FirmUp (Book Plea verdict noting)
open MoulinUnaided.Whole.CheckLayer (Low)
open Common (Nothing)
open Moulin.Proof.Box (X Ora)
variable {G : Setup} {α β : Type} {n : Notes G}

def low (x : Ask G) (s : Box.State G × Book) : X (x.Reply × Box.State G × Book) :=
  (Join.translate x).serve (noting MoulinUnaided.Box.answer FirmUp.adds) s
def mid := Law.nest (host (G := G)) (bare low)

def Holds (n : Notes G) (s : Box.State G × Book) : Prop := Covers s.1 n s.2
theorem noting_quiet {x : Call G} (hx : Quiet x) {s} (h : Holds n s) :
    Sure (fun r => Holds n r.2) (noting MoulinUnaided.Box.answer FirmUp.adds x s) := by
  obtain ⟨⟨F, K, hF⟩, sh⟩ := h
  refine .map ?_
  simp only [adds_quiet hx]
  exact ((Sure.of (K.quiet hx)).and (.of (shown_step x _ sh))).mono fun r j => ⟨⟨F, j.1, hF⟩, j.2⟩
def Left (q : Ask G → Prop) : Ask G ⊕ Empty → Prop := Sum.elim q fun _ => True
theorem low_calm : ∀ x s, Left Calm x → Holds n s → Sure (fun r => Holds n r.2) (bare low x s)
  | .inl (.up x), s, hx, h => by rw [bare, low, Join.translate, serve_call]; exact noting_quiet hx h
  | .inl (.coin ρ v), s, _, h => by
    rw [bare, low, Join.translate, serve_map, serve_call]; exact .map (noting_quiet (x := .toss ..) trivial h)
  | .inl (.gate ..), _, hx, _ => hx.elim
  | .inr e, _, _, _ => e.elim
theorem unpads_calm (L : Seen G) : ∀ l, Only (Left Calm) (unpads L l)
  | [] => trivial
  | _ :: l => .bind (.call trivial) fun _ => (unpads_calm L l).map
theorem mask_calm (y j r L l) (k : Whole.PadLayer.Kept G) : Only (Left Calm) (mask y j r L l k) := by
  refine .map ?_
  split_ifs
  exacts [(unpads_calm ..).map, .sample]
theorem cover_calm (x m) (k : Whole.PadLayer.Kept G) : Only (Left Calm) (Whole.PadLayer.cover x m k) := by
  refine .bind (.call trivial) fun v => ?_
  split
  · split_ifs
    exacts [mask_calm .., mask_calm .., trivial]
  · trivial
theorem host_calm {x : Ask G} (hx : Calm x) (k) : Only (Left Calm) (host x k) := by
  unfold host
  split
  · trivial
  · exact .bind (.call hx) fun _ => cover_calm ..
  · exact .bind (.call hx) fun _ => cover_calm ..
  · exact .map (.call hx)
  · exact .map (.call hx)
  · exact hx.elim
theorem served_calm {p : Below G α} (hp : Only (Left Calm) p) {s} (h : Holds n s) :
    Sure (fun r => Holds n r.2) (p.serve (bare low) s) :=
  (hp.keeps low_calm (.all fun _ => trivial) s h).mono fun _ j => j.2
theorem mid_calm : ∀ x z, Left Calm x → Holds n z.2 → Sure (fun r => Holds n r.2.2) (bare mid x z)
  | .inl _, _, hx, h => .map (served_calm (host_calm hx _) h)
  | .inr e, _, _, _ => e.elim

theorem mid_turn (β c y) (z : Whole.PadLayer.Kept G × Box.State G × Book) (h : Holds n z.2) :
    Sure (fun r => Holds (n.turned c (viewOf β z.2.1) y) r.2.2) (mid (.up ⟨.turn c y, trivial⟩) z) := by
  refine .map ?_
  rw [show host (.up ⟨.turn c y, trivial⟩) z.1 = Whole.PadLayer.pass (.up ⟨.turn c y, trivial⟩) >>= fun m => Whole.PadLayer.cover (.turn c y) m z.1 from rfl, serve_bind,
    Whole.PadLayer.pass, serve_call, bare, low, Join.translate, serve_call]
  refine Sure.bind (.map ((Sure.of (turn_ideal β h y)).and (.of (shown_step _ _ h.2)))) fun r j => served_calm (cover_calm ..) j
theorem only_true {Q : Type} {R : Q → Type} (p : Prog Q R α) : Only (fun _ => True) p := by
  induction p with
  | ret b => trivial
  | draw μ k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem mid_gate (rid a u out) (z : Whole.PadLayer.Kept G × Box.State G × Book) (h : Holds n z.2) :
    Sure (fun r => Holds (if r.1.isSome then n.began (gateTies a u out) else n) r.2.2) (mid (.gate rid a u out) z) := by
  obtain ⟨k, s, l⟩ := z
  obtain ⟨⟨F, K, hF⟩, sh⟩ := h
  have shown := (only_true (Join.translate (.gate rid a u out))).keeps (fun x s _ h => .of (shown_step x s h))
    (.all fun _ => trivial) s sh
  refine .map ?_
  rw [host, serve_bind, Whole.PadLayer.pass, serve_call, bare, low, gate_noting, bind_map_left]
  refine ((gate_began rid a u out s).and (shown.mono fun _ => And.right)).bind fun ⟨f, s'⟩ j => ?_
  have := K.began j.1
  cases f with
  | none => exact ⟨⟨F, this, hF⟩, j.2⟩
  | some f => exact fun _ _ => ⟨⟨F, this, hF⟩, j.2⟩
theorem draws_only {Q : Type} {R : Q → Type} {q : Q → Prop} (p : M α) : Only q (draws p : Prog Q R α) := by
  induction p with
  | ret b => trivial
  | coin n k ih => exact ih
  | ask x k ih => cases x; exacts [ih _, ih, ih]

end Scribe
end Firm
end Real
end Moulin.Proof
