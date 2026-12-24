import MoulinUnaided.Proof.Shared.FullLaw
import MoulinUnaided.Proof.Whole.Flat.Count
import MoulinUnaided.Proof.Whole.Flat.FullAny
import MoulinUnaided.Whole.Parts.OneLine
open Moulin.Engine MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Lines
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.DigestLayer.Lines (Shares on)
open MoulinUnaided.Whole.ProtocolView.Flat (host_keeps)
open MoulinUnaided.Whole.Marking (Whole)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} (l : Places) (k : Committees.Kit G) (last : α → State G → X Bool)
theorem lawful (r : (rules G k.nb).Ok) (x) :
    ∃ Good view Has, (on (world l k last).B ((world l k last).S x)).Lawful ((one l k last).at x) Good view Has :=
  ⟨_, _, _, ProtocolView.Unplaced.lawful (c₀ := (true, Marking.Whole, Early l G)) (side_lawful last k.pk) r⟩
def Clear (x : Fin 1) (z : (one l k last).σ x) : Prop := z.1.2.2.2.2.1 = fun _ => none
variable {l k last} {x : Fin 1} {t : (one l k last).σ x}
theorem host_ora (z : Moulin.Proof.Box.Ora) : (one l k last).host x (.move (.base (.inl (.up ⟨.ora z, trivial⟩)))) t =
    (·, t) <$> .ask (.inr (.inl z)) fun o => .ret (some ((o, none), []), []) := by
  show _ <$> Prog.serve _ (_ <$> Prog.bind (_ <$> After.beside _ ((ofCoins (Engine.Shared.answer (rules G k.nb) _ _ (.base _) _)).serve _ _)) _) _ = _
  rw [Shapes.answer_base]
  simp only [Moulin.Engine.answer]
  erw [if_pos ⟨_, rfl⟩]; rfl
theorem host_point (p) : (one l k last).host x (.oracle p) t = (·, t) <$> .ask (.inr (.inr (.inl p))) .ret := rfl
theorem host_block (h : Clear l k last x t) (b) : (one l k last).host x (.move (.base (.inr b))) t =
    (·, t) <$> .ask (.inr (.inr (.inr b))) fun o => .ret (some o, []) := by
  obtain ⟨⟨u, w, v, c, T, e⟩, _⟩ := t
  cases (show T = _ from h)
  rfl
variable (l k last)
theorem clear_keeps (x q t) (h : Clear l k last x t) : Leaves (Clear l k last x ·.2) ((one l k last).host x q t) :=
  bind_pure ((one l k last).host x q t) ▸ Hop.leaves_bind (host_keeps q t) fun _ e =>
    (congrArg (fun y : _ × CrsLayer.Written => y.2.1) e).trans h
theorem clear_asks (x z t) (h : Clear l k last x t) :
    (ask l k.nb last z).serve ((one l k last).host x) t = (·, t) <$> call (Sum.inr z) := by
  rcases z with z | p | b
  · exact (congrArg (Prog.bind · _) (host_ora z)).trans rfl
  · rfl
  · exact (congrArg (Prog.bind · _) (host_block h b)).trans rfl
theorem clear_free (q) (hq : (world l k last).B.free q) :
    ∃ f, ∀ x t, Clear l k last x t → (one l k last).host x q t = (·, t) <$> f := by
  rcases q with ((⟨⟨y, j⟩ | _ | _⟩ | b) | _ | _ | _ | _ | _ | _) | p <;> try cases hq
  · cases y <;> try cases hq
    exact ⟨_, fun _ _ _ => host_ora _⟩
  · exact ⟨_, fun _ _ h => host_block h b⟩
  · exact ⟨_, fun _ _ _ => host_point p⟩
theorem shares : Shares (world l k last).B (one l k last) (ask l k.nb last) :=
  ⟨Clear l k last, fun _ => rfl, clear_keeps l k last, clear_asks l k last, clear_free l k last⟩
theorem world_ok (r : (rules G k.nb).Ok) (hk : Committees.OneWorld.Kit.Ok k) : (world l k last).Ok k :=
  ⟨hk.2, lawful l k last r, shares l k last⟩
theorem world_counts : (world l k last).Counts 2048 :=
  let ⟨a, b, c⟩ := counts G α ∅ last k.pk
  ⟨a, b, c, fun _ => flat_calls l k.nb last true, ask_calls l k.nb last⟩
end MoulinUnaided.Whole.Lines
