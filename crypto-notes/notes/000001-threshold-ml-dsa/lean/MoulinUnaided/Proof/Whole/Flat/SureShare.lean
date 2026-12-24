import MoulinUnaided.Proof.Shared.FirmStringLift
import MoulinUnaided.Proof.Whole.Flat.Count
import MoulinUnaided.Proof.Whole.Flat.FullAny
import MoulinUnaided.Whole.StrongGame
open Shared.Gauss Moulin.Engine MoulinUnaided.Whole.Parts MoulinUnaided.Whole.Parts.Shapes MoulinUnaided.Whole.ProtocolView
noncomputable section
namespace MoulinUnaided.Whole.Lines.Listed
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.DigestLayer.Lines (Shares on)
open MoulinUnaided.Whole.ProtocolView.Flat (host_keeps)
open MoulinUnaided.Whole.Marking (Whole)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} (l : Places) (k : Committees.Kit G) (last : α → State G → Moulin.Proof.FirmUp.Book → Moulin.Proof.Box.X Bool)
theorem lawful (r : (rules G k.nb).Ok) (x) :
    ∃ Good view Has, (on (world l k last).B ((world l k last).S x)).Lawful ((one l k last).at x) Good view Has :=
  ⟨_, _, _, Unplaced.lawful (c₀ := (true, Marking.Whole, Early l G)) (Firm.side_lawful k.pk) r⟩
def Clear (x : Fin 1) (z : (one l k last).σ x) : Prop := z.1.2.2.2.2.1 = fun _ => none
variable {l k last} {x : Fin 1} {t : (one l k last).σ x}
theorem host_ora (z : Moulin.Proof.Box.Ora) : (one l k last).host x (.move (.base (.inl (.up ⟨.ora z, trivial⟩)))) t =
    (·, t) <$> .ask (.inr (.inl z)) fun o => .ret (some ((o, none), []), []) := by
  show _ <$> Prog.serve _ (_ <$> Prog.bind (_ <$> After.beside _ ((ofCoins (Engine.Shared.answer (rules G k.nb) _ _ (.base _) _)).serve _ _)) _) _ = _
  rw [answer_base]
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
    (ask l k.nb (fun (_ : α) (_ : State G) => pure false) z).serve ((one l k last).host x) t = (·, t) <$> call (Sum.inr z) := by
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
theorem shares : Shares (world l k last).B (one l k last) (ask l k.nb (fun (_ : α) (_ : State G) => pure false)) :=
  ⟨Clear l k last, fun _ => rfl, clear_keeps l k last, clear_asks l k last, clear_free l k last⟩
theorem flat_calls (nb strict q s) (hq : ¬ ora G q) : Law.Calls (fun _ => true) ((flat l nb last strict).host q s) 2048 := by
  have S := CheckKeys.small (G := G) (last := fun (_ : α) _ => pure false) (fun _ _ => trivial) true
  refine Law.calls_mono (Flat.host_calls (V := Firm.booked true last) (w := 1024) (o := Join.Ask.isOra) (fun y t => ?_)
    (fun u y v => cnt_on (fun _ _ => rfl) (fun v x => ?_) _ _ (gate_text (fun _ _ => le_rfl) _) y
      (fun _ _ => le_rfl) v) hq s) (by decide)
  · cases y
    exacts [Core.calls_map _ (S.calls (.base _) t.1), fun _ _ => trivial, Core.calls_map _ (S.calls (.enter ..) t.1)]
  · rcases x with _ | _
    · exact ⟨le_rfl, fun _ => trivial⟩
    · cases v
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
theorem world_counts : (world l k last).Counts 2048 :=
  let ⟨a, b, c⟩ := Firm.counts (last := last) k.pk ∅
  ⟨a, b, c, fun _ => flat_calls l last k.nb true, ask_calls l k.nb _⟩
end MoulinUnaided.Whole.Lines.Listed
