import Refine.GlazeSamples.Proof.Setup.Joins.Cuts
import Refine.GlazeSamples.Proof.Setup.Base
/-! # The first message and whole replies -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeSamples.Setup.Meets
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open _root_.Refine.MoulinUnaided _root_.Refine.MoulinUnaided.Wire
open GlazeLasting.Setup (Ask Desk Grows lengths message_length need_ok' own_length partner proves wide_of)

theorem opening : Opening := by
  intro _ ε ω O En ready μ a task count fresh m r d sz da dr e
  unfold Run.start at e
  obtain ⟨-, e⟩ := need_ok' e
  obtain ⟨n, e⟩ := need_ok' e
  obtain ⟨-, e⟩ := need_ok' e
  obtain ⟨-, e⟩ := need_ok' e
  cases e
  have p (g : Prop) : 0 ≠ proves g := by unfold proves; split <;> omega
  have one (x : Bytes) (n) (l : x.length = n) : Cut d μ.party n x := by
    have := cut_of d μ.party n x (fun _ => []) (by rw [sum_eq_zero fun k _ => by simp [Desk.part, dr, Ask.summed], l]; rfl) fun k _ => by simp [Whole, dr, Shape.linked, Shape.turn, p]
    rwa [show (List.range (d.ask.N - 1)).flatMap (fun _ => ([] : Bytes)) = [] by simp, List.append_nil] at this
  refine one _ _ (message_length (ch := channel ..) rfl (.cons (fun _ _ => ?_) .nil))
  have : μ.party < a.N := n.2 ▸ sz.2.2.2.2
  simp [plain, Field.sent, Field.entryOf, channel, Ask.channel, Parties.places, Ask.indices, this, len, Form.len, Form.bytes, Stream.first]

theorem closes : Closes := by
  intro _ w64 _ E ε ω I En σ L B c d x sg hd F e h hh
  have w := wide_of w64
  have ⟨_, _, hN, _, _, h4, h32⟩ := hd.shape
  obtain ⟨-, b⟩ | ⟨G, g, -, eg, hG, gp, gf⟩ := GlazeLasting.Setup.rel_cases hd.gather
  · simp [close, b] at e
  have ep : g.parties = ⟨false, d.ask.indices, 0⟩ := gp.trans hd.channel.2.2.1
  have all : g.owing = [] := by unfold close at e; simp only [eg] at e; exact (need_ok' e).1
  obtain ⟨s, -, hs⟩ := spec_imp_exists (gather_products w hG)
  obtain ⟨hands, -⟩ := prep_hand_out w B (g := g) (m := c.shape.parties) hd.layout (by simp [sg, Ask.indices, hN]) (by omega) (by omega) hs
    (by simp [ep, Ask.indices, hN]) (by rw [gf, hN]; exact Board.sole B sg _)
  rw [hN] at hands
  have whole : g.Whole := ⟨hG.fine, hG.fields.fine, fun j y q => (hG.came j y q).2, all⟩
  have came (i) (hi : i < d.ask.N) : g.came i ≠ none := fun q => by
    have ne := src_ne B sg d.round
    have (s : Wire.Side) (h : s ≠ .new) : i ∈ g.parties.places s := by rw [ep]; cases s <;> simp_all [Parties.places, Ask.indices]
    have m : i ∈ g.parties.places (senders g.fields) := by
      rw [gf]
      generalize Shape.fields d.ask En d.round = l at ne
      cases l with
      | nil => exact this _ nofun
      | cons f l => rw [senders]; split; exacts [this _ (ne f (.head _)), this _ nofun]
    have : i ∈ g.owing := List.mem_filter.2 ⟨m, by simpa using q⟩
    simp [all] at this
  intro fs
  have := (replies ε ω calls En).2.2 d g x F eg came e h hh
  rwa [Gather.reply, if_pos (by rw [ep]; simpa [Parties.IsNew, Ask.indices] using hh), List.length_append,
    lengths _ (fun f i => g.own _ h i f) (·.own g.parties h) fun i hi => own_length whole hands h hi, Gather.landed, ← List.flatMap_def,
    lengths _ (fun f i => g.common _ i f) (·.common g.parties) fun i hi => (whole.common_fits hands hi).1, gf, gp] at this

end Refine.GlazeSamples.Setup.Meets
