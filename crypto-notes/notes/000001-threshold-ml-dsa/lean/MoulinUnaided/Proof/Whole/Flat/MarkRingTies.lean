import Moulin.Proof.Engine.WholeJoin
import MoulinUnaided.Proof.Placing.A5
import MoulinUnaided.Proof.Placing.Run
import MoulinUnaided.Proof.Shared.FullLaw
import MoulinUnaided.Proof.Whole.Committees.MarkRingTies
import MoulinUnaided.Proof.Whole.Flat.FullAny
import MoulinUnaided.Whole.Game
open _root_.Common Moulin.Engine MoulinUnaided.Whole.Committees.Ring MoulinUnaided.Whole.CrsLayer.Any MoulinUnaided.Whole.Parts.Ring MoulinUnaided.Whole.ProtocolLayer MoulinUnaided.Whole.ProtocolView
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Any
open Classical Finset
open Common.Law (Calls)
open Moulin.Engine.Toss (calls_mono calls_bind calls_map)
open MoulinUnaided.Whole.LatticeCommit (calls_call)
open MoulinUnaided.Whole.SeedLayer (lower)
variable {G : Setup} {F : Face G} {ι X : Type} {strict : Bool} {name : Digest G → Piece} {gate : ℕ → ℕ} {whole early : ℕ → Prop}
  {nb : ℕ} {o : F.Q → Bool} {a b g l z f : Bool}
theorem layer_calls {c : Tell F ι X → Bool} {μ} {n : ℕ} (ha : ∀ p, c (.ask p) = a) (hl : c (.move .look) = l)
    (hb : ∀ y : Move (lower F ι X), low ι X o y = false → y ≠ .look → (∀ i v, y ≠ .pass i v) → c (.move y) = b)
    (hg : ∀ i v, c (.move (.pass i v)) = g) (hs : ∀ j t s, c (.start j t s) = b) (hf : ∀ e d v, c (.fix e d v) = f)
    (hr : ∀ s, c (.ring s) = false) (ht : ∀ d l, c (.last d l) ≤ z) (hz : ∀ m, c (.lead m) = z) {x : Act (upper F)} (hx : ¬ marks o x) (u : Book G ι)
    (h1 : (∃ i v, x = .move (.pass i v)) → l.toNat + g.toNat ≤ n)
    (h2 : (∀ i v, x ≠ .move (.pass i v)) → a.toNat + 2 * l.toNat + b.toNat + z.toNat + f.toNat ≤ n) :
    Calls c (layer strict name gate whole early nb μ x u) n := by
  have look : Calls c look l.toNat := calls_call _ hl
  have other (y : Move (lower F ι X)) (hy : low ι X o y = false) {γ : Type} (φ : y.Reply → γ) {n} (l : b.toNat ≤ n)
      (h : y ≠ .look := by nofun) (h' : ∀ i v, y ≠ .pass i v := by nofun) :
      Calls c (φ <$> (call (Tell.move y) : Telling F ι X y.Reply)) n := Toss.calls_mono (Toss.calls_map _ (calls_call _ (hb y hy h h'))) l
  have opens (n : ℕ) (u : Book G ι) : Calls c (opens n u) (l.toNat + z.toNat) := by
    refine Toss.calls_bind look fun s => ?_
    split
    · dsimp only
      split
      · trivial
      split
      swap
      · trivial
      have fin {p : Prop} {i : Decidable p} (d l) :
          Calls c (if p then call (Tell.last d l) else pure () : Telling F ι X Unit) z.toNat := by
        split
        exacts [Toss.calls_mono (calls_call _ rfl) (Bool.toNat_le_toNat (ht d l)), trivial]
      split
      · split
        · next now => exact Toss.calls_bind (m := 0) (calls_call _ (hz _)) fun _ => Toss.calls_map _ (by rw [if_neg fun e => now.1 e.1]; trivial)
        · exact Toss.calls_map _ (fin ..)
      · exact Toss.calls_map _ (fin ..)
    · trivial
  rcases x with ((y | s) | ⟨j, t⟩ | n | ⟨e, d⟩ | ⟨n, v⟩ | ⟨n, r, held, off⟩ | _) | p
  · have := h2 nofun
    exact other (.base (y, none)) (Bool.eq_false_iff.2 hx) _ (by omega)
  · exact absurd rfl hx
  · have := h2 nofun
    simp only [layer]
    split
    · trivial
    split
    swap
    · trivial
    refine Toss.calls_mono (Toss.calls_bind look fun s => Toss.calls_bind (m := 0) (calls_call (Tell.start j _ _) (hs ..)) fun y => ?_) (by omega)
    cases y
    · trivial
    exact Toss.calls_bind (n := 0) (m := 0) (calls_call _ (hr _)) fun _ => Toss.calls_bind (n := 0) (m := 0) (calls_call _ (hr _))
      fun _ _ _ => trivial
  · have := h2 nofun
    exact other (.audit n) rfl _ (by omega)
  · trivial
  · refine Toss.calls_mono (Toss.calls_bind (m := g.toNat) look fun s => ?_) (h1 ⟨_, _, rfl⟩)
    split
    · split
      · exact Toss.calls_bind (m := 0) (calls_call (Tell.move (.pass ..)) (hg ..)) fun _ => trivial
      · trivial
    · trivial
  · have := h2 nofun
    have go (u : Book G ι) : Calls c (call (Tell.move (.reply n r held off)) >>= fun y : Seen G =>
        (fun z => (((y, z.1), z.2) : (Seen G × List ℕ) × Book G ι)) <$> CrsLayer.opens n u) (b.toNat + (l.toNat + z.toNat)) :=
      Toss.calls_bind (calls_call (Tell.move (.reply n r held off)) (hb _ rfl nofun nofun)) fun _ => Toss.calls_map _ (opens n u)
    refine Toss.calls_mono (Toss.calls_bind (m := a.toNat + l.toNat + b.toNat + z.toNat + f.toNat) look fun s => ?_) (by omega)
    repeat' split
    all_goals first
      | exact other (.audit n) rfl _ (by omega)
      | exact Toss.calls_mono (go _) (by omega)
      | exact Toss.calls_mono (Toss.calls_bind (calls_call _ (ha _)) fun _ => Toss.calls_bind (calls_call _ (hf ..)) fun _ => go _) (by omega)
  · have := h2 nofun
    exact Toss.calls_mono (Toss.calls_map _ look) (by omega)
  · exact absurd rfl hx
end MoulinUnaided.Whole.CrsLayer.Any

namespace MoulinUnaided.Whole.ProtocolView.Unplaced
open Classical MoulinUnaided.Whole.DigestLayer
open _root_.Common (Leaves)
open MoulinUnaided.Whole.BaseView (Can)
open MoulinUnaided.Whole.SeedLayer (Taking)
open MoulinUnaided.Whole.CrsLayer (upper marks gates)
open MoulinUnaided.Whole.ProtocolView.Rings (can_keeps calls_move mild_keeps)
variable {G : Setup} {F : Face G} {α : Type} {c₀ : Tests} {V : Taking F α} {name : Digest G → Piece}
  {gate : ℕ → ℕ} {ρ : Rules G} {quiet : (Low F).Q → Bool} {P : V.σ → Prop}
attribute [local irreducible] answer Engine.Shared.answer CrsLayer.Any.layer
theorem host_keeps (hq : ∀ y k, quiet y → P k → Leaves (P ·.2) (V.answer y k))
    (out : ∀ y, (Low F).outer y → quiet y) (box : ∀ n v, ((Low F).box none (.toss n v)).Calls (!quiet ·) 0)
    {x : Act (upper F)} (hx : ¬ marks (fun _ => false) x) (hg : ∀ i v, x ≠ .move (.pass i v)) {z r}
    (hz : P (post ∅ V z)) (h : Can (ν V) (host c₀ V name gate ρ x z) r) : P (post ∅ V r.2) := by
  have step {s y} (hy : ∀ i v, y ≠ .pass i v) {w o} (hw : P w.2.1) (ho : Can (ν V) (step ∅ V ρ s y w) o) : P o.2.2.1 := by
    obtain ⟨b, hb, e⟩ := (of_step ho).1.map
    rw [← show b.2 = o.2.2.1 from congrArg (·.2.2) e]
    exact mild_keeps hq (calls_move (fun _ _ => rfl) (fun _ => rfl) out box s hy w.1) hw hb
  obtain ⟨a, ha, rfl⟩ := h.map
  refine can_keeps (c := gates) (I := fun w : Ground ∅ V => P w.2.1) (fun y w o hy hw ho => ?_)
    (layer_calls (a := false) (l := false) (b := false) (g := true) (z := false) (f := false) (fun _ => rfl) rfl
      (fun y _ _ e => by cases y <;> first | rfl | exact absurd rfl (e _ _)) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => le_rfl) (fun _ => rfl) hx _ (fun ⟨i, v, e⟩ => absurd e (hg i v))
      fun _ => le_rfl) hz ha
  cases y with
  | move y => exact step (by rintro _ _ rfl; cases hy) hw ho
  | start j t s => obtain ⟨_, ho⟩ := of_start ho; exact step (fun _ _ e => by cases e) hw ho
  | fix | last | lead => cases ho.pure; exact hw
  | ask | block => obtain ⟨_, -, rfl⟩ := ho.map; exact hw
  | ring s => cases s <;> obtain ⟨_, -, rfl⟩ := ho.map <;> exact hw
end MoulinUnaided.Whole.ProtocolView.Unplaced

namespace MoulinUnaided.Whole.Real.Ring
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open MoulinUnaided.Whole.CrsLayer (marks)
open MoulinUnaided.Whole.ProtocolView (post sees of_step engine_gate)
open MoulinUnaided.Whole.ProtocolView.Unplaced (host_keeps host_gate of_move)
open MoulinUnaided.Whole.DigestLayer (run)
open MoulinUnaided.Whole.DigestLayer.Lines (on)
open MoulinUnaided.Whole.DigestLayer.Ring (Ties)
open MoulinUnaided.Whole.Parts.Ring (Kept tied_answer tied_gate)
open MoulinUnaided.Whole.Committees.Ring (tied)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} (l : Places) (k : Kit G) (last : α → State G → X Bool)
abbrev under := Unplaced.game (true, Marking.Whole, Lines.Early l G) (ProtocolLayer.bound true last)
  DigestLayer.sidOf (fun no => (recOf no).run) (Parts.rules G k.nb)
abbrev view := sees ∅ (ProtocolLayer.bound true last) ProtocolLayer.view
theorem ties : Ties (Λ := under l k last) (ProtocolLayer.stack ∅ last k.pk) (view last) (Committees.Ring.tied last ∅) := by
  refine ⟨fun y z ts hy hz r hr => ?_, fun c rid z ts hz y hy r hr => ?_, fun _ _ _ _ h => h.shared _, fun _ _ _ _ _ _ => id⟩
  · have keeps {γ : Type} {y f} {r : γ × _} (hr : r ∈ (run (under l k last)
        (f <$> move y) z).support) (h1 : ¬ marks (fun _ => false) (.move y))
        (h2 : ∀ i v, y ≠ .pass i v) : Committees.Ring.tied last ∅ ts r.2.1 := by
      obtain ⟨o, ho, -, e⟩ := Unplaced.of_move hr
      exact e ▸ host_keeps (V := ProtocolLayer.bound true last) (P := fun z : CheckKeys.Post G => Parts.Ring.Kept ts z.2.2.2.w.1)
        (quiet := fun y => !(y.1 matches .gate ..)) (fun y _ hy => tied_answer last (x := y.1) (by rcases y with ⟨_ | _ | _, _⟩ <;> first | rfl | cases hy) y.2)
        (fun ⟨_, _⟩ ⟨_, e⟩ => by cases e; rfl) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) h1
        (fun i v e => h2 i v (Act.move.inj e)) hz ho
    cases y with
    | gate c rid => exact (hy c rid rfl).elim
    | other e => exact e.elim
    | _ => exact keeps hr nofun nofun
  · obtain ⟨o, ho, e1, e2⟩ := Unplaced.of_move hr
    rw [e1, e2, Option.isSome_map]
    rcases Unplaced.host_gate (c := c) z.1 with e | ⟨n, f, e⟩ <;> have ho := e ▸ ho
    · cases ho.pure; exact hz
    obtain ⟨b, hb, rfl⟩ := ho.map
    replace hb := (of_step hb).1
    show Parts.Ring.Kept (if b.1.isSome then _ else _) b.2.2.1.2.2.2.w.1
    rcases engine_gate (c := c) (z.1.1.2.1, z.1.1.2.2.1) with e | ⟨a, ha, e', ⟨-, ht⟩, -, e⟩ <;> have hb := e ▸ hb
    · rw [show b.1 = none from congrArg (·.1) hb.pure, show b.2.2.1 = _ from congrArg (·.2.2) hb.pure]; exact hz
    · obtain ⟨o, ho', e⟩ := hb.map
      obtain rfl : (a.party, a.dg.back, a.wait.bind (·.1)) = y := by
        simpa [view, sees, show (world _ _ z.1).runs[c]? = some a from ha] using hy
      rw [← show o.1 = b.1 from congrArg (·.1) e, ← show o.2 = b.2.2.1 from congrArg (·.2.2) e]
      have := ho'.leaves (tied_gate last _ { e' with t := e'.t.back } hz)
      rwa [ht] at this
theorem lawful : ∃ Good Has, (ProtocolLayer.stack ∅ last k.pk).Lawful (under l k last) Good (view last) Has :=
  ⟨_, _, Unplaced.lawful (side_lawful last k.pk) (Rules.Ok.numbered
    (Proof.Names.layoutFits Layout.placing G.cls (fun _ ht => Proof.Placing.placingOk _ (Parts.Layouts.valid ht)) k.nb))⟩
structure Line (x : Fin 1) (Good Has) : Prop where
  law : (on (family l k last).B ((family l k last).S x)).Lawful ((family l k last).Λ.at x) Good (view last) Has
  rings : Ties (Λ := (family l k last).Λ.at x) (on (family l k last).B ((family l k last).S x)) (view last) (Committees.Ring.tied last ∅)
theorem line (x) : ∃ Good Has, Line l k last x Good Has :=
  let ⟨Good, Has, h⟩ := lawful l k last
  ⟨Good, Has, h, ties l k last⟩
end MoulinUnaided.Whole.Real.Ring
