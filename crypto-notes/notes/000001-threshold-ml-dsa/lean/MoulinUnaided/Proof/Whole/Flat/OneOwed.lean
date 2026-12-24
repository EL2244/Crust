import MoulinUnaided.Proof.Shared.OneOwed
import MoulinUnaided.Proof.Shared.RowAfter
import MoulinUnaided.Proof.Shared.RowMid
import MoulinUnaided.Proof.Whole.Flat.OnePlan
import MoulinUnaided.Proof.Whole.Flat.OneRow
open MoulinUnaided.Layout MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer.Handed MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Parts
noncomputable section
namespace MoulinUnaided.Whole.Real
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.DigestLayer.Handed.Rows (Steady)
open MoulinUnaided.Whole.Parts.Solvers (acts counts small_bound)
open Shared.Gauss.Top (Credit)
open MoulinUnaided.Whole.Parts.Layouts (tally)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} {l : Places} {k : Kit G} {last : α → State G → X Bool}
attribute [local irreducible] comKeys layoutOf placing

def Bare (x : Fin 1) (z : (sole l k last).σ x) : Prop := Rows.Thin 0 z.1.1.moments.length z.1.2 ∧ z.1.2.2.2.1 = none
def paid (x : Fin 1) (z : (sole l k last).σ x) : ℕ := tally z.1.2.2.1.2.2.2.w.1
variable (hl : ∀ a t, Law.Calls (fun _ => true) (last a t) (1024 + tally t))
include hl
theorem sole_last (x a t) : Law.Calls (Sum.elim (fun _ => false) fun _ => true) ((sole l k last).last x a t) (1024 + paid x t) :=
  Law.calls_iff.2 (Law.spends_bind.2 ((Rows.spends_oracles (P := fun _ => True) (Toss.spends_true (Toss.calls_map _
    (Law.calls_iff.2 (spends_side (P := fun _ => True) (Toss.spends_true ((small_bound hl true).last a t.1.2.2.1)))))) t.2).imp
      fun _ _ _ => trivial))
theorem sole_reads : ∃ ans, (Lines.flat l k.nb last true).Reads (acts G) (fun _ => false) (·.1.2.2.2.2.1) ans fun _ => 1 :=
  let ⟨_, p⟩ := (small_bound hl true).plain
  ⟨_, Rows.Flat.text_reads (small_bound hl true) (rules G k.nb) 0 (fun _ : Unit => pure none) p⟩
theorem sole_credit : Credit (Lines.flat l k.nb last true) (acts G) (Sum.elim (fun _ => false) fun _ => true)
    (Bare (k := k) 0) (paid (k := k) 0) 3078 1 :=
  Rows.Flat.text_credit (small_bound hl true) (rules G k.nb) 0 _ (· = none) fun _ => rfl
theorem owing : Shared.Gauss.Top.Owed (told l k last) (free l k last) (fun _ => false) held Unset (fun _ => 1) 21546 7 := by
  obtain ⟨_, r⟩ := sole_reads (l := l) (k := k) hl
  obtain ⟨a, b, c⟩ := counts G α ∅ last k.pk
  exact DigestLayer.OnKeys.owed_atop (Λ := sole l k last) (data := fun t => (t.lines 0).2.1.2.2.2.2.1)
    (Inv := (Steady Bare ·.lines)) (φ := (Rows.sum paid ·.lines))
    (Rows.reads_atop (Λ := sole l k last) (data := (·.1.2.2.2.2.1)) ⟨r.host, r.weigh⟩)
    (Rows.credit_atop (Λ := sole l k last) (Inv := Bare) (φ := paid) (w := 3078)
      (e := 1) a b c (d := Sum.elim (fun _ => false) fun _ => true) (fun _ => sole_credit hl) (fun _ => rfl) (by omega) fun p a t =>
        Law.calls_mono (Rows.last_calls (Λ := sole l k last) (φ := paid) (l := 1024) (sole_last hl) false a (p, t))
          (by dsimp only; omega))
    fun _ h => (h 0).1.2 (h 0).2
end MoulinUnaided.Whole.Real
