import Moulin.Proof.Majority.Roster.FirmWideLift
import MoulinUnaided.Proof.Shared.FirmRosterWideCount
import MoulinUnaided.Proof.Shared.FirmStringWideCount
import MoulinUnaided.Proof.Shared.OneOwed
import MoulinUnaided.Proof.Whole.Flat.OneRow
import MoulinUnaided.Proof.Whole.Flat.SureLift
import MoulinUnaided.Proof.Whole.Flat.SureShare
open Common.Hop Moulin.Proof Moulin.Proof.FirmUp MoulinUnaided.Engine.Shared MoulinUnaided.Layout MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.CrsLayer.Any MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.DigestLayer.Handed MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Real.Listed
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open Moulin.Engine
open MoulinUnaided.Whole.DigestLayer.Handed.Rows (Steady)
open Common.Hop (raise)
open Shared.Gauss.Top (Credit)
open Moulin.Proof.Real.Firm.Wide (mute)
open Moulin.Proof.Taken.Firm (forA)
open MoulinUnaided.Whole.Parts.Firm (booked)
open MoulinUnaided.Whole.Parts.Firm.Wide (quiet small around_quiet)
open MoulinUnaided.Whole.Committees.Firm.Wide (via_once)
open Moulin.Proof.FirmUp (Book)
open MoulinUnaided.Whole.Parts.Layouts (tally)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} (l : Places) (k : Kit G) (last : α → State G → FirmUp.Book → X Bool)
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

omit l k in
theorem text_quiet (strict whole early ρ x s) :
    (Any.entire strict sidOf (fun no => (recOf no).run) whole early (booked true last) ρ).host x s =
    (Any.entire strict sidOf (fun no => (recOf no).run) whole early (quiet last) ρ).host x s := by
  have step (u y w) : Rows.stepG ∅ (booked true last) ρ u y w = Rows.stepG ∅ (quiet last) ρ u y w :=
    congrArg (fun h => (fun r : (y.Reply × World (eng G)) × CheckKeys.Post G × FirmUp.Book => (r.1.1, r.1.2, r.2, w.2.2)) <$>
      After.beside (booked true last) ((ofCoins (Engine.Shared.answer ρ (fun _ => u) (Engine.Shared.real ρ) y w.1)).serve h w.2.1)) (around_quiet last)
  refine congrArg (fun p => _ <$> Prog.serve _ p s.2) (((Rows.Flat.host_eq _ _ _ _ _ _ _ _ _ x s.1.1 s.1.2).trans
    (congrArg (fun h => _ <$> Prog.serve h _ _) (funext₂ fun y w => ?_))).trans
      (Rows.Flat.host_eq _ _ _ _ _ (quiet last) _ _ _ x s.1.1 s.1.2).symm)
  rcases y with y | ⟨j, t, _ | _⟩ | _ | _ | _ | _ | (_ | _) | _
  · exact step ..
  · exact bind_congr fun _ => step ..
  · exact bind_congr fun _ => bind_congr fun _ => step ..
  all_goals rfl
omit l k in
theorem open_text (strict whole early ρ) :
    let L := mute (Any.entire strict sidOf (fun no => (recOf no).run) whole early (booked true last) ρ)
    let o := marks (F := ProtocolLayer.face G) Join.Ask.isOra
    (∃ ans, L.Reads o (fun _ => false) (·.1.2.2.2.2.1) ans fun _ => 1) ∧ Credit L o (Sum.elim (fun _ => false) fun _ => true)
      (fun z => Rows.Thin (V := quiet last) 0 z.1.1.moments.length z.1.2 ∧ z.1.2.2.2.1 = none) (fun z => Parts.Layouts.tally z.1.2.2.1.1.2.2.2.w.1) 3078 1 := by
  obtain ⟨_, p⟩ := (small last).plain
  have r := Rows.Flat.text_reads (strict := strict) (name := sidOf) (gate := fun no => (recOf no).run) (whole := whole)
    (early := early) (small last) ρ 0 (fun _ : Unit => pure none) p
  have u := Rows.Flat.text_credit (strict := strict) (name := sidOf) (gate := fun no => (recOf no).run) (whole := whole)
    (early := early) (small last) ρ 0 (fun _ : Unit => pure none) (· = none) fun _ => rfl
  exact ⟨⟨_, fun s x hx => (text_quiet last strict whole early ρ x s).trans (r.host s x hx), r.weigh⟩, u.first,
    fun x s hx hs => (text_quiet last strict whole early ρ x s).symm ▸ u.host x s hx hs, fun _ _ _ => trivial⟩
variable {l k last} in
theorem text_last (h : ∀ a s l, Law.Calls Chain.Wide.isA (last a s l) 1) (x a s) : Law.Calls forA ((sole l k last).last x a s) 1 := by
  have one (q : X Bool) (f : Bool → Bool) (n) (hq : Law.Calls Chain.Wide.isA q n) (u) :
      Law.Calls forA (Prog.bind ((f <$> After.beside (booked true last) q).serve
        ((oracles (eng G) Unit).inner (booked true last).V) u) fun r => right ((oracles (eng G) Unit).last r.1 r.2)) n := by
    induction q generalizing n with
    | ret b => trivial
    | draw p f ih => exact fun b hb => ih b n (hq b hb)
    | ask z f ih => exact ⟨hq.1, fun r => ih r _ (hq.2 r)⟩
  exact one _ _ 1 (h ..) _
variable {l k last} in
def Bare (x : Fin 1) (z : (sole l k last).σ x) : Prop := Rows.Thin (V := quiet last) 0 z.1.1.moments.length z.1.2 ∧
  z.1.2.2.2.1 = none
variable {l k last} in
def paid (x : Fin 1) (z : (sole l k last).σ x) : ℕ := Parts.Layouts.tally z.1.2.2.1.1.2.2.2.w.1
theorem muted : Shared.Gauss.Top.Owed (mute (told l k last)) (free l k last) (fun _ => false) held Unset (fun _ => 1) 21546 7 := by
  obtain ⟨a, b, c, -⟩ := Lines.Listed.world_counts l k.base last
  obtain ⟨⟨_, r⟩, h⟩ := open_text last true Marking.Whole (Lines.Early l G) (Parts.rules G k.nb)
  exact OnKeys.owed_atop (Λ := sole l k last) (data := fun t => (t.lines 0).2.1.2.2.2.2.1)
    (last := fun _ _ _ => pure false) (Inv := (Steady Bare ·.lines)) (φ := (Rows.sum paid ·.lines))
    (Rows.reads_atop (Λ := sole l k last) (data := (·.1.2.2.2.2.1)) ⟨r.host, r.weigh⟩)
    (Rows.credit_mute (Λ := sole l k last) (Inv := Bare) (φ := paid) (w := 3078)
      (e := 1) a b c (d := Sum.elim (fun _ => false) fun _ => true)
      (fun _ => ⟨h.first, h.host, h.last⟩) (fun _ => rfl) (by omega) fun _ _ _ => trivial)
    fun _ h => (h 0).1.2 (h 0).2
variable {l k last}
theorem last_once (h : ∀ a t l, Law.Calls Chain.Wide.isA (last a t l) 1) (a t) :
    Law.Calls Sum.isLeft ((raise ((told l k last).last a t)).via (sorted l k last)) 1 := by
  let c₀ : Empty ⊕ (told l k last).Z → Bool := forA
  let c₂ : (told l k last).Z → Bool := fun | .inl z => Chain.Wide.isA z | _ => false
  have low : Law.Calls c₀ ((told l k last).last a t) 1 :=
    Law.calls_mono (Rows.last_calls (Y := telling G) (nb := k.nb) (route := (family l k last).route)
      (Λ := sole l k last) (φ := fun _ _ => 0) (l := 1)
      (fun x a t => text_last h x a t) false a (t.1.getD fun _ => [], t.2)) (by simp [Rows.sum])
  refine via_once (c := c₂) (fun z => ?_) (via_once ?_ low)
  · rcases z with (_ | _ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩
  · rintro (e | z | z)
    exacts [e.elim, calls_call _ (one_mul _).ge, calls_call _ (one_mul _).ge]
theorem lifts (hl : ∀ a t l, Law.Calls Chain.Wide.isA (last a t l) 1) : Lifts l k last := fun _ _ _ b n =>
  Taken.Firm.lift_spots (spots l k last) (muted l k last) (fun a t => Law.calls_mono (last_once hl a t) (by omega)) b n
end MoulinUnaided.Whole.Real.Listed
