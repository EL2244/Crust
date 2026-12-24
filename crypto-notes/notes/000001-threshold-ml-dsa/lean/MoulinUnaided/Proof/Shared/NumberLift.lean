import MoulinUnaided.Proof.Shared.NumberTop
import MoulinUnaided.Whole.Parts.Rules
open Common Common.Coin MoulinUnaided.Layout MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer MoulinUnaided.Whole.Parts
noncomputable section
namespace Moulin.Engine
open _root_.Common (Game)
variable {G : Setup} {F : Face G} {α β : Type} {box' : Option F.W → (x : IdealCall G) → Coin.Prog F.Q F.R (x.Reply F.T)}

def Top.back : (x : Top ⟨F.Q, F.W, F.I, F.T, F.R, F.outer, box'⟩) → Common.Prog (Top F) (Top.Reply F) (x.Reply _)
  | .base x => Common.call (R := Top.Reply F) (.base x)
  | .draw exact l => Common.call (R := Top.Reply F) (.draw exact l)
  | .enter v e => Common.call (R := Top.Reply F) (.enter v { e with t := e.t.back })
theorem tops_back (K : After F α) (B) :
    (tops (F := ⟨F.Q, F.W, F.I, F.T, F.R, F.outer, box'⟩)
      ⟨K.σ, K.Z, K.V, K.ν, K.init, K.answer, fun v e => K.enter v { e with t := e.t.back }, K.last⟩).chance B =
    (tops K).chance fun i => (B i).via Top.back := by
  have h (p : Common.Prog (Top ⟨F.Q, F.W, F.I, F.T, F.R, F.outer, box'⟩) (Top.Reply _) α) (s : K.σ) :
      p.serve (tops (F := ⟨F.Q, F.W, F.I, F.T, F.R, F.outer, box'⟩)
        ⟨K.σ, K.Z, K.V, K.ν, K.init, K.answer, fun v e => K.enter v { e with t := e.t.back }, K.last⟩).host s =
      (p.via Top.back).serve (tops K).host s := by
    induction p generalizing s with
    | ret a => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b s)
    | ask x k ih => cases x <;> exact congrArg (Common.Prog.bind _) (funext fun r => ih r.1 r.2)
  exact congrArg (fun p => odds (aside K.ν p))
    (congrArg (Common.Prog.bind _) (funext fun y => congrArg (Common.Prog.bind · _) (h (B y.1) y.2)))

variable (hc : ∀ v ρ y, box' v (.toss ρ y) = F.box v (.toss ρ y))
  (hg : ∀ v a u out, box' v (.final a u out) = F.box v (.final { a with t := a.t.back } u out))
include hg in
theorem Maj.Unfair.back {H : Bytes → Common.Out} {U : Upper F} {clean takes lay} (h : Maj.Unfair H U clean takes lay) :
    Maj.Unfair (F := ⟨F.Q, F.W, F.I, F.T, F.R, F.outer, box'⟩) H
      ⟨U.σ, U.init, U.answer, fun v e => U.enter v { e with t := e.t.back }⟩ clean (fun t => takes t.back)
      fun t => lay t.back where
  same w := ⟨(h.same w).1, fun _ => (h.same w).2 _⟩
  outer := h.outer
  enter v _ := h.enter v _
  fits v e := h.fits v { e with t := e.t.back }
  gate v a u out w h1 h2 h3 h4 h5 := by
    have := h.gate v a.back u out w h1 h2.back (a.t.back_old.symm ▸ h3) h4 (a.back_keeps.symm ▸ h5)
    simp only [a.back_keeps, a.back_entry] at this
    exact (congrArg (fun p => Maj.cleaned H clean (Coin.Prog.serve U.answer p w)) (hg (some v) a u out)).trans this
  refuse v a u out w h1 := (congrArg (fun p => Maj.cleaned H clean (Coin.Prog.serve U.answer p w)) (hg (some v) a u out)).trans
    (h.refuse v a.back u out w h1)
  honest v w e e' h1 h2 h3 h4 := h.honest v w _ _ (congrArg Task.back h1) h2 (e.t.back_old.symm ▸ h3) (e.t.back_to.symm ▸ h4)
include hc hg in
theorem relaxed_back {K : After F α} {lay} {coin : Prop} (h : Maj.Relaxed K lay coin) :
    Maj.Relaxed (F := ⟨F.Q, F.W, F.I, F.T, F.R, F.outer, box'⟩)
      ⟨K.σ, K.Z, K.V, K.ν, K.init, K.answer, fun v e => K.enter v { e with t := e.t.back }, K.last⟩ (fun t => lay t.back) coin :=
  let ⟨clean, takes, U, hl, hv⟩ := h
  ⟨clean, fun t => takes t.back, U.back hg, hl, fun c ρ v v' w => by simp only [hc]; exact hv c ρ v v' w⟩
end Moulin.Engine

namespace MoulinUnaided.Whole.ProtocolLayer
open MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (lawful_back relaxed_back tops_back)
open Moulin.Engine.Maj (Relaxed)
open MoulinUnaided.Whole.SeedLayer (pulled lower Narrow)
open Common (Game)
open Moulin.Proof.Box (X)

theorem carried (hc : Carried) (hr : Relaxes) (G : Setup) (α : Type) (last : α → Box.State G → X Bool) :
    (∀ B, let K := bound true last; let K' := bound false last
      (Game.on K.ν K.init K.around K.last).chance B = (Game.on K'.ν K'.init K'.around K'.last).chance B) ∧
    Narrow (bound false last) ∧
    (bound false last).ideal.Profile (Ask.isOra ·.1) (fun _ => false) (fun _ => 1) ∧
    ∀ (ι Y : Type) (ring : Y → ι → _) k,
      (G.Ok → (∀ t, t.Ok → (placing (kindOf (G := eng G) t)).Ok (kindOf t)) → ∀ nb,
        (pulled (bound false last) ring k).IdealRules (rules G nb).lay ∧
        (Unmarked last → Relaxed (pulled (bound false last) ring k) (rules G nb).lay False)) ∧
      ∀ B, (pulled (bound false last) ring k).ideal.chance B = chance ring k last B := by
  obtain ⟨h1, h2, h3, h4⟩ := hc G α last
  refine ⟨fun B => ?_, fun v k k' e z h => h2 v k k' { e with t := e.t.back } z (e.t.back_old.symm ▸ h), h3,
    fun ι Y ring k => ⟨fun hG ha nb => ⟨?_, fun hu => ?_⟩, fun _ => rfl⟩⟩
  · exact (tops_back (CheckKeys.bound true last) B).trans ((h1 _).trans (tops_back (CheckKeys.bound false last) B).symm)
  · exact lawful_back (F := lower (CheckLayer.face G) ι Y) (box' := (lower (face G) ι Y).box) (ρ := Layouts.rules G nb)
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) ((h4 ι Y ring k).2 hG ha)
  · exact relaxed_back (F := lower (CheckLayer.face G) ι Y) (box' := (lower (face G) ι Y).box)
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (hr.1 G α ι Y last ring k hG hu ha)
end MoulinUnaided.Whole.ProtocolLayer
