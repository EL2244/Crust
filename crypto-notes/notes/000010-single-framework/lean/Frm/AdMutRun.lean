import Frm.AdAbs
import Frm.AdMain
namespace Frm.Ad.Mut
open Skel Skel.Prog Skel.Dist Comp Classical
variable {X Y : Type}

/-- One record with the value x and public data φ x. -/
def oneSrc (φ : X → Y) (μ : Dist X) : Src Bool Y X Empty Empty := ⟨X, μ, fun x _ => .pure (some (φ x, x), x), fun _ q => q.elim⟩
/-- A one-time slot for both parties that opens ψ of the value. -/
def onePrg (Y : Type) (ψ : X → X) (x0 : X) : Prg Bool Y Bool Unit X X Unit Unit :=
  ⟨true, fun _ => [0], fun _ _ => some [false, true], fun _ _ _ vs => .ret (match vs with | [] => some fun v => ψ (v 0) | _ => none), x0⟩
def oneBox (x0 : X) : BoxPar Bool X X := ⟨fun _ => false, fun _ => True, fun G φ => ∀ a b, (∀ g ∈ G, a g = b g) → φ a = φ b, x0⟩
abbrev RQ (X : Type) := (SH Bool Bool Unit ⊕ Bool) ⊕ SQ Bool Bool Unit X X Unit Empty
abbrev RA (X Y : Type) := (SB Y Unit ⊕ Unit) ⊕ SD Bool Y Bool Unit X X Unit Empty
/-- Party false approves the input false and begins. Party true is corrupted, at once or after it has begun too. The echo is delivered, and
the result is the last opened value. -/
def script (x0 : X) (mid : Bool) : Prog (RQ X) (RA X Y) X :=
  .ask (.inl (.inl (.approve (false, false, none)))) fun _ => .ask (.inr (.inl (.inl (false, .begin () false)))) fun _ =>
  (if mid then Prog.ask (.inl (.inl (.approve (true, false, none)))) fun _ => call (.inr (.inl (.inl (true, .begin () false))))
    else Prog.ret (.inl (.inr ()) : RA X Y)).bind fun _ =>
  .ask (.inl (.inr true)) fun _ =>
  .ask (.inr (.inr (.inl (.inl (.inl (.allow false ⟨((), false, 0), [false, true], [], fun _ => x0⟩)))))) fun _ =>
  .ask (.inr (.inl (.inl (false, .next () false)))) fun _ =>
  .ask (.inr (.inr (.inl (.inl (.inl .log))))) fun a => match a with
    | .inr (.inr (.inl (.inl (.inl (.log (e :: _)))))) => .ret e.2.2
    | _ => .ret x0
noncomputable def oneSys (φ : X → Y) (μ : Dist X) (ψ : X → X) (x0 : X) :=
  schemeA (onePrg Y ψ x0) (· = [false, true]) [()] (boxA (·.length ≤ 1) (oneBox x0) (oneSrc φ μ))
/-- **The game is won against a program that opens the key**, with one party corrupted. The verifier accepts a preimage of the public key. -/
theorem forgeA_won (φ : X → Y) (μ : Dist X) (x0 : X) : forgeA (· = [false, true]) true (fun k _ x => .ret (decide (φ x = k)))
    (oneSys φ μ id x0) ((script x0 false).map fun x => (false, true, x)) = μ.mass := by
  simp [forgeA, noteA, nxt, hashA, Excused, Pol.Signed, Pol.Gate, via, Pr, mass, E_zero, script, oneSys, schemeA, runA, boxA, Fam.dyn, up, par,
    pol, mem, call, Prog.out, Res.sys, Proto.on, Res.par, oracle, run, party, box, wrap, Prog.run, Prog.map, Prog.bind, oneSrc, onePrg, oneBox,
    infos, opn, advance, inR, HP.prog, read1, readAll, Prg.name, put, Approved, Cache.keep, Cache.val, BSt.Asked, Dist.map]
/-- The same adversary loses on the input that the honest party approved. -/
theorem forgeA_lost (φ : X → Y) (μ : Dist X) (x0 : X) : forgeA (· = [false, true]) true (fun k _ x => .ret (decide (φ x = k)))
    (oneSys φ μ id x0) ((script x0 false).map fun x => (false, false, x)) = 0 := by
  simp [forgeA, noteA, nxt, hashA, Excused, Pol.Signed, Pol.Gate, via, Pr, mass, E_zero, script, oneSys, schemeA, runA, boxA, Fam.dyn, up, par,
    pol, mem, call, Prog.out, Res.sys, Proto.on, Res.par, oracle, run, party, box, wrap, Prog.run, Prog.map, Prog.bind, oneSrc, onePrg, oneBox,
    infos, opn, advance, inR, HP.prog, read1, readAll, Prg.name, put, Approved, Cache.keep, Cache.val, BSt.Asked, Dist.map]

end Frm.Ad.Mut
