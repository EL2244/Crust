import Rime.Proof.Game.SimBase
import Rime.Proof.Shake.MarkCopy
import Rime.Proof.Shake.Spec
import Rime.Witness.Live.SignBase
open Common.Hop Rime.Model Rime.Model.Key
noncomputable section
namespace Rime.Shake.Mk
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Control Rime.Model.Key
variable {ρ : Row} {W : World ρ.n} {σ α β ι : Type}
theorem ev_via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z) (r : (z : Z') → Prog Z V (V' z)) (p : Prog Z' V' α) :
    ev g (p.via r) = ev (fun z => ev g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _
  | ask z k ih => exact (ev_bind g (r z) _).trans (ih _)
theorem noDraw_of {Z : Type} {V : Z → Type} {p : Prog Z V α} (h : Drawless p) : NoDraw p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask z k ih => exact fun r => ih r (h r)
variable (C : Whole.Coding (signer ρ W)) (G : (z : Hash) → Ans C.L z)
theorem noDraw_text (z) : NoDraw (text C z) := by
  refine noDraw_via ?_ fun | .o _ => fun _ => trivial | .a _ => noDraw_each fun _ => noDraw_each fun _ _ => trivial
  cases z <;> exact fun _ => trivial
def tab (z : Ora (signer ρ W)) : z.Ans := ev G (text C z)
theorem fixed_text (p : X (signer ρ W) α) : fixed G (p.via (text C)) = fixed (tab C G) p :=
  Sim.fixed_via (fun z => fixed_of_noDraw G (noDraw_text C z)) p
def sval (p : Step C α) : Option α := ev G p.run
theorem sval_pure (a : α) : sval C G (pure a) = some a := rfl
theorem sval_bind (p : Step C α) (f : α → Step C β) : sval C G (p >>= f) = (sval C G p).bind fun a => sval C G (f a) := by
  refine (ev_bind G p.run _).trans ?_
  unfold sval; cases ev G p.run <;> rfl
theorem sval_up (u : Y (signer ρ W) α) : sval C G (up C u) = Live.val (tab C G) u := ev_via G _ _
theorem sval_forM (l : List ι) (f : ι → Step C Unit) :
    sval C G (l.forM f) = if ∀ a ∈ l, sval C G (f a) = some () then some () else none := by
  induction l with
  | nil => simp [sval_pure]
  | cons a l ih =>
    have : (a :: l).forM f = f a >>= fun _ => l.forM f := rfl
    rw [this, sval_bind, ih]
    cases h : sval C G (f a) <;> simp [h]
def Still (p : Step C α) : Prop := NoDraw p.run
variable {C}
theorem Still.pure (a : α) : Still C (Pure.pure a) := trivial
theorem Still.failure : Still C (Alternative.failure : Step C α) := trivial
theorem Still.bind {p : Step C α} {f : α → Step C β} (h : Still C p) (h' : ∀ a, Still C (f a)) : Still C (p >>= f) :=
  Live.noDraw_bind (p := p.run) h fun | none => trivial | some a => h' a
theorem Still.up {u : Y (signer ρ W) α} (h : Sure u) : Still C (Shake.up C u) := noDraw_via h (noDraw_text C)
theorem Still.forM (l : List ι) {f : ι → Step C Unit} (h : ∀ a, Still C (f a)) : Still C (l.forM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact Still.bind (h a) fun _ => ih
variable (C) (S : Coded C.L W.identity.VK σ)
def sg (seed : Key) (c m : Bytes) (rnd : Key) : Option σ := ev G (S.sign (tab C G (.h (.identity seed))) c m rnd)
def vf (vk : W.identity.VK) (c : String) (m : Dig) (s : σ) : Prop := ev G (S.verify vk (context c) m.bytes s) = true
theorem sval_sign (seed c m rnd) : sval C G (sign C S seed c m rnd) = sg C G S seed (context c) m.bytes rnd := by
  rw [sign, sval_bind, sval_up]; rfl
theorem sval_passes (vk c m s u) : sval C G (passes C S vk c m s) = some u ↔ vf C G S vk c m s := by
  rw [passes, sval_bind]
  have : sval C G (OptionT.lift (S.verify vk (context c) m.bytes s)) = some (ev G (S.verify vk (context c) m.bytes s)) := ev_bind ..
  rw [this, Option.bind_some, sval_up, val_test_some]; rfl
variable (x : Tests) (p : Description (setting ρ W)) (seed : Key) (i : Party (setting ρ W))
theorem sround_one (run rs mine e) : sval C G (round x C S p seed i (.other (.one run rs mine)) (.one e)) =
    (Live.val (tab C G) (toTwo x p i run rs mine e)).bind fun y => (sg C G S seed (context "round") y.2.2.1.bytes y.2.2.2).map fun s =>
      (.two (y.2.1, s), some (.two run rs y.1 e (y.2.1, s))) := by
  simp only [round, sval_bind, sval_up, sval_sign, sval_pure]
  exact Key.bind_eq rfl fun _ => by cases sg .. <;> rfl
theorem sround_two (run rs vw e₁ mine e) : sval C G (round x C S p seed i (.two run rs vw e₁ mine) (.two e)) =
    if e i = mine ∧ ∀ j, vf C G S (p.keys j) "round" (digest (tab C G) vw j (e j).1) (e j).2 then
      (Live.val (tab C G) (toThree x p i run rs vw e₁ fun j => (e j).1)).map fun y => (.three y.1 y.2.1, some (.other y.2.2))
    else none := by
  simp only [round, sval_bind, sval_up, sval_pure, sval_forM, test_bind, ite_bind, val_round, Option.bind_some, sval_passes]
  by_cases h : e i = mine
  swap
  · rw [if_neg h, if_neg fun c => h c.1]
  rw [if_pos h]
  by_cases h' : ∀ j, vf C G S (p.keys j) "round" (digest (tab C G) vw j (e j).1) (e j).2
  swap
  · rw [if_neg fun c => h' fun j => c j (List.mem_finRange j), if_neg fun c => h' c.2]
  refine (if_pos fun j _ => h' j).trans (Eq.trans ?_ (if_pos ⟨h, h'⟩).symm)
  cases Live.val .. <;> rfl
theorem sround_three (a e l) : sval C G (round x C S p seed i (.other a) (.three e l)) =
    (Live.val (tab C G) (Model.round x p seed i a (.three e l))).bind fun y => (bare y.1).map (·, y.2.map .other) := by
  have : round x C S p seed i (.other a) (.three e l) = (up C (Model.round x p seed i a (.three e l)) >>= fun y =>
      up C (need (bare y.1)) >>= fun m => pure (m, y.2.map .other)) := by cases a <;> rfl
  simp only [this, sval_bind, sval_up, sval_pure, val_need]
  exact Key.bind_eq rfl fun y => by cases bare y.1 <;> rfl
theorem sround_four (run rs v₂ v₃ rho sid e₃ ps got mine e) :
    sval C G (round x C S p seed i (.other (.four run rs v₂ v₃ rho sid e₃ ps got mine)) (.four e)) =
    (Live.val (tab C G) (toCert x p seed i run rs v₂ v₃ rho sid e₃ ps got mine e)).bind fun y =>
      (sg C G S seed (context "certify") y.2.2.2.1.bytes y.2.2.2.2).map fun s => (.sealed y.1 y.2.1 (y.2.2.1, s), none) := by
  simp only [round, sval_bind, sval_up, sval_sign, sval_pure]
  exact Key.bind_eq rfl fun _ => by cases sg .. <;> rfl
def certified (g : (z : Ora (signer ρ W)) → z.Ans) (V : Dig) (pub : Public (setting ρ W)) (j : Party (setting ρ W)) (b : Box) : Dig :=
  g (.h (.certify (gidOf g p V pub) (number j) b))
def Sized (pub : Public (setting ρ W)) (b : Party (setting ρ W) → Box) : Prop :=
  ∀ j, Listed j (pub.ids j).2.1 (pub.ids j).2.2 ∧ (b j).1.length = 32 * secretLength j
def groupOf (g : (z : Ora (signer ρ W)) → z.Ans) (V : Dig) (pub : Public (setting ρ W)) : Group (setting ρ W) :=
  ⟨gidOf g p V pub, pub.rho, g (.a pub.rho), pub.img, fun j => (pub.ids j).2.2⟩
theorem sval_check (r : Rec ρ W σ) : sval C G (check C S p r) =
    if Sized r.pub (fun j => (r.seals j).1) ∧ ∀ j, vf C G S (p.keys j) "certify" (certified p (tab C G) r.V r.pub j (r.seals j).1) (r.seals j).2
    then some (groupOf p (tab C G) r.V r.pub) else none := by
  simp only [check, sval_bind, sval_up, sval_pure, sval_forM, test_bind, ite_bind, val_named, val_H, val_expand, Option.bind_some,
    sval_passes, ← ite_and]
  congr 1
  simp [parties, Sized, certified]
theorem val_check (g : (z : Ora (signer ρ W)) → z.Ans) (r : RecoveryData (setting ρ W)) : Live.val g (Rime.check p r) =
    if Sized r.publicValues (fun j => (r.certifications j).1) ∧
      ∀ j, W.identity.verify (p.keys j) (context "certify") (certified p g r.view r.publicValues j (r.certifications j).1).bytes (r.certifications j).2
    then some (groupOf p g r.view r.publicValues) else none := by
  simp only [Rime.check, val_bind, val_pure, all_bind, test_bind, val_H, val_expand, Option.bind_some, val_test_some, ← ite_and]
  congr 1
  simp [parties, Sized, certified, gidOf]
theorem sval_recover (r : Rec ρ W σ) : sval C G (recover C S p seed i r) = (sval C G (check C S p r)).bind fun g =>
    ((Live.val (tab C G) (unbox seed g.gid (number i) (r.seals i).1)).bind fun b => Live.val (tab C G) (load r.pub i (keys b))).map (g, ·) := by
  simp only [recover, sval_bind, sval_up, sval_pure, val_bind, Option.map_bind, Option.bind_assoc, comp_def]
  exact Key.bind_eq rfl fun _ => Key.bind_eq rfl fun _ => by cases Live.val .. <;> rfl
theorem val_recover (g : (z : Ora (signer ρ W)) → z.Ans) (r : RecoveryData (setting ρ W)) : Live.val g (Rime.recover p seed i r) =
    (Live.val g (Rime.check p r)).bind fun y =>
    ((Live.val g (unbox seed y.gid (number i) (r.certifications i).1)).bind fun b => Live.val g (load r.publicValues i (keys b))).map (y, ·) := by
  simp only [Rime.recover, val_bind, val_pure, Option.map_bind, comp_def]
  exact Key.bind_eq rfl fun _ => Key.bind_eq rfl fun _ => by cases Live.val .. <;> rfl
variable {S} (h : S.Each Drawless)
include h
theorem still_sign (seed c m rnd) : Still C (sign C S seed c m rnd) :=
  Still.bind (p := up C (H (.identity seed))) (Still.up (.H _)) fun xi => noDraw_of (h.2.1 xi (context c) m.bytes rnd)
theorem still_passes (vk c m s) : Still C (passes C S vk c m s) :=
  Still.bind (p := OptionT.lift (S.verify vk (context c) m.bytes s))
    (Live.noDraw_bind (noDraw_of (h.2.2 vk (context c) m.bytes s)) fun _ => trivial) fun b => .up (.test (b = true))
attribute [local irreducible] Sure Still up passes sign
theorem still_check (r) : Still C (check C S p r) := by
  unfold check
  refine Still.bind (Still.up (Sure.test _)) fun _ => Still.bind (Still.up (sure_named ..)) fun _ => Still.bind
    (Still.forM _ fun _ => Still.bind (Still.up (Sure.H _)) fun _ => still_passes C h ..) fun _ =>
    Still.bind (Still.up (Sure.expand _)) fun _ => Still.pure _
theorem still_recover (r) : Still C (recover C S p seed i r) :=
  (still_check C p h r).bind fun _ => (Still.up ((sure_unbox ..).bind fun _ => sure_load ..)).bind fun _ => .pure _
theorem still_round (a r) : Still C (round x C S p seed i a r) := by
  have three (a e l) : Still C (round x C S p seed i (.other a) (.three e l)) := by
    have : round x C S p seed i (.other a) (.three e l) = (up C (Model.round x p seed i a (.three e l)) >>= fun y =>
      up C (need (bare y.1)) >>= fun m => pure (m, y.2.map .other)) := by cases a <;> rfl
    rw [this]
    exact Still.bind (Still.up (Key.sure_round ..)) fun _ => Still.bind (Still.up (Sure.need _)) fun _ => Still.pure _
  match a, r with
  | .other (.one ..), .one _ =>
    exact Still.bind (Still.up (sure_toTwo ..)) fun _ => Still.bind (still_sign C h ..) fun _ => Still.pure _
  | .two .., .two _ =>
    exact Still.bind (Still.up (Sure.test _)) fun _ => Still.bind (Still.forM _ fun _ => Still.bind (Still.up (sure_round ..))
      fun _ => still_passes C h ..) fun _ => Still.bind (Still.up (sure_toThree ..)) fun _ => Still.pure _
  | .other a, .three e l => exact three a e l
  | .other (.four ..), .four _ =>
    exact Still.bind (Still.up (sure_toCert ..)) fun _ => Still.bind (still_sign C h ..) fun _ => Still.pure _
  | .two .., .one _ | .two .., .three .. | .two .., .four _ | .other (.one ..), .two _ | .other (.one ..), .four _
  | .other (.two ..), .one _ | .other (.two ..), .two _ | .other (.two ..), .four _ | .other (.three ..), .one _
  | .other (.three ..), .two _ | .other (.three ..), .four _ | .other (.four ..), .one _ | .other (.four ..), .two _ =>
    exact Still.failure
end Rime.Shake.Mk
