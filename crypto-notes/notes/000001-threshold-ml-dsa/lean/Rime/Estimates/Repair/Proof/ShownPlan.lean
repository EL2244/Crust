import Common.Hops.Statement.Solver
import Rime.Estimates.Proof.ShownPlan
import Rime.Estimates.Repair.Model.Signing
import Rime.Estimates.Repair.Proof.Dealt
/-! # Suites 7 and 11: the layer that shows estimates

The layer toShown stands on the game after key generation of a masked signer on residuals (Rime.Estimates.Proof.Rest
and RestMask). That game shows bare estimates, each the scaled hidden piece plus noise. The layer computes the
estimates that hold the hidden piece from the bare ones and the known pieces, and the others from noise that it draws
or reads from F under a key with a corrupt party. It loads the shares below only when the group is named. The label of
estimates comes from a private table at sid. Most definitions are those of Rime.Estimates.Proof.ShownPlan. -/
open Common Common.Hop Rime.Estimates.Rest
noncomputable section
namespace Rime.Estimates.Repair.Shown
open Rime.Estimates.Shown
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}
export Rime.Estimates.Shown (Gs)
/-- The signer above the layer, that of suites 7 and 11. -/
abbrev Up (ρ : Row) (W : World ρ.n) : Signer (Gs ρ W) := Masked.signer ρ W
export Rime.Estimates.Shown (Low)
abbrev Player (ρ : Row) (W : World ρ.n) := Dealt.Input (Gs ρ W) → Prog (Dealt.Call (Up ρ W)) Dealt.Call.Reply Dealt.Output
export Rime.Estimates.Shown (Loaded tagged)

export Rime.Estimates.Shown (Draw strings)
variable (C' : PieceSet (Gs ρ W))
export Rime.Estimates.Shown (places hints slots)

export Rime.Estimates.Shown (up back Keep noted after challenge reply)

export Rime.Estimates.Shown (Above U below side)
/-- How the layer answers an oracle call: from its private table at the input of estimates, and by one call below
otherwise. Messages get no answer here. -/
def ans : (x : Dealt.Call (Up ρ W)) → U ρ W x.Reply
  | .s x => tagged (M := U ρ W) side (fun x => below (.s x)) x | .f y => below (.f y) | .tries => pure none | .deal _ => pure none
  | .load .. => pure false | .name .. => pure () | .request .. => pure (none, [])
export Rime.Estimates.Shown (forward request loads)
/-- How the layer answers each call. tries and deal pass below, and the layer keeps the bare estimates and the images.
load keeps the pieces after a check of their images. name draws the noise, computes the estimates, loads the shares
below and names the group there. Offer, Commit, Reveal and Sign pass below, and the layer answers Respond from the
responses that it kept, with the estimated part of the share added. -/
def host : (x : Dealt.Call (Up ρ W)) → Above ρ W → U ρ W (x.Reply × Above ρ W)
  | .s x, s => (·, s) <$> ans (.s x)
  | .f y, s => (·, s) <$> ans (.f y)
  | .tries, s => (fun r => (r.map fun _ => 0, r.elim s fun y => { s with y := y })) <$> below .tries
  | .deal img, s => (fun r => (r, r.elim s fun t => { s with img := some (update img C' t) })) <$> below (.deal img)
  | .load i E k, s => pure <| match s.img with
    | some img => if i ∉ W.C ∧ s.kept i = none ∧ ∀ C ∈ held (G := Gs ρ W) i, C ≠ C' → Common.image s.A (E C) = img C then
        (true, { s with kept := update s.kept i (some (E, k)) }) else (false, s)
    | none => (false, s)
  | .name gid sid vs, s => if s.img.isSome ∧ s.hints = none ∧ ∀ i ∉ W.C, (s.kept i).isSome then do
      let lab ← side sid; let X ← sample (unif (Draw ρ)); let h i := hints C' s.y X lab i ((s.kept i).getD 0)
      loads s.kept h (parties (Gs ρ W)); below (.name gid vs); pure ((), { s with hints := some h })
    else pure ((), s)
  | .request i l free x, s => (fun r => (r.1, { s with links := update s.links (i, l) r.2 })) <$>
      request (fun S => ρ.guess i S.1 (s.hints.getD 0 i)) i l free x (s.links (i, l))
/-- The layer from the signer with estimates to a masked signer on residuals. It answers the input of estimates from a
table of its own, takes the bare estimates from below, keeps the responses of each Sign, and at Respond adds the
estimated part of the share. -/
def toShown : Layer (Dealt.Input (Gs ρ W)) (Dealt.Call.Reply (T := Up ρ W)) Dealt.Output
    (Rest.Dealt.Input (Gs ρ W)) (Rest.Dealt.Call.Reply (T := Low ρ W)) Rest.Dealt.Output where
  σ := Above ρ W
  Z := Dig
  V _ := Dig
  ν _ := unif Dig
  first i := pure (i, ⟨i.2.1, [], none, fun _ => none, none, fun _ => ⟨none, none⟩⟩)
  host := host C'
  last o _ := pure o
abbrev isOra : Dealt.Call (Up ρ W) → Bool := Dealt.Call.isOra
export Rime.Estimates.Shown (isOra')

def Each (P : ∀ (ρ : Row) (W : World ρ.n), PieceSet (Gs ρ W) → Win → Player ρ W → Prop) : Prop :=
  ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Gs ρ W)) c B, 0 < ρ.t → ρ.t < ρ.n → W.C ⊆ C'.1 → P ρ W C' c B
def Shows : Prop := Each fun ρ W C' c B => (dealtGame (Up ρ W) c C').chance B ≤ (Rest.dealtGame (Low ρ W) c C').chance ((toShown C').run B)
def Passed : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Gs ρ W)) (B : Player ρ W) (N : ℕ), Sends isOra B N →
  (∀ v : Gains, v.Bounds isOra B → (v.under (max · 1) (8 * (N + 2))).Bounds isOra' ((toShown C').run B)) ∧
  Sends isOra' ((toShown C').run B) N
def Shape : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Gs ρ W)),
  (toShown C').Reads isOra isOra' (fun _ => ()) (fun _ => ans) (max · 1) ∧
  (toShown C').Steps isOra (Sum.elim isOra' fun _ => true) (fun _ => True) 8 ∧
  (toShown C').Steps isOra (onBelow (!isOra' ·)) (fun _ => True) (ρ.n + 1) ∧
  (∀ j, 1 ≤ j → Coded isOra isOra' (fun _ : Unit => ans (ρ := ρ) (W := W)) j) ∧
  ∀ y : Rest.Dealt.Call (Low ρ W), isOra' y → ∃ x : Dealt.Call (Up ρ W), isOra x ∧ x.Reply = y.Reply

export Rime.Estimates.Shown (Ora Ans)
def route (X : Draw ρ) : (z : Dealt.Ora (Up ρ W)) → Prog (Ora ρ W) (Ans ρ W) z.Ans
  | .s x => tagged (M := Prog (Ora ρ W) (Ans ρ W)) (fun sid => call (R := Ans ρ W) (.inl sid)) (fun x => call (R := Ans ρ W) (.inr (.s x))) x
  | .f y => call (R := Ans ρ W) (.inr (.f y))
  | .own i (.dither _) => pure (X (none, i))
  | .own i u => call (R := Ans ρ W) (.inr (.own i u))
  | .pair i j (.dither _) => pure (X (some i, j))
  | .pair i j u => call (R := Ans ρ W) (.inr (.pair i j u))
def start {Q : Type} {R : Q → Type} : Prog Q R (Dealt.Input (Gs ρ W) × Dealt.State (Up ρ W)) := do
  let rho ← sample (unif Key); let A ← sample (unif Mat); let ks ← sample (unif (Fin ρ.n → Key))
  pure ((rho, A, fun i => (W.identity.gen (ks i)).1), ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => ⟨none, none⟩, []⟩)
def finish (c : Win) (o : Dealt.Output) (s : Dealt.State (Up ρ W)) : Prog (Dealt.Ora (Up ρ W)) Dealt.Ora.Ans Bool :=
  if s.lost then pure false else s.group.elim (pure false) fun g =>
    verdict (Up ρ W) c (fun y => call (Dealt.Ora.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
def drawing (x : Dealt.Call (Up ρ W)) (s : Dealt.State (Up ρ W) × Draw ρ) :
    Prog (Ora ρ W) (Ans ρ W) (x.Reply × Dealt.State (Up ρ W) × Draw ρ) := do
  let X ← if (x matches .name ..) ∧ s.1.group = none then sample (unif (Draw ρ)) else pure s.2
  (fun r => (r.1, r.2, X)) <$> (Dealt.answer C' x s.1).via (route X)
def drawn (c : Win) : Game (Dealt.Input (Gs ρ W)) (Dealt.Call.Reply (T := Up ρ W)) Dealt.Output :=
  .on (laws (fun _ => unif Dig) Rest.Dealt.Ora.law) ((fun r => (r.1, r.2, 0)) <$> start) (drawing C')
    fun o s => (finish c o s.1).via (route s.2)

def Draws : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Gs ρ W)) c (B : Player ρ W),
  (dealtGame (Up ρ W) c C').chance B ≤ (drawn C' c).chance B
export Rime.Estimates.Shown (starred Noises Asks Asks' Agree)
def centre (τ : Asks ρ W) (g : Group (Gs ρ W)) (a : Share (Gs ρ W)) (S : SignerSet (Gs ρ W)) : Pair :=
  ρ.guess a.i S.1 fun j => (Masked.estimate a.i a.E (Hop.eval τ (noise (.estimate g.sid) id a.i)) j).getD 0
structure Mirrors (Tie : Asks ρ W → Group (Gs ρ W) → Share (Gs ρ W) → Masked.Link ρ W → Keep ρ W → Rest.Masked.Link ρ W → Prop) : Prop where
  start : ∀ τ g a, Tie τ g a ⟨none, none⟩ ⟨none, none⟩ ⟨none, none⟩
  sent : ∀ τ τ' g a room x l e l' (F F' : _ → ℝ≥0∞), Agree τ τ' → Tie τ g a l e l' →
    (∀ r m n m', Tie τ g a m (after x r n e) m' → F (r.map (back x), m, n) ≤ F' (r, m', n)) →
    avg (fixed τ (Masked.step g a room (up x) l)) F ≤
      avg (fixed τ' (Rest.Masked.step g.toGroup ⟨a.i, a.ks, slots a.E (centre τ g a)⟩ room x l')) F'
  kept : ∀ τ g a room u want l e l', Tie τ g a l e l' → let r := Hop.eval (fun y => τ (.f y)) (reply (centre τ g a) u want e)
    ∃ m, fixed τ (Masked.step g a room (.answer u want) l) = .pure (r.1, m, []) ∧ Tie τ g a m r.2 l'
def Keeps : Prop := ∀ (ρ : Row) (W : World ρ.n), ∃ Tie, Mirrors (ρ := ρ) (W := W) Tie
def Joins : Prop := Noises → Keeps → Each fun ρ W C' c B =>
  (drawn C' c).chance B ≤ (Rest.dealtGame (Low ρ W) c C').chance ((toShown C').run B)
end Rime.Estimates.Repair.Shown
