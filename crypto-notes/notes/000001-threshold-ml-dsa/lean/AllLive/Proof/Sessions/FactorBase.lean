import AllLive.Proof.Sessions.Apart
import Rime.Proof.Sessions.FactorVia
import NilasRoot.Proof.Tool
/-! # Routes for Factor: digests and pads at one seed -/
noncomputable section
namespace AllLive.Proof.Fac
open Classical Common Common.Hop Function
open Finset hiding image
open Par
variable {G : Setting} {Q Q' Z Z' α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Routes of the session cells -/
abbrev AtSeed (G : Setting) := Dig × G.Party × Seed
/-- Cells other than digests at seeds, pads at seeds, and pads by digest. -/
def other : Low G → Bool | .s (.commit ..) | .s (.commitPad ..) | .pads .. => false | _ => true
abbrev Rest (G : Setting) := {z : Low G // other z}
abbrev Rest.Ans : Rest G → Type := fun z => z.1.Ans
/-- A route that sends the digest and pads at a seed one way, pads by digest nowhere, and the rest another way. -/
def route (cm : AtSeed G → Prog Q R Dig) (pad : AtSeed G → Fin G.r.K → Prog Q R (Pad G.r.bits)) (rest : (z : Rest G) → Prog Q R z.1.Ans) :
    (z : Low G) → Prog Q R z.Ans
  | .s (.commit gid j sd) => cm (gid, j, sd)
  | .s (.commitPad gid j sd k) => pad (gid, j, sd) k
  | .pads .. => pure 0
  | .s (.expandA a) => rest ⟨.s (.expandA a), rfl⟩
  | .s (.expandS a) => rest ⟨.s (.expandS a), rfl⟩
  | .s (.deal a b) => rest ⟨.s (.deal a b), rfl⟩
  | .s (.parcelPad a) => rest ⟨.s (.parcelPad a), rfl⟩
  | .s (.parcelTag a b c d) => rest ⟨.s (.parcelTag a b c d), rfl⟩
  | .s (.parcel a) => rest ⟨.s (.parcel a), rfl⟩
  | .s (.group a) => rest ⟨.s (.group a), rfl⟩
  | .s (.token a b c d) => rest ⟨.s (.token a b c d), rfl⟩
  | .s (.seed a) => rest ⟨.s (.seed a), rfl⟩
  | .s (.nonce a b) => rest ⟨.s (.nonce a b), rfl⟩
  | .s (.session a b c d) => rest ⟨.s (.session a b c d), rfl⟩
  | .s (.label a b) => rest ⟨.s (.label a b), rfl⟩
  | .s (.scorePad a b c) => rest ⟨.s (.scorePad a b c), rfl⟩
  | .s (.coin a b) => rest ⟨.s (.coin a b), rfl⟩
  | .s (.mask a b c) => rest ⟨.s (.mask a b c), rfl⟩
  | .f y => rest ⟨.f y, rfl⟩
  | .lasting a b c => rest ⟨.lasting a b c, rfl⟩
  | .name n => rest ⟨.name n, rfl⟩
  | .under n u => rest ⟨.under n u, rfl⟩
  | .tok n => rest ⟨.tok n, rfl⟩
  | .mk a b c d => rest ⟨.mk a b c d, rfl⟩
theorem route_via (cm pad) (rest : (z : Rest G) → Prog Q R z.1.Ans) (r : (x : Q) → Prog Q' R' (R x)) :
    (fun z => (route cm pad rest z).via r) = route (fun x => (cm x).via r) (fun x k => (pad x k).via r) fun z => (rest z).via r := by
  funext z
  rcases z with x | _ | _ | _ | _ | _ | _ | _
  · cases x <;> rfl
  all_goals rfl
/-- Digest and pads read at their seed, and the pads read by digest. -/
def plainRoute : (z : Low G) → L G z.Ans := route (fun x => call (Low.s (.commit x.1 x.2.1 x.2.2)))
  (fun x k => call (Low.s (.commitPad x.1 x.2.1 x.2.2 k))) fun z => call z.1
def splitRoute : (z : Low G) → L G z.Ans := route (fun x => call (Low.s (.commit x.1 x.2.1 x.2.2)))
  (fun x k => do (· k) <$> call (Low.pads x.1 x.2.1 (← call (Low.s (.commit x.1 x.2.1 x.2.2))))) fun z => call z.1
theorem each_via' {j : ℕ} (r : (x : Q) → Prog Q' R' (R x)) (f : Fin j → Prog Q R α) :
    (each j f).via r = each j fun i => (f i).via r := Common.via_each r f
/-- The session code at the first form reads no pad by digest, so these routes give the two forms. -/
theorem redrawn_route (split : Bool) :
    (redrawn (G := G) false false).via (if split then splitRoute else plainRoute) = redrawn split false := by
  unfold Sim.via redrawn
  congr 1
  case e_h =>
    funext b w x
    cases x with
    | commit gid j sd => simp only [reads]; cases w (gid, j, sd) <;> cases split <;> first | rfl | exact Common.via_call _ _
    | commitPad gid j sd k => simp only [reads]; cases w (gid, j, sd) <;> cases split <;> first | rfl | exact Common.via_call _ _
    | expandA rho => simp only [reads, planted]; split_ifs <;> cases split <;> first | rfl | exact Common.via_call _ _
    | _ => cases split <;> exact Common.via_call _ _
  case e_f => funext y; cases split <;> exact Common.via_call _ _
  case e_close =>
    funext b g i n
    simp only [Common.via_bind, Common.via_sample]
    congr 1; funext ok; cases ok <;> cases split <;> simp [Common.via_bind, Common.via_call, Common.via_sample] <;> rfl
  case e_test =>
    funext b g i a lb
    simp only [Common.via_bind, Common.via_sample]
    congr 1; funext ok; cases ok <;> simp only [Bool.false_eq_true, if_false, if_true, Common.via_pure, Common.via_map, Common.via_sample]
  case e_mask =>
    funext b i s lb k v K
    simp only [early, tokened, inner, Common.via_map, each_via']
    congr 2; funext j
    split_ifs <;> cases split <;> simp only [pairMask, Bool.false_eq_true, if_false, if_true, Common.via_call, Common.via_pure] <;> rfl
  all_goals (funext a; simp only [Common.via_bind, Common.via_sample, Common.via_pure])
end AllLive.Proof.Fac
