import Faest.QProof.IcmCipher
/-! The worlds in the proof for A2. -/
namespace Faest.QI
open Prog hiding pure bind
open Ideal Ctx
variable (C : Ctx) (H : Fn C.P.M) {d : Nat}

def ins (iv : Block) (s : List (Nat × Nat)) : List Block := s.map fun tj => ivAdd iv tj.1 tj.2

/-- A partner for each slot, outside the earlier inputs of the call. -/
def drawT {κ : Nat} : List Block → List (BitVec κ × Block) → Prog Sig.empty (List (Triple κ 128))
  | _, [] => .pure []
  | used, kx :: r => (permStep 128 used).bind fun t => (drawT (kx.2 :: used) r).bind fun l => .pure ((kx.1, kx.2, t) :: l)

/-- Resampled mode. The state is the current cipher. -/
def hRes : Handler C.MuSig Sig.empty C.Ciph
  | .ro q, E => .pure (H q, E)
  | .new mu sets, E => (bits 128).bind fun ivpre => (mapList (fun s => (bits C.P.lam).bind fun k =>
      .pure (k, ins (ivOf C H ivpre mu) s)) sets).bind fun ks =>
      (drawT [] (ks.flatMap fun a => a.2.map fun x => (a.1, x))).bind fun l =>
        let E' := l.foldl Cipher.swapIn E
        .pure ((ivpre, ks.map fun a => a.2.map (E'.enc a.1)), E')

/-- Uniform answers, which are programmed into the current cipher. -/
def hOut : Handler C.MuSig Sig.empty C.Ciph
  | .ro q, E => .pure (H q, E)
  | .new mu sets, E => (bits 128).bind fun ivpre => (mapList (fun s => (bits C.P.lam).bind fun k =>
      (mapList (fun x => (bits 128).bind fun y => .pure (x, y)) (ins (ivOf C H ivpre mu) s)).bind fun l =>
        .pure (k, l)) sets).bind fun ks =>
      .pure ((ivpre, ks.map fun a => a.2.map (·.2)), ks.foldl (fun E a => program E a.1 a.2) E)

/-- The pairs of each challenge, oldest first. -/
abbrev Hist := List (List (Block × Block))

/-- Uniform answers, which are logged. -/
def hHist : Handler C.MuSig Sig.empty Hist
  | .ro q, s => .pure (H q, s)
  | .new mu sets, s => (bits 128).bind fun ivpre => (mapList (fun t =>
      mapList (fun x => (bits 128).bind fun y => .pure (x, y)) (ins (ivOf C H ivpre mu) t)) sets).bind fun ls =>
      .pure ((ivpre, ls.map fun l => l.map (·.2)), s ++ ls)

def Big (m : Nat) (s : Hist) : Prop := ∃ z, m < s.flatten.countP (·.1 = z) ∨ m < s.flatten.countP (·.2 = z)

structure MuHyp (B : C.QAdv C.MuSig d Bool) (p c qs n b K : Nat) : Prop where
  calls : B.Calls p c
  new : B.Asks C.isNew qs
  good : B.Asks (C.badNew n) 0
  short : B.Asks (C.longNew b) 0
  b_le : b ≤ 2 ^ 50
  few : qs * b * b < 2 ^ 128
  K_pos : 1 ≤ K
  spread : Spread C K H

/-- The value of `B` when the state of the handler is the cipher. -/
noncomputable def valS (h : Handler C.MuSig Sig.empty C.Ciph) (B : C.QAdv C.MuSig d Bool) (E : C.Ciph) : Rat :=
  runC H h Cipher.answer Cipher.answer B E (qinit d) Kb
noncomputable def valF (g : (q : MuQ C) → Prog C.O (C.MuSig.R q)) (B : C.QAdv C.MuSig d Bool) (E : C.Ciph) : Rat :=
  runC H (flat H g) (ans E) (ans E) B () (qinit d) Kb

end Faest.QI
