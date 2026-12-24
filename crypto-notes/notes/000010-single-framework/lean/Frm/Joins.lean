import Frm.EvJoin
import Frm.PreMain
import Frm.PreGameAbs
import Frm.LssTotal
import Frm.RunMore
namespace Frm
open Skel Comp Classical

/-- **A program with presignatures on any MPC layer**: forgery is at most the game with presignatures plus δ + n ε. -/
theorem Pre.engine_pre {Pt Pb Pp In X O Out Sg HX HY A C : Type} {δ ε : Rat} {Γ : Prg Pt Pb In Nat X O HX HY} {F : Pre.Two X Pb Pp In Out HX HY}
    {mk d uY sim} (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
    (hs : Pre.Shape Γ d) (h : Pre.FinSim Γ F mk d uY sim ε) {R : Res (Frm.BH Pt (Lab Nat In) X O) (Frm.BB Pb O) A C} {σ}
    (hR : Realizes δ R σ ((Frm.box B).on (Pre.preSrc F mk n))) (vf : Pb → In → Sg → Prog HX HY Bool) (T) :
    Frm.forge P true vf (Frm.scheme Γ P uY R) T ≤
      Pre.preEuf F vf uY (Pre.toPre (((((σ.left HX HY).right (Pt × Act Nat In) Unit).comp (simRun Γ P B _ _)).comp
        (Pre.simPre Γ P mk n sim)).absorb T)) + (δ + n * ε) :=
  Pre.pre_bound F P uY (master Γ P B hc hB uY hR (Pre.pre_realizes P B.x0 n hY hε hs h)) vf T

namespace Std
variable {Pt Pb In X HX HY Out : Type}
/-- A program that opens the key. -/
def leak : Prg Pt Pb In (List Pt) X X HX HY → Prg Pt Pb In (List Pt) X X HX HY := fun G =>
  { G with once := false, G := fun _ => [0], W := fun a _ => some a, next := fun _ _ _ vs => .ret (match vs with | [] => some (fun v => v 0) | _ => none) }
/-- A key that key generation can give and that has the public key p. -/
noncomputable def inv (gen : Dist X) (pub : X → Pb) (x0 : X) (p : Pb) : X := if h : ∃ k, gen.Supp k ∧ pub k = p then choose h else x0
theorem inv_pub {gen : Dist X} {pub : X → Pb} (hi : ∀ a b, gen.Supp a → gen.Supp b → pub a = pub b → a = b) (x0 : X) (k : X)
    (hk : gen.Supp k) : inv gen pub x0 (pub k) = k := by
  have h : ∃ k', gen.Supp k' ∧ pub k' = pub k := ⟨k, hk, rfl⟩
  unfold inv; rw [dif_pos h]; exact hi _ _ (choose_spec h).1 hk (choose_spec h).2
noncomputable def simLeak (gen : Dist X) (pub : X → Pb) (x0 : X) (_ : List Pt) (p : List Pb) (_ : In) (_ : Out) : Prog HX HY (List X) :=
  .ret (match p with | q :: _ => [inv gen pub x0 q] | [] => [])
/-- **The condition needs an efficient simulator.** The program that opens the key is simulatable from the output with error 0, for a
deterministic scheme whose generated keys have different public keys, by a simulator that inverts the public key. -/
theorem leak_sim (G : Prg Pt Pb In (List Pt) X X HX HY) (gen : Dist X) (pub : X → Pb) (sg : X → In → Out)
    (hi : ∀ a b, gen.Supp a → gen.Supp b → pub a = pub b → a = b) (x0 : X) (D mk uY) :
    OutSim (leak G) (⟨gen, pub, fun k m => .ret (sg k m)⟩ : Alg X Pb In Out HX HY) D mk (fun _ => none) 1 uY (simLeak gen pub x0) 0 where
  key k a m τ hk _ := by
    have e := inv_pub hi x0 k hk
    intro g _
    simp [trace, leak, hbind, HP.prog, Prog.bind, simLeak, e, two, Prog.run]
  slot _ _ _ _ _ _ _ h := nomatch h
end Std

end Frm
