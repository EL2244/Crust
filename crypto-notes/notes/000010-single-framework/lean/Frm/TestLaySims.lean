import Frm.TestBox
import Frm.DlMix
/-! Tests of the simulators for verified sums under the ordinary dealer, for two parties over seven elements and any lists to draw from.
Such lists exist by `Dl.lists_exist`. -/
namespace Frm.Test.LaySims
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Mac.Vs Frm.Dl

abbrev F := ZP 7
/-- Party 1 is corrupt. The points are 2 and 3, with the inverses 4 and 5, and the key is 5. -/
def bpar : BoxPar (Fin 2) F F := ⟨(· == 1), fun _ => True, fun _ _ => True, 0⟩
def pt (i : Fin 2) : F := if i = 0 then 2 else 3
def inv (i : Fin 2) : F := if i = 0 then 4 else 5
noncomputable abbrev born := stdBorn (Pt := Fin 2) (.pure (5 : F)) (fun _ => ()) .pure (fun _ => ()) 0
def rq : Req (Fin 2) Unit F F := ⟨(), [0, 1], [0], (· 0)⟩
noncomputable abbrev src := Std.stdSrc (Pt := Fin 2) (.pure (5 : F)) (fun _ => ()) .pure (fun _ => ()) 0
private theorem weight (q) : Sum.coOf (sham 1 pt q []) [0, 1] (1, 1) = 5 := by
  have h : ∃ a c, (∀ j ∈ [0, 1], (sham 1 pt q []).com j = c) ∧ (sham 1 pt q []).Recovers c (Sum.allRows (sham 1 pt q []) [0, 1]) a :=
    ⟨fun b => if b.1 = 0 then 3 else 5, 0, fun _ _ => rfl, show (3 * 1 + (5 * 1 + 0) : F) = 1 by decide,
      fun | 0, _ => show (3 * 2 ^ 1 + (5 * 3 ^ 1 + 0) : F) = 0 by decide⟩
  rw [Sum.coOf, dif_pos h]
  obtain ⟨c, -, h1, h2⟩ := Classical.choose_spec h
  generalize Classical.choose h = a at *
  have h1 : a (0, 0) * 1 + (a (1, 1) * 1 + 0) = 1 := h1
  have h2 : a (0, 0) * 2 ^ 1 + (a (1, 1) * 3 ^ 1 + 0) = 0 := h2 0 Nat.zero_lt_one
  grind
private theorem parts : (rq.W = [0, 1] ∧ rq.G = [0] ∧ ∀ v, rq.fn v = v 0) ∧ ((low 2 rq).r.lab = rq ∧ (low 2 rq).r.W = [0, 1] ∧ ∀ v, (low 2 rq).r.fn v = v 0) ∧
    ∀ (p q : Fin 2 → F) i, (sham 1 p q [1]).rows i = [i] ∧ (sham 1 p q [1]).com i = 0 :=
  ⟨⟨rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, fun _ => rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
abbrev A := Au (Fin 2) 2 F
private theorem value : (∀ a b : A, (@HAdd.hAdd A A A (@instHAdd A (auMod (K := F)).toAdd) a b).1 = a.1 + b.1) ∧ (∀ (r : F) (a : A), (Mod.smul r a).1 = r * a.1) ∧
    (∀ a : A, (Sum.neg F a).1 = -1 * a.1) ∧ (@OfNat.ofNat A 0 (@Zero.toOfNat0 A (auMod (K := F)).toZero)).1 = 0 ∧
    (∀ (p q : Fin 2 → F) (a : A) ρ i, ((sham 1 p q [1]).row 0 a ρ i).1 = 1 * a.1 + (p i ^ 1 * (ρ 0).1 + 0)) ∧ (∀ v, ((opnR F 2 rq).fn v).1 = (v 0).1) ∧
    (∀ c (a : Al _ F) (u : Be _ F 2) y, (shown c a u rq y).1 = y) ∧ (sham 1 pt inv [1]).ell 0 0 = 5 ∧ pt 0 = 2 ∧ pt 1 = 3 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, by decide, rfl, rfl⟩
/-- The value in the piece or in the opening share that party 0 sends. -/
def sent {α β γ δ ε ζ η : Type} : α ⊕ β ⊕ ((γ ⊕ Option A) ⊕ (δ ⊕ List (Fin 2 × ε × (Fin 2 → A))) ⊕ ζ) ⊕ η → Option F
  | .inr (.inr (.inl (.inl (.inr (some y))))) => some y.1
  | .inr (.inr (.inl (.inr (.inl (.inr [x]))))) => some (x.2.2 0).1
  | _ => none
/-- The key is dealt to party 0, which asks for it. The adversary then activates party 0 for its piece, or reads the tags below. -/
def calls {N P : Type} (piece : Bool) : List (BH (Fin 2) Unit F F ⊕ VQ (Fin 2) Unit F F 2 ⊕
    ((N ⊕ Fin 2 × Rq (Fin 2) Unit F F 2) ⊕ (((Nat × Fin 2) ⊕ Std.SA (Fin 2)) ⊕ Unit) ⊕ P) ⊕ Unit) :=
  [.inr (.inr (.inl (.inr (.inl (.inl (.inr (.give 0))))))), .inl (.opn 0 rq),
   .inr (.inr (.inl (if piece then .inl (.inr (0, low 2 rq)) else .inr (.inl (.inr ())))))]
variable (U : Lists (Fin 2) F F F 2 1) (H : List (Option F) → Rat)
local macro "runs" : tactic => `(tactic| (
  unfolds [calls, sent, simMixed, simVsums, simVs, simBelow, drawn, famStep, Lss.drawStep, Simu.comp, Simu.left, Simu.right, simM, sim, stepM, step, view, vlog, vlook,
    Ad.W.looks, opnE, Sum.padPair, Sum.padPairStep, Sum.addKnown, Sum.padShift, Sum.padShiftStep, Sum.corSum, simO, simG, simAt, gS, Sum.padSim, Sum.padStep, Sum.up,
    Sum.lift1, Sum.known, Sum.piece, Sum.Last, Sum.keys, Lss.step, Lss.getLog, Lss.Par.entry, Lss.Vis.at, Ad.W.mbox, Ad.W.Shown, Ad.vbox, Ad.All, box, stdBorn, src,
    Std.stdSrc, Sum.fill, Sum.draw, Sum.pairs, Sum.part, Lss.coins, Lss.msum, bpar, readAll, read1, Cache.keep, Cache.val, Sum.shift, Lss.lookup, parts, weight, value]
  repeat refine E_congr _ fun _ => ?_
  congr 5))

/-- The piece of the one honest party is the key less the share at the point 3 times its weight 5, under the pads of the pairs with party 1. -/
theorem pieces :
    let e := (alLaw U.pts U.fld 2).E fun _ => (beLaw (K := F) U.bet).E fun _ => (unif U.aux).E fun ρ => (unif U.out).E fun s => (unif U.out).E fun t =>
      H [none, none, some (5 - 5 * (3 * ρ.1) + s.1 - t.1)]
    ((script (calls true)).out ((simMixed (fun _ => true) 1 pt inv bpar U born 3 [1]).on ((Ad.W.mbox (fun _ => true) bpar).on src)).sys).E (fun l => H (l.map sent)) = e ∧
    ((script (calls true)).out ((simVsums 1 pt inv bpar U born Unit [1] 3).on ((Ad.vbox bpar).on src)).sys).E (fun l => H (l.map sent)) = e := by
  constructor <;> (runs; grind)

/-- With pads over the whole set and none named, the piece has no pad. -/
theorem piece_all : ((script (calls true)).out ((simVs Unit 1 pt inv [1] bpar.cor 3 U born.born).on ((Ad.vbox bpar).on src)).sys).E (fun l => H (l.map sent)) =
    (alLaw U.pts U.fld 2).E fun _ => (beLaw (K := F) U.bet).E fun _ => (unif U.aux).E fun ρ => H [none, none, some (5 - 5 * (3 * ρ.1))] := by
  runs; grind

/-- The opening share of party 0 is its share of 0 plus the key times 5, the value at the point 2 of the line that is 1 at 0 and 0 at 3. -/
theorem opening : ((script (calls false)).out ((simMixed (fun _ => false) 1 pt inv bpar U born 3 [1]).on ((Ad.W.mbox (fun _ => false) bpar).on src)).sys).E
    (fun l => H (l.map sent)) = (alLaw U.pts U.fld 2).E fun _ => (beLaw (K := F) U.bet).E fun _ => (unif U.aux).E fun ρ => H [none, none, some (2 * ρ.1 + 5 * 5)] := by
  runs; show _ + 5 * 5 = _; grind

end Frm.Test.LaySims
