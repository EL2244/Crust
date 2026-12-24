import Gyre.Async.Statement.Game.Fallback
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Fallback
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Whole Gyre.Async.Whole.Chain Gyre.Async.Hiding Classical
variable {L : Type} [Field L] [Algebra Fq L]
variable {s : Sid ℕ (V L)} {k j : ℕ} {pub : Pub ℕ (V L)} {pf : Proof ℕ (V L)}

section General
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c c' : Ctx K A P} {B B' : BoxP A P}
variable {s : Sid P A} {ys : List Shape} {pub : Pub P A} {k j : ℕ}
theorem mul_meets (hI : 2 ≤ c.I.N) (hF : B.Fits c) (hm : c.circ.mode s (.first ys) k = .mul) (x : Wire → A) (pf : Proof P A)
    (ht : pf.ts = tsOf s.f (c.weight s pub.deals (.pre k) j pf.hashes)
      (c.mulCols s ys (.pre k) j (c.preVals s (.first ys) pub.vals k x) x) (c.mulMasks s ys (.pre k) j x))
    (hv : mulMaskedP c B s ys pub (.pre k) j pf.hashes pf.ts x = pf.masked) :
    (mulFormsP c B s ys pub (.pre k) j pf 0).ev x * (mulFormsP c B s ys pub (.pre k) j pf 1).ev x =
      (mulFormsP c B s ys pub (.pre k) j pf 2).ev x := by
  simp only [mulFormsP, ← hv]
  exact chain_meets (half c) _ _ _ _ _ _ _ (two_half c hI) x (mul_sum c B s ys pub k j x hm pf.hashes _ (hF.mul s ys pub.vals k hm) _ ht)
structure MulSame (c c' : Ctx K A P) (B B' : BoxP A P) (s : Sid P A) (ys : List Shape) (pub : Pub P A) (k : ℕ) : Prop where
  rounds : B'.rounds s ys (.pre k) 2 = B.rounds s ys (.pre k) 2
  calls : B'.mulCalls = B.mulCalls
  theta : B'.mulTheta = B.mulTheta
  mask : B'.mask s ys (.pre k) 2 = B.mask s ys (.pre k) 2
  weight : c'.weight = c.weight
  list : listOf c' s (.first ys) pub.vals (.pre k) = listOf c s (.first ys) pub.vals (.pre k)
  nodes : c'.I = c.I
  mu : c'.circ.mu = c.circ.mu
  zero : c'.circ.zero = c.circ.zero
theorem MulSame.masked (h : MulSame c c' B B' s ys pub k) (hs ts) :
    mulMaskedP c' B' s ys pub (.pre k) j hs ts = mulMaskedP c B s ys pub (.pre k) j hs ts := by
  unfold mulMaskedP mulW omegaAt
  simp only [h.rounds, h.calls, h.theta, h.mask, h.weight, h.list]
theorem MulSame.forms (h : MulSame c c' B B' s ys pub k) (pf) :
    mulFormsP c' B' s ys pub (.pre k) j pf = mulFormsP c B s ys pub (.pre k) j pf := by
  unfold mulFormsP mulSum mulW omegaAt half
  simp only [h.rounds, h.calls, h.theta, h.mask, h.weight, h.list, h.nodes, h.mu, h.zero]
end General

theorem veiled_veiled (p : Setup L) (hs) : p.veiled s j (p.veiled s j hs) = p.veiled s j hs := by
  refine List.ext_getElem (by simp [Setup.veiled]) fun u _ _ => ?_
  simp only [Setup.veiled, List.getElem_mapIdx]
  split_ifs <;> rfl
def weightOn (υ : MulCall (V L) → V L) (s : Sid ℕ (V L)) (ds : List (Stmts ℕ (V L))) (st : Step) (j : ℕ)
    (v : List (List (V L) × ℕ)) (u : ℕ) : V L :=
  let θ b := diag (nth (υ ⟨s, ds, st, j, 0, ⟨none, v, [], []⟩⟩) b); θ 27 * bitProd 27 θ u

end Gyre.Async.Fallback
