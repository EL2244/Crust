import Graupel.Flat.Proof.Ending.All
import Graupel.Flat.Statement.Reductions.Key
/-! # Flat Graupel: the game that reads no key, as a run of the solver for MLWE -/
noncomputable section
namespace Graupel.Flat.Signer.End
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps Cover)
open Graupel.Proof.Hops.Core (lazy_sample map_decide)
attribute [local irreducible] offsetPoint firstGood bestOffset
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (C : Caps)

section
variable (up : (z : Inner) → Prog Q R z.Ans) (r : (x : Q) → Prog Q' R' (R x))
theorem routed_keyless (G v) : routed r (keyless C G up v) = keyless C G (fun z => (up z).via r) v := by
  have e (c : Code R' Inner.Ans PlainBlock (Fin 8) (Fin 8 → Seed) Try Cover) :
    c = ⟨c.ora, c.hash, c.more, c.fixes, c.opens, c.tells, c.closes, c.frees⟩ := rfl
  rw [e (keyless C G _ _), routed]
  congr 1
  · funext z set; exact (Hop.via_map ..).trans (congrArg _ (via_reading up r z set))
  · funext set y; exact via_read up r set y
  · funext nb n s; exact via_fresh C r (fun _ => Rejection.idealBlock) nb n s
  · funext x b set
    exact via_fixes C up r G _ _ (fun x b c u => Rejection.simulated _ _ v b x.k c x.dev u) x b set
  · funext d y set
    exact (via_telling r _ d y).trans (congrArg (telling · d y) (funext fun d => (via_blind r _ G d).trans
      (congrArg (blind G · d) (funext fun z => via_read up r set z))))
  · funext x d set; exact via_unlocked C r _ _ x d set
theorem via_forges (pk) (hash : Bytes → Prog Q R Out) (freed o) :
    (Signer.forges pk hash freed o).via r = Signer.forges pk (fun y => (hash y).via r) freed o := by
  cases o
  · rfl
  · simp only [Signer.forges, Option.elim, verify, recompute, digest, Hop.via_bind, Hop.via_pure]
end
/-- The run of the game at fixed data. -/
def judged (k : Plain) (p : Caller) : Prog Inner Inner.Ans Bool :=
  p.serve (hosting C (simple C) (·.1.pk)) (k, outset) >>= fun r => (simple C r.2.1).forges r.2.1.1.pk r.1 r.2.2
theorem outer_judged (k : Plain) (p : Caller) : (judged C k p).via outer =
    p.serve (toKey C).host (k, outset) >>= fun r => (keyless C r.2.1.1 outer r.2.1.2).forges r.2.1.1.pk r.1 r.2.2 := by
  have code (k : Plain) : routed outer (simple C k) = keyless C k.1 outer k.2 :=
    (routed_keyless C call outer k.1 k.2).trans (by rw [call_via])
  rw [judged, Hop.via_bind, Hop.via_serve]
  refine congrArg₂ (· >>= ·) (congrArg (p.serve · _) (funext fun x => funext fun s => ?_)) (funext fun y => ?_)
  · exact (Hop.via_map ..).trans (congrArg _ ((via_code ..).trans (by rw [code])))
  · rw [← code]; exact via_forges ..
/-- The solver accepts with the chance of a win in the game, for each law of t given A. -/
theorem key_eq (law : Mat → PMF (Vec 6 Fq)) (B) : (plainOn C law).chance B = World.rom.env.Pr (do
    let a ← World.rom.matrix; (toKey C).run B (a, ← sample (law a.2))) := by
  have a (p : Common.P Prop) : World.rom.env.Pr p =
      (lazy (fun _ => unif Out) ((fun b : Prop => decide b) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_map, map_decide]
    exact congrArg (fun q : PMF Prop => (q True).toReal) ((PMF.pure_bind ..).trans (Key.random_law ..))
  have b : (plainOn C law).chance B = (lazy Inner.dist (sample (plainsOn C law) >>= fun k => judged C k (B k.1))
      (fun _ => none) true).toReal := by
    rw [plainOn, chance_on]
    exact congrArg (fun p => (lazy Inner.dist p (fun _ => none) true).toReal) (bind_map_left ..)
  refine b.trans (Eq.symm ((a _).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)))
  rw [← lazy_outer, Hop.via_bind, via_sample, lazy_sample, plains_eq, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  refine (lazy_map ..).trans ((congrArg (PMF.map _) (Common.moved ..)).trans ((lazy_map ..).symm.trans ?_))
  have same (ν ν' : (z : Bytes ⊕ Inner) → PMF (Mix z)) (p p' : Prog _ Mix Bool) (U : Tab Mix) (e : ∀ z, ν z = ν' z)
      (e' : p = p') (u : ∀ z, U z = none) : lazy ν p U = lazy ν' p' fun _ => none := by
    rw [funext u, funext e, e']
  simp only [PMF.bind_bind, PMF.bind_map]
  refine (same _ mixLaw _ (sample (unif WMatrix) >>= fun W => sample (unif ZMatrix) >>= fun M =>
    sample (Rejection.gridGaussian C.bits) >>= fun r => _) _ (fun z => ?_) (congrArg (Prog.draw _) (funext fun W =>
      congrArg (Prog.draw _) (funext fun M => congrArg (Prog.draw _) (funext fun r => ?_)))) fun z => ?_).trans rfl
  · cases z <;> rfl
  · let k : Plain := (⟨a.1, a.2, s, W, M⟩, r)
    show _ <$> ((B k.1).serve (toKey C).host (k, outset) >>= fun r => (toKey C).last r.1 r.2) =
      (judged C k (B k.1)).via outer
    rw [outer_judged]
    refine (_root_.map_bind (m := Prog _ Mix) ..).trans (congrArg _ (funext fun y => ?_))
    refine (Functor.map_map (f := Prog _ Mix) ..).trans ?_
    simp only [Bool.decide_eq_true, id_map']
  · cases z <;> rfl
end Graupel.Flat.Signer.End
