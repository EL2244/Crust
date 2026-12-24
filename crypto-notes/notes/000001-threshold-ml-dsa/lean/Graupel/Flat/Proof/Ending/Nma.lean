import Graupel.Flat.Proof.Ending.Down
/-! # Flat Graupel: key-only forgery as a run on the oracles of the signer's games -/
noncomputable section
namespace Graupel.Flat.Signer.End
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps Cover Yields Valid yields_verify)
open Graupel.Proof.Hops.Core (lazy_sample map_decide)
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood bestOffset
variable {Z α β : Type} {V : Z → Type} (C : Caps)

def lift (p : Common.P α) : Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) α := p.via fun y => call (Sum.inl y)
theorem serve_lift (ν : (z : Z) → PMF (V z)) (p : Common.P α) (T) : (lift p).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask y k ih => exact congrArg (Prog.ask y) (funext ih)
theorem aside_bind (ν : (z : Z) → PMF (V z)) (p : Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) α) (f : α → Common.P β) :
    aside ν p >>= f = aside ν (p >>= fun a => lift (f a)) := by
  rw [aside, aside, bind_map_left]
  refine Eq.trans ?_ (congrArg (Prod.fst <$> ·) (Law.serve_bind p _ _)).symm
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (_root_.map_bind (m := Common.P) ..).symm
  rw [serve_lift, Functor.map_map]; exact (id_map' _).symm
abbrev Mix : Bytes ⊕ Inner → Type := Two (fun _ => Out) Inner.Ans
def mixLaw : (z : Bytes ⊕ Inner) → PMF (Mix z) | .inl _ => unif Out | .inr z => Inner.dist z
def toMix : Inner → Bytes ⊕ Inner | .inl (.H y) => .inl y | z => .inr z
def fromMix : (z : Inner) → Mix (toMix z) → z.Ans | .inl (.H _), v | .inl (.last ..), v | .inr _, v => v
theorem lazy_outer (p : Prog Inner Inner.Ans α) :
    lazy mixLaw (p.via outer) (fun _ => none) = lazy Inner.dist p fun _ => none := by
  rw [← Moment.tables.1 _ _ _ _ Mix Inner.dist mixLaw toMix fromMix _
      (by rintro ((_ | _) | _) ((_ | _) | _) h <;> cases h <;> rfl) (by rintro ((_ | _) | _) <;> exact PMF.map_id _),
    show (fun z => fromMix z <$> call (toMix z)) = outer from funext (by rintro ((_ | _) | _) <;> rfl)]
def hashing (y : Bytes) : Prog Inner Inner.Ans Out := call (Sum.inl (Base.H y))
def verdict (pk : PK) (o : Output) : Common.P Bool :=
  (fun b : Prop => decide b) <$> accepts (M := Common.P) call 55 pk (o.getD Key.spare).1 (o.getD Key.spare).2
/-- The stock verifier under the true hash. -/
def accepting (pk : PK) (o : Output) : Prog Inner Inner.Ans Bool := (verdict pk o).via hashing
theorem outer_accepting (pk o) : (accepting pk o).via outer = lift (verdict pk o) :=
  (Proof.Sign.Table.via_via ..).trans rfl
theorem fixed_accepting (G : Answers) (pk) (f : Bytes × Sig) :
    fixed G (accepting pk (some f)) = .pure (decide (Valid (truth G) pk f ∧ weight f.2.h ≤ 55)) := by
  have e (p : Common.P Bool) : fixed G (p.via hashing) = fixed (V := fun _ => Out) (truth G) p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg q.bind (funext ih)
    | ask y k ih => exact ih _
  have y : Yields (fixed (V := fun _ => Out) (truth G) : Common.P Bool → _) (verify (M := Common.P) call pk f.1 f.2)
      (Valid (truth G) pk f) := yields_verify (Yields.call (V := fun _ => Out) (truth G)) pk f.1 f.2
  rw [accepting, e, verdict, accepts, _root_.map_bind]
  exact (y _).trans (congrArg PMF.pure (decide_eq_decide.2 Iff.rfl))
def running (k : Plain) (p : Caller) : Prog Inner Inner.Ans (Output × Board) := p.serve ((forger C k).serve C k.1.pk) outset
variable (law : Mat → PMF (Vec 6 Fq))
def forging (B : Given → Caller) : Prog Inner Inner.Ans Bool :=
  sample (plainsOn C law) >>= fun k => running C k (B k.1) >>= fun r => accepting k.1.pk r.1
theorem plains_eq : plainsOn C law = (unif (Rho × Mat)).bind fun a => (law a.2).bind fun t => (unif WMatrix).bind fun W =>
    (unif ZMatrix).bind fun M => (Rejection.gridGaussian C.bits).map (⟨a.1, a.2, t, W, M⟩, ·) := by
  rw [plainsOn, Reprogram.unif_prod, Reprogram.unif_prod (A := Rho)]
  refine congrArg (PMF.bind _) (funext fun ρ => ?_)
  rw [Reprogram.unif_prod]
  refine congrArg (PMF.bind _) (funext fun A => ?_)
  refine (PMF.bind_comm _ (law A) _).trans (congrArg (PMF.bind _) (funext fun s => ?_))
  rw [Reprogram.unif_prod]
theorem outer_running (k : Plain) (p : Caller) :
    (running C k p).via outer = p.serve ((sparing C k.1 outer k.2).serve C k.1.pk) outset := by
  rw [running, Hop.via_serve]
  refine congrArg (p.serve · outset) (funext fun x => funext fun s => ?_)
  rw [via_code, routed_sparing, call_via]
theorem accepted_eq (B) : accepted law ((toForger C).run B) =
    (lazy Inner.dist (forging C law B) (fun _ => none) true).toReal := by
  have a (p : Common.P Prop) : World.rom.env.Pr p =
      (lazy (fun _ => unif Out) ((fun b : Prop => decide b) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_map, map_decide]
    exact congrArg (fun q : PMF Prop => (q True).toReal) ((PMF.pure_bind ..).trans (Key.random_law ..))
  refine (a _).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)
  rw [← lazy_outer, forging, Hop.via_bind, via_sample, lazy_sample, plains_eq, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  refine (congrArg (lazy _ · _) ((_root_.map_bind (m := Common.P) ..).trans (aside_bind ..))).trans ((Common.moved ..).trans ?_)
  have same (ν ν' : (z : Bytes ⊕ Inner) → PMF (Mix z)) (p p' : Prog _ Mix Bool) (U : Tab Mix) (e : ∀ z, ν z = ν' z)
      (e' : p = p') (u : ∀ z, U z = none) : lazy ν p U = lazy ν' p' fun _ => none := by
    rw [funext u, funext e, e']
  simp only [PMF.bind_bind, PMF.bind_map]
  refine (same _ mixLaw _ (sample (unif WMatrix) >>= fun W => sample (unif ZMatrix) >>= fun M =>
    sample (Rejection.gridGaussian C.bits) >>= fun r => _) _ (fun z => ?_) (congrArg (Prog.draw _) (funext fun W =>
      congrArg (Prog.draw _) (funext fun M => congrArg (Prog.draw _) (funext fun r => ?_)))) fun z => ?_).trans rfl
  · cases z <;> rfl
  · let k : Plain := (⟨a.1, a.2, s, W, M⟩, r)
    show ((B k.1).serve (toForger C).host (k, outset) >>= fun r => (toForger C).last r.1 r.2) >>= _ =
      (running C k (B k.1) >>= fun r => accepting k.1.pk r.1).via outer
    rw [Hop.via_bind, outer_running]
    refine (LawfulMonad.bind_assoc (m := Prog _ Mix) ..).trans ((congrArg (· >>= _)
      (serve_hosting C (fun k : Plain => sparing C k.1 outer k.2) (·.1.pk) k _ _)).trans ((bind_map_left ..).trans ?_))
    exact congrArg _ (funext fun y => (outer_accepting ..).symm)
  · cases z <;> rfl
end Graupel.Flat.Signer.End
