import SeedEngine.Setup.Proof.MarksTools
import SeedEngine.Setup.Proof.Through
/-! The game with uniform secrets is the game on marks, read through the values of the marks. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Marking
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Ask Seeds Client seeds owner opener)
open SeedEngine.Keyed (fetch answering)
open scoped ENNReal

variable {G : Setting} {W : G.Wiring} {Z α : Type}

/-- The honest parties on keys, with the calls of a hash handed on. -/
def below (W : G.Wiring) : (c : G.Call G.K ⊕ Z) → G.State G.K →
    Prog Z (fun _ => G.K) (Two Call.Ans (fun _ => G.K) c × G.State G.K)
  | .inl c, s => (honest c s).via fun y : G.K × G.Plain => pure (W.F y.1 y.2.label)
  | .inr y, s => .ask y fun a => .ret (a, s)

variable (z : Seeds W.κ G.H G.Slot)

/-- The box on marks in which each link is a key from the hash. -/
def keyBox : Box W (G.Call G.K ⊕ G.Pairing G.Mark) (Two Call.Ans fun _ => G.K) G.Mark G.K :=
  markBox z (fun y => .ask (.inr y) .ret) (fun y => .ask (.inr y) .ret) fun c => .ask (.inl c) .ret

/-- The game on marks, over the hash. -/
def game (A : Network W α) : Prog (G.Pairing G.Mark) (fun _ => G.K) ((α × G.Kept G.Mark) × G.State G.K) :=
  (A.serve (layer (keyBox z)) fun _ => none).serve (below W) (blank G _)

/-- The value of a mark. -/
def val (u : G.Slot → Key) : G.Mark → Key := Sum.elim u id

/-- The answers of the service with uniform secrets. -/
def service : (q : Ask W.κ G.H G.Slot) → q.Reply
  | .link x => ((z.links x).1, z.uniform ((owner Slot.host (fun x => (z.links x).1) x.host (z.links x).1).getD x))
  | .open j c => val z.uniform (mark z j c)

theorem ideal_eq (q) : GyreHelped.Links.Kem.ideal Slot.host z q = pure (service z q) := by
  cases q with
  | link x => rfl
  | «open» j c =>
    simp only [GyreHelped.Links.Kem.ideal, GyreHelped.Links.Kem.spared, service, mark]
    cases owner Slot.host (fun x => (z.links x).1) j c <;> rfl

/-- Calls of the first kind get fixed answers, and those of the second are handed on. -/
def side {Q : Type} {R : Q → Type} {V : Z → Type} (k : (q : Q) → R q) : (c : Q ⊕ Z) → Prog Z V (Two R V c)
  | .inl q => pure (k q)
  | .inr y => call y

theorem aside_side {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (h : (x : Q') → σ → PMF (R' x × σ))
    (ν : (y : Z) → PMF (V y)) (k : (q : Q) → R q) (p : Prog (Q ⊕ Z) (Two R V) α) (T : Tab V) (s : σ) :
    lawWith h ((p.serve (keeps ν) T).via fun q => pure (k q)) s = (lawWith (ro ν) (p.via (side k)) T).map (·, s) := by
  induction p generalizing T with
  | ret a => exact (PMF.pure_map (·, s) (a, T)).symm
  | draw l f ih => simp only [Prog.serve, Prog.via, lawWith, ih, PMF.map_bind]
  | ask c f ih =>
    rcases c with q | y
    · exact ih (k q) T
    · have b : (Prog.ask (R := Two R V) (.inr y) f).via (side k) = .ask y fun v => (f v).via (side k) := rfl
      rw [b, lawWith]
      cases e : T y with
      | some v =>
        have a : (Prog.ask (R := Two R V) (.inr y) f).serve (keeps ν) T = (f v).serve (keeps ν) T := by
          simp only [Prog.serve, keeps, e]; rfl
        rw [a, ih, ro_some _ e, PMF.pure_bind]
      | none =>
        have a : (Prog.ask (R := Two R V) (.inr y) f).serve (keeps ν) T =
          .draw (ν y) fun v => (f v).serve (keeps ν) (update T y (some v)) := by simp only [Prog.serve, keeps, e]; rfl
        rw [a, ro_none _ e, PMF.bind_map, PMF.map_bind]
        simp only [Prog.via, lawWith, ih]; rfl

/-- The calls of the layer on bytes, with the service answered. -/
def routeBytes : (c : G.Call G.K ⊕ Outer W) →
    Prog (G.Call G.K ⊕ G.Pairing Key) (Two Call.Ans fun _ => G.K) (Two Call.Ans Outer.Ans c)
  | .inl c => .ask (.inl c) .ret
  | .inr (.inl q) => pure (service z q)
  | .inr (.inr y) => .ask (.inr y) .ret
/-- The calls of the layer on marks, with values for marks. -/
def routeMarks : (c : G.Call G.K ⊕ G.Pairing G.Mark) →
    Prog (G.Call G.K ⊕ G.Pairing Key) (Two Call.Ans fun _ => G.K) (Two Call.Ans (fun _ => G.K) c)
  | .inl c => .ask (.inl c) .ret
  | .inr y => .ask (.inr (onPair (val z.uniform) y)) .ret

theorem routes (A : Network W α) : Prod.fst <$> (A.serve (layer (onBytes fun j => (z.keys j).1)) fun _ => none).via (routeBytes z) =
    Prod.fst <$> (A.serve (layer (keyBox z)) fun _ => none).via (routeMarks z) := by
  simp only [via_serve, layer_via]
  have := serve_abs (onKept (val z.uniform)) (layer_map (val z.uniform) (boxVia (keyBox z) (routeMarks z))
    (boxVia (onBytes fun j => (z.keys j).1) (routeBytes z)) rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) rfl) A fun _ => none
  rw [show (fun _ => none : G.Kept Key) = onKept (val z.uniform) fun _ => none from rfl, ← this, Functor.map_map]

theorem via_pure_via {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (g : (x : Q) → R x)
    (k : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R α) : (p.via fun x => pure (g x)).via k = p.via fun x => pure (g x) := by
  rw [via_via]; rfl

theorem client_eq (A : Network W Prop) :
    ((·.1.1) <$> (A.serve (layer (onBytes fun j => (z.keys j).1)) fun _ => none).serve underBytes fun _ => .unused).via
      (side (service z)) = ((·.1.1) <$> game z A).via fun y => call (onPair (val z.uniform) y) := by
  have a : (fun c s => (underBytes c s).via (side (service z))) = fun c s => (routeBytes z c).serve (below W) s := by
    funext c s
    rcases c with c | q | y
    · exact (via_pure_via ..).trans (bind_pure _).symm
    · rfl
    · rfl
  have b : (fun c s => (below W c s).via fun y => call (onPair (val z.uniform) y)) =
      fun c s => (routeMarks z c).serve (below W) s := by
    funext c s
    rcases c with c | y
    · exact (via_pure_via ..).trans (bind_pure _).symm
    · rfl
  have c := congrArg (fun p => Prod.fst <$> p.serve (below W) (blank G _)) (routes z A)
  simp only [serve_map, Functor.map_map] at c
  rw [via_map, via_map, game, via_serve underBytes, via_serve (below W), a, b, ← serve_via, ← serve_via]
  exact c

/-- **Values against marks.** -/
theorem values_le (A : Network W Prop) :
    Env.closed.law ((client A fun j => (z.keys j).1).via (GyreHelped.Links.Kem.ideal Slot.host z)) True ≤
      mean (lawWith (ro fun _ => unif G.K) (game z A) fun _ => none) fun r =>
        ind (r.1.1.1 ∨ Clash (V := fun _ => G.K) (onPair (val z.uniform)) r.2) := by
  rw [show GyreHelped.Links.Kem.ideal Slot.host z = fun q => pure (service z q) from funext (ideal_eq z), Env.law_true, client, aside,
    via_map]
  refine mean_le _ fun s _ => ?_
  rw [mean_lawWith_map, aside_side, mean_map, client_eq]
  refine (through_le (V := fun _ => G.K) (onPair (val z.uniform)) (fun _ => unif G.K) _ id (image_none _)).trans_eq ?_
  rw [mean_lawWith_map]; rfl

end SeedEngine.Setup.Proof.Marking
