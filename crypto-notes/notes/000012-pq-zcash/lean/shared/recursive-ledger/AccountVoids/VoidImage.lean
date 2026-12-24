import AccountVoids.LeftInverseProgs
import AccountVoids.VoidMachine
/-! Voids: the image of a run under a bijection of terms. -/
namespace LedgerRules.VoidMachine
open LedgerRules.Criterion List
/-- a step by step image -/
structure Img (c c' : Core Term) (E E' : Env Term) (f : Term → Term) (mv : Move c → Move c') (mw : World c → World c') : Prop where
  start : mw (World.start c) = World.start c'
  step : ∀ w m, step E' (mw w) (mv m) = (step E w m).map mw
  formed : ∀ w m, (mv m).formed E' (mw w) = m.formed E w
  ev : ∀ w, (mw w).ev = w.ev
  K : ∀ w, (mw w).K = w.K.map f
  view : ∀ w, (mw w).view.map (·.wire E'.lt) = (w.view.map (·.wire E.lt)).map (dmap f)
  fair : ∀ w mde, fair mde (mw w) = fair mde w
  inp : ∀ m, (mv m).input = dmap f m.input
  disk : ∀ m, (mv m).disk = m.disk
  named : ∀ m, (match mv m with | m@(.plan ..) => m.input.words.all fun x => (acctOf c' E' x).isNone | _ => true) =
    match m with | m@(.plan ..) => m.input.words.all fun x => (acctOf c E x).isNone | _ => true
  serv : ∀ w, Serv E w → Serv E' (mw w)
def Consts (D : Design) : Prop := ∀ o o' : Ops Term, ((D Term o).maxActs, (D Term o).maxMemo, (D Term o).maxValue, life (D Term o)) =
  ((D Term o').maxActs, (D Term o').maxMemo, (D Term o').maxValue, life (D Term o')) ∧ ∀ ch q co, ((D Term o).serve ch q co).1 = []
open TermBytes in
theorem img {D : Design} (h : Prog D) (cs : Consts D) (a C) (o o' : Ops Term) (f g : Term → Term) (hH : ∀ t xs, f (o.H t xs) = o'.H t (xs.map f)) (hn : ∀ k, f (o.num k) = o'.num k)
    (li : ∀ x, g (f x) = x) (ri : ∀ x, f (g x) = x) (hl : ∀ x y, o'.lt (f x) (f y) = o.lt x y) (h0 : ∀ x, o.H 0 [x] = .h 0 (.ofList [x])) (h0' : ∀ x, o'.H 0 [x] = .h 0 (.ofList [x]))
    (fs : ∀ p, f (.seed p) = .seed p) (fc : ∀ i j, f (.coin i j) = .coin i j) :
    ∃ mv mw, Img (D Term o) (D Term o') (symEnv a C o.lt) (kn (symEnv a C o'.lt) fun K y => Term.known (K.map g) (g y)) f mv mw := by
  let S : TermBytes.Src := ⟨o⟩; obtain ⟨_, _⟩ := h S
  let t0 : Tgt := { W := Term, o := o', f, hH, hn, inv := g, li }
  let E := symEnv a C S.o.lt
  let E' (t : Tgt) : Env t.W := { seed := fun p => t.f (E.seed p), coin := fun i j => t.f (E.coin i j), memo := fun i j => t.f (E.memo i j), nseed := fun k => t.f (E.nseed k), accts := a, roles := C, knows := fun K y => Term.known (K.map t.inv) (t.inv y), lt := t.o.lt, pub := fun x => t.o.H 0 [x] }
  have : EM E E' := ⟨.rfl, .rfl, .rfl, .rfl, .cst, .cst, fun {k x} => .all fun t => by
    show Term.known ((k.map t.f).map t.inv) (t.inv (t.f x)) = Term.known k x
    rw [t.li, map_map, map_congr_left (f := _ ∘ _) (g := id) fun x _ => t.li x, map_id], LibMirror.LedgerRules.Ops.lt, fun {x} => by have := LibMirror.LedgerRules.Ops.H (g := 0) (xs := [x]); rw [show S.o.H 0 [x] = _ from h0 x] at this; exact this⟩
  have ee : (kn (symEnv a C o'.lt) fun K y => Term.known (K.map g) (g y)) = E' t0 := by simp only [E', E, t0, kn, symEnv, fs, fc, h0']
  have u : ∀ {p : Tgt → Prop}, Box p → p t0 := fun ⟨_, b⟩ => b t0 fun y _ => ⟨fun e => by rw [← li y.1, show f y.1 = f y.2 from e, li], hl _ _⟩
  rw [ee]; show ∃ mv mw, Img (D Term S.o) (D t0.W t0.o) E (E' t0) f mv mw
  have el : E.lt = S.o.lt := rfl
  clear_value E
  refine ⟨mp (α := Move (D Term S.o)) t0, mp (α := World (D Term S.o)) t0, (u LibMirror.LedgerRules.World.start).symm, fun w m => u LibMirror.LedgerRules.step, fun w m => u (p := fun t => (mp t m).formed (E' t) (mp t w) = m.formed E w) ?_, fun _ => rfl, fun _ => rfl,
    fun w => u (p := fun t => (mp t w).view.map (·.wire t.o.lt) = mp t (w.view.map (·.wire E.lt))) ?_, fun w mde => ?_, fun m => u (LibMirror.LedgerRules.Move.input (m := m)), fun m => u (LibMirror.LedgerRules.Move.disk (m := m)), fun m => ?_, fun w s => ⟨(cs _ o).2, fun n m r => ?_⟩⟩
  · show R (m.formed E w) _; unf; par
  · rw [el]; show R (w.view.map (·.wire S.o.lt)) _; par
  · have k := (cs o' o).1; simp only [Prod.mk.injEq] at k
    have s : R (w.nodes.all fun n => (seedsOn w n).eraseDups.length == (seedsOn w n).length) fun t => (mp t w).nodes.all fun n => (seedsOn (mp t w) n).eraseDups.length == (seedsOn (mp t w) n).length := by par
    have l : ∀ N : Nat, R (w.nodes.all fun n => n.chain.length < N) fun t => (mp t w).nodes.all fun n => n.chain.length < N := fun N => by par
    have s := u s; have l := fun N => u (l N); dsimp only at s l
    rw [LedgerRules.fair, LedgerRules.fair, fair0, fair0, s, l, show (D t0.W t0.o).maxActs = _ from k.1, show (D t0.W t0.o).maxMemo = _ from k.2.1, show (D t0.W t0.o).maxValue = _ from k.2.2.1, show life (D t0.W t0.o) = _ from k.2.2.2]; rfl
  · cases m with
    | plan p d tip q tp =>
      have s : R ((Move.plan (c := D Term S.o) p d tip q tp).input.words.all fun x => (acctOf (D Term S.o) E x).isNone) fun t =>
        (mp t (Move.plan (c := D Term S.o) p d tip q tp)).input.words.all fun x => (acctOf (D t.W t.o) (E' t) x).isNone := by generalize Move.plan .. = m; par
      exact u s
    | _ => rfl
  · obtain ⟨n, m', rfl⟩ := mem_map.1 m
    obtain ⟨r, rfl⟩ : ∃ r0 : List Term, r = mp t0 r0 := ⟨r.map g, by show r = (r.map g).map f; rw [map_map, map_congr_left (f := _ ∘ _) (g := id) fun x _ => ri x, map_id]⟩
    have z : R (runSteps E w (some (n.chain.flatMap (fun b => ((D Term S.o).docBlk b).words) ++ r)) [] [] ((D Term S.o).store n.chain)).isSome fun t =>
      (runSteps (E' t) (mp t w) (some ((mp t n).chain.flatMap (fun b => ((D t.W t.o).docBlk b).words) ++ mp t r)) [] [] ((D t.W t.o).store (mp t n).chain)).isSome := by par
    exact (u z).trans (s.2 n m' r)
end LedgerRules.VoidMachine
