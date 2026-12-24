import AccountVoids.LeftInverseProgs
import AccountVoids.VoidMachine
import AccountVoids.SplitTagTerms
import LedgerRules.PrivacyRunDetermined
/-! The split tag, machine: the image of a run under a one-to-one map of terms, for any two notions of knowledge that the map links. -/
namespace LedgerRules.SharedClauses.SplitTag
open LedgerRules.Criterion LedgerRules.VoidMachine List
/-- a move that writes nothing, read on another core -/
def cv {c c' : Core Term} : Move c → Move c'
  | .plan a b d e f => .plan a b d e f | .part a b => .part a b | .join a b _ e => .join a b [] e | .press a b => .press a b
  | .prove a b d e f g => .prove a b d e f g | .job a b d e f => .job a b d e f | .send a b => .send a b | .agg a b d e => .agg a b d e
  | .ask a b d e f g => .ask a b d e f g | .serve a b d => .serve a b d | .mine a b => .mine a b | .credit a b d e => .credit a b d e | .reveal x => .reveal x | _ => .nop
theorem cv_nil {c c' c2 : Core Term} {m : Move c} (h : m.input = .nil) : (cv m : Move c').input = .nil ∧ cv m = m ∧ (cv (cv m : Move c') : Move c2) = cv m := by
  cases m with
  | plan => exact ⟨h, rfl, rfl⟩
  | join _ _ l => cases l; exact ⟨rfl, rfl, rfl⟩; cases h
  | _ => first | exact ⟨rfl, rfl, rfl⟩ | cases h
structure Img (c c' : Core Term) (E E' : Env Term) (f : Term → Term) (mv : Move c → Move c') (mw : World c → World c') : Prop where
  start : mw (World.start c) = World.start c'
  step : ∀ w m, step E' (mw w) (mv m) = (step E w m).map mw
  formed : ∀ w m, (mv m).formed E' (mw w) = m.formed E w
  ev : ∀ w, (mw w).ev = w.ev
  K : ∀ w, (mw w).K = w.K.map f
  view : ∀ w, (mw w).view.map (·.wire E'.lt) = (w.view.map (·.wire E.lt)).map (dmap f)
  fair : ∀ w mde, fair mde (mw w) = fair mde w
  inp : ∀ m, (mv m).input = dmap f m.input
  cv : ∀ m, m.input = .nil → mv m = cv m
theorem Img.run {c c' E E' f mv mw} (i : Img c c' E E' f mv mw) {ms : List _} (n : ∀ m ∈ ms, Move.input m = .nil) : run E' (World.start c') (ms.map SplitTag.cv) = (run E (World.start c) ms).map mw := by
  have : ∀ ms : List _, LedgerRules.run E' (World.start c') (ms.map mv).reverse = (LedgerRules.run E (World.start c) ms.reverse).map mw := fun ms => by
    induction ms with | nil => exact congrArg some i.start.symm | cons m ms j => rw [map_cons, TwoOrders.run_snoc, TwoOrders.run_snoc, j]; cases LedgerRules.run E _ ms.reverse; rfl; exact i.step ..
  rw [← map_congr_left fun m u => i.cv m (n m u)]; simpa only [map_reverse, reverse_reverse] using this ms.reverse
def Consts (D : Design) : Prop := ∀ o o' : Ops Term, ((D Term o).maxActs, (D Term o).maxMemo, (D Term o).maxValue, life (D Term o)) =
  ((D Term o').maxActs, (D Term o').maxMemo, (D Term o').maxValue, life (D Term o'))
open TermBytes Classical in
theorem img {D : Design} (h : Prog D) (cs : Consts D) (a C) (o o' : Ops Term) {c c'} (e : D Term o = c) (e' : D Term o' = c') (f g : Term → Term) (hH : ∀ t xs, f (o.H t xs) = o'.H t (xs.map f)) (hn : ∀ k, f (o.num k) = o'.num k)
    (li : ∀ x, g (f x) = x) (hl : ∀ x y, o'.lt (f x) (f y) = o.lt x y) (h0 : ∀ x, o.H 0 [x] = .h 0 (.ofList [x])) (h0' : ∀ x, o'.H 0 [x] = .h 0 (.ofList [x]))
    (fs : ∀ p, f (.seed p) = .seed p) (fc : ∀ i j, f (.coin i j) = .coin i j) :
    ∃ mv mw, ∀ κ : List Term → Term → Bool, (∀ K x, κ (map f K) (f x) = Term.known K x) → Img c c' (symEnv a C o.lt) (kn (symEnv a C o'.lt) κ) f mv mw := by
  subst e e'
  let S : TermBytes.Src := ⟨o⟩; obtain ⟨_, _⟩ := h S
  let t0 : Tgt := { W := Term, o := o', f, hH, hn, inv := g, li }
  refine ⟨mp (α := Move (D Term S.o)) t0, mp (α := World (D Term S.o)) t0, fun κ hκ => ?_⟩
  let E := symEnv a C S.o.lt
  let kk (t : Tgt) : List t.W → t.W → Bool := if h : t0 = t then Eq.rec (motive := fun t _ => List t.W → t.W → Bool) κ h else fun K y => Term.known (K.map t.inv) (t.inv y)
  let E' (t : Tgt) : Env t.W := { seed := fun p => t.f (E.seed p), coin := fun i j => t.f (E.coin i j), memo := fun i j => t.f (E.memo i j), nseed := fun k => t.f (E.nseed k), accts := a, roles := C, knows := kk t, lt := t.o.lt, pub := fun x => t.o.H 0 [x] }
  have k0 : kk t0 = κ := dif_pos rfl
  have : EM E E' := ⟨.rfl, .rfl, .rfl, .rfl, .cst, .cst, fun {k x} => .all fun t => by
    show kk t (k.map t.f) (t.f x) = Term.known k x
    by_cases q : t0 = t
    · subst q; rw [k0]; exact hκ ..
    · simp only [kk, dif_neg q]; rw [t.li, map_map, map_congr_left (f := _ ∘ _) (g := id) fun x _ => t.li x, map_id],
    LibMirror.LedgerRules.Ops.lt, fun {x} => by have := LibMirror.LedgerRules.Ops.H (g := 0) (xs := [x]); rw [show S.o.H 0 [x] = _ from h0 x] at this; exact this⟩
  have ee : kn (symEnv a C o'.lt) κ = E' t0 := by simp only [E', k0]; simp only [E, t0, kn, symEnv, fs, fc, h0']
  have u : ∀ {p : Tgt → Prop}, Box p → p t0 := fun ⟨_, b⟩ => b t0 fun y _ => ⟨fun e => by rw [← li y.1, show f y.1 = f y.2 from e, li], hl _ _⟩
  rw [ee]; show Img (D Term S.o) (D t0.W t0.o) E (E' t0) f _ _
  have el : E.lt = S.o.lt := rfl
  clear_value kk E
  refine ⟨(u LibMirror.LedgerRules.World.start).symm, fun w m => u LibMirror.LedgerRules.step, fun w m => u (p := fun t => (mp t m).formed (E' t) (mp t w) = m.formed E w) ?_, fun _ => rfl, fun _ => rfl,
    fun w => u (p := fun t => (mp t w).view.map (·.wire t.o.lt) = mp t (w.view.map (·.wire E.lt))) ?_, fun w mde => ?_, fun m => u (LibMirror.LedgerRules.Move.input (m := m)), fun m n => ?_⟩
  · show R (m.formed E w) _; unf; par
  · rw [el]; show R (w.view.map (·.wire S.o.lt)) _; par
  · have k := cs o' o; simp only [Prod.mk.injEq] at k
    have s : R (w.nodes.all fun n => (seedsOn w n).eraseDups.length == (seedsOn w n).length) fun t => (mp t w).nodes.all fun n => (seedsOn (mp t w) n).eraseDups.length == (seedsOn (mp t w) n).length := by par
    have l : ∀ N : Nat, R (w.nodes.all fun n => n.chain.length < N) fun t => (mp t w).nodes.all fun n => n.chain.length < N := fun N => by par
    have s := u s; have l := fun N => u (l N); dsimp only at s l
    rw [LedgerRules.fair, LedgerRules.fair, fair0, fair0, s, l, show (D t0.W t0.o).maxActs = _ from k.1, show (D t0.W t0.o).maxMemo = _ from k.2.1, show (D t0.W t0.o).maxValue = _ from k.2.2.1, show life (D t0.W t0.o) = _ from k.2.2.2]; rfl
  · cases m with
    | plan p d tip q tp =>
      have n := filterMap_eq_nil_iff.1 (dlist_inj (b := []) n)
      have z : ∀ y ∈ q.outs.map (·.1) ++ [q.chg], mp t0 y = y := fun y m => by cases y; rfl; cases n _ m
      have z2 : q.outs.map (fun y => ((mp t0 y.1 : LedgerRules.Payee Term), y.2)) = q.outs := (map_congr_left fun y m => by rw [z _ (mem_append_left _ (mem_map_of_mem m))]).trans (map_id' _)
      exact congrArg (Move.plan p d tip · tp) (congrArg₂ (fun x y => ({ q with outs := x, chg := y } : IReq Term))
        z2 (z _ (by simp)))
    | join _ _ l => cases l; rfl; cases n
    | _ => first | rfl | cases n
/-- the core that takes no ask -/
abbrev mute (D : Design) : Design := fun W _ o => { D W o with ask := fun _ _ _ _ _ _ _ => none }
open TermBytes in
theorem prog_mute {D} (h : Prog D) : Prog (mute D) := fun S => let ⟨m, l⟩ := h S
  letI : CM (mute D Term S.o) fun t => mute D t.W t.o := { m with }
  ⟨this, { l with ask_ := fun _ _ => .all fun _ => rfl }⟩
end LedgerRules.SharedClauses.SplitTag
