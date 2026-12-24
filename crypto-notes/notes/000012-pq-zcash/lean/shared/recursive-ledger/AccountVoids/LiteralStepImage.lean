import AccountVoids.ByteStepForms
import AccountVoids.HistorySlotProgs
import AccountVoids.VoidMachine
import LedgerRules.RelatedDocuments
/-! Literal voids: the image of a step, for moves that ask nothing of the idle party. -/
namespace LedgerRules.LiteralVoids
open LedgerRules.Criterion LedgerRules.VoidMachine LedgerRules.ChainCircuits List TermBytesModel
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
structure Img (s : Acct) (c c' : Core Term) (E E' : Env Term) (f : Term → Term) (mv : Move c → Move c') (mw : World c → World c') : Prop where
  start : mw (World.start c) = World.start c'
  step : ∀ w m, @MOk ⟨Term.lt, s, {}⟩ _ w m → step E' (mw w) (mv m) = (step E w m).map mw
  nxt : ∀ w m, (∀ r x, w.plan? r = some x → x.p ≠ s.1) → (LedgerRules.step E' (mw w) (mv m)).isSome = (LedgerRules.step E w m).isSome ∧ (mv m).formed E' (mw w) = m.formed E w
  ev : ∀ w, (mw w).ev = w.ev
  K : ∀ w, (mw w).K = w.K.map f
  view : ∀ w, (mw w).view.map (·.wire E'.lt) = (w.view.map (·.wire E.lt)).map (dmap f)
  fair : ∀ w mde, fair mde (mw w) = fair mde w
  inp : ∀ m, (mv m).input = dmap f m.input
  disk : ∀ m, (mv m).disk = m.disk
  named : ∀ m, (match mv m with | m@(.plan ..) => m.input.words.all fun x => (acctOf c' E' x).isNone | _ => true) =
    match m with | m@(.plan ..) => m.input.words.all fun x => (acctOf c E x).isNone | _ => true
  cv : ∀ m, m.input = .nil → mv m = cv m
variable (P : Par) (s : Acct)
open Classical in
noncomputable def kap (K : List Term) (y : Term) : Bool := Term.known K y || (f P s (finv P s y) == y && Term.known (K.map (finv P s)) (finv P s y))
theorem kap_f (K x) : kap P s (K.map (f P s)) (f P s x) = Term.known K x := by
  simp only [kap, finv_f, map_map, Function.comp_def, map_id', beq_self_eq_true, Bool.true_and]
  exact Bool.eq_iff_iff.2 ⟨fun h => (Bool.or_eq_true_iff.1 h).elim known_up id, fun h => Bool.or_eq_true_iff.2 (.inr h)⟩
/-- D' is D with voids: its code commutes with the two-sorted map, and its keys are the core's but for the idle party's names -/
structure Lit (D' D : Design) : Prop where
  laws : ∀ lt, letI : TermBytesModel.Src := ⟨lt, s, P⟩; ∃ _ : CM (D' Term Src.o) fun t => D t.W t.o, Laws (D' Term Src.o)
  vt : P.vt = .empty
  cs : ∀ o o' : Ops Term, ((D Term o).maxActs, (D Term o).maxMemo, (D Term o).maxValue, life (D Term o)) = ((D' Term o').maxActs, (D' Term o').maxMemo, (D' Term o').maxValue, life (D' Term o'))
  pk : ∀ lt p j, (D' Term (symOps lt)).pk ((D' Term _).pak (.seed p) j) = if p = s.1 then nm s j else (pak (symOps lt) box (.seed p) j).pk (symOps lt) P
  sk : ∀ lt p j, (D' Term (symOps lt)).sk (.seed p) j = if p = s.1 then .seed p else (symOps lt).H DomainTagNumber.key [.seed p]
  pk' : ∀ W [DecidableEq W] (o : Ops W) sd j, (D W o).pk ((D W o).pak sd j) = (pak o box sd j).pk o P ∧ (D W o).sk sd j = o.H DomainTagNumber.key [sd]
variable {P s}
theorem img {D' D : Design} (h : Lit P s D' D) (a C lt lt') (hl : ∀ x y, lt' (f P s x) (f P s y) = lt x y) :
    ∃ mv mw, Img s (D' Term (symOps lt)) (D Term (symOps lt')) (symEnv a C lt) (kn (symEnv a C lt') (kap P s)) (f P s) mv mw := by
  let S : TermBytesModel.Src := ⟨lt, s, P⟩; obtain ⟨_, _⟩ := h.laws lt; have : Emp P := ⟨h.vt⟩
  let t0 : Tgt := { W := Term, o := symOps lt', f := f P s, hH := f_h, hn := fun _ => rfl, inv := finv P s, li := finv_f, sd := .seed s.1, hs := f_seeds, hz := f_nm, kn := kap P s, hk := kap_f P s }
  let E := symEnv a C S.o.lt
  let E' (t : Tgt) : Env t.W := { seed := fun p => if p = s.1 then t.sd else t.f (E.seed p), coin := fun i j => t.f (E.coin i j), memo := fun i j => t.f (E.memo i j), nseed := fun k => t.f (E.nseed k), accts := a, roles := C, knows := t.kn, lt := t.o.lt, pub := fun x => t.o.H 0 [x] }
  have em : EM E E' := ⟨fun n => .all fun _ => if_neg n, .rfl, .rfl, .rfl, .cst, .cst, .all fun t => t.hk .., TermBytesModel.LibMirrorModel.LedgerRules.Ops.lt, TermBytesModel.LibMirrorModel.LedgerRules.Ops.H (xs := [_]) (by decide)⟩
  have : KM (D' Term S.o) (fun t => D t.W t.o) E E' := by
    constructor <;> intro ⟨p, j⟩
    · show TermBytesModel.R ((D' Term (symOps lt)).pk ((D' Term _).pak (.seed p) j)) fun t => (D t.W t.o).pk ((D t.W t.o).pak (if p = s.1 then t.sd else t.f (.seed p)) j)
      simp only [h.pk, (h.pk' ..).1]; split
      · exact .all fun t => (t.hz j).symm
      · exact R.sub (fun t y => PK.pk t.o P y) TermBytesModel.LibMirrorModel.LedgerRules.ChainCircuits.pak TermBytesModel.LibMirrorModel.LedgerRules.ChainCircuits.PK.pk
    · refine R.sub (a := (D' Term (symOps lt)).sk (.seed p) j) (a' := fun t => (D t.W t.o).sk (if p = s.1 then t.sd else t.f (.seed p)) j) (fun t y => (E' t).pub y) ?_ em.pub
      simp only [h.sk, (h.pk' _ _ _ j).2]; split
      · next e => exact .all fun t => e ▸ t.hs.symm
      · exact TermBytesModel.LibMirrorModel.LedgerRules.Ops.H (xs := [_]) (by decide)
  have ee : kn (symEnv a C lt') (kap P s) = E' t0 := by
    simp only [E', E, t0, kn, symEnv]; congr 1
    · funext p; split; next e => rw [e]
      next e => exact (f_seed e).symm
    all_goals (repeat' (apply funext; intro)); exact (f_coin (by omega)).symm
  have u : ∀ {p : Tgt → Prop}, Box p → p t0 := fun ⟨_, b⟩ => b t0 fun y _ => ⟨inj, hl _ _⟩
  rw [ee]; show ∃ mv mw, Img s (D' Term S.o) (D t0.W t0.o) E (E' t0) (f P s) mv mw
  have el : E.lt = S.o.lt := rfl
  clear_value E
  refine ⟨mp (α := Move (D' Term S.o)) t0, mp (α := World (D' Term S.o)) t0, (u TermBytesModel.LibMirrorModel.LedgerRules.World.start).symm, fun w m k => u (stepJ k), fun w m k => (someJ k).imp u u, fun _ => rfl, fun _ => rfl,
    fun w => u (p := fun t => (mp t w).view.map (·.wire t.o.lt) = mp t (w.view.map (·.wire E.lt))) ?_, fun w mde => ?_, fun m => u (TermBytesModel.LibMirrorModel.LedgerRules.Move.input (m := m)), fun m => u (TermBytesModel.LibMirrorModel.LedgerRules.Move.disk (m := m)), fun m => ?_, fun m n => ?_⟩
  · rw [el]; show TermBytesModel.R (w.view.map (·.wire S.o.lt)) _; par
  · have k := h.cs (symOps lt') (symOps lt); simp only [Prod.mk.injEq] at k
    have s : TermBytesModel.R (w.nodes.all fun n => (seedsOn w n).eraseDups.length == (seedsOn w n).length) fun t => (mp t w).nodes.all fun n => (seedsOn (mp t w) n).eraseDups.length == (seedsOn (mp t w) n).length := by par
    have l : ∀ N : Nat, TermBytesModel.R (w.nodes.all fun n => n.chain.length < N) fun t => (mp t w).nodes.all fun n => n.chain.length < N := fun N => by par
    have s := u s; have l := fun N => u (l N); dsimp only at s l
    rw [LedgerRules.fair, LedgerRules.fair, fair0, fair0, s, l, show (D t0.W t0.o).maxActs = _ from k.1, show (D t0.W t0.o).maxMemo = _ from k.2.1, show (D t0.W t0.o).maxValue = _ from k.2.2.1, show life (D t0.W t0.o) = _ from k.2.2.2]; rfl
  · cases m with
    | plan p d tip q tp =>
      have s : TermBytesModel.R ((Move.plan (c := D' Term S.o) p d tip q tp).input.words.all fun x => (acctOf (D' Term S.o) E x).isNone) fun t =>
        (mp t (Move.plan (c := D' Term S.o) p d tip q tp)).input.words.all fun x => (acctOf (D t.W t.o) (E' t) x).isNone := by generalize Move.plan .. = m; par
      exact u s
    | _ => rfl
  · cases m with
    | plan p d tip q tp =>
      have n := filterMap_eq_nil_iff.1 (dlist_inj (b := []) n)
      have z : ∀ y ∈ q.outs.map (·.1) ++ [q.chg], mp t0 y = y := fun y m => by cases y; rfl; cases n _ m
      have z2 : q.outs.map (fun y => ((mp t0 y.1 : LedgerRules.Payee Term), y.2)) = q.outs := (map_congr_left fun y m => by rw [z _ (mem_append_left _ (mem_map_of_mem m))]).trans (map_id' _)
      exact congrArg (Move.plan p d tip · tp) (congr (congrArg (fun x y => ({ q with outs := x, chg := y } : IReq Term))
        z2) (z _ (by simp)))
    | join _ _ l => cases l; rfl; cases n
    | _ => first | rfl | cases n
end LedgerRules.LiteralVoids
