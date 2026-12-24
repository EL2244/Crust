import Graupel.Proof.Resharing.LiveSort
import Graupel.Proof.Resharing.OutMu
import Graupel.Statement.Resharing.Release
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Text Graupel.Reshare.Out
/-! # Graupel across resharing at a true release: the flat game with the record -/
noncomputable section
namespace Graupel.Reshare.Release
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazy_map laws right Nothing Layer Game Gains Sends onSide onBelow via_call via_sample via_ite via_self)
open Common.Hop (play val raise logger)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_then serve_map map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed leaves_then leaves_via)
open Graupel.Out (leaves_fixed note serve_onto)
open Graupel.Reshare.Runs (flagging flagged flagged_plain flagged_good)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {Q Z Z' τ σ σ' α β : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
  (F : Prims E L kem.CT) (C : Finset (Seat L))
attribute [local irreducible] rings
abbrev Final (F : Prims E L kem.CT) := Forgery (types L kem.EK) → Players F → List (Entry L) → Prog Oracles Oracles.Ans Bool
/-- A host with the record. -/
def noted (π : σ → Players F) (h : (x : Move (scheme F)) → σ → Prog Z V (x.Reply × σ)) (x : Move (scheme F)) (s : σ × List (Entry L)) :
    Prog Z V (x.Reply × σ × List (Entry L)) := (fun r => (r.1, r.2, entries F (π s.1).core x r.1 ++ s.2)) <$> h x s.1
section
variable (ora : (z : Oracles) → Prog Z V z.Ans) (box : Flags L → Box L kem.CT V τ) (first : Prog Z V (Issued L kem × τ))
def marked (A : Adversary F) : Prog Z V (Forgery (types L kem.EK) × (Players F × τ × Flags L) × List (Entry L)) :=
  Out.opening F C ora first >>= fun y => (A y.1).serve (noted F (·.1) (flagging F C ora box)) ((y.2.1, y.2.2, ⟨[], [], []⟩), [])
theorem marked_fst (A) : (fun r => (r.1, r.2.1)) <$> marked F C ora box first A = flagged F C ora box first A := by
  rw [marked, flagged, then_map]
  exact congrArg _ (funext fun y => serve_onto Prod.fst (fun x s => (map_twice ..).trans (id_map _)) _ _)
theorem marked_plain (b : Box L kem.CT V τ) (A) :
    (fun r => (r.1, r.2.1.1, r.2.1.2.1)) <$> marked F C ora (fun _ => b) first A = stage F C ora b first A := by
  rw [← flagged_plain, ← marked_fst, map_twice]
theorem marked_via (ρ : (z : Z) → Prog Z' V' (V z)) (A) : (marked F C ora box first A).via ρ =
    marked F C (fun z => (ora z).via ρ) (fun f x t => (box f x t).via ρ) (first.via ρ) A := by
  have host (x w) : (flagging F C ora box x w).via ρ =
      flagging F C (fun z => (ora z).via ρ) (fun f x t => (box f x t).via ρ) x w := by
    rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
    · exact Hop.via_map ..
    · simp only [flagging, via_ite, Hop.via_map, Hop.via_pure, stepping, Hop.via_serve, served_via]
    · rfl
    · exact x.elim
  simp only [marked, Hop.via_bind, opening_via, Hop.via_serve, noted, Hop.via_map, host]
  rfl
theorem marked_serve (H : (z : Z) → σ → Prog Z V (V z × σ)) (kept : ∀ z s, (ora z).serve H s = (·, s) <$> ora z) (s : σ) (A) :
    (marked F C ora box first A).serve H s = (fun r => ((r.1, (r.2.1.1, r.2.1.2.1.1, r.2.1.2.2), r.2.2), r.2.1.2.1.2)) <$> marked F C ora
      (fun f => Law.nest (box f) H) ((fun y => (y.1.1, y.1.2, y.2)) <$> first.serve H s) A := by
  have code (f i) (x : Ask E L kem.CT) (u : Trace E L × τ × σ) : (fun y => (y.1, (y.2.1, y.2.2.1), y.2.2.2)) <$>
      Out.served F ora (Law.nest (box f) H) i x u = Law.nest (Out.served F ora (box f) i) H x ((u.1, u.2.1), u.2.2) := by
    cases x <;> simp only [Out.served, Law.nest, Text.serve_map, kept, map_twice]
    rfl
  have host (x : Move (scheme F)) (w : Players F × (τ × σ) × Flags L) : (fun y => (y.1, (y.2.1, y.2.2.1.1, y.2.2.2), y.2.2.1.2)) <$>
      flagging F C ora (fun f => Law.nest (box f) H) x w =
      Law.nest (flagging F C ora box) H x ((w.1, w.2.1.1, w.2.2), w.2.1.2) := by
    rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
    · simp only [flagging, Law.nest, Text.serve_map, kept, map_twice]
    · simp only [flagging, Law.nest]
      split_ifs; swap; rfl
      have := serve_onto (fun u : Trace E L × τ × σ => ((u.1, u.2.1), u.2.2)) (code w.2.2 i) ((w.1.core i).step n x) (w.1.trace, w.2.1)
      rw [Law.serve_serve] at this
      have := congrArg ((fun y => ((some (y.1.1, notes w.1.log.pub.1.pk y.1.1) : (Move.step i n x).Reply),
        (after F w.1 i n x y.1 y.2.1.1, y.2.1.2, w.2.2.after C (w.1.core i) n x y.1), y.2.2)) <$> ·) this
      simp only [map_twice] at this
      simp only [stepping, Text.serve_map, map_twice]
      exact this
    · rfl
    · exact x.elim
  have host' (x : Move (scheme F)) (w : (Players F × (τ × σ) × Flags L) × List (Entry L)) :
      (fun y => (y.1, ((y.2.1.1, y.2.1.2.1.1, y.2.1.2.2), y.2.2), y.2.1.2.1.2)) <$>
      noted F (·.1) (flagging F C ora fun f => Law.nest (box f) H) x w =
      Law.nest (noted F (·.1) (flagging F C ora box)) H x (((w.1.1, w.1.2.1.1, w.1.2.2), w.2), w.1.2.1.2) := by
    have := congrArg ((fun y => (y.1, (y.2.1, entries F w.1.1.core x y.1 ++ w.2), y.2.2)) <$> ·) (host x w.1)
    simp only [noted, Law.nest, Text.serve_map, map_twice] at this ⊢
    exact this
  simp only [marked, Out.opening, serve_then, then_assoc, map_then, then_map]
  refine congrArg _ (funext fun k => ?_)
  rw [Text.serve_via, serve_kept (r := fun z => ora (.inl z)) fun z => kept .., map_then]
  refine congrArg _ (funext fun d => ?_)
  have := serve_onto (fun w : (Players F × (τ × σ) × Flags L) × List (Entry L) => (((w.1.1, w.1.2.1.1, w.1.2.2), w.2), w.1.2.1.2)) host'
    (A (begun F C k.1.1 d).1) (((begun F C k.1.1 d).2, (k.1.2, k.2), ⟨[], [], []⟩), [])
  rw [Law.serve_serve] at this
  have := congrArg ((fun y => ((y.1, y.2.1), y.2.2)) <$> ·) this
  simp only [map_twice] at this
  exact (id_map _).symm.trans this.symm
end
/-- The layers are the flat game. -/
theorem chain_chance (fin : Final F) (B : Game (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) Bool) (A : Adversary F) :
    Game.chance ((noting F C fin).comp B) A = (lazy (laws Oracles.dist B.ν) (marked F C cell (fun _ x t => boxed (B.host x t))
      (boxed (B.first ())) A >>= fun r => (fin r.1 r.2.1.1 r.2.2).via cell >>= fun a => boxed (B.last a r.2.1.2.1)) (fun _ => none) true).toReal := by
  refine congrArg (fun p : PMF Bool => (p true).toReal) ((fixed_aside ..).trans (congrArg (lazy _ · _) ?_))
  have e : raise (marked F C near (fun _ x t => right (B.host x t)) (right (B.first ())) A >>= fun r =>
      (fin r.1 r.2.1.1 r.2.2).via near >>= fun a => right (B.last a r.2.1.2.1)) = marked F C cell (fun _ x t => boxed (B.host x t))
      (boxed (B.first ())) A >>= fun r => (fin r.1 r.2.1.1 r.2.2).via cell >>= fun a => boxed (B.last a r.2.1.2.1) := by
    simp only [raise, Hop.via_bind, marked_via, via_twice]
    rfl
  have first : ((noting F C fin).comp B).first () = (fun y => (y.1, (y.2.1, []), y.2.2)) <$> Out.opening F C near (right (B.first ())) := by
    rw [← chain_first F C (fun _ _ => pure false) B]
    show right _ >>= _ = _ <$> (right _ >>= _)
    erw [then_map]
    exact congrArg _ (funext fun k => ((congrArg _ (Text.serve_map ..)).trans (map_twice ..)).trans (by erw [map_twice]; rfl))
  have host (x) (w : (Players F × B.σ × Flags L) × List (Entry L)) : (fun r => (r.1, (r.2.1.1, r.2.2), r.2.1.2.1)) <$>
      noted F (·.1) (flagging F C near fun _ x t => right (B.host x t)) x w = ((noting F C fin).comp B).host x ((w.1.1, w.2), w.1.2.1) := by
    have a : (fun r => (r.1, r.2.1, r.2.2.1)) <$> flagging F C near (fun _ x t => right (B.host x t)) x w.1 =
        Out.hosting F near (fun x t => right (B.host x t)) x (w.1.1, w.1.2.1) := by
      rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
      · exact map_twice ..
      · simp only [flagging, Out.hosting]
        split_ifs; exacts [map_twice .., rfl]
      · rfl
      · exact x.elim
    replace a := a.trans (chain_host F C (fun _ _ => pure false) B x (w.1.1, w.1.2.1)).symm
    have := congrArg ((fun y => (y.1, (y.2.1, entries F w.1.1.core x y.1 ++ w.2), y.2.2)) <$> ·) a
    rw [map_twice] at this
    refine (map_twice ..).trans (this.trans ?_)
    exact (map_twice ..).trans (Eq.symm ((congrArg _ (Text.serve_map ..)).trans ((map_twice ..).trans rfl)))
  have last (f w) : ((noting F C fin).comp B).last f w = (fin f w.1.1 w.1.2).via near >>= fun a => right (B.last a w.2) := by
    show ((fin f w.1.1 w.1.2).via _).serve _ w.2 >>= _ = _
    erw [inner_near, map_then]
    rfl
  rw [← e, first, marked, then_assoc]
  erw [map_then]
  refine congrArg raise (congrArg _ (funext fun y => ?_))
  have := serve_onto (fun w : (Players F × B.σ × Flags L) × List (Entry L) => ((w.1.1, w.2), w.1.2.1)) host (A y.1) ((y.2.1, y.2.2, ⟨[], [], []⟩), [])
  erw [← this, map_then]
  exact congrArg _ (funext fun r => last ..)
def judged (fin : Final F) (r : Forgery (types L kem.EK) × (Players F × Out.Lasting L kem × Flags L) × List (Entry L)) :
    Prog (Oracles ⊕ Z) (Joint V) Bool := (sound · r.2.1.2.1.2) <$> (fin r.1 r.2.1.1 r.2.2).via cell
theorem named_chance (fin : Final F) (n : ℕ) (A : Adversary F) : Game.chance ((noting F C fin).comp (named F C n sound)) A =
    (lazy Cells.law (marked F C cell (fun _ => keeping F C n) (starting C 6) A >>= judged F fin) (fun _ => none) true).toReal := by
  have host : (fun x t => boxed ((named F C n sound).host x t)) = keeping F C n := funext fun x => funext fun t =>
    (boxed_eq _).trans ((Hop.via_map ..).trans (congrArg _ ((vault_via ..).trans (congrArg
      (fun u => vault F C 6 (1 ≤ n) (means t.1 u) x t.2) (funext fun _ => funext fun _ => funext fun _ => hidden_via ..)))))
  have first : boxed ((named F C n sound).first ()) = starting C 6 :=
    (boxed_eq _).trans ((Hop.via_map ..).trans (congrArg _ (closed_via ..)))
  rw [chain_chance, host, first]
  exact congrArg (fun p => (lazy Cells.law (_ >>= p) (fun _ => none) true).toReal) (funext fun r =>
    congrArg (((fin r.1 r.2.1.1 r.2.2).via cell) >>= ·) (funext fun a => (boxed_eq _).trans (Hop.via_pure ..)))
/-- A change of the cells of the stores. -/
theorem routed {ρ : (y : Oracles ⊕ Z) → Prog (Oracles ⊕ Z') (Joint V') (Joint V y)} (ora : ∀ z, ρ (.inl z) = cell z) (fin : Final F)
    {box : Flags L → Box L kem.CT (Joint V) (Out.Lasting L kem)} {box'} (e : ∀ f x t, (box f x t).via ρ = box' f x t) (A : Adversary F) :
    (marked F C cell box (starting C 6) A >>= judged F fin).via ρ = marked F C cell box' (starting C 6) A >>= judged F fin := by
  have e₁ : (fun z => (cell z : Prog _ (Joint V) _).via ρ) = cell := funext fun z => (via_call ..).trans (ora z)
  have e₄ : (starting C 6 : Prog _ (Joint V) _).via ρ = starting (kem := kem) C 6 := (Hop.via_map ..).trans (congrArg _ (closed_via ..))
  rw [Hop.via_bind, marked_via, e₁, e₄, funext fun f => funext fun x => funext (e f x)]
  exact congrArg _ (funext fun r => by rw [judged, judged, Hop.via_map, via_twice, e₁])
/-- The run with a log of some cells. -/
theorem logged_run {κ : Type} (key : Oracles ⊕ Z → Option κ) (none : ∀ z, key (.inl z) = none) (fin : Final F)
    (box : Flags L → Box L kem.CT (Joint V) (Out.Lasting L kem)) (A : Adversary F) :
    let p := marked F C cell (fun f => Law.nest (box f) (note key)) ((fun y => (y.1.1, y.1.2, y.2)) <$> (starting C 6).serve (note key) []) A
    let j (r : _ × (Players F × (Out.Lasting L kem × List κ) × Flags L) × List (Entry L)) : Prog _ (Joint V) Bool :=
      judged F fin (r.1, (r.2.1.1, r.2.1.2.1.1, r.2.1.2.2), r.2.2)
    marked F C cell box (starting C 6) A >>= judged F fin = p >>= j ∧
      (marked F C cell box (starting C 6) A >>= judged F fin).serve (note key) [] = p >>= fun r => (·, r.2.1.2.1.2) <$> j r := by
  intro p j
  have kept (z : Oracles) (l) : (cell z : Prog _ (Joint V) _).serve (note key) l = (·, l) <$> cell z := by
    show Prog.ask _ _ = Prog.ask _ _
    simp only [none]; rfl
  have noted := marked_serve F C cell box (starting C 6) (note key) kept [] A
  have last (r l) : (judged F fin r : Prog _ (Joint V) _).serve (note key) l = (·, l) <$> judged F fin r := by
    rw [judged, Text.serve_map, Text.serve_via, serve_kept (r := cell) fun z => kept z l, map_twice, map_twice]
  constructor
  · conv_lhs => rw [← fst_note key (marked F C cell box (starting C 6) A) []]
    rw [noted, map_twice, map_then]
  · rw [serve_then, noted, map_then]
    simp only [last]
    rfl
end Graupel.Reshare.Release
