import Gyre.Records.Late.Proof.StepNode
import Gyre.Late.Proof.Eval
/-! # Honest code on fixed tables, in the late game and in the shadow of the translator -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open Gyre.Late (run via_const serve_const)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} (F : Format κ) {Q σ α : Type} {R : Q → Type}

/-- The digest of a datum on the table. -/
def digest (T : (x : In κ) → x.Out) (a : Datum κ) : κ.Digest := run (fun n => T (.hash n)) default (F.code a)
/-- Data and reads answered by the table, with the list kept, and calls of the layer below passed on. -/
def resolveT (T : (x : In κ) → x.Out) : (x : Q ⊕ Datum κ ⊕ In κ) → List (Entry κ) →
    Prog Q R (Two R (Two (fun _ => κ.Digest) In.Out) x × List (Entry κ))
  | .inl a, l => (·, l) <$> call a
  | .inr (.inl a), l => pure (digest F T a, .datum a (digest F T a) :: l)
  | .inr (.inr x), l => pure (T x, if x matches .pad .. then l else .read x (T x) :: l)

variable {F}
@[simp] theorem resolveT_datum (T : (x : In κ) → x.Out) (a : Datum κ) (l : List (Entry κ)) :
    resolveT (Q := Q) (R := R) F T (.inr (.inl a)) l = pure (digest F T a, .datum a (digest F T a) :: l) := rfl
@[simp] theorem resolveT_read (T : (x : In κ) → x.Out) (x : In κ) (l : List (Entry κ)) :
    resolveT (Q := Q) (R := R) F T (.inr (.inr x)) l = pure (T x, if x matches .pad .. then l else .read x (T x) :: l) := rfl
theorem serve_resolve (hF : ∀ a, NoDraw (F.code a)) (T : (x : In κ) → x.Out) (c : Act κ Q R α) (l : List (Entry κ)) :
    (c.serve (resolve F) l).via (fun | .inl a => call a | .inr y => pure (T y)) = c.serve (resolveT F T) l := by
  rw [via_serve]
  congr 1
  funext x l
  rcases x with a | a | y
  · simp [resolve, resolveT]
  · simp only [resolve, resolveT, via_map, via_via, below, via_call]
    rw [via_const _ default (hF a)]; rfl
  · simp only [resolve, resolveT, below, via_map, via_call]
    cases y <;> rfl

theorem hostL_eq (hF : ∀ a, NoDraw (F.code a)) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (T : (x : In κ) → x.Out)
    (hook : Hook κ Q R σ) (ω : Draws κ) (mv : Move κ) (s : State κ × σ) :
    hostL F Γ H E T hook ω (.inr mv) s = (fun (y, l) => ((y.1, (y.2.1.procs[mv.proc s.1]?).map fun x =>
      (x.toFace, kind (place Γ H E y.2.1 x).1, (place Γ H E y.2.1 x).2)), { y.2.1 with log := l }, y.2.2)) <$>
      (drive F Γ H E hook ω mv s.1 s.2).serve (resolveT F T) s.1.log := by
  unfold hostL answer
  rw [via_map]
  exact congrArg _ (serve_resolve hF T _ _)
section Shadow
variable (F) (ρ : Record κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- The table that the shadow reads: pads are zero. -/
def table0 (g : Tables κ) : (x : In κ) → x.Out
  | .pad .. => (0 : Fq)
  | x => table ρ F Γ H E g x
variable {F} {ρ Γ H E}
theorem read_ofFn (r : Ext Fq) : Ext.read (nth fun i : Fin 16 => (List.ofFn r).getD i 0) 0 = r := by
  funext k; simp only [Ext.read, nth, List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp

theorem shadow_serve {Q' τ : Type} {R' : Q' → Type} (hF : ∀ a, NoDraw (F.code a)) (g : Tables κ)
    (VF : (x : Reshare.Move p ⊕ In κ) → Outer κ (Two (fun _ => List Fq) In.Out x))
    (hV1 : ∀ mv, VF (.inl mv) = move mv) (hV2 : ∀ y, VF (.inr y) = fetch ρ F Γ H E true y)
    (K : (x : Reshare.Move p ⊕ In κ) → τ → Prog Q' R' (Two (fun _ => List Fq) In.Out x × τ))
    (hK1 : ∀ y t, K (.inr y) t = pure (g.2 y, t)) (hK2 : ∀ y t, K (.inl (.hash y)) t = pure (List.ofFn (g.1 (.inl y)), t))
    (c : Act κ (Reshare.Move p) (fun _ => List Fq) α) (l : List (Entry κ)) (t : τ) :
    ((c.serve (resolve F) l).via VF).serve K t =
      (c.serve (resolveT F (table0 F ρ Γ H E g)) l).serve (fun mv t => K (.inl mv) t) t := by
  rw [serve_via, serve_serve_pair, serve_serve_pair]
  congr 2
  funext x u
  rcases x with a | a | y
  · simp [resolve, resolveT, move, hV1]
  · simp only [resolve, resolveT, serve_map, serve_via, below, serve_call, hV2, fetch, own, hK1]
    rw [serve_const (fun n => g.2 (.hash n)) default (hF a)]
    simp [digest, table0, table]
  · cases y with
    | challenge a =>
      simp only [resolve, resolveT, serve_map, serve_call, below, hV2, fetch]
      cases hr : routeG ρ a with
      | none => simp [own, hK1, table0, table, hr]
      | some y =>
        simp only [serve_map, serve_call, hr, Option.elim, move, hK2, map_pure, table0, table]
        rw [read_ofFn]
        rfl
    | pad k sid d u' i l' => simp [resolve, resolveT, below, hV2, fetch, table0]
    | hash n => simp [resolve, resolveT, below, hV2, fetch, own, hK1, table0, table]
    | kappa k sid i l' => simp [resolve, resolveT, below, hV2, fetch, own, hK1, table0, table]
    | stream k sid i l' => simp [resolve, resolveT, below, hV2, fetch, own, hK1, table0, table]
/-- The shadow of a move, served by a host whose reads of tables keep its state. -/
theorem shadow_move {Q' τ : Type} {R' : Q' → Type} (hF : ∀ a, NoDraw (F.code a)) (g : Tables κ) (ν : Fin p.procs → κ.Digest)
    (K : (x : Reshare.Move p ⊕ In κ) → τ → Prog Q' R' (Two (fun _ => List Fq) In.Out x × τ))
    (hK1 : ∀ y t, K (.inr y) t = pure (g.2 y, t)) (hK2 : ∀ y t, K (.inl (.hash y)) t = pure (List.ofFn (g.1 (.inl y)), t))
    (mv : Move κ) (sb : State κ) (t : τ) :
    (shadow ρ F Γ H E ν (.inr mv) sb).serve K t = (fun r => (((r.1.1.1, (r.1.1.2.1.procs[mv.proc sb]?).map fun x =>
      (x.toFace, kind (place Γ H E r.1.1.2.1 x).1, (place Γ H E r.1.1.2.1 x).2)), { r.1.1.2.1 with log := r.1.2 }.blank), r.2)) <$>
      ((drive F Γ H E (fun _ s _ _ _ _ _ _ => (·, ()) <$> call (.release (mv.proc s))) (0, ν) mv sb ()).serve
        (resolveT F (table0 F ρ Γ H E g)) sb.log).serve (fun m t => K (.inl m) t) t := by
  unfold shadow answer
  simp only [via_map, serve_map, Sum.isRight_inr, Functor.map_map]
  rw [shadow_serve hF g _ (by intro; rfl) (by intro; rfl) K hK1 hK2]
end Shadow
end Gyre.Records.Late
