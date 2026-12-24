import Flurry.Proof.HideLogs
import Flurry.Proof.HideHidden
import Flurry.Proof.MaskHost
import Common.Prog
import Common.Oracle
import Common.Tools.Prog
import Common.Basic
import Common.OracleGames.Proof.Move
import Common.MLDSA
import Common.OracleGames.Statement.Hide
import Common.OracleGames.Proof.Law
import Common.Tools.Mean
import Common.Dist
/-! # The two worlds of the host of pair keys, as the game on the functions of pairs read through a map of points -/
noncomputable section
open Common
namespace Flurry.PairHide
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q Z Z' α : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

/-- The answers a below a program that also makes side calls. -/
def under (a : (x : Q) → Prog Z' V' (R x)) : (c : Q ⊕ Z) → Prog (Z' ⊕ Z) (Two V' V) (Two R V c)
  | .inl x => (a x).via fun z => call (Sum.inl z)
  | .inr z => call (Sum.inr z)
theorem serve_under (ν : (z : Z) → PMF (V z)) (a : (x : Q) → Prog Z' V' (R x)) (q : Prog (Q ⊕ Z) (Two R V) α) (T) :
    (q.serve (keeps ν) T).via a = (q.via (under a)).serve (keeps ν) T := by
  induction q generalizing T with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b T)
  | ask c k ih =>
    have e : (keeps ν c T).via a = (under a c).serve (keeps ν) T := by
      cases c with
      | inl x =>
        show ((·, T) <$> call x).via a = ((a x).via _).serve _ T
        rw [via_map, via_call]
        generalize a x = p
        induction p with
        | ret a => rfl
        | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
        | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
      | inr z =>
        refine Eq.trans ?_ (serve_call (keeps (V := V') ν) (.inr z) T).symm
        show (keeps (V := R) ν (.inr z) T).via a = keeps (V := V') ν (.inr z) T
        simp only [keeps]; cases T z <;> rfl
    show (keeps ν c T >>= fun r => (k r.1).serve (keeps ν) r.2).via a = (under a c >>= fun r => (k r).via (under a)).serve _ T
    rw [via_bind, serve_seq, e]; exact congrArg _ (funext fun r => ih r.1 r.2)
abbrev Big (G : Setting) := Two (Own.Ans (G := G)) (Plain G)
abbrev bigLaw (G : Setting) : (z : Own G ⊕ (Bytes ⊕ Own G)) → PMF (Big G z) := laws Own.law plainLaw
theorem lazy_under (a : (x : Q) → Prog (Own G) Own.Ans (R x)) (q : Prog (Q ⊕ (Bytes ⊕ Own G)) (Two R (Plain G)) α) :
    lazy Own.law ((aside plainLaw q).via a) (fun _ => none) = lazy (bigLaw G) (q.via (under a)) fun _ => none := by
  rw [aside, via_map, serve_under]
  refine (Common.moved _ _ _ _ _ _ _ _ _ _).trans ?_
  congr 1; funext c; cases c <;> rfl

/-- A point below, and the map of its values. -/
abbrev Spot (G : Setting) (Y : Type) := (z : Own G ⊕ (Bytes ⊕ Own G)) × (Big G z → Y)
def pairSpot (o : Option (Party G × Party G)) (p : PairKey) (x : Paired G) : Spot G x.Ans :=
  o.elim ⟨.inl (.g (.pair p x)), id⟩ fun ij => ⟨.inl (.hidden ij.1 ij.2 x), id⟩
/-- Where a call lands in world b on the keys s. If sent fails, the functions of pairs stay aside. -/
def spot (sent b : Bool) (s : Keys G) : (z : Bytes ⊕ Own G) → Spot G (Plain G z)
  | .inl y => ⟨.inr (.inl y), id⟩
  | .inr (.g (.pair p x)) => pairSpot (if b then hitAt s p x else none) p x
  | .inr (.hidden i j x) => if sent then ⟨.inl (.hidden i j x), id⟩ else ⟨.inr (.inr (.hidden i j x)), id⟩
  | .inr (.g x) => ⟨.inr (.inr (.g x)), id⟩
  | .inr (.pad st d) => ⟨.inr (.inr (.pad st d)), id⟩
def go (sent b : Bool) (s : Keys G) (z : Bytes ⊕ Own G) : Prog _ (Big G) (Plain G z) :=
  (spot sent b s z).2 <$> call (spot sent b s z).1
theorem route_go (b : Bool) (s : Keys G) (z : Bytes ⊕ Own G) : (route z).via (under (ans b s)) = go true b s z := by
  rcases z with y | x | _ | _
  · rfl
  · cases x with
    | pair p x =>
      refine (via_call _ _).trans ?_
      show (host.read b s (p, x)).via _ = (pairSpot (if b then hitAt s p x else none) p x).2 <$>
        call (pairSpot (if b then hitAt s p x else none) p x).1
      cases b with
      | false => rfl
      | true =>
        simp only [host, if_true]
        cases hitAt s p x <;> rfl
    | _ => rfl
  · rfl
  · rfl
theorem spot_law (sent b : Bool) (s : Keys G) (z : Bytes ⊕ Own G) :
    (bigLaw G (spot sent b s z).1).map (spot sent b s z).2 = plainLaw z := by
  rcases z with y | x | _ | _
  · exact PMF.map_id _
  · cases x with
    | pair p x =>
      show (bigLaw G (pairSpot (if b then hitAt s p x else none) p x).1).map
        (pairSpot (if b then hitAt s p x else none) p x).2 = _
      cases (if b then hitAt s p x else none) <;> exact PMF.map_id _
    | _ => exact PMF.map_id _
  · exact PMF.map_id _
  · cases sent <;> exact PMF.map_id _
theorem hit_key {s : Keys G} {p : PairKey} {x : Paired G} {ij : Party G × Party G} (h : hitAt s p x = some ij) :
    s ij.1 ij.2 = p := by
  cases x <;> simp only [hitAt] at h <;> split_ifs at h with e <;> cases h
  exacts [e, e, e, e, e]
/-- In world false, and in world true with the functions of pairs aside, no two calls land on one point. -/
theorem spot_inj (b : Bool) (s : Keys G) : Injective fun z => (spot (!b) b s z).1 := by
  refine LeftInverse.injective (g := fun
    | .inl (.hidden i j x) => if b then .inr (.g (.pair (s i j) x)) else .inr (.hidden i j x)
    | .inl z => .inr z | .inr z => z) fun z => ?_
  rcases z with y | x | _ | _
  · rfl
  · cases x with
    | pair p x =>
      cases b with
      | false => rfl
      | true =>
        simp only [spot, if_true]
        cases e : hitAt s p x with
        | none => rfl
        | some ij => simp only [pairSpot, Option.elim, hit_key e]
    | _ => rfl
  · rfl
  · cases b <;> rfl
theorem lazy_go (b : Bool) (s : Keys G) (p : Prog (Bytes ⊕ Own G) (Plain G) α) :
    lazy (bigLaw G) (p.via (go (!b) b s)) (fun _ => none) = lazy plainLaw p fun _ => none :=
  Factored.lazy_renamed_on _ _ (fun _ => false) (fun _ _ _ _ e => spot_inj b s e) (fun z _ => spot_law _ _ s z) p _ _
    (Factored.calls_false p) fun _ _ => rfl
/-- The oracles that a program reads through the map. -/
def pulled (sent b : Bool) (s : Keys G) (g : (z : Own G ⊕ (Bytes ⊕ Own G)) → Big G z) (z : Bytes ⊕ Own G) : Plain G z :=
  (spot sent b s z).2 (g (spot sent b s z).1)
theorem fixed_go (sent b : Bool) (s : Keys G) (g) (p : Prog (Bytes ⊕ Own G) (Plain G) α) :
    Common.fixed g (p.via (go sent b s)) = Common.fixed (pulled sent b s g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem lazy_decide {ν : (z : Z) → PMF (V z)} (p : Prog Z V Prop) (T) :
    lazy ν ((fun a : Prop => decide a) <$> p) T true = lazy ν p T True := by
  rw [lazy_map, ← mean_ind_eq, mean_map, ← mean_ind_true]
  exact congrArg _ (funext fun a => by simp)
end Flurry.PairHide
