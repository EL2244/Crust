import Refine.Freshet.Proof.Game.Joint
/-! # The forger's game on the model's oracles -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function MeasureTheory
open Refine.RangeKeys.Spec (cut pack zeros)
open Refine.RangeKeys (Wide)
open Refine.Nilas.Code (value sigOf Hashed)
open _root_.Freshet
open scoped ENNReal
variable [Lock] {Y : Setting}
variable {α β : Type}

/-! ## The code of the game with H below and a private table for G -/
def toTwo : (z : Views.Point Y.St) → Prog (Bytes ⊕ Views.GIn Y.St) (Two (fun _ => Out) Views.GIn.Ans) z.Ans
  | .h b => call (R := Two (fun _ => Out) Views.GIn.Ans) (.inl b)
  | .g z => call (R := Two (fun _ => Out) Views.GIn.Ans) (.inr z)
abbrev GTab (Y : Setting) := Tab (Views.GIn.Ans (St := Y.St))
def down (o : Views.O Y.St α) (T : GTab Y) : P (α × GTab Y) := (o.via toTwo).serve (keeps Views.GIn.law) T
theorem down_bind (o : Views.O Y.St α) (f : α → Views.O Y.St β) (T) :
    down (o >>= f) T = down o T >>= fun r => down (f r.1) r.2 := by
  simp only [down, Common.via_bind, serve_seq]
theorem down_map (o : Views.O Y.St α) (f : α → β) (T) : down (f <$> o) T = (fun r => (f r.1, r.2)) <$> down o T := by
  simp only [down, Common.via_map, serve_map]
theorem down_sample (p : PMF α) (T) : down (sample p : Views.O Y.St α) T = (·, T) <$> sample p := rfl
theorem down_hash (p : P α) (T) : down (onH p : Views.O Y.St α) T = (·, T) <$> p := by
  unfold onH
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [Common.via_bind, Common.via_sample, down_bind, down_sample, bind_map_left, ih, _root_.map_bind]
  | hc x k ih =>
    have : down (Views.hashH x : Views.O Y.St Out) T = (·, T) <$> call x := rfl
    simp only [Common.via_bind, Common.via_call, down_bind, this, bind_map_left, ih, _root_.map_bind]
def spot : Views.Point Y.St → Bytes ⊕ Views.GIn Y.St | .h x => .inl x | .g z => .inr z
def spotted : (z : Views.Point Y.St) → Two (fun _ => Out) Views.GIn.Ans (spot z) → z.Ans | .h _, v | .g _, v => v
theorem lazy_down (o : Views.O Y.St α) :
    lazy (fun _ => unif Out) (Prod.fst <$> down o fun _ => none) (fun _ => none) = lazy Views.Point.law o fun _ => none := by
  rw [down, moved, ← lazy_renamed (e := spot) (m := spotted)
    (ν' := fun | .inl _ => unif Out | .inr z => Views.GIn.law z) (T' := fun _ => none) ?_ ?_ o (fun _ => none) fun _ => rfl]
  · have : o.via toTwo = renamed spot spotted o := by
      rw [renamed, show (fun z (_ : Unit) => (fun v => (spotted z v, ())) <$> call (spot z)) =
        fun z s => (·, s) <$> toTwo (Y := Y) z from funext fun z => by cases z <;> rfl, serve_still]
      simp only [Functor.map_map, id_map']
    rw [this]; congr 1 <;> (funext c; rcases c with c | c <;> rfl)
  · intro x y h; cases x <;> cases y <;> simp_all [spot]
  · intro z; cases z <;> exact PMF.map_id _

/-! ## The game of forgery on the model's oracles -/
abbrev Log := List (Bytes × Option Bytes)
/-- The model's steps and the signers, with a log of what party i signs under the key sk. -/
def logged (i : Party Y) (sk : Y.K.SK) (a : Rho × Mat) (k : Pairs Y) : (c : Views.Move Y.St ⊕ Party Y × Bytes) →
    Views.State Y.St × Log → Views.O Y.St (Two Views.Move.Reply (fun _ => Option Bytes) c × Views.State Y.St × Log)
  | .inl y, u => (fun r => (r.1, r.2, u.2)) <$> Views.step Y.St a y u.1
  | .inr (j, b), u => if j = i then (fun σ => (σ, u.1, (b, σ) :: u.2)) <$> onH (Y.K.sign sk b)
      else (·, u) <$> onH (Y.K.sign (k j).2 b)
def eufGame (base : Oracles) (A : Adversary Y) (i : Party Y) : Views.O Y.St Prop := do
  let k₀ ← onH Y.K.keygen
  let a ← sample (unif (Rho × Mat))
  let k ← each Y.s.n fun _ => onH Y.K.keygen
  let r ← (run base a (update (fun j => (k j).1) i k₀.1) A).serve (logged i k₀.2 a k) (.empty, [])
  let f := (r.1.2.forged.map (·.2)).getD ([], [])
  (· ∧ f.1 ∉ r.2.2.map Prod.fst) <$> onH (Y.K.verify k₀.1 f.1 f.2)

def toForging : (z : Views.Point Y.St) → Forging Y z.Ans
  | .h b => (call (Sum.inl (Sum.inl b)) : Forging Y _)
  | .g z => (call (Sum.inr z) : Forging Y _)
section
variable (sk : Y.K.SK)
/-- A forger's code, with its private table and the signing oracle. -/
def twice (p : Forging Y α) (T : GTab Y) (log : Log) : P ((α × GTab Y) × Log) :=
  (p.serve (keeps Views.GIn.law) T).serve (Y.K.scheme.oracle sk) log
theorem twice_bind (p : Forging Y α) (f : α → Forging Y β) (T log) :
    twice sk (p >>= f) T log = twice sk p T log >>= fun r => twice sk (f r.1.1) r.1.2 r.2 := by
  simp only [twice, serve_seq]
theorem twice_map (p : Forging Y α) (f : α → β) (T log) :
    twice sk (f <$> p) T log = (fun r => ((f r.1.1, r.1.2), r.2)) <$> twice sk p T log := by
  simp only [twice, serve_map]
theorem twice_sample (l : PMF α) (T log) : twice sk (sample l) T log = (fun b => ((b, T), log)) <$> sample l := rfl
theorem twice_code (o : Views.O Y.St α) (T log) : twice sk (o.via toForging) T log = (·, log) <$> down o T := by
  induction o using Prog.induction_do generalizing T with
  | hp a => rfl
  | hs β l k ih =>
    simp only [Common.via_bind, Common.via_sample, twice_bind, twice_sample, down_bind, down_sample, bind_map_left, ih,
      _root_.map_bind]
  | hc x k ih =>
    have : twice sk (toForging x) T log = (·, log) <$> down (call x) T := by
      cases x with
      | h x => rfl
      | g z => show Prog.serve _ (keeps _ _ T >>= _) _ = _ <$> (keeps _ _ T >>= _); simp only [keeps]; split <;> rfl
    simp only [Common.via_bind, Common.via_call, twice_bind, this, down_bind, bind_map_left, ih, _root_.map_bind]
theorem via_forging (p : P α) : (p.via fun b => (call (Sum.inl (Sum.inl b)) : Forging Y Out)) = (onH p).via toForging := by
  rw [onH, via_via]; rfl
/-- The handler of the forger. -/
def asking (i : Party Y) (a : Rho × Mat) (k : Pairs Y) : (c : Views.Move Y.St ⊕ Party Y × Bytes) → Views.State Y.St →
    Forging Y (Two Views.Move.Reply (fun _ => Option Bytes) c × Views.State Y.St)
  | .inl y, m => (Views.step Y.St a y m).via toForging
  | .inr (j, b), m => (·, m) <$> if j = i then (call (Sum.inl (Sum.inr b)) : Forging Y _) else (onH (Y.K.sign (k j).2 b)).via toForging
theorem twice_run (i : Party Y) (a : Rho × Mat) (k : Pairs Y) (p : Below Y α) (m T log) :
    twice sk (p.serve (asking i a k) m) T log =
      (fun r => (((r.1.1, r.1.2.1), r.2), r.1.2.2)) <$> down (p.serve (logged i sk a k) (m, log)) T := by
  induction p using Prog.induction_do generalizing m T log with
  | hp a => rfl
  | hs β l f ih =>
    simp only [twice_bind, twice_sample, serve_seq, serve_sample, down_bind, down_sample, bind_map_left, ih, _root_.map_bind]
  | hc x f ih =>
    have : twice sk (asking i a k x m) T log =
        (fun r => (((r.1.1, r.1.2.1), r.2), r.1.2.2)) <$> down (logged i sk a k x (m, log)) T := by
      rcases x with y | ⟨j, b⟩
      · simp only [asking, logged, twice_code, down_map, Functor.map_map]
      · simp only [asking, logged, twice_map]; split
        · rw [down_map, down_hash, Functor.map_map, Functor.map_map]
          show _ <$> (SigScheme.oracle Y.K.scheme sk (.inr b) log >>= _) = _
          simp only [SigScheme.oracle, bind_map_left, _root_.map_bind]; rfl
        · simp only [twice_code, down_map, Functor.map_map]
    simp only [twice_bind, this, serve_seq, serve_call, down_bind, bind_map_left, ih, _root_.map_bind]
end
theorem euf_eq (base : Oracles) (A : Adversary Y) (i : Party Y) : Y.K.scheme.euf World.rom.env (toForger base A i) =
    (lazy Views.Point.law (eufGame base A i) (fun _ => none) True).toReal := by
  rw [← lazy_down]
  refine congrArg (fun p : PMF Prop => (p True).toReal) ((Env.law_random ..).trans (congrArg (lazy _ · _) ?_))
  have run (k₀ : Bytes × Y.K.SK) : (toForger base A i k₀.1).serve (Y.K.scheme.oracle k₀.2) [] =
      (fun r => (r.1.1, r.2)) <$> twice k₀.2 (sample (unif (Rho × Mat)) >>= fun a =>
        (each Y.s.n fun _ => onH Y.K.keygen).via toForging >>= fun k =>
          (run base a (update (fun j => (k j).1) i k₀.1) A).serve (asking i a k) .empty >>= fun r =>
            pure ((r.1.2.forged.map (·.2)).getD ([], []))) (fun _ => none) [] := by
    refine (serve_map ..).trans (congrArg (fun p => _ <$> twice k₀.2 p _ _) ?_)
    simp only [via_each, via_forging]
    refine congrArg _ (funext fun a => congrArg _ (funext fun k => congrArg (· >>= _) (congrArg (Prog.serve · _ _) ?_)))
    funext c m
    rcases c with y | ⟨j, b⟩
    · exact congrArg (Prog.via · _) (funext fun z => by cases z <;> rfl)
    · rfl
  simp only [run, twice_bind, twice_sample, twice_code, twice_run, twice_map, eufGame, down_bind, down_hash, down_sample, down_map,
    bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc, Functor.map_map, bind_pure_comp]
/-- Without its log, the run is that of the reduction under the keys with k₀ at party i. -/
theorem logged_fst (i : Party Y) (a : Rho × Mat) (k : Pairs Y) (k₀ : Bytes × Y.K.SK) (p : Below Y α) (u) :
    (fun r => (r.1, r.2.1)) <$> p.serve (logged i k₀.2 a k) u = p.serve (under a (update k i k₀)) u.1 := by
  refine serve_abs Prod.fst (fun c u => ?_) p u
  rcases c with y | ⟨j, b⟩
  · simp only [logged, under, Functor.map_map, id_map']
  · simp only [logged, under]; split
    · rename_i e; subst e; simp only [Functor.map_map, update_self]
    · rename_i e; simp only [Functor.map_map, update_of_ne e]

end Refine.Freshet.Code
