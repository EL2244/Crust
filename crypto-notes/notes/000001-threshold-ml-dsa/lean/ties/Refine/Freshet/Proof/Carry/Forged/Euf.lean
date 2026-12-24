import Refine.Freshet.Proof.Carry.Joint
/-! # The forger's game on the model's oracles -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}
namespace Euf
variable {α β : Type}

/-! ## Code of the game with private tables -/
def toTwo (z : Point Y.G) : Prog (Bytes ⊕ Point Y.G) (Two (fun _ => Out) Point.Ans) z.Ans := call (R := Two (fun _ => Out) Point.Ans) (.inr z)
abbrev Tabs (Y : Setting) := Tab (Point.Ans (G := Y.G))
def down (o : Dealing.O Y.G α) (T : Tabs Y) : P (α × Tabs Y) := (o.via toTwo).serve (keeps Point.law) T
theorem down_bind (o : Dealing.O Y.G α) (f : α → Dealing.O Y.G β) (T) :
    down (o >>= f) T = down o T >>= fun r => down (f r.1) r.2 := by
  simp only [down, Common.via_bind, serve_seq]
theorem down_map (o : Dealing.O Y.G α) (f : α → β) (T) : down (f <$> o) T = (fun r => (f r.1, r.2)) <$> down o T := by
  simp only [down, Common.via_map, serve_map]
theorem down_sample (p : PMF α) (T) : down (sample p : Dealing.O Y.G α) T = (·, T) <$> sample p := rfl
theorem lazy_down (o : Dealing.O Y.G α) :
    lazy (fun _ => unif Out) (Prod.fst <$> down o fun _ => none) (fun _ => none) = lazy Point.law o fun _ => none := by
  rw [down, moved, ← lazy_renamed (V' := Two (fun _ : Bytes => Out) Point.Ans) (e := Sum.inr) (m := fun _ v => v)
    (ν' := fun | .inl _ => unif Out | .inr z => Point.law z) (T' := fun _ => none) Sum.inr_injective (fun _ => PMF.map_id _) o
    (fun _ => none) fun _ => rfl]
  have : o.via toTwo = renamed (V' := Two (fun _ : Bytes => Out) Point.Ans) Sum.inr (fun _ v => v) o := by
    rw [renamed]
    refine Eq.trans ?_ (congrArg _ (serve_still toTwo o ()).symm)
    simp only [Functor.map_map, id_map']
  rw [this]; congr 1 <;> (funext c; rcases c with c | c <;> rfl)

/-! ## The game of forgery on the model's oracles -/
abbrev Log := List (Bytes × Option Bytes)
/-- The model's host and the signers, with a log of what party i signs under the key sk. -/
def logged (i : Party Y) (sk : Y.SK) (a : Rho × Mat) (k : Pairs Y) : (c : Dealing.Move Y.G ⊕ Party Y × Bytes) →
    Dealing.State Y.G × Log → Dealing.O Y.G (Two Dealing.Move.Reply (fun _ => Bytes) c × Dealing.State Y.G × Log)
  | .inl y, u => (fun r => (r.1, r.2, u.2)) <$> beneath a k (.inl y) u.1
  | .inr (j, b), u => if j = i then (fun σ => (σ, u.1, (b, some σ) :: u.2)) <$> sample (Y.sign sk b)
      else (·, u) <$> sample (Y.sign (k j).2 b)
def game (E : Fin Y.G.D ↪ Party Y) (A : Adversary Y) (i : Party Y) : Dealing.O Y.G Prop := do
  let k₀ ← sample Y.keygen
  let a ← sample (unif (Rho × Mat))
  let k ← each Y.s.n fun _ => sample Y.keygen
  let r ← (finish a (update (fun j => (k j).1) i k₀.1) E A).serve (logged i k₀.2 a k) (.empty, [])
  let f := (r.1.2.forged.map (·.2)).getD ([], [])
  pure (Y.O.verify 65 k₀.1 f.1 f.2 = true ∧ f.1 ∉ r.2.2.map Prod.fst)

def toForging (z : Point Y.G) : Forging Y z.Ans := (call (Sum.inr z) : Forging Y _)
section
variable (sk : Y.SK)
/-- A forger's code, with its private tables and the signing oracle. -/
def twice (p : Forging Y α) (T : Tabs Y) (log : Log) : P ((α × Tabs Y) × Log) :=
  (p.serve (keeps Point.law) T).serve (Y.scheme.oracle sk) log
theorem twice_bind (p : Forging Y α) (f : α → Forging Y β) (T log) :
    twice sk (p >>= f) T log = twice sk p T log >>= fun r => twice sk (f r.1.1) r.1.2 r.2 := by
  simp only [twice, serve_seq]
theorem twice_map (p : Forging Y α) (f : α → β) (T log) :
    twice sk (f <$> p) T log = (fun r => ((f r.1.1, r.1.2), r.2)) <$> twice sk p T log := by
  simp only [twice, serve_map]
theorem twice_sample (l : PMF α) (T log) : twice sk (sample l) T log = (fun b => ((b, T), log)) <$> sample l := rfl
theorem twice_code (o : Dealing.O Y.G α) (T log) : twice sk (o.via toForging) T log = (·, log) <$> down o T := by
  induction o using Prog.induction_do generalizing T with
  | hp a => rfl
  | hs β l k ih =>
    simp only [Common.via_bind, Common.via_sample, twice_bind, twice_sample, down_bind, down_sample, bind_map_left, ih,
      _root_.map_bind]
  | hc x k ih =>
    have : twice sk (toForging x) T log = (·, log) <$> down (call x) T := by
      show Prog.serve _ (keeps _ _ T >>= _) _ = _ <$> (keeps _ _ T >>= _); simp only [keeps]; split <;> rfl
    simp only [Common.via_bind, Common.via_call, twice_bind, this, down_bind, bind_map_left, ih, _root_.map_bind]
/-- The handler of the forger. -/
def asking (i : Party Y) (a : Rho × Mat) (k : Pairs Y) : (c : Dealing.Move Y.G ⊕ Party Y × Bytes) → Dealing.State Y.G →
    Forging Y (Two Dealing.Move.Reply (fun _ => Bytes) c × Dealing.State Y.G)
  | .inl y, m => (beneath a k (.inl y) m).via toForging
  | .inr (j, b), m => (·, m) <$> if j = i then (·.getD []) <$> (call (Sum.inl (Sum.inr b)) : Forging Y (Option Bytes))
      else sample (Y.sign (k j).2 b)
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
      · simp only [asking, logged]; split <;> rfl
    simp only [twice_bind, this, serve_seq, serve_call, down_bind, bind_map_left, ih, _root_.map_bind]
end
theorem euf_eq (E) (A : Adversary Y) (i : Party Y) : Y.scheme.euf World.rom.env (toForger E A i) =
    (lazy Point.law (game E A i) (fun _ => none) True).toReal := by
  rw [← lazy_down]
  refine congrArg (fun p : PMF Prop => (p True).toReal) ((Env.law_random ..).trans (congrArg (lazy _ · _) ?_))
  have run (k₀ : Bytes × Y.SK) : (toForger E A i k₀.1).serve (Y.scheme.oracle k₀.2) [] =
      (fun r => (r.1.1, r.2)) <$> twice k₀.2 (sample (unif (Rho × Mat)) >>= fun a =>
        (each Y.s.n fun _ => (sample Y.keygen : Dealing.O Y.G _)).via toForging >>= fun k =>
          (finish a (update (fun j => (k j).1) i k₀.1) E A).serve (asking i a k) .empty >>= fun r =>
            pure ((r.1.2.forged.map (·.2)).getD ([], []))) (fun _ => none) [] := by
    refine (serve_map ..).trans (congrArg (fun p => _ <$> twice k₀.2 p _ _) ?_)
    simp only [via_each, Common.via_sample]
    refine congrArg _ (funext fun a => congrArg _ (funext fun k => congrArg (· >>= _) (congrArg (Prog.serve · _ _) ?_)))
    funext c m
    rcases c with y | ⟨j, b⟩
    · rw [asking, beneath, via_via]
      exact congrArg (Prog.via · _) (funext fun z => by cases z <;> rfl)
    · rfl
  simp only [run, twice_bind, twice_sample, twice_code, twice_run, twice_map, game, down_bind, down_sample, down_map,
    bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Functor.map_map, bind_pure_comp, map_pure]
/-- Without its log, the run is that of the reduction under the keys with k₀ at party i. -/
theorem logged_fst (i : Party Y) (a : Rho × Mat) (k : Pairs Y) (k₀ : Bytes × Y.SK) (p : Below Y α) (u) :
    (fun r => (r.1, r.2.1)) <$> p.serve (logged i k₀.2 a k) u = p.serve (beneath a (update k i k₀)) u.1 := by
  refine serve_abs Prod.fst (fun c u => ?_) p u
  rcases c with y | ⟨j, b⟩
  · simp only [logged, beneath, Functor.map_map, id_map']
  · simp only [logged, beneath]; split
    · rename_i e; subst e; simp only [Functor.map_map, update_self]
    · rename_i e; simp only [Functor.map_map, update_of_ne e]

end Euf
end Refine.Freshet.Whole
