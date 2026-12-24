import Refine.Freshet.Statement.Prepare.Bounds
import Common.Tools.Coupled
import Common.Tools.Calls
import Common.Tools.Same
import Common.Tools.OracleTable
import Common.OracleGames.Main
import Common.Hops.Proof.LawVia
import Freshet.Dealing.Proof.VouchBase
/-! # The run of the reduction in the model's game -/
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

/-! ## Programs over a fixed table -/
namespace Fix
variable {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z)
theorem bind (p : Prog Z V α) (f : α → Prog Z V β) :
    Common.fixed g (p >>= f) = (Common.fixed g p).bind fun a => Common.fixed g (f a) := Hop.fixed_bind g p f
theorem map (f : α → β) (p : Prog Z V α) : Common.fixed g (f <$> p) = (Common.fixed g p).map f := Hop.fixed_map g f p
theorem pure (a : α) : Common.fixed g (Pure.pure a : Prog Z V α) = PMF.pure a := rfl
theorem sample (l : PMF α) : Common.fixed g (Common.sample l : Prog Z V α) = l := PMF.bind_pure l
theorem call (z : Z) : Common.fixed g (Common.call z : Prog Z V (V z)) = PMF.pure (g z) := rfl
theorem each {n : ℕ} (f : Fin n → Prog Z V α) : Common.fixed g (Common.each n f) = Common.each n fun i => Common.fixed g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, bind, ih, pure]; rfl
variable {g}
/-- A step with one outcome. -/
theorem «then» {p : Prog Z V α} {x : α} (h : Common.fixed g p = PMF.pure x) (f : α → Prog Z V β) :
    Common.fixed g (p >>= f) = Common.fixed g (f x) := by rw [bind, h, PMF.pure_bind]
theorem each_pure {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α} (h : ∀ i, Common.fixed g (f i) = PMF.pure (v i)) :
    Common.fixed g (Common.each n f) = PMF.pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, «then» (h 0), «then» (ih fun i => h i.succ)]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
end Fix
variable [Lock] {Y : Setting}

/-- The model's host with its tokens, and the signers, under the reduction. -/
def beneath (a : Rho × Mat) (k : Pairs Y) : (c : Dealing.Move Y.G ⊕ Party Y × Bytes) → Dealing.State Y.G →
    Dealing.O Y.G (Two Dealing.Move.Reply (fun _ => Bytes) c × Dealing.State Y.G)
  | .inl y, m => (Dealing.host a y m).via (Dealing.below fun _ => ())
  | .inr (i, b), m => (·, m) <$> sample (Y.sign (k i).2 b)
/-- The end of a run. -/
structure End (Y : Setting) where (a : Rho × Mat) (k : Pairs Y) (F : Dealing.Forgery Y.G) (t : Kept Y) (m : Dealing.State Y.G)
def played (E : Fin Y.G.D ↪ Party Y) (A : Adversary Y) : Dealing.O Y.G (End Y) := do
  let a ← sample (unif (Rho × Mat))
  let k ← each Y.s.n fun _ => sample Y.keygen
  let r ← (finish a (fun i => (k i).1) E A).serve (beneath a k) .empty
  pure ⟨a, k, r.1.1, r.1.2, r.2⟩
/-- The verdict of the model's game. -/
def judged (e : End Y) : Dealing.O Y.G Prop :=
  (fun ok => Dealing.Ending.Forged ⟨e.a, fun _ => (), e.F, ok, e.m⟩) <$> Dealing.passes e.a (fun _ => ()) e.F
/-- The mean over whole tables of the chance that p gives a true proposition. -/
def whole (p : Dealing.O Y.G Prop) : ℝ≥0∞ :=
  letI : ∀ z : Point Y.G, MeasurableSpace z.Ans := fun _ => ⊤
  ∫⁻ T, Common.fixed T p True ∂Measure.infinitePi fun z => (Point.law z).toMeasure
theorem whole_eq_lazy (p : Dealing.O Y.G Prop) : whole p = lazy Point.law p (fun _ => none) True := by
  let _ : ∀ z : Point Y.G, MeasurableSpace z.Ans := fun _ => ⊤
  have : ∀ z : Point Y.G, DiscreteMeasurableSpace z.Ans := fun _ => ⟨fun _ => trivial⟩
  have one (p : PMF Prop) : ∑' a, p a * (if a then 1 else 0) = p True := by
    rw [tsum_eq_single True fun b hb => by simp [show ¬ b from fun h => hb (eq_true h)]]; simp
  simp only [whole, ← one]
  exact (drawn _ _ _ _ p _).symm
/-- A program of the reduction, run on the model's host and the signers over the table T. -/
def below {α : Type} (T : Y.Table) (a : Rho × Mat) (k : Pairs Y) (p : Below Y α) (m : Dealing.State Y.G) : PMF (α × Dealing.State Y.G) :=
  Common.fixed T (p.serve (beneath a k) m)
variable (T : Y.Table) (a : Rho × Mat) (k : Pairs Y)
theorem below_pure {α : Type} (v : α) (m) : below T a k (pure v) m = PMF.pure (v, m) := rfl
theorem below_bind {α β : Type} (p : Below Y β) (f : β → Below Y α) (m) :
    below T a k (p >>= f) m = (below T a k p m).bind fun r => below T a k (f r.1) r.2 := by
  simp only [below, serve_seq, Fix.bind]
theorem below_map {α β : Type} (f : β → α) (p : Below Y β) (m) : below T a k (f <$> p) m = (below T a k p m).map fun r => (f r.1, r.2) := by
  simp only [below, serve_map, Fix.map]
theorem below_sample {α : Type} (l : PMF α) (m) : below T a k (sample l) m = l.map (·, m) := rfl
theorem below_move (y : Dealing.Move Y.G) (m) :
    below T a k (move y) m = Common.fixed T ((Dealing.host a y m).via (Dealing.below fun _ => ())) := by
  rw [below, move, serve_call, beneath]
theorem below_ask (κ) {l : Party Y} (hl : l ∉ Y.C) (x m) : below T a k (ask κ l x) m = Common.fixed T (Dealing.act m κ l a x) := by
  rw [ask, below_move, Dealing.host, if_neg hl, via_via]
  exact congrArg _ (via_self _)
theorem below_call (z : Point Y.G) (m) : below T a k (move (.call z)) m = PMF.pure (if Callable z then some (T z) else none, m) := by
  rw [below_move]
  cases z with
  | coins => rw [if_neg (by simp [Callable])]; rfl
  | salt κ i l =>
    by_cases h : i ∈ Y.C ∨ l ∈ Y.C
    · rw [if_pos (show Callable (.salt κ i l) from h)]; simp only [Dealing.host]; rw [if_pos h]; rfl
    · rw [if_neg (show ¬ Callable (.salt κ i l) from h)]; simp only [Dealing.host]; rw [if_neg h]; rfl
  | _ => rw [if_pos (by simp [Callable])]; rfl
/-- A fetched table holds the true answers at the listed points, and the old ones elsewhere. -/
theorem below_fetch (T' : Y.Table) (zs : List (Point Y.G)) (h : ∀ z ∈ zs, Callable z) (m) :
    below T a k (fetch T' zs) m = PMF.pure (fun z => if z ∈ zs then T z else T' z, m) := by
  unfold fetch
  induction zs generalizing T' with
  | nil => simp only [List.foldlM_nil, below_pure, List.not_mem_nil, if_false]
  | cons z zs ih =>
    rw [List.foldlM_cons, below_bind, below_map, below_call, if_pos (h z List.mem_cons_self), PMF.pure_map, PMF.pure_bind,
      ih _ fun y hy => h y (List.mem_cons_of_mem _ hy)]
    congr 2; funext y
    by_cases e : y = z
    · subst e; simp
    · simp [e]
theorem below_askSign (i b m) : below T a k (askSign i b) m = (Y.sign (k i).2 b).map (·, m) := by
  rw [below, askSign, serve_call, beneath, Fix.map, Fix.sample]
/-- An honest dealing of the model shows outOf. -/
theorem act_deal {m : Dealing.State Y.G} {κ l} (h : ¬ m.dealt κ l) : Common.fixed T (Dealing.act m κ l a .deal) =
    PMF.pure (some (outOf T a.2 κ l), { m with dealt := update m.dealt κ (update (m.dealt κ) l True) }) := by
  have lot (b) : Common.fixed T (Dealing.lot κ l (coinsOf T κ l) b) = PMF.pure (Y.drawn b (drawOf T κ l b).1, (drawOf T κ l b).2) := rfl
  rw [Dealing.act, if_neg h, Fix.then (x := coinsOf T κ l) rfl,
    Fix.then (Fix.each_pure (v := fun b => ((outOf T a.2 κ l).cm b, (outOf T a.2 κ l).bodies b)) fun b => rfl),
    Fix.then (Fix.each_pure (v := (outOf T a.2 κ l).listed) fun b => ?_),
    Fix.then (Fix.each_pure (v := heldOf T κ l) fun j => ?_),
    Fix.then (Fix.each_pure (v := (outOf T a.2 κ l).roots) fun j => rfl)]
  · rfl
  · rw [Dealing.holding, Fix.then (Fix.each_pure lot)]; rfl
  · simp only [Dealing.listed, outOf]; split <;> rfl
/-- A reduction that has stopped stays so. -/
theorem stays (y : Move Y) {t : Kept Y} (h : t.Stopped) (m) : ∀ r ∈ (below T a k (relay a (fun i => (k i).1) y t) m).support, r.1.2.Stopped := by
  have still {α : Type} {p : Below Y α} {f : α → y.Reply × Kept Y} (hf : ∀ x, (f x).2.Stopped) :
      ∀ r ∈ (below T a k (p >>= fun x => pure (f x)) m).support, r.1.2.Stopped := by
    intro r hr
    rw [below_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨x, -, hr⟩ := hr
    rw [below_pure, PMF.mem_support_pure_iff] at hr
    exact hr ▸ hf _
  have done {v : y.Reply × Kept Y} (hv : v.2.Stopped) : ∀ r ∈ (below T a k (pure v) m).support, r.1.2.Stopped :=
    still (p := pure ()) fun _ => hv
  cases y with
  | point z => rw [relay]; split; exacts [still fun _ => h, done h]
  | parcel κ i l pc =>
    rw [relay]; split
    · split
      · dsimp only; rw [← LawfulMonad.bind_assoc]; exact still fun _ => h
      · exact done h
    · exact done h
  | enrol keys =>
    refine done ?_
    split
    · split <;> exact h
    · exact h
  | sign i b => rw [relay, if_neg fun c => c.1 h]; exact done h
  | guess x => exact done h
  | ask κ l c =>
    rw [relay]; split
    · rw [if_pos (.inl h)]; exact done h
    · exact done h

end Refine.Freshet.Whole
