import RobustTables.Proof.Joined.Whole.Plan
import RobustTables.Proof.Sworn.Feigned

/-! # One table for all oracles of the simulation -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open RobustTables.Ahead.Nesting (aside_serve aside_map)
open RobustTables.Sworn.Flat (lazy_aside aside_seq both)

namespace Flat
section General
variable {Q Q' V σ α β : Type} {R : Q → Type} {R' : Q' → Type} {B : V → Type}
theorem lift_pass (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (c : Prog Q R α) (s : σ) : (lift (V := B) c).serve (Ahead.Nesting.pass k) s = lift (c.serve k s) := by
  induction c using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs γ l f ih => simp only [lift, via_bind, via_sample, serve_seq, serve_sample, bind_map_left] at ih ⊢; simp only [ih]
  | hc x f ih => simp only [lift, via_bind, via_call, serve_seq, serve_call, Ahead.Nesting.pass] at ih ⊢; simp only [ih]
theorem aside_sample (ν : (z : V) → PMF (B z)) (l : PMF β) (f : β → Prog (Q ⊕ V) (Two R B) α) : aside ν (sample l >>= f) = sample l >>= fun b => aside ν (f b) := by
  simp only [aside, serve_seq, serve_sample, bind_map_left, _root_.map_bind]
theorem lazy_sample (ν : (z : Q) → PMF (R z)) (l : PMF β) (f : β → Prog Q R α) (T) : lazy ν (sample l >>= f) T = l.bind fun b => lazy ν (f b) T := rfl
/-- Two families of random oracles, each with its table. -/
def paired (μ : (z : Q) → PMF (R z)) (ν : (z : V) → PMF (B z)) : (x : Q ⊕ V) → Tab R × Tab B → PMF (Two R B x × Tab R × Tab B)
  | .inl z, s => (ro μ z s.1).map fun r => (r.1, r.2, s.2)
  | .inr z, s => (ro ν z s.2).map fun r => (r.1, s.1, r.2)
theorem paired_lazy (μ : (z : Q) → PMF (R z)) (ν : (z : V) → PMF (B z)) (c : Prog (Q ⊕ V) (Two R B) α) :
    (lawWith (paired μ ν) c (fun _ => none, fun _ => none)).map Prod.fst = lazy (both μ ν) c fun _ => none := by
  have e := lawWith_abs (h := paired μ ν) (h' := ro (both μ ν)) (fun u => join u.1 u.2) (fun x u => ?_) c (fun _ => none, fun _ => none)
  · rw [MoulinCores.Blur.lazy_ro, show (fun _ => none : Tab (Two R B)) = join (fun _ => none) (fun _ => none) from funext fun z => by cases z <;> rfl, ← e,
      PMF.map_comp]
    rfl
  obtain ⟨T, U⟩ := u
  rcases x with x | z
  · rcases e : T x with _ | v
    · rw [paired, ro_none _ e, ro_none _ (show join T U (.inl x) = none from e), PMF.map_comp, PMF.map_comp]
      exact congrArg₂ PMF.map (funext fun v => congrArg (v, ·) (join_left ..)) rfl
    · rw [paired, ro_some _ e, ro_some _ (show join T U (.inl x) = some v from e), PMF.pure_map, PMF.pure_map]
  · rcases e : U z with _ | v
    · rw [paired, ro_none _ e, ro_none _ (show join T U (.inr z) = none from e), PMF.map_comp, PMF.map_comp]
      exact congrArg₂ PMF.map (funext fun v => congrArg (v, ·) (join_right ..)) rfl
    · rw [paired, ro_some _ e, ro_some _ (show join T U (.inr z) = some v from e), PMF.pure_map, PMF.pure_map]
/-- A draw at the head of the game may stand before all oracles. -/
theorem draw_out (μ : (z : Q') → PMF (R' z)) (ν : (z : V) → PMF (B z)) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (l : PMF β) (f : β → Prog (Q ⊕ V) (Two R B) α) (u : σ)
    (φ : α → ℝ≥0∞) : mean (lazy μ (Prod.fst <$> (aside ν (sample l >>= f)).serve k u) fun _ => none) φ =
      mean l fun b => mean (lazy μ (Prod.fst <$> (aside ν (f b)).serve k u) fun _ => none) φ := by
  rw [aside_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind, lazy_sample, mean_bind]
/-- The first of six draws may come last. -/
theorem first_last {α₀ α₁ α₂ α₃ α₄ α₅ : Type} (l₀ : PMF α₀) (l₁ : PMF α₁) (l₂ : α₁ → PMF α₂) (l₃ : PMF α₃) (l₄ : PMF α₄) (l₅ : PMF α₅)
    (f : α₁ → α₂ → α₃ → α₄ → α₅ → α₀ → ℝ≥0∞) :
    (mean l₁ fun a => mean (l₂ a) fun b => mean l₃ fun c => mean l₄ fun d => mean l₅ fun t => mean l₀ fun e => f a b c d t e) =
      mean l₀ fun e => mean l₁ fun a => mean (l₂ a) fun b => mean l₃ fun c => mean l₄ fun d => mean l₅ fun t => f a b c d t e := by
  simp only [mean_comm l₀]
end General
/-- The hashes for tallies and locks beside the hash of the engine are one family of random oracles. -/
theorem beside_law {G : SeedEngine.Setting} [G.Chosen] (E : RobustTools.Extra G) {α : Type} (c : Prog (G.Hash ⊕ E.Hash) (Two (Setting.Hash.Ans G) fun _ => G.Dg) α) :
    (E.beside G.oracle).law c = lazy (both (Setting.Hash.law G) fun _ : E.Hash => unif G.Dg) c fun _ => none := by
  have e : (E.beside G.oracle).answer = paired (Setting.Hash.law G) fun _ : E.Hash => unif G.Dg := by
    funext x u
    rcases x with x | x <;> rfl
  rw [← paired_lazy, ← e]
  exact (congrArg (PMF.bind · _) (PMF.pure_map ..)).trans (PMF.pure_bind ..)
theorem unnoted {α : Type} (c : Prog (Lower E J) Lower.Val α) (N : Note C J) : Prod.fst <$> c.serve noting N = c := by
  induction c using Prog.induction_do generalizing N with
  | hp a => rfl
  | hs γ l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih =>
    rw [serve_seq, serve_call, _root_.map_bind]
    simp only [ih]
    rcases x with z | z | z <;> simp only [noting, bind_map_left]
variable (Z : Setup E J) {α : Type}
/-- The parties of batches, with the look at the points of a run. -/
def peeking (X : Rules F C C') : (z : Peeks E) → Eng E → Prog (Hashes E) Hashes.Val (z.Val × Eng E)
  | .inl c, e => Leaves.parties E X.profile c e
  | .inr y, e => pure (peek e y.1 y.2, e)
theorem withPeeks_eq (X : Rules F C C') (P : Prog (Peeks E) Peeks.Val α) : withPeeks E X.profile P =
    (batchStreams E).bind fun e => (E.beside (F.setting C C').oracle).law (Prod.fst <$> P.serve (peeking X) (first J e).2) := by
  refine congrArg (PMF.bind _) (funext fun e => congrArg (fun k => (E.beside (F.setting C C').oracle).law (Prod.fst <$> P.serve k (first J e).2)) ?_)
  funext z s
  rcases z with c | ⟨j, n⟩ <;> rfl
theorem batches_eq : batches Z = Ahead.Nesting.pass (V := Course.Extra.Val) (Ahead.Nesting.pass (V := Inner.Val) (peeking Z.X)) := by
  funext z e
  rcases z with ((c | y) | z) | z
  · rfl
  · rfl
  · simp only [batches, Ahead.Nesting.pass, lift, own, via_map, via_call]
  · rfl
/-- The holders, as the host of a move. -/
def holders : (x : Bytes ⊕ Chain.Act E J.R) → Chain.Hall J.R → Chain.Over J.R C (Peeks E) Peeks.Val (Two (fun _ => Out) Chain.Act.Reply x × Chain.Hall J.R)
  | .inl z, s => (·, s) <$> Chain.below (hashed z)
  | .inr x, s => Chain.act Z.X Z.N false (ports E) Z.code Z.key Z.υ x s
/-- The game below on one key and fixed streams is one host, and the oracles of the simulator may stand below it. -/
theorem served_eq (c : Prog (Lower E J) Lower.Val α) (e : Hid E) :
    (Course.tooled (Course.trueTools Z.w Z.t) (.start _, ()) ((aside Added.law c).serve (holders Z) {})).serve (Ahead.Nesting.pass (V := Inner.Val) (peeking Z.X)) (first J e).2 =
      aside Course.Extra.law (aside Added.law ((fun r => ((r.1, r.2.1.1), r.2.2)) <$> c.serve (playing Z) (first J e))) := by
  have t : Course.tooled (Course.trueTools Z.w Z.t) (.start _, ()) ((aside Added.law c).serve (holders Z) {}) =
      aside Course.Extra.law (Prod.fst <$> ((aside Added.law c).serve (holders Z) {}).serve (tools Z) (.start _, ())) := by
    unfold Course.tooled
    congr 3
    funext z u
    rcases z with z | z <;> rfl
  rw [t, aside_serve, ← batches_eq, serve_map, serve_serve_pair (holders Z), serve_map, serve_serve_pair, aside_serve]
  simp only [Functor.map_map, ← aside_map Added.law]
  congr 4
  funext z s
  rcases z with (z | x) | z
  · simp only [Ahead.Nesting.pass, playing, holders, Chain.below, hashed, lift, own, via_call, serve_map, serve_call, tools, batches, Functor.map_map, via_map]
  · simp only [Ahead.Nesting.pass, playing, holders, below, serve_map, Functor.map_map]
  · rfl
/-- The rest of the game after the draws. -/
def tail (A : Chain.Player E J.R (Bytes × Sig)) : Batch.Code Y (Peeks E) Peeks.Val Prop := do
  let (y, s) ← Course.tooled (Course.trueTools Z.w Z.t) (.start _, ()) (A.serve (holders Z) {})
  (· ∨ s.split) <$> (forged Z.key s.home.held.desk.book y).via hashed
theorem play_eq (X : Rules F C C') (N many code ν) (A : KeyShown → Chain.Player E J.R (Bytes × Sig)) : Chain.play X N code ν false (ports E) A = aside (Inner.law ν)
    (sample (ideal Stock.key) >>= fun key => sample (maskedKey key.2) >>= fun v => sample (unif (F.Dg → Finset p.Party → F.Rounds)) >>= fun υ =>
      sample (wordStreams (J.R.words C)) >>= fun w => sample (tallyStreams (J.R.tallying C)) >>= fun t => tail ⟨X, N, many, code, key, υ, w, t⟩ (A v)) := by
  unfold Chain.play tail
  congr
  funext key
  congr
  funext v
  congr
  funext υ
  congr
  funext w
  congr
  funext t
  congr
  funext z s
  rcases z with z | z <;> rfl
/-- The claim on one key and fixed streams. -/
theorem fixed_streams (ν) (e : Hid E) (A : Player E J (Bytes × Sig)) : drawn ν (Prod.fst <$> simRun Z e A) =
    lazy (both (Setting.Hash.law (F.setting C C')) fun _ : E.Hash => unif F.Dg)
      (Prod.fst <$> (aside (Inner.law ν) (tail Z (unsworn Z.X Z.many A))).serve (peeking Z.X) (first J e).2) fun _ => none := by
  have last (c : P Prop) (u : Eng E) : (c.via (hashed (Y := Y) (A := Peeks.Val (E := E)))).serve (Ahead.Nesting.pass (V := Inner.Val) (peeking Z.X)) u =
      (·, u) <$> c.via fun z => own (V := Inner.Val) (.inl (.inl (.inl (.inl z)))) := by
    rw [serve_via]
    simp only [hashed, own, serve_call, Ahead.Nesting.pass]
    rw [serve_still]
  rw [aside_serve, ← aside_map, tail, serve_seq, unsworn_eq, served_eq, _root_.map_bind, aside_seq, aside_seq, lazy_aside, lazy_aside, lazy_aside, drawn]
  congr 1
  · funext z
    rcases z with (((z | z) | (((z | z) | z) | z) | z) | z) | z <;> rfl
  · conv_rhs => rw [← unnoted (core Z.X Z.many A) []]
    simp only [simRun, serve_map, bind_map_left, _root_.map_bind, Functor.map_map, hashing, lift, via_via, via_call, via_map, last, own]
theorem mean_fst (ν) (e : Hid E) (A : Player E J (Bytes × Sig)) :
    (mean (drawn ν (simRun Z e A)) fun r => ind r.1) = mean (drawn ν (Prod.fst <$> simRun Z e A)) ind := by
  rw [drawn, drawn, MoulinCores.Blur.lazy_ro, MoulinCores.Blur.lazy_ro, lawWith_map, mean_map, mean_map, mean_map]
/-- The claim on fixed streams of batches. -/
theorem on_streams (X : Rules F C C') (N many code ν) (A : KeyShown → Player E J (Bytes × Sig)) (e : Hid E) :
    (mean (ideal Stock.key) fun key => mean (maskedKey key.2) fun v => mean (unif (F.Dg → Finset p.Party → F.Rounds)) fun υ =>
      mean (wordStreams (J.R.words C)) fun w => mean (tallyStreams (J.R.tallying C)) fun t =>
        mean (drawn ν (simRun ⟨X, N, many, code, key, υ, w, t⟩ e (A v))) fun r => ind r.1) =
    mean ((E.beside (F.setting C C').oracle).law (Prod.fst <$> (Chain.play X N code ν false (ports E) fun v => unsworn X many (A v)).serve (peeking X) (first J e).2)) ind := by
  rw [play_eq X N many, beside_law, draw_out]
  refine congrArg (mean _) (funext fun key => ?_)
  rw [draw_out]
  refine congrArg (mean _) (funext fun v => ?_)
  rw [draw_out]
  refine congrArg (mean _) (funext fun υ => ?_)
  rw [draw_out]
  refine congrArg (mean _) (funext fun w => ?_)
  rw [draw_out]
  refine congrArg (mean _) (funext fun t => ?_)
  exact (mean_fst ..).trans (congrArg (mean · ind) (fixed_streams ..))
end Flat
open Flat

theorem feigned : Feigned := fun p F Y C C' E J _ _ X code N many ε _ _ ν A => by
  have h := on_streams X N many code ν A
  unfold ports at h
  rw [withPeeks_eq (J := J), ← mean_ind_true, mean_bind, overAll]
  exact (first_last ..).trans (congrArg (mean _) (funext h))

end RobustTables.Whole.Knit.Hop
