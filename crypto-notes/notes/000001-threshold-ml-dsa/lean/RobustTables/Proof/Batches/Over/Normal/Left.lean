import RobustTables.Proof.Batches.Over.Normal.Tables

/-! # The game on the functionality as one program under one family of random oracles -/
noncomputable section
namespace RobustTables.Batch.Over.Norm
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open Common.Prog
open MoulinCores (Blur)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {α : Type}
  (X : Rules F C C') (N : ℕ) (ν : Shares → PMF Pair)

theorem fixed_served {Z Q σ : Type} {V : Z → Type} {R : Q → Type} (g : (z : Z) → V z) (k : (x : Q) → σ → Prog Z V (R x × σ))
    (D : Prog Q R α) (s : σ) : fixed g (D.serve k s) = lawWith (fun x s => fixed g (k x s)) D s := by
  induction D generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x f ih =>
    show fixed g (k x s >>= fun r => (f r.1).serve k r.2) = _
    rw [fixed_bind]; exact congrArg (PMF.bind _) (funext fun r => ih r.1 r.2)
theorem lawWith_first {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (h : (x : Q ⊕ Z) → σ → PMF (Two R V x × σ)) (x : Prog Q R α) (s : σ) :
    lawWith h (lift x) s = lawWith (fun z => h (.inl z)) x s := by
  rw [lift, lawWith_via]; congr 1; funext z t; exact lawWith_call ..

variable (E) in
/-- The hashes of batches. -/
abbrev HZ := (F.setting C C').Hash ⊕ E.Hash
abbrev HV : HZ E → Type := Two (Setting.Hash.Ans (F.setting C C')) fun _ => F.Dg
def lawH : (z : HZ E) → PMF (HV z) := two (Setting.Hash.law _) fun _ => unif F.Dg
/-- The functionality as code on the hashes. -/
def funcCode : (c : Lower E) → (F.setting C C').Func → Prog (HZ E) HV (c.Ans × (F.setting C C').Func)
  | .inl (.inl u), f => lift (user X.profile u f)
  | .inl (.inr z), f => lift (adversary matching z f)
  | .inr z, f => (·, f) <$> own (V := fun _ => F.Dg) z
theorem fixed_funcCode (h : Hashes E) (c : Lower E) (f) : fixed h (funcCode X c f) = funcHost X h c f := by
  rcases c with (u | z) | z
  · exact fixed_lift h _
  · exact fixed_lift h _
  · rfl
/-- The functionality with the tables of the hashes. -/
def besideHost : (c : Lower E) → ((F.setting C C').Func × Tab (Setting.Hash.Ans (F.setting C C'))) × Tab (fun _ : E.Hash => F.Dg) →
    PMF (c.Ans × ((F.setting C C').Func × Tab (Setting.Hash.Ans (F.setting C C'))) × Tab fun _ : E.Hash => F.Dg)
  | .inl (.inl u), s => (lawWith (ro (Setting.Hash.law _)) (user X.profile u s.1.1) s.1.2).map fun r => (r.1.1, (r.1.2, r.2), s.2)
  | .inl (.inr z), s => (lawWith (ro (Setting.Hash.law _)) (adversary matching z s.1.1) s.1.2).map fun r => (r.1.1, (r.1.2, r.2), s.2)
  | .inr z, s => (ro (fun _ : E.Hash => unif F.Dg) z s.2).map fun r => (r.1, s.1, r.2)
theorem beside_answer : (E.beside (func X.profile matching)).answer = besideHost X := by
  funext c s
  rcases c with (u | z) | z
  · exact PMF.map_comp ..
  · exact PMF.map_comp ..
  · rfl
theorem beside_abs (x : Prog (Lower E) Lower.Ans α) (f) : (lawWith (besideHost X) x ((f, fun _ => none), fun _ => none)).map
    (fun r => (r.1, r.2.1.1, join r.2.1.2 r.2.2)) = lawWith (Common.under (ro lawH) (funcCode X)) x (f, fun _ => none) := by
  rw [← join_none]
  refine lawWith_abs (h := besideHost X) (fun s => (s.1.1, join s.1.2 s.2)) (fun c s => ?_) x ((f, fun _ => none), fun _ => none)
  obtain ⟨⟨f, a⟩, b⟩ := s
  rcases c with (u | z) | z
  · simp only [besideHost, Common.under, funcCode, lawH, lawWith_lift, PMF.map_comp]; rfl
  · simp only [besideHost, Common.under, funcCode, lawH, lawWith_lift, PMF.map_comp]; rfl
  · simp only [besideHost, Common.under, funcCode, lawH, lawWith_map, own, lawWith_call, PMF.map_comp]
    rw [ro_right, PMF.map_comp]; rfl
theorem beside_law (x : Prog (Lower E) Lower.Ans α) : (E.beside (func X.profile matching)).law x =
    (unif (F.Dg → F.Sources × F.Values)).bind fun t => lazy lawH (Prod.fst <$> x.serve (funcCode X) (firstFunc t)) fun _ => none := by
  refine ext_mean fun φ => ?_
  rw [Env.mean_law, mean_bind, beside_answer]
  refine (mean_map _ _ _).trans ((mean_bind _ _ _).trans (congrArg _ (funext fun t => (mean_map _ _ _).trans ((mean_pure _ _).trans ?_))))
  rw [Blur.lazy_ro, mean_map, mean_lawWith_map, mean_lawWith_serve, ← beside_abs, mean_map]; rfl

variable (P : KeyShown → Player Y E (Bytes × Sig))
/-- The code that answers the adversary. -/
def homeCode (key : Key) (υ : F.Dg → Finset p.Party → F.Rounds) :
    (x : Bytes ⊕ Turn Y E) → Home Y → Code Y E.Call (Extra.Call.Ans E) (Two (fun _ => Out) Turn.Reply x × Home Y)
  | .inl z, s => (·, s) <$> hashed z
  | .inr x, s => turn X N true ports key υ x s
/-- The game around the batches. -/
def body : Code Y E.Call (Extra.Call.Ans E) Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2); let υ ← sample (unif (F.Dg → Finset p.Party → F.Rounds))
  let r ← (P w).serve (homeCode X N key υ) {}
  (forged key r.2.held.desk.book r.1).via hashed
theorem lately_eq : lately X N ν P = aside (Inner.law ν) (body X N P) := by
  rw [lately, play, body]
  congr
/-- The whole game as one program. -/
def gameL : Prog (HZ E ⊕ Inner Y) (Two HV Inner.Val) Prop := do
  let t ← sample (unif (F.Dg → F.Sources × F.Values))
  Prod.fst <$> (Prod.fst <$> (body X N P).serve (plus (code X)) (.start, firstSim)).serve (plus (funcCode X)) (firstFunc t)
theorem left_lazy : E.ideal X.profile matching (lately X N ν P) = lazy (two lawH (Inner.law ν)) (gameL X N P) fun _ => none := by
  show (E.beside (func X.profile matching)).law (Prod.fst <$> (lately X N ν P).serve (code X) (.start, firstSim)) = _
  rw [lately_eq, serve_aside, aside_map, beside_law]
  refine congrArg (PMF.bind _) (funext fun t => ?_)
  rw [serve_aside, aside_map, lazy_aside]; rfl
/-- The functions of the left side, as one family. -/
def famL (g : Fns Y E) : (z : HZ E ⊕ Inner Y) → Two HV Inner.Val z
  | .inl z => g.hash z | .inr (.inl z) => g.left z | .inr (.inr a) => g.hidden a
theorem under_left (g : Fns Y E) : Common.under (fun x f => fixed (famL g) (plus (funcCode X) x f)) (plus (code X)) = hostL X g := by
  funext x e
  rcases x with c | z | a
  · show PMF.map _ (lawWith _ (lift (code X c e.1)) e.2) = PMF.map _ (lawWith (funcHost X g.hash) _ _)
    rw [lawWith_first]
    congr 2
    funext z f
    exact (fixed_lift _ _).trans (fixed_funcCode X g.hash z f)
  · show PMF.map _ (lawWith _ ((·, e.1) <$> own (V := Inner.Val) (Sum.inl z)) e.2) = _
    rw [lawWith_map, own, lawWith_call]
    exact (PMF.map_comp ..).trans (PMF.pure_map ..)
  · show PMF.map _ (lawWith _ ((·, e.1) <$> own (V := Inner.Val) (Sum.inr a)) e.2) = _
    rw [lawWith_map, own, lawWith_call]
    exact (PMF.map_comp ..).trans (PMF.pure_map ..)
theorem under_home (g : Fns Y E) (key υ) : Common.under (hostL X g) (homeCode X N key υ) = host g.left (left X N g key υ) := by
  funext x l
  rcases x with z | x
  · show PMF.map _ (lawWith _ ((·, l.1) <$> hashed z) l.2) = _
    rw [lawWith_map, hashed, own, lawWith_call]
    exact (PMF.map_comp ..).trans (PMF.pure_map ..)
  · rfl
theorem left_fixed (g : Fns Y E) : fixed (famL g) (gameL X N P) True = valueL X N g P := by
  rw [gameL, fixed_bind, fixed_sample, ← mean_ind_true, mean_bind, valueL]
  refine Eq.trans ?_ ((mean_comm _ _ _).trans (congrArg _ (funext fun key => (mean_comm _ _ _).trans (congrArg _ (funext fun w => mean_comm _ _ _)))))
  refine congrArg _ (funext fun t => ?_)
  rw [fixed_map, mean_map, fixed_served, mean_lawWith_map, mean_lawWith_serve, under_left, body, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun key => ?_)
  rw [mean_lawWith_sample_seq]
  refine congrArg _ (funext fun w => ?_)
  rw [mean_lawWith_sample_seq]
  refine congrArg _ (funext fun υ => ?_)
  rw [mean_lawWith_seq, mean_lawWith_serve, under_home, winL, win]
  refine congrArg _ (funext fun r => ?_)
  rw [lawWith_fixed (k := hashed) (v := g.left.H) fun z => lawWith_call (hostL X g) (.inr (.inl (.inl (.inl (.inl z))))) _, mean_map, last, ← mean_ind_true]

end RobustTables.Batch.Over.Norm
