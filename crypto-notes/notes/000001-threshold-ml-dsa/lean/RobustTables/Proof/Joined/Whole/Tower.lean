import RobustTables.Proof.Joined.Whole.Plan
import RobustTables.Proof.Joined.Game.Tower

/-! # Signatures and accounts over any host -/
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
open RobustTables.Sworn (law_logged)
open RobustTables.Knitting (answered proved)

section Tower
variable {Q τ α : Type} {A : Q → Type} (ex : (z : Added J C) → Prog Q A z.Val) (H : (z : Q) → τ → PMF (A z × τ)) (L : Acts C J) (b : Keys J.Y) (t : τ)
theorem tower_left (z : Q ⊕ J.Y.Γ.Call p.N) : tower ex H (.inl z) (L, b, t) = (under H logged z (b, t)).map fun r => (r.1, L, r.2) := by
  simp only [tower, under, Groups.ideal, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem tower_lift (x : Prog (Q ⊕ J.Y.Γ.Call p.N) (Two A (Scheme.Call.Reply J.Y.Γ p.N)) α) (u : Keys J.Y × τ) :
    lawWith (tower ex H) (lift x) (L, u) = (lawWith (under H logged) x u).map fun r => (r.1, L, r.2) := by
  induction x generalizing u with
  | ret a => exact (PMF.pure_map (fun r : α × Keys J.Y × τ => (r.1, L, r.2)) (a, u)).symm
  | draw l k ih => simp only [lift, Prog.via, lawWith, PMF.map_bind] at ih ⊢; exact congrArg l.bind (funext fun c => ih c u)
  | ask z k ih =>
    show lawWith _ (call (R := Two (Two A _) _) (.inl z) >>= fun r => lift (k r)) _ = _
    rw [lawWith_call_seq, tower_left ex H L u.1 u.2, PMF.bind_map, lawWith, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
/-- A port runs on the host below. -/
theorem tower_port (x : Prog Q A α) : lawWith (tower ex H) (port x) (L, b, t) = (lawWith H x t).map fun r => (r.1, L, b, r.2) := by
  rw [port, tower_lift, law_logged, PMF.map_comp]; rfl
theorem tower_port_seq {β : Type} {x : Prog Q A α} {v t'} (h : lawWith H x t = .pure (v, t')) (f : α → Over J C Q A β) :
    lawWith (tower ex H) (port x >>= f) (L, b, t) = lawWith (tower ex H) (f v) (L, b, t') := by
  rw [lawWith_seq, tower_port, h, PMF.pure_map, PMF.pure_bind]
theorem tower_port_map {β : Type} {x : Prog Q A α} {v t'} (h : lawWith H x t = .pure (v, t')) (f : α → β) :
    lawWith (tower ex H) (f <$> port x) (L, b, t) = .pure (f v, L, b, t') := by
  rw [lawWith_map, tower_port, h, PMF.pure_map, PMF.pure_map]
theorem tower_service (x : J.Y.Γ.Call p.N) : lawWith (tower ex H) (service x) (L, b, t) =
    (lawWith H (Scheme.serve True x b) t).map fun r => (r.1.1, L, r.1.2, r.2) := by
  rw [service, tower_lift, own, lawWith_call, under, PMF.map_comp]; rfl
theorem tower_keys : lawWith (tower ex H) (service .keys) (L, b, t) = .pure (fun j => (b.key j).1, L, b, t) := by
  rw [tower_service]; exact PMF.pure_map _ _
theorem tower_show (j) : lawWith (tower ex H) (service (.show j)) (L, b, t) = .pure ((b.key j).2, L, { b with shown := insert j b.shown }, t) := by
  rw [tower_service]; exact PMF.pure_map _ _
theorem tower_check (j m s) : lawWith (tower ex H) (service (.check j m s)) (L, b, t) =
    .pure (J.Y.Γ.checks (b.key j).1 m s ∧ ¬ (True ∧ b.Forged j m s), L, b, t) := by
  rw [tower_service]; exact PMF.pure_map _ _
theorem tower_sign (j m) : lawWith (tower ex H) (service (.sign j m)) (L, b, t) =
    (J.Y.Γ.sign (b.key j).2 m).map fun s => (s, L, { b with signed := (j, m) :: b.signed }, t) := by
  rw [tower_service]
  simp only [Scheme.serve, Scheme.serveBy, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem tower_answer (j sm l y) : lawWith (tower ex H) (act (.answer j sm l y)) (L, b, t) = (unif (accounting J.toJoint C).veils.Vals).map fun u =>
    let m := L.said.next j sm l (fun l' => y 0 l') u
    (m, answered L j sm l y m, b, t) := by
  rw [act, own, lawWith_call]
  simp only [tower, under, Groups.ideal, lawWith_sample_seq, lawWith_pure, PMF.map_bind, PMF.pure_map]; rfl
/-- The simulated message, under the function `f` for the steps of its chain. -/
def talked (f : ℕ → J.Y.Dg → (accounting J.toJoint C).Part → J.Y.Dg × (accounting J.toJoint C).Coins) (S : Statement J) (st : J.Y.Dg) : PMF (Option (accounting J.toJoint C).Talk) :=
  fixed (Z := Empty) (V := fun _ => Unit) (fun _ => ()) (Checks.talk (G := (accounting J.toJoint C).toChecks) (flat C S) (fun r g e => pure (f r g e))
    (fun t => sample (Accounting.drawn (flat C S) t)) (Checks.depth (G := (accounting J.toJoint C).toChecks) (flat C S) + 2) st [])
theorem law_talk {Z σ : Type} {V : Z → Type} {K : (z : Z) → σ → PMF (V z × σ)} {hash : ℕ → J.Y.Dg → (accounting J.toJoint C).Part → Prog Z V (J.Y.Dg × (accounting J.toJoint C).Coins)}
    {f : ℕ → J.Y.Dg → (accounting J.toJoint C).Part → J.Y.Dg × (accounting J.toJoint C).Coins} {s : σ} (h : ∀ r g e, lawWith K (hash r g e) s = .pure (f r g e, s)) (S : Statement J) (n g u) :
    lawWith K (Checks.talk (G := (accounting J.toJoint C).toChecks) (flat C S) hash (fun t => sample (Accounting.drawn (flat C S) t)) n g u) s =
      (fixed (Z := Empty) (V := fun _ => Unit) (fun _ => ()) (Checks.talk (G := (accounting J.toJoint C).toChecks) (flat C S) (fun r g e => pure (f r g e))
        (fun t => sample (Accounting.drawn (flat C S) t)) n g u)).map (·, s) := by
  induction n generalizing g u with
  | zero => exact (PMF.pure_map (·, s) _).symm
  | succ n ih =>
    simp only [Checks.talk, lawWith_sample_seq, fixed_bind, fixed_sample, PMF.map_bind, pure_bind]
    refine congrArg _ (funext fun e => ?_)
    rw [lawWith_seq, h, PMF.pure_bind]
    dsimp only
    split_ifs
    · exact (PMF.pure_map (·, s) _).symm
    · exact ih _ _
theorem tower_prove {f} (h : ∀ r g e, lawWith H (ex (.inl (.step r g e))) t = .pure (f r g e, t)) (j st S hs) :
    lawWith (tower ex H) (act (.prove j st S hs)) (L, b, t) = (talked f S st).map fun m => (m, proved L j st S hs m, b, t) := by
  rw [act, own, lawWith_call]
  simp only [tower, under, Groups.ideal, lawWith_seq]
  rw [law_talk (f := f) (s := (b, t)) fun r g e => by rw [law_logged, h, PMF.pure_map], PMF.bind_map, PMF.map_bind]
  simp only [comp_apply, lawWith_pure, PMF.pure_map]; rfl
end Tower

end RobustTables.Whole.Knit.Hop
