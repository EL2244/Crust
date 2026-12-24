import RobustTables.Proof.Sworn.Plan

/-! # Signatures and accounts over any host -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}

section Records
variable {H : Type} [Fintype H] {f : ℕ} {G : Accounting H f} (L : G.Log)
/-- The record after an answer `m`. -/
def answered (j : H) (sm : G.Sm) (l : H) (y : G.Masks → H → G.veils.Vals) (m : G.veils.Vals) : G.Log := { L with
  said := L.said.note j sm l m, first := update L.first j (update (L.first j) sm (some y)), foul := L.foul ∨ L.Fouls (.answer j sm l y) }
/-- The record after a message `m`. -/
def proved (j : H) (st : G.Dg) (S : G.Statement) (h : H → G.Hand) (m : Option G.Talk) : G.Log := { L with
  proved := update L.proved j (update (L.proved j) st (some (S, h, m))), foul := L.foul ∨ L.Fouls (.prove j st S h) }
theorem answered_first (j sm l y m j' sm') : (answered L j sm l y m).first j' sm' = if j' = j ∧ sm' = sm then some y else L.first j' sm' := by
  by_cases e : j' = j <;> simp [answered, e, update_apply]
theorem proved_proved (j st S h m j' st') : (proved L j st S h m).proved j' st' = if j' = j ∧ st' = st then some (S, h, m) else L.proved j' st' := by
  by_cases e : j' = j <;> simp [proved, e, update_apply]
end Records

section Tower
variable {Q τ α : Type} {A : Q → Type} (ex : (z : Y.Extra C) → Prog Q A z.Val) (H : (z : Q) → τ → PMF (A z × τ)) (L : Log Y C) (b : Keys Y) (t : τ)
theorem law_logged (x : Prog Q A α) : lawWith (under H (logged (Y := Y))) (lift x) (b, t) = (lawWith H x t).map fun r => (r.1, b, r.2) := by
  induction x generalizing t with
  | ret a => exact (PMF.pure_map (fun r : α × τ => (r.1, b, r.2)) (a, t)).symm
  | draw l k ih => simp only [lift, Prog.via, lawWith, PMF.map_bind] at ih ⊢; exact congrArg l.bind (funext fun c => ih c t)
  | ask z k ih =>
    have e : under H (logged (Y := Y)) (.inl z) (b, t) = (H z t).map fun r => (r.1, b, r.2) := by
      simp only [under, logged, lawWith_map, lawWith_call, PMF.map_comp]; rfl
    show lawWith _ (call (R := Two A _) (.inl z) >>= fun r => lift (k r)) _ = _
    rw [lawWith_call_seq, e, PMF.bind_map, lawWith, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem tower_left (z : Q ⊕ Y.Γ.Call p.N) : tower ex H (.inl z) (L, b, t) = (under H logged z (b, t)).map fun r => (r.1, L, r.2) := by
  simp only [tower, under, Accounting.ideal, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem tower_lift (x : Prog (Q ⊕ Y.Γ.Call p.N) (Two A (Scheme.Call.Reply Y.Γ p.N)) α) (u : Keys Y × τ) :
    lawWith (tower ex H) (lift x) (L, u) = (lawWith (under H logged) x u).map fun r => (r.1, L, r.2) := by
  induction x generalizing u with
  | ret a => exact (PMF.pure_map (fun r : α × Keys Y × τ => (r.1, L, r.2)) (a, u)).symm
  | draw l k ih => simp only [lift, Prog.via, lawWith, PMF.map_bind] at ih ⊢; exact congrArg l.bind (funext fun c => ih c u)
  | ask z k ih =>
    show lawWith _ (call (R := Two (Two A _) _) (.inl z) >>= fun r => lift (k r)) _ = _
    rw [lawWith_call_seq, tower_left ex H L u.1 u.2, PMF.bind_map, lawWith, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
/-- A port runs on the host below. -/
theorem tower_port (x : Prog Q A α) : lawWith (tower ex H) (port x) (L, b, t) = (lawWith H x t).map fun r => (r.1, L, b, r.2) := by
  rw [port, tower_lift, law_logged, PMF.map_comp]; rfl
theorem tower_port_seq {β : Type} {x : Prog Q A α} {v t'} (h : lawWith H x t = .pure (v, t')) (f : α → Y.Over C Q A β) :
    lawWith (tower ex H) (port x >>= f) (L, b, t) = lawWith (tower ex H) (f v) (L, b, t') := by
  rw [lawWith_seq, tower_port, h, PMF.pure_map, PMF.pure_bind]
theorem tower_port_map {β : Type} {x : Prog Q A α} {v t'} (h : lawWith H x t = .pure (v, t')) (f : α → β) :
    lawWith (tower ex H) (f <$> port x) (L, b, t) = .pure (f v, L, b, t') := by
  rw [lawWith_map, tower_port, h, PMF.pure_map, PMF.pure_map]
theorem tower_service (x : Y.Γ.Call p.N) : lawWith (tower ex H) (service x) (L, b, t) =
    (lawWith H (Scheme.serve True x b) t).map fun r => (r.1.1, L, r.1.2, r.2) := by
  rw [service, tower_lift, own, lawWith_call, under, PMF.map_comp]; rfl
theorem tower_keys : lawWith (tower ex H) (service .keys) (L, b, t) = .pure (fun j => (b.key j).1, L, b, t) := by
  rw [tower_service]; exact PMF.pure_map _ _
theorem tower_show (j) : lawWith (tower ex H) (service (.show j)) (L, b, t) = .pure ((b.key j).2, L, { b with shown := insert j b.shown }, t) := by
  rw [tower_service]; exact PMF.pure_map _ _
theorem tower_check (j m s) : lawWith (tower ex H) (service (.check j m s)) (L, b, t) =
    .pure (Y.Γ.checks (b.key j).1 m s ∧ ¬ (True ∧ b.Forged j m s), L, b, t) := by
  rw [tower_service]; exact PMF.pure_map _ _
theorem tower_sign (j m) : lawWith (tower ex H) (service (.sign j m)) (L, b, t) =
    (Y.Γ.sign (b.key j).2 m).map fun s => (s, L, { b with signed := (j, m) :: b.signed }, t) := by
  rw [tower_service]
  simp only [Scheme.serve, Scheme.serveBy, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
/-- A test that passes is on a shown key or a signed text. -/
theorem passes {j m s} (h : Y.Γ.checks (b.key j).1 m s ∧ ¬ (True ∧ b.Forged j m s)) : j ∈ b.shown ∨ (j, m) ∈ b.signed := by
  by_contra c
  exact h.2 ⟨trivial, h.1, fun e => c (.inl e), fun e => c (.inr e)⟩
theorem tower_answer (j sm l y) : lawWith (tower ex H) (act (.answer j sm l y)) (L, b, t) = (unif (Y.accounting C).veils.Vals).map fun u =>
    let m := L.said.next j sm l (fun l' => y 0 l') u
    (m, answered L j sm l y m, b, t) := by
  rw [act, own, lawWith_call]
  simp only [tower, under, Accounting.ideal, lawWith_sample_seq, lawWith_pure, PMF.map_bind, PMF.pure_map]; rfl
/-- The simulated message, under the function `f` for the steps of its chain. -/
def talked (f : ℕ → Y.Dg → (Y.accounting C).Part → Y.Dg × (Y.accounting C).Coins) (S : Y.Statement) (st : Y.Dg) : PMF (Option (Y.accounting C).Talk) :=
  fixed (Z := Empty) (V := fun _ => Unit) (fun _ => ()) (Checks.talk (G := (Y.accounting C).toChecks) S (fun r g e => pure (f r g e))
    (fun t => sample (Accounting.drawn S t)) (Checks.depth (G := (Y.accounting C).toChecks) S + 2) st [])
theorem law_talk {Z σ : Type} {V : Z → Type} {K : (z : Z) → σ → PMF (V z × σ)} {hash : ℕ → Y.Dg → (Y.accounting C).Part → Prog Z V (Y.Dg × (Y.accounting C).Coins)}
    {f : ℕ → Y.Dg → (Y.accounting C).Part → Y.Dg × (Y.accounting C).Coins} {s : σ} (h : ∀ r g e, lawWith K (hash r g e) s = .pure (f r g e, s)) (S : Y.Statement) (n g u) :
    lawWith K (Checks.talk (G := (Y.accounting C).toChecks) S hash (fun t => sample (Accounting.drawn S t)) n g u) s =
      (fixed (Z := Empty) (V := fun _ => Unit) (fun _ => ()) (Checks.talk (G := (Y.accounting C).toChecks) S (fun r g e => pure (f r g e))
        (fun t => sample (Accounting.drawn S t)) n g u)).map (·, s) := by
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
  simp only [tower, under, Accounting.ideal, lawWith_seq]
  rw [law_talk (f := f) (s := (b, t)) fun r g e => by rw [law_logged, h, PMF.pure_map], PMF.bind_map, PMF.map_bind]
  simp only [comp_apply, lawWith_pure, PMF.pure_map]; rfl
end Tower

end RobustTables.Sworn
