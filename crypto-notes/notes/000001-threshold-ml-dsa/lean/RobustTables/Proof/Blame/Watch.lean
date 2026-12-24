import RobustTables.Proof.Blame.Tools

/-! # The simulated run without its record -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Watching
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C}

/-- The true values of the wires, under fixed functions. -/
theorem world_gives (s : X.State) (src side) :
    Gives (byFun g) (trueWorld key s src side) (worldOf key (low g) (keysIn g) s.1 s.2.2 src side) := fun u => by
  rw [trueWorld, (true_extra (.inr ())).seq, lawWith_seq, law_foldlM (F := adding key (low g) s.2.2), PMF.pure_bind,
    law_foldlM (F := fun W d => { W with masks := update W.masks d (latesOf (low g) (.inr d)) }), foldl_masks]
  · have := foldl_adding (key := key) (low g) (keysIn g) s.1 s.2.2 src side src.items []
    refine congrArg (fun W => PMF.pure (W, u)) ?_
    simp only [worldOf, List.not_mem_nil, if_false, List.append_nil, List.mem_reverse] at this ⊢
    erw [this]
    rfl
  · exact fun W d => (gives_fixed (v := low g (.inl (.inr (.inr d)))) rfl).map _ u
  · rintro W (n | n | n)
    · exact (gives_fixed (v := low g (.inr (.inr n))) rfl).map _ u
    · exact (gives_fixed (v := low g (.inl (.inl (.inr (.kitKeys n))))) rfl).map _ u
    · exact (gives_fixed (v := low g (.inl (.inl (.inr (.coinKeys n))))) rfl).map _ u
theorem fixed_of_gives {Z α : Type} {V : Z → Type} {f : (z : Z) → V z} {c : Prog Z V α} {v} (h : Gives (byFun f) c v) : fixed f c = .pure v := by
  rw [fixed_eq_lawWith]
  exact (congrArg (PMF.map Prod.fst) (h ())).trans (PMF.pure_map _ _)
theorem fixed_statement (s : X.State) (j c) :
    fixed g (statement (truePorts key s).early (truePorts key s).late s.1 j c) = .pure (statementOf Y (low g) s.1 j c) := by
  rcases c with (_ | _) | (_ | _) <;> rfl
variable (C' key g) in
/-- The values for the name that a call may hash. -/
def valueFor (u : Sim Y C) : Bytes ⊕ Y.Deed C → Val Y C
  | .inr (.ask (.name j c)) => trueVal C' key g u (j, c) | .inr (.prove j c) => trueVal C' key g u (j, c) | _ => (fun c => plain c [], 0)
theorem fixed_valuing (u : Sim Y C) (x) : fixed g (valuing C' key u.up x) = .pure (valueFor C' key g u x) := by
  have e (j c) : fixed g (statement (truePorts key u.state).early (truePorts key u.state).late u.state.1 j c >>= fun S =>
      valOf C' (streams u.oath).2 j S <$> trueWorld key u.state (sourcesOf c) (streams u.oath).1) = .pure (trueVal C' key g u (j, c)) := by
    rw [fixed_bind, fixed_statement, PMF.pure_bind, fixed_map, fixed_of_gives (world_gives _ _ _), PMF.pure_map]; rfl
  rcases x with z | x
  · rfl
  cases x with
  | ask z => cases z <;> first | exact e .. | rfl
  | prove j c => exact e j c
  | _ => rfl
/-- The record after a call. -/
def after (g : Fns Y C) (v : Val Y C) : Y.Oracle C → Chains Y C → Chains Y C
  | .inr (.inl (.name j c)), R => (update R.1 (.name (j, c)) (R.1 (.name (j, c)) <|> full g (.name (j, c))), update R.2 (j, c) (R.2 (j, c) <|> some v))
  | .inr (.inl (.step r d e)), R => (update R.1 (.step r d e) (R.1 (.step r d e) <|> full g (.step r d e)), R.2)
  | _, R => R
theorem fixed_recording (v : Val Y C) (z R) : fixed g (recording v z R) = .pure (g z, after g v z R) := by
  rcases z with z | z | z
  · rfl
  · cases z <;> rfl
  · rfl
theorem fixed_recorded {α : Type} (v : Val Y C) (c : Y.Code C α) (R) : (fixed g (c.serve (recording v) R)).map Prod.fst = fixed g c := by
  induction c generalizing R with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih => exact (PMF.map_bind ..).trans (congrArg l.bind (funext fun b => ih b R))
  | ask z k ih =>
    show (fixed g (recording v z R >>= fun r => (k r.1).serve (recording v) r.2)).map _ = _
    rw [fixed_bind, fixed_recording, PMF.pure_bind]
    exact ih _ _
/-- One call of the simulated run, written out. -/
theorem onDeed_eq (x) (u : Sim Y C) : onDeed C' Q key g x u =
    (fixed g ((whole C' Q key x u.up).serve (recording (valueFor C' key g u x)) u.chains)).map fun r =>
      (r.1.1, ⟨u.count + deedFee x, r.2, u.failed ∨ Fails u.up.2.2.1 r.1.2.2.2.1 x r.1.1, r.1.2⟩) := by
  rw [onDeed, watch, fixed_bind, fixed_valuing, PMF.pure_bind, bind_pure_comp, fixed_map]
theorem fixed_whole (x) (u : Upper Y C) : fixed g (whole C' Q key x u) =
    (right C' Q key g x (u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2, ())).map fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1) :=
  ext_mean fun φ => by
    rw [After.mean_fixed, whole, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, lowered, mean_lawWith_serve, mean_lawWith_serve, mean_map, Sworn.right,
      under, mean_map]
    rfl
theorem onDeed_up (x) (u : Sim Y C) : (onDeed C' Q key g x u).map (fun r => (r.1, r.2.up)) = fixed g (whole C' Q key x u.up) := by
  rw [onDeed_eq, PMF.map_comp]
  exact fixed_recorded (valueFor C' key g u x) _ u.chains
/-- A call notes whether its signature has failed. -/
theorem step_failed {x u r u'} (h : Step C' Q key g x u r u') : u'.failed = (u.failed ∨ Fails u.book u'.book x r) := by
  rw [Step, onDeed_eq] at h
  obtain ⟨y, -, e⟩ := (PMF.mem_support_map_iff ..).1 h
  cases e
  rfl
end Watching
open Watching

theorem marginal : Marginal := fun _ _ _ _ _ _ _ _ _ _ _ x u => (onDeed_up x u).trans (fixed_whole x u.up)

end RobustTables.Blame
