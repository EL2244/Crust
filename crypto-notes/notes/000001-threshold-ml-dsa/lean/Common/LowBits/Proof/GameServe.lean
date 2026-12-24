import Common.LowBits.Proof.Prog
import Common.LowBits.Proof.Plan
/-! # The probes, as the signing oracle serves them -/
noncomputable section
namespace Common.LowBits
open Classical Function
variable {Q α β γ : Type} {R : Q → Type}

abbrev Entry := Bytes × Option Sig
/-- The signing oracle of the games, for any signer. -/
def signer (sign : Bytes → Prog Q R (Option Sig)) :
    (x : Q ⊕ Bytes) → List Entry → Prog Q R (Two R (fun _ => Option Sig) x × List Entry)
  | .inl y, log => (·, log) <$> call y
  | .inr m, log => (fun s => (s, (m, s) :: log)) <$> sign m
theorem oracle_eq (W : World) (full : Bool) (χ : PMF Pair) (L : ℕ) (k : (Rho × Mat) × Pair) :
    (W.mldsa full χ L 55).oracle k = signer (Stock.sign W.hash 55 L k.1 k.2) :=
  funext fun x => by cases x <;> rfl
variable (sign : Bytes → Prog Q R (Option Sig))

/-- A run does not read the log that it starts from. -/
theorem serve_log (p : Prog (Q ⊕ Bytes) (Two R fun _ => Option Sig) α) (l log : List Entry) :
    p.serve (signer sign) (l ++ log) = (fun r => (r.1, r.2 ++ log)) <$> p.serve (signer sign) l := by
  induction p generalizing l with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b l)
  | ask x k ih =>
    show signer sign x (l ++ log) >>= (fun r => (k r.1).serve (signer sign) r.2) =
      _ <$> (signer sign x l >>= fun r => (k r.1).serve (signer sign) r.2)
    cases x with
    | inl y => simp only [signer, map_bind, bind_map_left, ih]
    | inr m => simp only [signer, map_bind, bind_map_left, ← List.cons_append, ih]
theorem serve_up (p : Prog Q R α) (log : List Entry) :
    (p.via fun y => call (R := Two R fun _ => Option Sig) (Sum.inl y)).serve (signer sign) log = (·, log) <$> p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem serve_each {Q' : Type} {R' : Q' → Type} {g : (x : Q') → List γ → Prog Q R (R' x × List γ)} {p : Prog Q' R' α}
    {p' : Prog Q R (α × γ)} (e : ∀ log, p.serve g log = (fun v => (v.1, v.2 :: log)) <$> p') (N : ℕ) (log : List γ) :
    (each N fun _ => p).serve g log =
      (fun v => (fun i => (v i).1, (List.ofFn fun i => (v i).2).reverse ++ log)) <$> each N fun _ => p' := by
  induction N generalizing log with
  | zero => exact congrArg Prog.ret (Prod.ext (Subsingleton.elim ..) rfl)
  | succ N ih =>
    simp only [each, serve_bind, e, ih, bind_map_left, map_bind, serve_pure, map_pure]
    refine congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg _ (Prod.ext (funext fun i => ?_) ?_)))
    · cases i using Fin.cases <;> rfl
    · simp [List.ofFn_succ]

/-- What follows the draw of the message in one probe: the row, with the entry of the log. -/
def probeOn (hash : Bytes → Prog Q R Out) (L : ℕ) (a : Rho × Mat) (s : Pair) (m : Bytes) :
    Prog Q R (Option Row × Entry) := do
  let answer ← Stock.sign hash 55 L a s m
  let r ← answer.elim (pure none) fun σ => do
    pure (some (Row.of a.2 (scaleUp (high (image a.2 s))) σ (sampleInBall (← hash σ.ct))))
  pure (r, m, answer)
def probeAt (hash : Bytes → Prog Q R Out) (pre : Bytes) (L : ℕ) (a : Rho × Mat) (s : Pair) :
    Prog Q R (Option Row × Entry) := sample (message pre) >>= probeOn hash L a s
theorem serve_probe (W : World) (pre : Bytes) (L : ℕ) (a : Rho × Mat) (s : Pair) (log : List Entry) :
    (probe W pre (a, scaleUp (high (image a.2 s)))).serve (signer (Stock.sign W.hash 55 L a s)) log =
      (fun v => (v.1, v.2 :: log)) <$> probeAt W.hash pre L a s := by
  simp only [probe, probeAt, probeOn, serve_bind, serve_sample, serve_call, signer, bind_map_left, map_bind]
  refine congrArg _ (funext fun m => congrArg _ (funext fun answer => ?_))
  cases answer with
  | none => rfl
  | some σ => simp only [Option.elim, serve_bind, serve_up, serve_pure, bind_map_left, bind_assoc, pure_bind, map_pure]

/-! ## The probes read the hash through its calls alone -/
theorem sign_via (hash : Bytes → Prog Q R Out) (L : ℕ) (a : Rho × Mat) (s : Pair) (m : Bytes) :
    (Stock.sign (call (R := fun _ => Out)) 55 L a s m).via hash = Stock.sign hash 55 L a s m := by
  simp only [Stock.sign, digest, Stock.attempt, challengeOf, via_bind, via_firstSome, via_call, via_pure, via_sample]
theorem probeAt_via (hash : Bytes → Prog Q R Out) (pre : Bytes) (L : ℕ) (a : Rho × Mat) (s : Pair) :
    (probeAt (call (R := fun _ => Out)) pre L a s).via hash = probeAt hash pre L a s := by
  simp only [probeAt, probeOn, via_bind, via_sample, sign_via, via_pure]
  refine congrArg _ (funext fun m => congrArg _ (funext fun answer => ?_))
  cases answer with
  | none => rfl
  | some σ => simp only [Option.elim, via_bind, via_call, via_pure]
theorem fixed_probeAt (H : Bytes → Out) (pre : Bytes) (L : ℕ) (a : Rho × Mat) (s : Pair) :
    (fixed H (probeAt (call (R := fun _ => Out)) pre L a s)).map Prod.fst = probeLaw H pre L a s := by
  rw [probeAt, fixed_bind, fixed_sample, PMF.map_bind, probeLaw]
  refine congrArg _ (funext fun m => ?_)
  have e : signLaw H L a s m = fixed H (Stock.sign (call (R := fun _ => Out)) 55 L a s m) := by
    rw [signLaw, run, ← sign_via]; exact fixed_via H _ _
  rw [probeOn, fixed_bind, PMF.map_bind, e, PMF.map]
  refine congrArg _ (funext fun answer => ?_)
  cases answer with
  | none => simp only [Option.elim, pure_bind, fixed_pure, PMF.pure_map, comp, Option.map]
  | some σ =>
    simp only [Option.elim, bind_assoc, pure_bind, fixed_bind, fixed_call, fixed_pure, PMF.pure_bind, PMF.pure_map, comp,
      Option.map, rowOf]
end Common.LowBits
