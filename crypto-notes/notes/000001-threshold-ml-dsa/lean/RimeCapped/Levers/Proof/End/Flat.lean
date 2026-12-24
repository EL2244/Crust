import RimeCapped.Levers.Proof.End.Games
import RimeCapped.Proof.End.Steps
/-! # The simulator and the late box as one host

The joint state also keeps, for each challenge input, the number of the last attempt that had it as the input of a candidate. -/
noncomputable section
namespace RimeCapped.Levers.End
open Classical Finset Function Common Levers.Row
open RimeCapped.End (Table hro law_hro hro_early hro_some hro_none mem_hro below serve_hash)
open scoped ENNReal
variable {ρ : Row} {α σ Q : Type} {R : Q → Type}

structure Joint (S : Source ρ) where (s : Sim.State ρ) (owner : Bytes → Option ℕ) (b : Box.State S)
/-- The challenge inputs of all candidates. -/
def inputs (o : Vec 6 Fq) (I : ρ.Places) (k : ρ.Index) (r : Vec 6 ℤ) (aim : Core.Aim ρ) (m : Fin ρ.G) : Bytes :=
  aim.mu ++ w1Encode (candidate I (position o I (k + aim.up) (steps I r + aim.fine)) m)
/-- The inputs at which a reveal aims the attempt j, if it does and none of them was met. -/
def aimedAt (j : ℕ) (aim : Option (Core.Aim ρ)) (s : Sim.State ρ) : Option (Fin ρ.G → Bytes) := match s.attempts j with
  | some ⟨_, _, k, _, .kept o I r⟩ => ((aim.filter (·.mu.length = 64)).map (inputs o I k r)).filter fun y => ¬ ∃ m, y m ∈ s.met
  | _ => none
/-- The inputs y now belong to the attempt j. -/
def claim (g : Bytes → Option ℕ) (y : Fin ρ.G → Bytes) (j : ℕ) (z : Bytes) : Option ℕ := if ∃ m, y m = z then some j else g z
def mark : Core.Call ρ → Sim.State ρ → (Bytes → Option ℕ) → Bytes → Option ℕ
  | .reveal j aim, s, g => (aimedAt j aim s).elim g fun y => claim g y j
  | _, _, g => g
def readP (s : Sim.State ρ) (y : Bytes) : P Out := (s.written y).elim (call y) pure
/-- μ, the challenge input, and whether the forgery is valid and the simulator is not lost. -/
def finish (a : Rho × Mat) (o : Forgery) (s : Sim.State ρ) : P (Bytes × Bytes × Prop) :=
  s.key.elim (pure ([], [], False)) fun key => do
    let r ← recompute (readP s) (.of a key.2) o.1 o.2
    let v ← verify (readP s) (.of a key.2) o.1 o.2
    pure (r.1, r.1 ++ w1Encode r.2.1, ¬ s.lost ∧ v)

variable {S : Source ρ} (a : Rho × Mat) (img : Vec 6 Fq → Vec 6 Fq)
def joint (c : Core.Call ρ) (u : Joint S) : P (c.Reply × Joint S) :=
  (fun r => (r.1.1, ⟨r.1.2, mark c u.s u.owner, r.2⟩)) <$> (Sim.answer img c u.s).serve (below (Box.answer false S a.2)) u.b
/-- One step on the joint state and the table of H. -/
def step (c : Core.Call ρ) (x : Joint S × Table) : PMF (c.Reply × Joint S × Table) := under hro (joint a img) c x
def play (p : Core.Player ρ) (u : Joint S) : P (Joint S × Bytes × Bytes × Prop) :=
  p.serve (joint a img) u >>= fun r => (r.2, ·) <$> finish a r.1 r.2.s
variable (E : Joint S → Bytes → Bytes → Prop)
/-- The chance of a valid forgery with E. -/
def val (p : Core.Player ρ) (x : Joint S × Table) : ℝ≥0∞ :=
  mean (lawWith hro (play a img p x.1) x.2) fun r => ind (r.1.2.2.2 ∧ E r.1.1 r.1.2.1 r.1.2.2.1)

theorem val_ret (o : Forgery) (x : Joint S × Table) : val a img E (.ret o) x =
    mean (lawWith hro (finish a o x.1.s) x.2) fun r => ind (r.1.2.2 ∧ E x.1 r.1.1 r.1.2.1) := by
  unfold val play
  show mean (lawWith hro ((x.1, ·) <$> finish a o x.1.s) x.2) _ = _
  rw [mean_lawWith_map]
theorem val_eq (p : Core.Player ρ) (x : Joint S × Table) :
    val a img E p x = mean (lawWith (step a img) p x) fun r => val a img E (.ret r.1) r.2 := by
  simp only [val_ret]
  unfold val play
  rw [mean_lawWith_seq, mean_lawWith_serve]
  simp only [mean_lawWith_map]; rfl
theorem val_draw {β : Type} (l : PMF β) (k : β → Core.Player ρ) (x : Joint S × Table) :
    val a img E (.draw l k) x = mean l fun b => val a img E (k b) x := by
  simp only [val_eq a img E (k _)]; rw [val_eq]; exact mean_bind _ _ _
theorem val_ask (c : Core.Call ρ) (k : c.Reply → Core.Player ρ) (x : Joint S × Table) :
    val a img E (.ask c k) x = mean (step a img c x) fun r => val a img E (k r.1) r.2 := by
  simp only [val_eq a img E (k _)]; rw [val_eq]; exact mean_bind _ _ _
theorem serve_read (s : Sim.State ρ) (y : Bytes) (b : Box.State S) :
    (Sim.read s y).serve (below (Box.answer false S a.2)) b = (·, b) <$> readP s y := by
  unfold Sim.read readP
  cases s.written y with
  | none => exact serve_call _ _ _
  | some o => rfl
/-- The start of the joint state. -/
def start (S : Source ρ) : Joint S :=
  ⟨⟨none, fun _ => none, fun _ => none, [], false, [], []⟩, fun _ => none, ⟨.empty, fun _ => none, S.start⟩⟩
theorem run_eq (F : Sim.State ρ → Bytes → Bytes → Prop) (B : Core.Player ρ) (T : Table) :
    law (Box.run false S a.2 (Sim.ends a img F B)) T True = val a img (fun u => F u.s) B (start S, T) := by
  rw [law_hro, ← mean_ind_true, mean_map, Box.run, RimeCapped.End.beside_eq, mean_lawWith_map, Sim.ends, Sim.serve, serve_seq, serve_serve_pair,
    mean_lawWith_seq, mean_lawWith_map, val, play, mean_lawWith_seq]
  have e := serve_abs (fun u : Joint S => (u.s, u.b)) (h := joint a img) (h' := fun x (u : Sim.State ρ × Box.State S) =>
    (fun r => (r.1.1, r.1.2, r.2)) <$> (Sim.answer img x u.1).serve (below (Box.answer false S a.2)) u.2)
    (fun x u => by simp only [joint, Functor.map_map]) B (start S)
  erw [← e, mean_lawWith_map]
  refine mean_congr _ fun r _ => ?_
  simp only [mean_lawWith_map, finish]
  cases r.1.2.s.key with
  | none => simp
  | some key =>
    simp only [Option.elim_some, serve_map]
    rw [← RimeCapped.End.via_forged, serve_hash _ _ _ _ (serve_read a r.1.2.s), RimeCapped.End.via_forged]
    simp only [forged, mean_lawWith_map, mean_lawWith_seq, mean_lawWith_pure, and_assoc]
end RimeCapped.Levers.End
