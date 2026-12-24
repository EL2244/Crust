import RimeCapped.Proof.Any.End.Games
import RimeCapped.Proof.End.Flat
/-! # Any T of N: the simulator and the late box as one host -/
noncomputable section
namespace RimeCapped.Any.End
open Classical Finset Function Common Row
open RimeCapped.End (Table hro law_hro below beside_eq serve_hash via_forged)
open scoped ENNReal
variable {G : Sharing} {S : Source G}

structure Joint (S : Source G) where (s : Sim.State G) (b : Box.State S)
def readP (s : Sim.State G) (y : Bytes) : P Out := (s.written y).elim (call y) pure
/-- μ, the challenge input, and whether the forgery is valid and the simulator is not lost. -/
def finish (a : Rho × Mat) (o : Forgery) (s : Sim.State G) : P (Bytes × Bytes × Prop) :=
  s.key.elim (pure ([], [], False)) fun key => do
    let r ← recompute (readP s) (.of a key.2) o.1 o.2
    let v ← verify (readP s) (.of a key.2) o.1 o.2
    pure (r.1, r.1 ++ w1Encode r.2.1, ¬ s.lost ∧ v)

variable (a : Rho × Mat) (shown : Key G) (img : Vec 6 Fq → Vec 6 Fq)
def joint (c : Core.Call G) (u : Joint S) : P (c.Reply × Joint S) :=
  (fun r => (r.1.1, ⟨r.1.2, r.2⟩)) <$> (Sim.answer a.2 shown img c u.s).serve (below (Box.answer false S a.2)) u.b
/-- One step on the joint state and the table of H. -/
def step (c : Core.Call G) (x : Joint S × Table) : PMF (c.Reply × Joint S × Table) := under hro (joint a shown img) c x
def play (p : Core.Player G) (u : Joint S) : P (Joint S × Bytes × Bytes × Prop) :=
  p.serve (joint a shown img) u >>= fun r => (r.2, ·) <$> finish a r.1 r.2.s
variable (E : Sim.State G → Bytes → Bytes → Prop)
/-- The chance of a valid forgery with E. -/
def val (p : Core.Player G) (x : Joint S × Table) : ℝ≥0∞ :=
  mean (lawWith hro (play a shown img p x.1) x.2) fun r => ind (r.1.2.2.2 ∧ E r.1.1.s r.1.2.1 r.1.2.2.1)

theorem val_ret (o : Forgery) (x : Joint S × Table) : val a shown img E (.ret o) x =
    mean (lawWith hro (finish a o x.1.s) x.2) fun r => ind (r.1.2.2 ∧ E x.1.s r.1.1 r.1.2.1) := by
  unfold val play
  show mean (lawWith hro ((x.1, ·) <$> finish a o x.1.s) x.2) _ = _
  rw [mean_lawWith_map]
theorem val_eq (p : Core.Player G) (x : Joint S × Table) :
    val a shown img E p x = mean (lawWith (step a shown img) p x) fun r => val a shown img E (.ret r.1) r.2 := by
  simp only [val_ret]
  unfold val play
  rw [mean_lawWith_seq, mean_lawWith_serve]
  simp only [mean_lawWith_map]; rfl
theorem val_draw {β : Type} (l : PMF β) (k : β → Core.Player G) (x : Joint S × Table) :
    val a shown img E (.draw l k) x = mean l fun b => val a shown img E (k b) x := by
  simp only [val_eq a shown img E (k _)]; rw [val_eq]; exact mean_bind _ _ _
theorem val_ask (c : Core.Call G) (k : c.Reply → Core.Player G) (x : Joint S × Table) :
    val a shown img E (.ask c k) x = mean (step a shown img c x) fun r => val a shown img E (k r.1) r.2 := by
  simp only [val_eq a shown img E (k _)]; rw [val_eq]; exact mean_bind _ _ _

theorem serve_read (s : Sim.State G) (y : Bytes) (b : Box.State S) :
    (Sim.read s y).serve (below (Box.answer false S a.2)) b = (·, b) <$> readP s y := by
  unfold Sim.read readP
  cases s.written y with
  | none => exact serve_call _ _ _
  | some o => rfl
/-- The start of the joint state. -/
def start (S : Source G) : Joint S :=
  ⟨⟨none, .empty, fun _ => none, [], false⟩, ⟨fun _ => .empty, fun _ => none, fun _ => none, S.start⟩⟩
theorem run_eq (B : Core.Player G) (T : Table) :
    law (Box.run false S a.2 (Sim.ends a shown img E B)) T True = val a shown img E B (start S, T) := by
  rw [law_hro, ← mean_ind_true, mean_map, Box.run, beside_eq, mean_lawWith_map, Sim.ends, Sim.serve, serve_seq, serve_serve_pair,
    mean_lawWith_seq, mean_lawWith_map, val, play, mean_lawWith_seq]
  have e := serve_abs (fun u : Joint S => (u.s, u.b)) (h := joint a shown img) (h' := fun x (u : Sim.State G × Box.State S) =>
    (fun r => (r.1.1, r.1.2, r.2)) <$> (Sim.answer a.2 shown img x u.1).serve (below (Box.answer false S a.2)) u.2)
    (fun x u => by simp only [joint, Functor.map_map]) B (start S)
  erw [← e, mean_lawWith_map]
  refine mean_congr _ fun r _ => ?_
  simp only [mean_lawWith_map, finish]
  cases r.1.2.s.key with
  | none => simp
  | some key =>
    simp only [Option.elim_some, serve_map]
    rw [← via_forged, serve_hash _ _ _ _ (serve_read a r.1.2.s), via_forged]
    simp only [forged, mean_lawWith_map, mean_lawWith_seq, mean_lawWith_pure, and_assoc]
end RimeCapped.Any.End
