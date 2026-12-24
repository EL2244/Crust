import RimeCapped.Proof.End.Games
/-! # The simulator and the late box as one host

The joint state also keeps, for each challenge input, the number of the last attempt that was aimed at it. -/
noncomputable section
namespace RimeCapped.End
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {α σ Q : Type} {R : Q → Type}

abbrev Table := Bytes → Option Out
/-- H as a random oracle with the table of its values. -/
abbrev hro : (y : Bytes) → Table → PMF (Out × Table) := ro fun _ : Bytes => unif Out
theorem law_hro (p : P α) (T : Table) : law p T = (lawWith hro p T).map Prod.fst := by rw [law_eq_lazy, lazy_eq_lawWith]; rfl
theorem hro_early (p : P α) {T : Table} {y : Bytes} (h : T y = none) (φ : α → ℝ≥0∞) : mean (lawWith hro p T) (fun r => φ r.1) =
    mean (unif Out) fun o => mean (lawWith hro p (update T y (some o))) fun r => φ r.1 := by
  convert ro_early (fun _ : Bytes => unif Out) y p T h (φ := fun r => φ r.1) fun _ _ _ => rfl
theorem hro_some {T : Table} {y : Bytes} {o : Out} (h : T y = some o) : hro y T = .pure (o, T) := ro_some _ h
theorem hro_none {T : Table} {y : Bytes} (h : T y = none) : hro y T = (unif Out).map fun o => (o, update T y (some o)) := by
  convert ro_none (fun _ : Bytes => unif Out) h
theorem mem_hro {T : Table} {y : Bytes} {r : Out × Table} (h : r ∈ (hro y T).support) : r.2 = update T y (some r.1) := by
  convert (mem_ro (fun _ : Bytes => unif Out) h).1
def below (h : (x : Q) → σ → PMF (R x × σ)) : (x : Bytes ⊕ Q) → σ → P (Two (fun _ => Out) R x × σ)
  | .inl y, s => (·, s) <$> call y
  | .inr x, s => sample (h x s)
theorem beside_eq (h : (x : Q) → σ → PMF (R x × σ)) (p : Beside R α) (s : σ) : beside h p s = Prod.fst <$> p.serve (below h) s := by
  unfold beside; congr 2

structure Joint (S : Source ρ) where (s : Sim.State ρ) (owner : Bytes → Option ℕ) (b : Box.State S)
/-- The input at which a reveal aims the attempt j, if it does. -/
def aimedAt (A : Mat) (j : ℕ) (aim : Option (Core.Aim ρ)) (s : Sim.State ρ) : Option Bytes := match s.attempts j with
  | some ⟨_, _, k, _, .kept e I r⟩ =>
    (aim.filter (·.mu.length = 64)).map fun aim => aim.mu ++ w1Encode (highs A e I (k + aim.up) (steps I r + aim.fine))
  | _ => none
def mark (A : Mat) : Core.Call ρ → Sim.State ρ → (Bytes → Option ℕ) → Bytes → Option ℕ
  | .reveal j aim, s, g => (aimedAt A j aim s).elim g fun y => update g y (some j)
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
  (fun r => (r.1.1, ⟨r.1.2, mark a.2 c u.s u.owner, r.2⟩)) <$> (Sim.answer a.2 img c u.s).serve (below (Box.answer false S a.2)) u.b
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
/-- The value of H at a new input may be drawn first. -/
theorem val_early (p : Core.Player ρ) (u : Joint S) {T : Table} {y : Bytes} (h : T y = none) :
    val a img E p (u, T) = mean (unif Out) fun o => val a img E p (u, update T y (some o)) :=
  hro_early (play a img p u) h fun r => ind (r.2.2.2 ∧ E r.1 r.2.1 r.2.2.1)

theorem serve_hash (h : (x : Q) → σ → PMF (R x × σ)) (p : P α) (g : Bytes → Beside R Out) (g' : Bytes → P Out)
    (e : ∀ y b, (g y).serve (below h) b = (·, b) <$> g' y) (b : σ) : (p.via g).serve (below h) b = (·, b) <$> p.via g' := by
  rw [serve_via, ← serve_still]; congr 1; funext y b; exact e y b
theorem serve_read (s : Sim.State ρ) (y : Bytes) (b : Box.State S) :
    (Sim.read s y).serve (below (Box.answer false S a.2)) b = (·, b) <$> readP s y := by
  unfold Sim.read readP
  cases s.written y with
  | none => exact serve_call _ _ _
  | some o => rfl
theorem via_forged {Q' : Type} {R' : Q' → Type} (g : Bytes → Prog Q' R' Out) (k : PK) (o : Forgery) (new : Bytes → Bytes → Prop) :
    (forged (call : Bytes → P Out) k o new).via g = forged g k o new := by
  simp only [forged, via_bind, via_pure, via_recompute', via_verify', via_call]
/-- The start of the joint state. -/
def start (S : Source ρ) : Joint S :=
  ⟨⟨none, fun _ => none, fun _ => none, [], false, [], []⟩, fun _ => none, ⟨.empty, fun _ => none, S.start⟩⟩
theorem run_eq (F : Sim.State ρ → Bytes → Bytes → Prop) (B : Core.Player ρ) (T : Table) :
    law (Box.run false S a.2 (Sim.ends a img F B)) T True = val a img (fun u => F u.s) B (start S, T) := by
  rw [law_hro, ← mean_ind_true, mean_map, Box.run, beside_eq, mean_lawWith_map, Sim.ends, Sim.serve, serve_seq, serve_serve_pair,
    mean_lawWith_seq, mean_lawWith_map, val, play, mean_lawWith_seq]
  have e := serve_abs (fun u : Joint S => (u.s, u.b)) (h := joint a img) (h' := fun x (u : Sim.State ρ × Box.State S) =>
    (fun r => (r.1.1, r.1.2, r.2)) <$> (Sim.answer a.2 img x u.1).serve (below (Box.answer false S a.2)) u.2)
    (fun x u => by simp only [joint, Functor.map_map]) B (start S)
  erw [← e, mean_lawWith_map]
  refine mean_congr _ fun r _ => ?_
  simp only [mean_lawWith_map, finish]
  cases r.1.2.s.key with
  | none => simp [mean_lawWith_pure]
  | some key =>
    simp only [Option.elim_some, serve_map]
    rw [← via_forged, serve_hash _ _ _ _ (serve_read a r.1.2.s), via_forged]
    simp only [forged, mean_lawWith_map, mean_lawWith_seq, mean_lawWith_pure, and_assoc]
end RimeCapped.End
