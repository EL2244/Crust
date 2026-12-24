import Glaze.Game.Proof.RimeKeys.Tools
/-! # Writing matrix and pair keys: cells that may be drawn early -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated (PairKeys)
open Generated.Plant (Hash₃ OnHash)
open Generated.Plant.Writing (Anew Host anew_indep leaves_bind leaves_all leaves_map leaves_mono upd upd_self upd_of_ne rare card_seed card_digest)
variable {ρ : Row} {Γ : Setting} {R : ℕ} {σ α β γ : Type}

/-! ## Cells -/
inductive Cell (ρ : Row) | ora (z : Ora₇ ρ) | key (z : Dig × Party ρ × Party ρ)
abbrev Cell.Val : Cell ρ → Type | ora z => z.Ans | key _ => B32
def Cell.law : (c : Cell ρ) → PMF c.Val | ora z => z.law | key _ => Common.unif B32
/-- The cells that only reads touch at level 2. -/
def Cell.Lazy : Cell ρ → Prop | ora (.coin ..) | ora (.pad ..) => False | _ => True
abbrev Cells (ρ : Row) := Tab (Cell.Val (ρ := ρ))
def cells (m : Mach Γ R) : Cells Γ.ρ | .ora z => m.table z | .key z => m.board.keys z
def put (m : Mach Γ R) (T : Cells Γ.ρ) : Mach Γ R := { m with table := fun z => T (.ora z), board := { m.board with keys := fun z => T (.key z) } }
theorem put_cells (m : Mach Γ R) : put m (cells m) = m := rfl
@[simp] theorem cells_put (m : Mach Γ R) (T) : cells (put m T) = T := funext fun c => by cases c <;> rfl
theorem put_ora (m : Mach Γ R) (T z a) : put m (update T (.ora z) a) = { put m T with table := update (put m T).table z a } := by
  have e : (fun w => update T (.ora z) a (.ora w)) = update (fun w => T (.ora w)) z a := funext fun w => by
    by_cases s : w = z
    · subst s; simp
    · rw [update_of_ne s, update_of_ne fun c => s (Cell.ora.inj c)]
  simp only [put, e, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
theorem put_key (m : Mach Γ R) (T z a) : put m (update T (.key z) a) = { put m T with board := { (put m T).board with
    keys := @update _ _ (fun a b => propDecidable (a = b)) (put m T).board.keys z a } } := by
  have e : (fun w => update T (.key z) a (.key w)) = @update _ _ (fun a b => propDecidable (a = b)) (fun w => T (.key w)) z a := funext fun w => by
    by_cases s : w = z
    · subst s; simp
    · unfold update; rw [dif_neg s, dif_neg fun c => s (Cell.key.inj c)]
  simp only [put, e, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
/-- An empty cell may be drawn at once. -/
def Fills (W : Cells ρ → ℝ≥0∞) : Prop := ∀ c T, c.Lazy → T c = none → W T = mean c.law fun a => W (update T c (some a))
namespace Fills
theorem mean {W : β → Cells ρ → ℝ≥0∞} (p : PMF β) (h : ∀ b, Fills (W b)) : Fills fun T => mean p fun b => W b T := fun c T l e => by
  rw [mean_comm]; exact congrArg _ (funext fun b => h b c T l e)
theorem read (c' : Cell ρ) {W : c'.Val → Cells ρ → ℝ≥0∞} (h : ∀ a, Fills (W a)) :
    Fills fun T => Common.mean (ro Cell.law c' T) fun r => W r.1 r.2 := fun c T l e => by
  by_cases s : c' = c
  · subst s
    simp only [ro_none _ e, mean_map]
    refine congrArg _ (funext fun a => ?_)
    rw [ro_some _ (update_self ..), mean_pure]
  · have k (a : c.Val) : update T c (some a) c' = T c' := update_of_ne s ..
    rcases t : T c' with _ | w
    · simp only [ro_none _ t, fun a => ro_none Cell.law ((k a).trans t), mean_map]
      rw [mean_comm]
      refine congrArg _ (funext fun w => ?_)
      rw [h w c _ l ((update_of_ne (Ne.symm s) ..).trans e)]
      simp only [update_comm s]
    · simp only [ro_some _ t, fun a => ro_some Cell.law ((k a).trans t), mean_pure]
      exact h w c T l e
theorem write {W : Cells ρ → ℝ≥0∞} (h : Fills W) {c' : Cell ρ} (n : ¬ c'.Lazy) (a) : Fills fun T => W (update T c' a) := fun c T l e => by
  have s : c' ≠ c := fun s => n (s ▸ l)
  simp only [h c _ l ((update_of_ne (Ne.symm s) ..).trans e), update_comm s]
theorem look {W : γ → Cells ρ → ℝ≥0∞} (h : ∀ a, Fills (W a)) {g : Cells ρ → γ} (hg : ∀ c T a, c.Lazy → g (update T c a) = g T) :
    Fills fun T => W (g T) T := fun c T l e => by
  simp only [hg c T _ l]; exact h _ c T l e
end Fills

/-! ## The machine in parts -/
variable (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (j i : Party Γ.ρ) (run : ℕ)
/-- The state after the view gets the number `r`. -/
def counted (m : Mach Γ R) (v : Entries Γ.ρ) (s : Party Γ.ρ → B32) (r : Fin R) : Mach Γ R :=
  { m with count := m.count + 1, number := update m.number v (some r), coins := update m.coins v s }
theorem numbering_two (X v c) (m : Mach Γ R) : numbering j 2 X v c m =
    pure (if h : m.count < R then counted m v (coinsOf j m.table v c) ⟨_, h⟩ else m) := by
  unfold numbering; split <;> rfl
theorem coin_high {k} (hk : 2 ≤ k) (X v) (m : Mach Γ R) : answer test C j k X (.act j run (.coin v)) m =
    sample (Common.unif B32) >>= fun c => (c, ·) <$> numbering j k X v c (m.write (.coin j c) (v j).digest) := by
  simp only [answer, if_pos hk, if_true]
/-- Salt and matrix are read again. -/
def ahead (t : Trail Γ.ρ) (salt : Dig) (A : Mat) (m : Mach Γ R) : OnHash Γ (Unit × Mach Γ R) :=
  m.read (.salt (t.step 1) (m.coins (t.step 1))) >>= fun r => (fun r' => ((),
    { r'.2 with seed := update r'.2.seed (t.step 1) (r.1.1, r.1.2, r'.1) }.halt (salt ≠ r.1.1 ∨ A ≠ r'.1))) <$> r.2.read (.matrix r.1.2)
/-- The entry of round 3, from the piece. -/
def back (t : Trail Γ.ρ) (A : Mat) (p : Option Pair) (m : Mach Γ R) : OnHash Γ (Option (Dig × Image) × Mach Γ R) :=
  p.elim (pure (none, m)) fun p => if i = j then (some ·, { m with piece := update m.piece (i, run) p }) <$> sample (Common.unif (Dig × Image)) else
    sample (Common.unif B32) >>= fun op => (fun r => (some (r.1.1, image A p + r.1.2), r.2)) <$>
      { m with piece := update m.piece (i, run) p, op := update m.op (i, run) op }.read (.pad t i op)
theorem hide_two (X t salt A) (m : Mach Γ R) : answer test C j 2 X (.act i run (.hide t salt A)) m =
    ahead t salt A m >>= fun r => sample (samples.map (piece test)) >>= fun p => back j i run t A p r.2 := by
  simp only [answer, ahead, back, Nat.reduceLeDiff, if_false, le_refl, true_and]
  rw [LawfulMonad.bind_assoc]; refine congrArg _ (funext fun r => ?_); rw [_root_.bind_map_left]
theorem hide_three (X t salt A) (m : Mach Γ R) : answer test C j 3 X (.act i run (.hide t salt A)) m =
    ahead t salt A m >>= fun r => back j i run t A ((r.2.number (t.step 1)).bind fun r => (X r).2.1 i) r.2 := by
  simp only [answer, ahead, back, Nat.reduceLeDiff, if_true, le_refl, true_and, pure_bind]
  rw [LawfulMonad.bind_assoc]; refine congrArg _ (funext fun r => ?_); rw [_root_.bind_map_left]
variable {test C j i run}
theorem allows_put {n Qr runs} (m : Mach Γ R) (T y) : (put m T).Allows C j n Qr runs y ↔ m.Allows C j n Qr runs y := by
  rcases y with _ | _ | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try cases x
  all_goals rfl

/-! ## Steps that keep the freedom to draw a cell early -/
def Keeps (H : Host Γ σ) (f : Mach Γ R → OnHash Γ (β × Mach Γ R)) : Prop := ∀ F : (β × Mach Γ R) × σ → ℝ≥0∞,
  (∀ a m h, Fills fun T => F ((a, put m T), h)) → ∀ m h, Fills fun T => mean (lawWith H (f (put m T)) h) F
namespace Keeps
variable {H : Host Γ σ} {f : Mach Γ R → OnHash Γ (β × Mach Γ R)}
theorem off (e : ∀ m T, f (put m T) = (fun r => (r.1, put r.2 T)) <$> f m) : Keeps H f := fun F hF m h => by
  simp only [e, mean_lawWith_map]; exact .mean _ fun r => hF _ _ _
theorem bind {g : β → Mach Γ R → OnHash Γ (γ × Mach Γ R)} (hf : Keeps H f) (hg : ∀ a, Keeps H (g a)) :
    Keeps H fun m => f m >>= fun r => g r.1 r.2 := fun F hF m h => by
  simp only [mean_lawWith_seq]; exact hf _ (fun a m h => hg a F hF m h) m h
theorem draw (p : PMF γ) {g : γ → Mach Γ R → OnHash Γ (β × Mach Γ R)} (hg : ∀ a, Keeps H (g a)) :
    Keeps H fun m => sample p >>= fun a => g a m := fun F hF m h => by
  simp only [mean_lawWith_sample_seq]; exact .mean _ fun a => hg a F hF m h
theorem map (hf : Keeps H f) (w : β → γ) {u : β → Mach Γ R → Mach Γ R} (e : ∀ a m T, u a (put m T) = put (u a m) T) :
    Keeps H fun m => (fun r => (w r.1, u r.1 r.2)) <$> f m := fun F hF m h => by
  simp only [mean_lawWith_map]; exact hf _ (fun a m h => by simpa only [e] using hF (w a) (u a m) h) m h
theorem pre (hf : Keeps H f) {u : Mach Γ R → Mach Γ R} (e : ∀ m T, u (put m T) = put (u m) T) : Keeps H fun m => f (u m) :=
  fun F hF m h => by simpa only [e] using hf F hF (u m) h
theorem given {g : γ → Mach Γ R → OnHash Γ (β × Mach Γ R)} (hg : ∀ a, Keeps H (g a)) {a : Mach Γ R → γ}
    (e : ∀ m T c b, c.Lazy → a (put m (update T c b)) = a (put m T)) : Keeps H fun m => g (a m) m := fun F hF m h =>
  Fills.look (W := fun x T => mean (lawWith H (g x (put m T)) h) F) (fun x => hg x F hF m h) (g := fun T => a (put m T))
    fun c T b l => e m T c b l
theorem write (hf : Keeps H f) {z : Ora₇ Γ.ρ} (n : ¬ (Cell.ora z).Lazy) (a) : Keeps H fun m => f (m.write z a) := fun F hF m h => by
  simpa only [put_ora, Mach.write] using (hf F hF m h).write n (some a)
theorem ret (a : β) : Keeps H fun m : Mach Γ R => pure (a, m) := off fun _ _ => rfl
theorem serve {Q : Type} {A : Q → Type} {k : (x : Q) → Mach Γ R → OnHash Γ (A x × Mach Γ R)} (hk : ∀ x, Keeps H (k x)) (p : Prog Q A β) :
    Keeps H (p.serve k) := by
  induction p with
  | ret a => exact ret a
  | draw l f ih => exact draw l ih
  | ask x f ih => exact (hk x).bind ih
theorem cell (c : Cell Γ.ρ) {f : Mach Γ R → OnHash Γ (c.Val × Mach Γ R)} (e : ∀ m T, f (put m T) =
    (T c).elim ((fun a => (a, put m (update T c (some a)))) <$> sample c.law) fun a => pure (a, put m T)) : Keeps H f := fun F hF m h => by
  have this (T) : mean (lawWith H (f (put m T)) h) F = mean (ro Cell.law c T) fun r => F ((r.1, put m r.2), h) := by
    rw [e]
    rcases t : T c with _ | a
    · simp only [Option.elim_none, mean_lawWith_map, mean_lawWith_sample, ro_none _ t, mean_map]
    · simp only [Option.elim_some, mean_lawWith_pure, ro_some _ t, mean_pure]
  simp only [this]; exact .read c fun a => hF a m h
theorem read (z : Ora₇ Γ.ρ) : Keeps H fun m : Mach Γ R => m.read z := cell (.ora z) fun m T => by simp only [put_ora]; rfl
theorem still (p : OnHash Γ β) : Keeps H fun m : Mach Γ R => (·, m) <$> p := off fun m T => by simp only [Functor.map_map]
theorem ite {c : Prop} [Decidable c] {g : Mach Γ R → OnHash Γ (β × Mach Γ R)} (hf : Keeps H f) (hg : Keeps H g) :
    Keeps H fun m => if c then f m else g m := by split <;> assumption
theorem ask (C : Finset (Party Γ.ρ)) (c x) : Keeps H fun m : Mach Γ R => m.ask C c x := by
  cases x with
  | sign x => cases c <;> exact off fun _ _ => rfl
  | check l x => exact off fun _ _ => rfl
  | key salt l =>
    rcases c with _ | i
    · exact off fun _ _ => rfl
    · refine cell (.key (salt, min i l, max i l)) fun m T => ?_
      simp only [put_key, Mach.ask, board, Option.elim_some, Game.cell]
      show _ <$> _ <$> (T (.key (salt, min i l, max i l))).elim _ _ = _
      cases T (.key (salt, min i l, max i l)) <;> rfl
  | coins x y =>
    refine off fun m T => ?_
    simp only [Mach.ask, board]
    by_cases k : m.board.Certified x
    · rw [if_pos k, if_pos (show (put m T).board.Certified x from k)]; rfl
    · rw [if_neg k, if_neg (show ¬ (put m T).board.Certified x from k)]; rfl
theorem stepOn (C : Finset (Party Γ.ρ)) (i run x y z) : Keeps H fun m : Mach Γ R => m.stepOn C i run x y z :=
  serve (fun y => by cases y; exacts [still _, ask C _ _]) _
theorem ahead (t salt A) : Keeps H (ahead (R := R) t salt A) := by
  have one (s) := (read (H := H) (R := R) (.salt (t.step 1) s)).bind fun y => (read (.matrix y.2)).map (fun _ => ())
    (u := fun A' m => { m with seed := update m.seed (t.step 1) (y.1, y.2, A') }.halt (salt ≠ y.1 ∨ A ≠ A')) fun _ _ _ => rfl
  exact given one (a := fun m => m.coins (t.step 1)) fun _ _ _ _ _ => rfl
theorem back (j i run t A p) : Keeps H (back (R := R) j i run t A p) := by
  rcases p with _ | p
  · exact ret _
  · exact ite (off fun _ _ => rfl) (draw _ fun op => ((read (.pad t i op)).map (fun a => some (a.1, image A p + a.2)) (u := fun _ m => m) fun _ _ _ => rfl).pre
      (u := fun m => { m with piece := update m.piece (i, run) p, op := update m.op (i, run) op }) fun _ _ => rfl)
variable (test C j)
theorem answer (X y) : Keeps H (answer (R := R) test C j 2 X y) := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact still _
  · exact read _
  · exact ask C c x
  cases x with
  | ora z => exact read _
  | sign x => exact ask C _ (.sign x)
  | check l x => exact ask C _ (.check l x)
  | toss => exact ite (still _) (draw _ fun c => (read (.coin i c)).pre (u := fun m => { m with coin := update m.coin (i, run) c }) fun _ _ => rfl)
  | coin v =>
    by_cases e : i = j; swap
    · simp only [funext fun m : Mach Γ R => show Plant.answer test C j 2 X (.act i run (.coin v)) m = pure (m.coin (i, run), m) from if_neg e]
      exact off fun _ _ => rfl
    subst e
    simp only [funext fun m : Mach Γ R => coin_high test C i run (k := 2) le_rfl X v m, numbering_two]
    refine draw _ fun c => write (f := fun m => pure (c, if h : m.count < R then counted m v (coinsOf i m.table v c) ⟨_, h⟩ else m)) ?_ id _
    refine given (g := fun s m => pure (c, if h : m.count < R then counted m v s ⟨_, h⟩ else m)) (a := fun m => coinsOf i m.table v c)
      (fun s => off fun m T => ?_) fun m T c b l => ?_
    · by_cases h : m.count < R
      · rw [dif_pos h, dif_pos (show (put m T).count < R from h)]; rfl
      · rw [dif_neg h, dif_neg (show ¬ (put m T).count < R from h)]; rfl
    · have this (i s) : update T c b (.ora (.coin i s)) = T (.ora (.coin i s)) := update_of_ne (fun e => by subst e; exact l) ..
      funext i; simp only [coinsOf, put, this]
  | hide t salt A =>
    rw [funext fun m : Mach Γ R => hide_two test C j i run X t salt A m]
    exact (ahead t salt A).bind (g := fun _ m => sample (samples.map (piece test)) >>= fun p => Writing.back j i run t A p m)
      fun _ => draw _ fun p => back j i run t A p
  | «open» t =>
    refine ite ?_ (off fun _ _ => rfl)
    have one (y : Image) := draw (H := H) (R := R) (Common.unif B32) fun op =>
      (ret op).write (z := .pad (t.take 2) j op) id ((t.step 3 j).digest, (t.step 3 j).hidden - y)
    exact given one (a := fun m => image (m.seed (t.step 1)).2.2 (m.piece (i, run))) fun _ _ _ _ _ => rfl
  | keep x => exact off fun _ _ => rfl
  | load x =>
    exact (serve (fun l => ask C (some i) (.key x.salt l)) (each (M := Prog (Party Γ.ρ) fun _ => B32) _ call)).bind (g := fun pair m => pure (True,
      { m with states := update m.states (i, x, process run) ((m.states (i, x, process run)).or (some (x.start i ((m.boxes (i, x)).getD 0) pair))) }))
      fun _ => off fun _ _ => rfl
  | session x y =>
    have one (o : Option (scheme₃ Γ).State) : Keeps H fun m : Mach Γ R => o.elim (pure (none, m)) fun z => (fun r => (some r.1.1.1,
        { r.2 with states := update r.2.states (i, x, process run) (some r.1.2) })) <$> m.stepOn C i run x y z := by
      rcases o with _ | z
      · exact ret _
      · exact (stepOn C i run x y z).map (fun a => some a.1.1) (u := fun a m => { m with states := update m.states (i, x, process run) (some a.2) })
          fun _ _ _ => rfl
    exact given one (a := fun m => m.states (i, x, process run)) fun _ _ _ _ _ => rfl
theorem machine (n Qr runs X y) : Keeps H (machine (R := R) test C j n Qr runs 2 X y) := by
  have after (a) (m : Mach Γ R) (T) : (put m T).after y a = put (m.after y a) T := by
    rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try rfl
    cases x <;> first | rfl | (cases a <;> rfl)
  have before : Keeps H fun m : Mach Γ R => Plant.answer test C j 2 X y (m.before j y) := by
    rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try exact answer test C j X _
    cases x with
    | «open» t =>
      refine given (g := fun s m => Plant.answer test C j 2 X (.act i run (.open t))
        (if i = j then { m with echo := update m.echo (t.step 1) (some (t, s)) } else m))
        (a := fun m l => if l = j then 0 else imageOf m.table t l) (fun s => (answer test C j X _).pre
          (u := fun m => if i = j then { m with echo := update m.echo (t.step 1) (some (t, s)) } else m) fun _ _ => by split <;> rfl)
        fun m T c b l => ?_
      have this (t i s) : update T c b (.ora (.pad t i s)) = T (.ora (.pad t i s)) := update_of_ne (fun e => by subst e; exact l) ..
      simp only [imageOf, put, this]
    | _ => exact answer test C j X _
  exact (before.pre (u := fun m => m.halt (¬ m.Allows C j n Qr runs y)) fun m T => by rw [propext (allows_put m T y)]; rfl).map id
    (u := fun a m => m.after y a) after
end Keeps
/-- At level 2 an empty cell may be drawn before the rest of the run. -/
theorem run_fills {n Qr runs} (H : Host Γ σ) (X) (D : Prog (Inner Γ) Inner.Ans α) (F : (α × Mach Γ R) × σ → ℝ≥0∞)
    (hF : ∀ a m h, Fills fun T => F ((a, put m T), h)) (m h) :
    Fills fun T => mean (lawWith H (D.serve (machine test C j n Qr runs 2 X) (put m T)) h) F :=
  Keeps.serve (Keeps.machine test C j n Qr runs X) D F hF m h

end Glaze.Game.RimeKeys.Plant.Writing
