import Glaze.Game.Proof.RimeKeys.Plan
import Glaze.Game.Proof.Generated.PlantWrites
/-! # Tools that the hops share -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated.Plant (Hash₃ OnHash)
open Generated.Plant.Writing (leaves_bind leaves_all leaves_map leaves_mono leaves_serve)
variable {Γ : Setting} {R k : ℕ} {α β : Type} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {j : Party Γ.ρ} {n : Numbers} {Qr : ℕ}
  {runs : Party Γ.ρ → ℕ} {m : Mach Γ R}

theorem halt_of (m : Mach Γ R) {P : Prop} (h : ¬ P) : m.halt P = m := by simp [Mach.halt, h]
variable (test) in
theorem machine_of {X y} (h : m.Allows C j n Qr runs y) : machine test C j n Qr runs k X y m =
    (fun r => (r.1, r.2.after y r.1)) <$> answer test C j k X y (m.before j y) := by rw [machine, halt_of m (not_not.2 h)]
/-- A property of all values of a map. -/
theorem leaves_any {Q : Type} {A : Q → Type} (p : Prog Q A α) {f : α → β} {P : β → Prop} (h : ∀ a, P (f a)) : Leaves P (f <$> p) :=
  leaves_map (leaves_all (P := fun _ => True) _ fun _ => trivial) fun a _ => h a
/-- An invariant of the host. -/
theorem leaves_host {Q Q' τ : Type} {A : Q → Type} {A' : Q' → Type} {I : τ → Prop} {h : (x : Q) → τ → Prog Q' A' (A x × τ)}
    (keep : ∀ x s, I s → Leaves (fun r => I r.2) (h x s)) (p : Prog Q A α) {s} (hs : I s) : Leaves (fun r => I r.2) (p.serve h s) :=
  leaves_mono (leaves_serve keep (leaves_all (P := fun _ => True) _ fun _ => trivial) hs) fun _ r => r.2

/-! ## The longer answers in parts -/
variable (j k) in
theorem answer_coin (X run v) (m : Mach Γ R) : answer test C j k X (.act j run (.coin v)) m =
    (if 2 ≤ k then sample (Common.unif B32) else pure (m.coin (j, run))) >>= fun c =>
      (c, ·) <$> numbering j k X v c (if 2 ≤ k then m.write (.coin j c) (v j).digest else m) := by
  rw [answer, if_pos rfl]; dsimp only; split <;> rfl
/-- The two repeated reads before a piece is hidden. -/
def front (t : Trail Γ.ρ) (salt : Dig) (A : Mat) (m : Mach Γ R) : OnHash Γ (Mach Γ R) :=
  m.read (.salt (t.step 1) (m.coins (t.step 1))) >>= fun r => (fun r' =>
    { r'.2 with seed := update r'.2.seed (t.step 1) (r.1.1, r.1.2, r'.1) }.halt (salt ≠ r.1.1 ∨ A ≠ r'.1)) <$> r.2.read (.matrix r.1.2)
variable (j k) in
/-- The entry of round 3, for the piece `p`. -/
def cover (i : Party Γ.ρ) (run : ℕ) (t : Trail Γ.ρ) (A : Mat) (m : Mach Γ R) (p : Pair) : OnHash Γ (Option (Dig × Image) × Mach Γ R) :=
  if 2 ≤ k ∧ i = j then (some ·, { m with piece := update m.piece (i, run) p }) <$> sample (Common.unif (Dig × Image)) else
    sample (Common.unif B32) >>= fun op => (fun r => (some (r.1.1, image A p + r.1.2), r.2)) <$>
      { m with piece := update m.piece (i, run) p, op := update m.op (i, run) op }.read (.pad t i op)
variable (j k) in
theorem answer_hide (X i run t salt A) (m : Mach Γ R) : answer test C j k X (.act i run (.hide t salt A)) m = front t salt A m >>= fun m =>
    (if 3 ≤ k then pure ((m.number (t.step 1)).bind fun r => (X r).2.1 i) else sample (samples.map (piece test))) >>= fun p =>
      p.elim (pure (none, m)) (cover k j i run t A m) := by
  rw [answer, front, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun ⟨y, m⟩ => ?_)
  rw [_root_.bind_map_left]
  dsimp only
  refine congrArg _ (funext fun ⟨A', m⟩ => ?_)
  dsimp only; split <;> rfl

/-! ## A stop stays -/
theorem read_stop (h : m.stop) (z) : Leaves (fun r => r.2.stop) (m.read z) := by
  unfold Mach.read; cases m.table z
  exacts [fun _ => h, h]
theorem ask_stop (h : m.stop) (c x) : Leaves (fun r => r.2.stop) (m.ask C c x) := leaves_any _ fun _ => h
theorem stepOn_stop (h : m.stop) (i run x y z) : Leaves (fun r => r.2.stop) (m.stepOn C i run x y z) :=
  leaves_host (I := fun m : Mach Γ R => m.stop) (fun y _ s => by cases y; exacts [leaves_any _ fun _ => s, ask_stop s (some i) (.coins x _)]) _ h
theorem numbering_stop (h : m.stop) (X v c) : Leaves (fun r => r.stop) (numbering j k X v c m) := by
  unfold numbering; split
  · dsimp only; split
    exacts [leaves_any _ fun _ => .inl h, h]
  · exact h
theorem front_stop (h : m.stop) (t salt A) : Leaves (fun r => r.stop) (front t salt A m) :=
  leaves_bind (read_stop h _) fun _ a => leaves_map (read_stop a _) fun _ b => .inl b
theorem answer_stop (X y) (h : m.stop) : Leaves (fun r => r.2.stop) (answer test C j k X y m) := by
  have all {γ : Type} (p : OnHash Γ γ) : Leaves (fun _ => True) p := leaves_all _ fun _ => trivial
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact leaves_any _ fun _ => h
  · exact read_stop h _
  · exact ask_stop h ..
  cases x with
  | ora z => exact read_stop h _
  | sign x => exact ask_stop h _ (.sign x)
  | check l x => exact ask_stop h _ (.check l x)
  | toss => rw [answer]; split; exacts [leaves_any _ fun _ => h, leaves_bind (all _) fun c _ => read_stop (by exact h) (.coin i c)]
  | coin v =>
    by_cases e : i = j
    · subst e; rw [answer_coin]
      refine leaves_bind (all _) fun c _ => leaves_map (numbering_stop ?_ X v c) fun _ s => s
      split <;> exact h
    · rw [answer, if_neg e]; exact h
  | hide t salt A =>
    rw [answer_hide]
    refine leaves_bind (front_stop h ..) fun m b => leaves_bind (all _) fun p _ => ?_
    cases p
    · exact b
    · rw [Option.elim_some, cover]; split
      exacts [leaves_any _ fun _ => b, leaves_bind (all _) fun _ _ => leaves_map (read_stop (by exact b) _) fun _ s => s]
  | «open» t => rw [answer]; split; exacts [leaves_any _ fun _ => h, h]
  | keep x => exact h
  | load x =>
    refine leaves_bind (leaves_host (I := fun m : Mach Γ R => m.stop) (fun l _ s => ask_stop s _ (.key x.salt l)) _ h) fun r s => ?_
    show (if 4 ≤ k then _ else _ : Mach Γ R).stop
    split <;> exact s
  | session x y =>
    rw [answer]; dsimp only; split
    · generalize (if (i, x, process run) ∈ m.loaded then m.merged (i, x) else none) = o; cases o
      · exact h
      · dsimp only [Option.elim]; split
        exacts [leaves_map (stepOn_stop h ..) fun _ s => s, h]
    · cases m.states _
      exacts [h, leaves_map (stepOn_stop h ..) fun _ s => s]
theorem before_stop (y) : (m.before j y).stop = m.stop := by
  rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try rfl
  cases x <;> first | rfl | (simp only [Mach.before]; split <;> rfl)
theorem after_stop (y a) : (m.after y a).stop = m.stop := by
  rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try rfl
  cases x <;> first | rfl | (cases a <;> rfl)
theorem machine_stop (X y) (h : m.stop ∨ ¬ m.Allows C j n Qr runs y) : Leaves (fun r => r.2.stop) (machine test C j n Qr runs k X y m) :=
  leaves_map (answer_stop X y ((before_stop y).mpr h)) fun _ s => (after_stop ..).mpr s
theorem run_stop (X) (D : Prog (Inner Γ) Inner.Ans α) (h : m.stop) : Leaves (fun r => r.2.stop) (D.serve (machine test C j n Qr runs k X) m) :=
  leaves_host (I := fun m : Mach Γ R => m.stop) (fun y _ s => machine_stop X y (.inl s)) D h

/-! ## The end of a run -/
/-- A test of the end that is at most 1 and counts nothing after a stop. -/
structure Final {σ : Type} (φ : (α × Mach Γ R) × σ → ℝ≥0∞) : Prop where
  one : ∀ r, φ r ≤ 1
  stop : ∀ r, r.1.2.stop → φ r = 0
/-- The test at the end of `chance`. -/
def ending (j : Party Γ.ρ) (r : (Result Γ × Mach Γ R) × (world₃ Γ).env.σ) : ℝ≥0∞ :=
  mean (lawWith (world₃ Γ).env.answer (accepts (world₃ Γ).hash 55 r.1.1.1.k.pk r.1.1.2.1 r.1.1.2.2) r.2) fun z =>
    ind (z.1 ∧ r.1.2.Won j r.1.1.1 r.1.1.2.1)
theorem chance_eq (k) (D : Caller Γ) : chance R test C j n Qr runs k D = (mean (world₃ Γ).env.start fun h => mean (draws test R) fun X =>
    mean (lawWith (world₃ Γ).env.answer (D.serve (machine test C j n Qr runs k X) ({} : Mach Γ R)) h) (ending j)).toReal := by
  simp only [chance, World.Pr, Env.pr_eq_mean, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_pure]; rfl
theorem final : Final (ending (R := R) j) :=
  ⟨fun _ => mean_ind_le_one .., fun _ s => le_zero_iff.1 (mean_le _ fun _ _ => (ind_neg fun w => w.2.1 s).le)⟩
/-- After a stop, the rest of a run counts nothing. -/
theorem Final.zero {σ : Type} {φ : (α × Mach Γ R) × σ → ℝ≥0∞} (f : Final φ) (H : (z : Hash₃ Γ) → σ → PMF (Hashes₃ Γ z × σ)) (X)
    (D : Prog (Inner Γ) Inner.Ans α) (s : m.stop) (h : σ) : mean (lawWith H (D.serve (machine test C j n Qr runs k X) m) h) φ = 0 :=
  le_zero_iff.1 (mean_le _ fun z hz => (f.stop z (lawWith_leaves (run_stop X D s) _ z hz)).le)

end Glaze.Game.RimeKeys.Plant
