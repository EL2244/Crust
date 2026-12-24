import RobustTables.Witness.Chain.Played.Plan
import MoulinCores.Witness.Engine.Runs.Won

/-! # An honest batch and its run: from functions to the game, and players on batches -/
noncomputable section
namespace RobustTables.Chain.Witness.Played
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools (Extra Wording Tallying Committing)
open RobustTools.Witness.Batch (Fn Sure host begin)
open Firm Firm.Course Batch
open RobustTables.Batch.Witness.Run (Choice Host Behind Goes Misses turns known)
open RobustTables.Witness.Run (collect message entered Served trueReply)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C' : Sets p.Party p.f} {E : Extra (F.setting ∅ C')} {R : Y.firm.Course} [Fintype F.R.Slot] [Fintype F.R.R₁]
  {Q : Type} {A : Q → Type} {α β : Type}
open MoulinCores.Run.Honest (of_aside answered)
open RobustTables.Batch.Witness.Run (sure_ends)

section Tools
variable {Z Z' σ : Type} {V : Z → Type} {V' : Z' → Type}
theorem fixed_serve (g : (z : Z') → V' z) (k : (x : Z) → σ → Prog Z' V' (V x × σ)) (x : Prog Z V α) (s : σ) :
    fixed g (x.serve k s) = lawWith (fun x s => fixed g (k x s)) x s := by
  induction x generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x f ih => exact (fixed_bind ..).trans (congrArg (fixed g (k x s)).bind (funext fun r => ih r.1 r.2))
/-- Code whose calls a host answers by a function leaves the state of the host as it is. -/
theorem law_still {H : (z : Z') → σ → PMF (V' z × σ)} {k : (z : Z) → Prog Z' V' (V z)} {g : (z : Z) → V z} {s : σ}
    (e : ∀ z, lawWith H (k z) s = .pure (g z, s)) (x : Prog Z V α) : lawWith H (x.via k) s = (fixed g x).map (·, s) := by
  rw [lawWith_via]
  induction x with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw l f ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z f ih =>
    show (lawWith H (k z) s).bind _ = _
    rw [e, PMF.pure_bind]; exact ih _
theorem leaves_bind {P : β → Prop} {x : Prog Z V α} {k : α → Prog Z V β} (h : Leaves (fun a => Leaves P (k a)) x) : Leaves P (x >>= k) := by
  induction x with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b)
  | ask z f ih => exact fun v => ih v (h v)
theorem leaves_all {P : α → Prop} {x : Prog Z V α} (h : ∀ a, P a) : Leaves P x := by
  induction x with
  | ret a => exact h a
  | draw l f ih => exact ih
  | ask z f ih => exact ih
theorem leaves_mono {P P' : α → Prop} {x : Prog Z V α} (h : Leaves P x) (i : ∀ a, P a → P' a) : Leaves P' x := by
  induction x with
  | ret a => exact i a h
  | draw l f ih => exact fun b => ih b (h b)
  | ask z f ih => exact fun v => ih v (h v)
theorem leaves_then {P : β → Prop} {x : Prog Z V α} {k : α → Prog Z V β} (h : ∀ a, Leaves P (k a)) : Leaves P (x >>= k) := leaves_bind (leaves_all h)
theorem leaves_map {P : β → Prop} {x : Prog Z V α} {f : α → β} (h : Leaves (fun a => P (f a)) x) : Leaves P (f <$> x) := leaves_bind (k := fun a => pure (f a)) h
end Tools

variable {X : Rules F ∅ C'} {N : ℕ} {late : Bool} {W : Ports E Q A} {code : F.Dg → Bytes} {key : Key} {υ : F.Dg → Finset p.Party → F.Rounds} {h : Host E A}
  {ω : Point E R}
/-- The game runs its player on the holders `acts`. -/
theorem play_eq (ν) (P : KeyShown → Player E R (Bytes × Sig)) : play X N code ν late W P = aside (Inner.law ν) (do
    let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2); let υ ← sample (unif (F.Dg → Finset p.Party → F.Rounds))
    let ws ← sample (wordStreams (R.words ∅)); let ts ← sample (tallyStreams (R.tallying ∅))
    let (y, s) ← tooled (trueTools ws ts) (.start _, ()) ((P w).serve (acts X N late W code key υ) {})
    (· ∨ s.split) <$> (Firm.forged key s.home.held.desk.book y).via hashed) := by
  unfold play; congr; funext key; congr; funext w; congr; funext υ; congr; funext ws; congr; funext ts; congr; funext x s; cases x <;> rfl
/-- The ends of a script, read on the code of the holders. -/
theorem ends_iff {P : α → Hall R × Under E R → Prop} {S : Player E R α} {s : Hall R} {u : Under E R} : Ends X N late W code key υ ω h P S (s, u) ↔
    ∀ y ∈ (lawWith (ω.tools h) (S.serve (acts X N late W code key υ) s) u).support, P y.1.1 (y.1.2, y.2) := by
  rw [lawWith_serve]
  exact ⟨fun k y hy => by obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; exact k z hz,
    fun k z hz => k _ ((PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩)⟩

theorem fromPoints : FromPoints := by
  intro p F Y C' E R _ _ Q A X N late W code key υ h α S P g ν w t e all y hy
  rw [fixed_serve] at hy
  obtain ⟨o, hy⟩ := of_aside _ hy
  rw [lawWith_via] at hy
  obtain ⟨x, hy⟩ := of_aside _ hy
  let ω : Point E R := ⟨g, o, x, w, t⟩
  have low : (fun z e => lawWith (fun z e => fixed g (h z e)) (answered o z) e) = ω.low h := by
    funext z e; cases z; exacts [lawWith_call .., rfl]
  rw [low, lawWith_via] at hy
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
  rw [lawWith_serve] at hz
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
  refine ends_iff.1 (all o x) (r.1, r.2.2, r.2.1.1) ?_
  refine (congrArg PMF.support (lawWith_abs (h' := ω.tools h) (fun u : ((R.tallying ∅).commits.State × Unit) × E.Mem × E.Held => (u.2, u.1.1))
    (fun z u => ?_) _ ((.start _, ()), e))).subset ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
  rw [PMF.map_comp]
  rcases z with (z | z) | z | z
  · simp only [lawWith_map, lawWith_call, answered, PMF.map_comp]; rfl
  · simp only [lawWith_map, lawWith_call, answered, PMF.map_comp]; exact PMF.pure_map ..
  · exact PMF.pure_map ..
  · refine (congrArg (PMF.map _) (law_still (g := ω.hash) (fun z => lawWith_call ..) _)).trans ?_
    rw [PMF.map_comp]; rfl

/-! ## Players on batches -/
theorem law_below (x : Code Y Q A α) (e : E.Mem × E.Held) (τ : (R.tallying ∅).commits.State) :
    lawWith (ω.tools h) (below (R := R) x) (e, τ) = (lawWith (ω.low h) x e).map fun r => (r.1, r.2, τ) := by
  rw [below, lift, lift, lawWith_via, lawWith_via]
  refine Eq.trans (congrFun (congrFun (congrArg lawWith (funext₂ fun z s => ?_)) x) _)
    (lawWith_abs (h := ω.low h) (h' := fun z s => ω.tools h (.inl (.inl z)) s) (fun e => (e, τ)) (fun z e => rfl) x e).symm
  exact (lawWith_call ..).trans (lawWith_call ..)
theorem always_ends {x : Code Y Q A α} {e Φ} (a : Batch.Witness.Run.Always ω.g h x e Φ) : ∀ r ∈ (lawWith (ω.low h) x e).support, Φ r.1 r.2 := by
  induction x generalizing e with
  | ret b => intro r hr; rw [mem_lawWith_pure.1 hr]; exact a
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (a b) r hr
  | ask z k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases z with z | z
    · exact ih y.1 (sure_ends a y hy) r hr
    · rw [(PMF.mem_support_pure_iff _ _).1 hy] at hr; exact ih _ (a _) r hr
/-- The move is no move of the game below and no look at a reply. -/
def Own : Batch.Turn Y E → Prop | .move _ | .cover _ => False | _ => True
theorem act_own {x : Batch.Turn Y E} (hx : Own x) (s : Hall R) : act X N late W code key υ (.batch x) s =
    (fun r => (r.1, { s with home := r.2 })) <$> below (Batch.turn X N late W key υ x s.home) := by
  cases x <;> first | rfl | exact hx.elim
theorem own_of {x : Batch.Turn Y E} {k : _ → Batch.Player Y E α} (h : Plain (.ask (.inr x) k)) : Own x ∧ ∀ r, Plain (k r) := by
  cases x <;> first | exact ⟨trivial, h.2⟩ | exact absurd h.1 (Nat.not_succ_le_zero 0)
theorem serve_up {S : Batch.Player Y E α} (hS : Plain S) (s : Hall R) : (up R S).serve (acts X N late W code key υ) s =
    (fun r => (r.1, { s with home := r.2 })) <$> below (S.serve (turns X N late W key υ) s.home) := by
  have seq {γ δ : Type} (x : Code Y Q A γ) (f : γ → Code Y Q A δ) : below (R := R) (C := ∅) (x >>= f) = below x >>= fun a => below (f a) := by simp only [below, lift, via_bind]
  have mapped {γ δ : Type} (x : Code Y Q A γ) (f : γ → δ) : below (R := R) (C := ∅) (f <$> x) = f <$> below x := by simp only [below, lift, via_map]
  induction S generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hS b) s)
  | ask z k ih =>
    rcases z with z | x
    · change (acts X N late W code key υ (.inl z) s >>= fun r => (up R (k r.1)).serve _ r.2) =
        _ <$> below (turns X N late W key υ (.inl z) s.home >>= fun r => (k r.1).serve _ r.2)
      rw [seq, _root_.map_bind]
      simp only [acts, turns, mapped, bind_map_left]
      exact bind_congr fun r => ih r (hS.2 r) s
    · obtain ⟨hx, hk⟩ := own_of hS
      change (acts X N late W code key υ (.inr (.batch x)) s >>= fun r => (up R (k r.1)).serve _ r.2) =
        _ <$> below (turns X N late W key υ (.inr x) s.home >>= fun r => (k r.1).serve _ r.2)
      rw [seq, _root_.map_bind]
      simp only [acts, turns, act_own hx, bind_map_left]
      exact bind_congr fun r => ih r.1 (hk _) _
theorem rooted_keeps (s : Home Y) (j n rid o) : Leaves (fun r => r.2.front.chosen = s.front.chosen) (rooted late W key s j n rid o) := by
  unfold rooted
  cases late
  · exact leaves_then fun _ => leaves_then fun _ => leaves_bind (leaves_map (leaves_all fun _ => leaves_then fun _ => rfl))
  · exact leaves_bind (leaves_map (leaves_all fun _ => leaves_then fun _ => rfl))
/-- Such a move chooses no set. -/
theorem turn_keeps {x : Batch.Turn Y E} (hx : Own x) (s : Home Y) : Leaves (fun r => r.2.front.chosen = s.front.chosen) (Batch.turn X N late W key υ x s) := by
  cases x <;> simp only [Batch.turn]
  case hash => exact leaves_map (leaves_all fun _ => rfl)
  case key => show Front.chosen _ = _; split_ifs <;> rfl
  case fix => split_ifs; exacts [rfl, leaves_map (leaves_all fun _ => rfl)]
  case read => rfl
  case draw => split_ifs; exacts [rfl, leaves_map (leaves_all fun _ => by dsimp only; split <;> rfl)]
  case start => split_ifs; exacts [leaves_map (leaves_all fun _ => by dsimp only; split <;> rfl), rfl]
  case post j n z =>
    refine leaves_then fun g => ?_
    split
    · split_ifs; exacts [leaves_map (rooted_keeps ..), rfl]
    · rfl
  case collect j n =>
    cases s.runs j n with
    | none => rfl
    | some y =>
      dsimp only [Option.elim]
      split_ifs
      all_goals first | rfl | refine leaves_then fun g => ?_
      all_goals split
      all_goals first | rfl | exact leaves_bind (leaves_map (leaves_all fun _ => rfl))
  all_goals exact hx.elim
theorem serve_keeps {S : Batch.Player Y E α} (hS : Plain S) (s : Home Y) :
    Leaves (fun r => r.2.front.chosen = s.front.chosen) (S.serve (turns X N late W key υ) s) := by
  induction S generalizing s with
  | ret a => rfl
  | draw l k ih => exact fun b => ih b (hS b) s
  | ask z k ih =>
    change Leaves _ (turns X N late W key υ z s >>= fun r => (k r.1).serve _ r.2)
    rcases z with z | x
    · exact leaves_bind (leaves_map (leaves_all fun r => ih r (hS.2 r) s))
    · obtain ⟨hx, hk⟩ := own_of hS
      exact leaves_bind (leaves_mono (turn_keeps hx s) fun r e => e ▸ ih r.1 (hk _) r.2)

theorem lifts : Lifts := by
  intro p F Y C' E R _ _ Q A X N late W code key υ h α S ω s e τ Φ hS go
  refine ends_iff.2 fun y hy => ?_
  rw [serve_up hS] at hy
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
  rw [law_below] at hz
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
  exact ⟨always_ends go r hr, rfl, rfl, lawWith_leaves (serve_keeps hS s.home) e r hr, rfl⟩

end RobustTables.Chain.Witness.Played
