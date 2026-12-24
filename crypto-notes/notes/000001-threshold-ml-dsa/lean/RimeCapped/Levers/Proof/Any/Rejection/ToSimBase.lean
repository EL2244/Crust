import RimeCapped.Levers.Proof.Any.Rejection.Facts
import RimeCapped.Levers.Proof.Any.Copy.Worth
import RimeCapped.Levers.Proof.Rejection.ToSimBase
/-! # The simulator's state and the box, read from the common state -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams.Follow
open Classical Finset Function Common Levers.Row
open Any.Core (Record Attempt Team Stage)
open RimeCapped.Reject (chal)
open RimeCapped.Reject.Follow (mean_ro merged afterRead merged_after law_ask)
open RimeCapped.Any (nearest)
open Reject.Follow (coined)
open scoped ENNReal
variable {G : Sharing}
section
variable {σ β : Type} {h : (c : Box.Call G) → σ → PMF (c.Reply × σ)} {T : Bytes → Option Out} {b : σ}
theorem worth_sample (l : PMF β) (k : β → Box.Player G Prop) : worth h (sample l >>= k) T b = mean l fun v => worth h (k v) T b :=
  worth_draw ..
theorem worth_box (c : Box.Call G) (k : c.Reply → Box.Player G Prop) :
    worth h (Sim.box c >>= k) T b = mean (h c b) fun r => worth h (k r.1) T r.2 := worth_call ..
theorem worth_hashed (y : Bytes) (k : Out → Box.Player G Prop) : worth h (Sim.hash y >>= k) T b =
    mean ((T y).elim (unif Out) pure) fun o => worth h (k o) (update T y (some o)) b := worth_hash ..
/-- A program that calls H alone, run through the simulator's own calls. -/
theorem worth_own (q : P β) (k : β → Box.Player G Prop) : ∀ T, worth h (q.via Sim.hash >>= k) T b =
    mean (lawWith (ro fun _ => unif Out) q T) fun r => worth h (k r.1) r.2 b := by
  induction q with
  | ret a => exact fun T => (mean_pure (a, T) fun r => worth h (k r.1) r.2 b).symm
  | draw l f ih => exact fun T => (worth_draw ..).trans ((congrArg _ (funext fun v => ih v T)).trans (mean_bind ..).symm)
  | ask y f ih =>
    intro T
    refine ((congrArg (worth h · T b) (bind_assoc (Sim.hash y) _ k)).trans (worth_hashed y _)).trans ?_
    rw [lawWith, mean_bind, mean_ro]
    exact congrArg _ (funext fun o => ih o _)
theorem challenges_own (mu : Bytes) (I : G.ρ.Places) (a : Vec 6 ℤ) :
    challenges (Sim.hash (G := G)) mu I a = (challenges (call : Bytes → P Out) mu I a).via Sim.hash := by
  simp only [challenges, via_each, via_map, via_challengeOf', via_call]
theorem worth_read (s : Sim.State G) (y : Bytes) (k : Out → Box.Player G Prop) : worth h (Sim.read s y >>= k) T b =
    mean ((merged s.written T y).elim (unif Out) pure) fun o => worth h (k o) (afterRead s.written T y o) b := by
  unfold Sim.read merged afterRead
  rcases s.written y with _ | o
  · exact worth_hashed y k
  · exact (mean_pure' o fun o => worth h (k o) T b).symm
theorem worth_via (s : Sim.State G) (q : P Prop) : ∀ T, worth h (q.via (Sim.read s)) T b = law q (merged s.written T) True := by
  induction q with
  | ret a => exact fun T => rfl
  | draw l k ih => exact fun T => (worth_draw ..).trans (by simp only [ih]; exact (PMF.bind_apply ..).symm)
  | ask y k ih =>
    intro T
    rw [law_ask]
    exact (worth_read s y _).trans (mean_congr _ fun o ho => by rw [ih, merged_after ho])
theorem hash_seed {g : Seed → Out} (L : ∀ y, y.length = 48 → T y = preload g y) (o : Out) (k : Out → Box.Player G Prop) :
    worth h (Sim.hash (take 48 o) >>= k) T b = worth h (k (g fun i => (take 48 o).getD i 0)) T b := by
  have e : T (take 48 o) = some (g fun i => (take 48 o).getD i 0) := by rw [L _ (length_take48 o), preload, if_pos (length_take48 o)]
  rw [worth_hashed, e, Option.elim_some, mean_pure', update_eq_self_iff.2 e.symm]
end

/-! ## The simulator's records -/
abbrev Log (G : Sharing) := Record G (Seen G.ρ) Challenge
def simTry (h : Held G.ρ) (u : Try G) : Attempt G G.ρ.Index := ⟨u.slot, u.team, u.stage, u.kept.map ({ · with r := h.2 }), h.1⟩
def simTeam (x : Sim.Toss G) (T : Crew G) : Team G (Sim.Toss G) := ⟨T.S, T.num, T.x, T.offsets, T.keys, T.aim, x⟩
/-- The records with the index and the refinement of each attempt and the toss of each team. -/
def recast (s : Log G) (a : Name G → Held G.ρ) (τ : Name G → Sim.Toss G) : Record G G.ρ.Index (Sim.Toss G) :=
  ⟨fun n => (s.attempts n).map (simTry (a n)), fun m => (s.teams m).map (simTeam (τ m)), s.aimed, s.flagged⟩
section
variable (s : Log G) (a : Name G → Held G.ρ) (τ : Name G → Sim.Toss G) (n : Name G)
theorem recast_filter (p : Stage → Bool) :
    ((recast s a τ).attempts n).filter (fun u => p u.stage) = ((s.attempts n).filter fun u => p u.stage).map (simTry (a n)) := by
  simp only [recast]
  rcases s.attempts n with _ | u
  · rfl
  · simp only [Option.map_some, Option.filter, simTry]; split_ifs <;> rfl
theorem recast_choose (h : Held G.ρ) (u : Try G) (how) : (recast s a τ).choose (simTry h u) how = s.choose u how := by
  rcases how with e | I
  · simp only [Record.choose, recast, simTry]
    rcases u.team with _ | m
    · rfl
    · simp only [Option.bind_some]; rcases s.teams m with _ | T <;> rfl
  · rfl
theorem recast_others {S num i} {P : Attempt G G.ρ.Index → Prop} {P' : Try G → Prop} (h : ∀ v u, P (simTry v u) ↔ P' u) :
    (recast s a τ).Others S num i P ↔ s.Others S num i P' := by
  refine forall₂_congr fun l _ => ?_
  simp only [recast]
  rcases s.attempts (l, num l) with _ | u <;> simp [h]
theorem recast_mayJoin (x : Join G) : (recast s a τ).MayJoin n x ↔ s.MayJoin n x :=
  and_congr_right fun _ => and_congr_right fun _ => recast_others s a τ fun _ _ => Iff.rfl
theorem recast_aims (h : Held G.ρ) (u : Try G) (aim) : (recast s a τ).aims n (simTry h u) aim =
    (s.aims n u aim).map fun z => (z.1, simTeam (τ z.1) z.2.1, z.2.2) := by
  obtain ⟨slot, team, stage, kept, val⟩ := u
  rcases team with _ | m
  · rfl
  simp only [Record.aims, simTry, Option.bind_eq_bind, Option.bind_some]
  rw [show (recast s a τ).teams m = (s.teams m).map (simTeam (τ m)) from rfl]
  rcases s.teams m with _ | T
  · rfl
  rcases aim with _ | x
  · rfl
  rcases kept with _ | ⟨_ | e, I, r⟩
  · rfl
  · rfl
  simp only [Option.map_some, Option.bind_some, simTeam]
  rw [if_congr (and_congr_right fun _ => and_congr_right fun _ => recast_others s a τ
    (P' := fun v => v.stage = .shown ∧ ∃ k' ∈ v.kept, k'.e = some e ∧ k'.I = I) fun v u => ?_) rfl rfl]
  · split_ifs <;> rfl
  · simp only [simTry]; rcases u.kept with _ | k <;> simp
theorem recast_member (st : Stage) : (recast s a τ).member n st = (s.member n st).map fun x =>
    (simTry (a n) x.1, simTeam (τ (x.1.team.getD n)) x.2.1, x.2.2.1, { x.2.2.2 with r := (a n).2 }) := by
  simp only [Record.member, recast_filter s a τ n (· = st), Option.bind_eq_bind]
  rcases (s.attempts n).filter _ with _ | ⟨slot, _ | m, stage, kept, val⟩
  · rfl
  · rfl
  simp only [Option.map_some, Option.bind_some, simTry]
  rw [show (recast s a τ).teams m = (s.teams m).map (simTeam (τ m)) from rfl]
  rcases s.teams m with _ | ⟨S, num, x, os, keys, _ | y, c⟩
  · rfl
  · rfl
  rcases kept with _ | v <;> rfl
theorem recast_put (h : Held G.ρ) (u : Try G) : (recast s a τ).put n (simTry h u) = recast (s.put n u) (update a n h) τ := by
  simp only [Record.put, recast, Record.mk.injEq, and_true]
  funext m
  by_cases e : m = n
  · subst e; simp
  · simp [e]
theorem recast_put' (u : Try G) : (recast s a τ).put n (simTry (a n) u) = recast (s.put n u) a τ := by
  rw [recast_put, update_eq_self]
theorem recast_drawn (hn : s.teams n = none) (slot join l keys v) (k : G.ρ.Index) (x : Sim.Toss G) :
    (recast s a τ).drawn n slot join l keys k x = recast (s.drawn n slot join l keys v 0) (update a n (k, 0)) (update τ n x) := by
  have e (m) : (s.teams m).map (simTeam (update τ n x m)) = (s.teams m).map (simTeam (τ m)) := by
    by_cases c : m = n
    · subst c; rw [hn]; rfl
    · rw [update_of_ne c]
  rcases join with _ | j
  · refine (recast_put s a τ n (k, 0) ⟨slot, none, .drawn, none, v⟩).trans ?_
    simp only [recast, Record.drawn, Option.elim_none, Record.put, e]
  · simp only [Record.drawn, Option.elim_some, recast, Record.put, Record.mk.injEq, and_true]
    refine ⟨funext fun m => ?_, funext fun m => ?_⟩
    · by_cases c : m = n
      · subst c; simp only [update_self, Option.map_some]; split_ifs <;> rfl
      · simp only [update_of_ne c]
        rcases s.attempts m with _ | u
        · rfl
        · simp only [Option.map_some]; split_ifs <;> rfl
    · by_cases c : m = n
      · subst c; simp only [update_self]; rfl
      · simp only [update_of_ne c]
end

/-! ## The box -/
/-- A team with this toss is armed, and the vector of its arm. -/
def Armed (x : Sim.Toss G) : Prop := x.arm.isSome
def armC (x : Sim.Toss G) : Challenge := x.arm.elim 0 (·.2 - G.ρ.fixed)
variable (A : Mat) (g : Seed → Out) (key : Key G)
abbrev img : Vec 6 Fq := image A (nearest (key.piece G.C))
def armOf (m : Name G) (T : Crew G) (c : Challenge) : Box.Arm G := Sim.arm key.shown (img A key) m.1 ⟨T.S, T.num, 0, 0⟩ c
def entry (τ : Name G → Sim.Toss G) (h : Held G.ρ) (u : Try G) : Box.Entry G :=
  ⟨u.slot, h.1, u.team.filter fun m => Armed (τ m), u.kept.elim (u.val.tried.map fun _ => none) fun v => some (some (v.I, h.2)), u.stage = .answered⟩
def armedOf (s : Log G) (τ : Name G → Sim.Toss G) (rs : Name G → Option Pair) (m : Name G) : Option (Box.Armed G) :=
  ((s.teams m).filter fun _ => Armed (τ m)).map fun T => ⟨armOf A key m T (armC (τ m)), 0, none, rs m⟩
def deskOf (u : Known G) (τ : Name G → Sim.Toss G) (rs : Name G → Option Pair) : Desk G :=
  ⟨u.1.books, fun n => (u.1.log.attempts n).map (entry τ (u.2 n)), armedOf A key u.1.log τ rs⟩
def simOf (u : Known G) (τ : Name G → Sim.Toss G) (W : Bytes → Option Out) : Sim.State G :=
  ⟨u.1.key.map (img A key, ·), recast u.1.log u.2 τ, W, u.1.met, false⟩
abbrev Whole (G : Sharing) := Known G × (Name G → Cell G)
/-- c times the rounded hidden piece. -/
def lifted (c : Challenge) : Pair := (scale c (nearest (key.piece G.C)).1, scale c (nearest (key.piece G.C)).2)
/-- The tables of H. -/
structure Tables (t : Shared G) (W T : Bytes → Option Out) : Prop where
  table : t.table = merged W T
  seeds : ∀ y, y.length = 48 → T y = preload g y
  fresh : ∀ y, y ∉ t.met → y.length ≠ 48 → T y = none ∧ W y = none
/-- The hidden values of the teams, the simulator's tosses τ and the responses rs in the box. -/
structure Link (s : Log G) (a : Name G → Held G.ρ) (b : Name G → Cell G) (τ : Name G → Sim.Toss G) (rs : Name G → Option Pair) : Prop where
  point : ∀ n u, s.attempts n = some u → u.kept.isSome → u.stage ∈ [.shown, .flagged, .answered, .done] → u.val.w = point (a n).1 + modq (a n).2
  all : ∀ m T, s.teams m = some T → T.aim ≠ none → (∀ l ∈ T.S.honest, (τ m).coins l) → Armed (τ m) ∧ armC (τ m) = T.val
  before : ∀ m T, s.teams m = some T → T.aim = none → (τ m).arm = coined g (b m).2.1
  after : ∀ m T, s.teams m = some T → T.aim ≠ none → (τ m).c = T.val
  set : ∀ n u m, s.attempts n = some u → u.team = some m → u.stage ∈ [.flagged, .answered] → (τ m).coins n.1
  coin : ∀ n u m T, s.attempts n = some u → u.team = some m → s.teams m = some T → T.aim ≠ none → u.stage ∉ [.flagged, .answered, .done] →
    (b m).1 n.1 = (τ m).coins n.1
  waits : ∀ m u, s.attempts m = some u → u.stage ≠ .answered → (b m).2.2 = none
  drew : ∀ m u T, s.attempts m = some u → u.stage = .answered → s.teams m = some T →
    (∀ l ∈ T.S.honest, ∃ v, s.attempts (l, T.num l) = some v ∧ v.stage = .answered) ∨
      ∃ z, (b m).2.2 = some z ∧ (Armed (τ m) ∧ armC (τ m) = T.val → rs m = some (z + lifted key T.val))
abbrev source (G : Sharing) (key : Key G) : Source G := knows G (key.piece G.C)
abbrev lateBox := Box.answer false (source G key) A
/-- The chance that the player p wins from the box that the state gives. -/
def worthAt (p : Box.Player G Prop) (T : Bytes → Option Out) (u : Known G) (τ : Name G → Sim.Toss G) (rs : Name G → Option Pair) : ℝ≥0∞ :=
  worth (lateBox A key) p T ((deskOf A key u τ rs).on _ ())
/-- From states that match, the step of the host lies below that of the simulator. -/
def Follows (κ : Choice) (p : PMF (Option Out)) (c : Core.Call G) : Prop := ∀ (u : Whole G) τ rs W T (F : c.Reply × Whole G → ℝ≥0∞)
  (K : c.Reply × Sim.State G → Box.Player G Prop), Wf key u.1.1 → Tables g u.1.1 W T → Link g key u.1.1.log u.1.2 u.2 τ rs →
  (∀ r u', u'.1.1.lost → F (r, u') = 0) →
  (∀ r u' τ' rs' W' T', Tables g u'.1.1 W' T' → Link g key u'.1.1.log u'.1.2 u'.2 τ' rs' →
    F (r, u') ≤ worthAt A key (K (r, simOf A key u'.1 τ' W')) T' u'.1 τ' rs') →
  mean ((early G g p).host κ A g key c u) F ≤ worthAt A key (Sim.answer key.shown (fun _ => img A key) c (simOf A key u.1 τ W) >>= K) T u.1 τ rs
end RimeCapped.Levers.Any.Teams.Follow
