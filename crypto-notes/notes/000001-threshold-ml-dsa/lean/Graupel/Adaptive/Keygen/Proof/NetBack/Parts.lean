import Graupel.Adaptive.Keygen.Proof.NetBack.Owed
import Graupel.Adaptive.Keygen.Proof.Net.Splits
import Graupel.Adaptive.Keygen.Proof.Back.Parts
/-! # Part (b) on the lattice engine: the split by the party that never falls, on exact draws -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack.Part
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs)
open Moulin.Engine.End (stringP lawM_string)
open Graupel.Keygen.Whole.Start (merge merge_none)
open Graupel.Keygen.Whole.Mirror (with_left)
open Graupel.Keygen.Program (rules Attacker)
open Net (Seat Base World Spare Far Stat Tables Caller far state stat afterwards tables eager string share static watch)
open Plays (Real Lone Tied)
open _root_.Graupel.Adaptive.Keygen.One (signing_corrupt fallen_corrupt)
open scoped ENNReal
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N}

/-! ## The layer on the table samplers -/
abbrev Layer (N : ℕ) (D : Tape) := Prop × World N × Desk D × Spare N
variable (loads c n h) in
/-- The layer serving, with the table samplers in the engine. -/
def tabled (s : Crs (Base N)) : (x : Net.Move T N F) → Layer N D → Caller T N F c h (x.Ans T N D F × Layer N D)
  | .start j, u => (fun r => (r.1, u.1, r.2)) <$> Net.serving T N loads D F c n h s (.start j) u.2
  | .reply j i r y, u => (fun r => (r.1, u.1, r.2)) <$> Net.serving T N loads D F c n h s (.reply j i r y) u.2
  | x, u => serving T N loads D F c n h s x u
variable (n) in
def Clean (s : Crs (Far N h)) (u : (World N × Real T N D F) × Tables N) (v : Layer N D × Stat T N F c h × Answers) : Prop :=
  ¬ v.1.1 ∧ Net.Joined n s u (v.1.2, v.2)
/-- A fall of h that sets the flag is served in the game. -/
theorem served (lt : h.party.val < N) (s) (u : (World N × Real T N D F) × Tables N) (safe : h.party ∉ fallen T N F u.1.2.2.2.1)
    (few : #(fallen T N F u.1.2.2.2.1) + 1 < T) : ∀ r ∈ (under (ro (tables N)) (eager loads c n h s) (.base (.fall h.party)) u).support,
      h.party ∈ fallen T N F r.2.1.2.2.2.1 := by
  obtain ⟨⟨w, ω, z, g, l⟩, t⟩ := u
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨y, hy, rest⟩ := mem_lawWith_seq.1 hy
  obtain ⟨_, -, rest⟩ := mem_lawWith_seq.1 rest
  rw [mem_lawWith_pure.1 rest]
  rw [Net.plainly_base] at hy
  obtain ⟨y₁, h₁, e₁⟩ := mem_lawWith_map.1 hy
  subst e₁
  dsimp only at h₁
  rw [Net.split t, Net.law_later] at h₁
  obtain ⟨y₂, h₂, e₂⟩ := (PMF.mem_support_map_iff ..).1 h₁
  subst e₂
  change y₂ ∈ (lawWith _ (ite _ _ (_ <$> signing T N F (.corrupt h.party) (g, l))) _).support at h₂
  erw [if_neg (not_le.2 lt)] at h₂
  rw [signing_corrupt, if_pos ⟨few, safe⟩] at h₂
  obtain rfl := mem_lawWith_pure.1 h₂
  exact (fallen_corrupt g h.party).symm ▸ mem_insert_self ..
theorem clean_step (fit : Plays.Fit T N h.party) (s : Crs (Far N h)) (x : Net.Move T N F) (u) (v : Layer N D × _) (e : Clean n s u v) :
    Coupled (fun r r' => h.party ∈ fallen T N F r.2.1.2.2.2.1 ∨ r.1 = r'.1 ∧ Clean n s r.2 r'.2) 1 0
      (under (ro (tables N)) (eager loads c n h (string s)) x u) (under (far T N F c n h) (tabled loads c n h (string s)) x v) := by
  have base := Net.joined_step (loads := loads) Net.transports fit s x u _ e.2
  have flagged (p : Prop) (lost : p → ∀ r ∈ (under (ro (tables N)) (eager loads c n h (string s)) x u).support,
      h.party ∈ fallen T N F r.2.1.2.2.2.1) {q : Prop} (iff : q ↔ v.1.1 ∨ p) (law : under (far T N F c n h) (tabled loads c n h (string s)) x v =
        (under (far T N F c n h) (Net.serving T N loads D F c n h (string s)) x (v.1.2, v.2)).map fun r => (r.1, (q, r.2.1), r.2.2)) :
      Coupled (fun r r' => h.party ∈ fallen T N F r.2.1.2.2.2.1 ∨ r.1 = r'.1 ∧ Clean n s r.2 r'.2) 1 0
        (under (ro (tables N)) (eager loads c n h (string s)) x u) (under (far T N F c n h) (tabled loads c n h (string s)) x v) := by
    intro G G' one le
    rw [law, mean_map]
    refine with_left base (I := fun r => p → h.party ∈ fallen T N F r.2.1.2.2.2.1) (fun r m a => lost a r m) G _ one fun r r' m => le _ _ ?_
    by_cases a : p
    · exact .inl (m.1 a)
    · exact m.2.imp_right fun b => ⟨b.1, fun f => (iff.1 f).elim e.1 a, b.2⟩
  obtain ⟨⟨lost, w', k, p⟩, v⟩ := v
  have mapped {α β γ : Type} (P : Caller T N F c h (α × β)) (f : α × β → α × γ) (g : α × β × Stat T N F c h × Answers → α × γ × Stat T N F c h × Answers)
      (e : ∀ r : (α × β) × Stat T N F c h × Answers, ((f r.1).1, (f r.1).2, r.2) = g (r.1.1, r.1.2, r.2)) :
      (lawWith (far T N F c n h) (f <$> P) v).map (fun r => (r.1.1, r.1.2, r.2)) =
        ((lawWith (far T N F c n h) P v).map fun r => (r.1.1, r.1.2, r.2)).map g := by
    rw [lawWith_map, PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext e)
  obtain ⟨t, τ, W, z, e₁, e₂, net, tied, -⟩ := e.2
  rcases x with x | j | ⟨j, i, r, y⟩ | ⟨a, d⟩ | d | j
  · refine flagged (x = .fall h.party ∧ #k.fallen + 1 < T) ?_ (by simp) (mapped _ _ _ fun _ => rfl)
    rintro ⟨rfl, few⟩
    exact served (fit.2.2.trans_le fit.1) _ u tied.safe (tied.fallen ▸ few)
  · exact flagged False nofun (by simp) (mapped _ _ _ fun _ => rfl)
  · exact flagged False nofun (by simp) (mapped _ _ _ fun _ => rfl)
  · exact flagged False nofun (by simp) (mapped _ _ _ fun _ => rfl)
  · by_cases l : ¬ w'.passed ∧ w'.Tagged k.fallen .final d
    · have new : u.1.1.passed = false := net.passed.symm.trans (Bool.eq_false_iff.2 l.1)
      have right := net.passes (c := c) (n := n) fit.2.1 (net.tags ▸ l.2 h (tied.fallen ▸ tied.safe)) new s z t
      refine flagged False nofun (q := lost ∨ some () = none) (by simp) ?_
      dsimp only at e₂
      rw [e₂, new]
      simp only [under, tabled, serving, Net.serving, if_pos l, lawWith_map, static]
      erw [lawWith_call, right]
      simp only [PMF.pure_map]
    · refine flagged False nofun (q := lost) (by simp) ?_
      simp only [under, tabled, serving, Net.serving, if_neg l, lawWith_pure, PMF.pure_map]
  · exact flagged False nofun (by simp) (mapped _ _ _ fun _ => rfl)

/-! ## One cell -/
variable (c n) in
/-- The verdict of the game with one party on the last states. -/
def final (f : Forgery types) (v : Stat T N F c h × Answers) : ℝ≥0∞ :=
  mean (lawWith (ro dist) ((solo T N h.party F c).last f v.1.2.2.1.2 : Keygen.Code Prop) v.2) fun y => ind y.1
variable (c n h) in
/-- The chance of the layer H around X, from the string s and the first states k and b. -/
def remote (H : (s : Crs (Base N)) → (x : Net.Move T N F) → Layer N D → Caller T N F c h (x.Ans T N D F × Layer N D))
    (X : Net.Adversary T N D F) (s : Crs (Far N h)) (k : Desk D) (b : Lone T N F) : ℝ≥0∞ :=
  mean (lawWith (under (far T N F c n h) (H (string s))) (X (string s))
    ((False, empty N, k, fun _ => none), state n s ⟨[], [], [], []⟩ false b fun _ => none)) fun r => final c (ending N D h r.1 r.2.1) r.2.2
variable (X : Net.Adversary T N D F)
theorem share_le (fit : Plays.Fit T N h.party) (s : Crs (Far N h)) {a k b} (tied : Tied T N h.party D F a k b) (waits : ∀ j, a.2.1.round j = 21) :
    share loads c n h X (string s) a ≤ remote c n h (tabled loads c n h) X s k b := by
  have run := Keygen.Whole.Mirror.run (Net.eager_stays (loads := loads) (c := c) (n := n) (string s)) (clean_step fit s)
    (X (string s)) (s := ((.empty N, a), fun _ => none)) (t := ((False, empty N, k, fun _ => none), state n s ⟨[], [], [], []⟩ false b fun _ => none))
    ⟨id, _, _, _, _, merge_none.symm, rfl, ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, nofun, nofun, nofun, nofun, fun _ q => absurd rfl q,
      fun _ => rfl, fun _ _ => rfl, nofun⟩, tied, fun _ => waits⟩
  refine (run _ _ (fun _ => mul_le_one' (ind_le_one _) (mean_le_one _ fun _ => ind_le_one _)) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro ⟨f, ⟨w, a⟩, Y⟩ ⟨f', ⟨lost, w', k, p⟩, Y'⟩ (e | ⟨e, no, t, τ, W, z, e₁, e₂, net, tied, waits⟩)
  · exact (mul_eq_zero_of_left (ind_neg fun m => (Plays.mem_honest.1 (m.2 ▸ (Plays.lead_mem fit.1 fit.2.1 m.1).1)).2 e) _).le.trans zero_le
  dsimp only at e e₁ e₂ tied no net waits ⊢
  subst e e₁ e₂
  refine (congrArg (_ * ·) (Net.verdicts_merge f a t τ)).trans_le ?_
  cases q : w.passed
  · have none : ¬ a.2.1.handle.isSome := fun st => by
      obtain ⟨v, -, all⟩ := tied.games.after st
      have := tied.order.range _ _ _ (all h.party (Plays.lead_honest fit tied.safe)).1
      have := waits q h.party
      omega
    refine (mul_eq_zero_of_right _ (le_antisymm (mean_le _ fun r m => ?_) zero_le)).le.trans zero_le
    obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 m
    exact (ind_neg fun u => none u.1).le
  · rw [final, ending, if_neg (by simp [no, net.passed, q])]
    exact Plays.cell_le fit (.inr tied) f t

/-! ## Exact draws in the engine -/
omit X in
theorem watch_runs {τ : Type} {g : (x : Net.Static T N F c h) → τ → PMF (x.Reply × τ)} {p : Caller T N F c h _} {i d w t} :
    ∀ r ∈ (lawWith g (p >>= watch T N F c h i d w) t).support, ∀ j, j ≠ h → r.1.2.runs j = w.runs j := fun r m j q => by
  obtain ⟨y, -, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨_, -, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨_, -, m⟩ := mem_lawWith_seq.1 m
  rw [show r = _ from mem_lawWith_pure.1 m]
  rcases y.1 with _ | y
  · exact update_of_ne q ..
  · dsimp only [Option.elim_some]; split_ifs <;> exact update_of_ne q ..
omit X in
theorem pays (s) (x : Net.Move T N F) (u : Layer N D × Stat T N F c h × Answers) (fin : owes h n u.1.2.1 ≠ ⊤) :
    (∀ r ∈ (under (far T N F c n h) (tabled loads c n h s) x u).support, owes h n r.2.1.2.1 ≤ owes h n u.1.2.1) ∧ ∀ G,
      mean (under (far T N F c n h) (tabled loads c n h s) x u) (fun r => grown (owes h n r.2.1.2.1) * G r) ≤
        grown (owes h n u.1.2.1) * mean (under (far T N F c n h) (serving T N loads D F c n h s) x u) G := by
  obtain ⟨⟨lost, w, k, p⟩, v⟩ := u
  have go (y) := engine_pays (g := far T N F c n h) s k.fallen (Net.toss T N F c h)
    (fun i w => static T N F c h (.start h (Net.task _)) >>= watch T N F c h i [] w)
    (fun i r x a w => static T N F c h (.reply i (Net.heard h r) x.held 0) >>= watch T N F c h i (r :: a.dg) w)
    (fun _ _ _ => watch_runs) (fun _ _ _ _ _ _ => watch_runs) fin y v
  have same {x : Net.Move T N F} (e : tabled loads c n h s x (lost, w, k, p) = serving T N loads D F c n h s x (lost, w, k, p))
      (runs : ∀ r ∈ (lawWith (far T N F c n h) (serving T N loads D F c n h s x (lost, w, k, p)) v).support, r.1.2.2.1.runs = w.runs) :
      (∀ r ∈ (under (far T N F c n h) (tabled loads c n h s) x ((lost, w, k, p), v)).support, owes h n r.2.1.2.1 ≤ owes h n w) ∧ ∀ G,
        mean (under (far T N F c n h) (tabled loads c n h s) x ((lost, w, k, p), v)) (fun r => grown (owes h n r.2.1.2.1) * G r) ≤
          grown (owes h n w) * mean (under (far T N F c n h) (serving T N loads D F c n h s) x ((lost, w, k, p), v)) G := by
    simp only [under, e]
    refine ⟨fun r m => ?_, fun G => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact (owes_congr fun j _ => congrFun (runs y hy) j).le
    · rw [mean_map, mean_map, ← mean_mul]
      exact mean_mono _ fun y hy => mul_le_mul_left (grown_mono (owes_congr fun j _ => congrFun (runs y hy) j).le) _
  rcases x with x | j | ⟨j, i, r, y⟩ | ⟨a, d⟩ | d | j
  · refine same rfl fun r m => ?_
    obtain ⟨y, m₁, rfl⟩ := mem_lawWith_map.1 m
    obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 m₁
    rfl
  · obtain ⟨one, two⟩ := go (.inl j)
    refine ⟨fun r m => ?_, fun G => ?_⟩
    · obtain ⟨y₁, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      obtain ⟨y₂, m₂, rfl⟩ := mem_lawWith_map.1 m₁
      obtain ⟨y₃, m₃, rfl⟩ := mem_lawWith_map.1 m₂
      exact one y₃ m₃
    · simp only [under, tabled, serving, Net.serving, lawWith_map, mean_map]
      exact two _
  · obtain ⟨one, two⟩ := go (.inr (j, i, r, y))
    refine ⟨fun r m => ?_, fun G => ?_⟩
    · obtain ⟨y₁, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      obtain ⟨y₂, m₂, rfl⟩ := mem_lawWith_map.1 m₁
      obtain ⟨y₃, m₃, rfl⟩ := mem_lawWith_map.1 m₂
      exact one y₃ m₃
    · simp only [under, tabled, serving, Net.serving, lawWith_map, mean_map]
      exact two _
  · refine same rfl fun r m => ?_
    obtain ⟨y, m₁, rfl⟩ := mem_lawWith_map.1 m
    simp only [Net.serving] at m₁
    split_ifs at m₁
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 m₁; rfl
    · rw [show y = _ from mem_lawWith_pure.1 m₁]
  · refine same rfl fun r m => ?_
    simp only [serving] at m
    split_ifs at m
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 m; rfl
    · rw [show r = _ from mem_lawWith_pure.1 m]
  · refine same rfl fun r m => ?_
    obtain ⟨y, m₁, rfl⟩ := mem_lawWith_map.1 m
    rw [show y = _ from mem_lawWith_pure.1 m₁]
theorem remote_le (s : Crs (Far N h)) (k b) : remote c n h (tabled loads c n h) X s k b ≤
    .ofReal (Real.exp (N * n * 2 ^ (-75.79 : ℝ))) * remote c n h (serving T N loads D F c n h) X s k b := by
  have main := weighed (under (far T N F c n h) (tabled loads c n h (string s))) (under (far T N F c n h) (serving T N loads D F c n h (string s)))
    (fun u => grown (owes h n u.1.2.1)) (fun u => owes h n u.1.2.1 ≠ ⊤)
    (fun x u i r m => ne_top_of_le_ne_top i ((pays (string s) x u i).1 r m)) (fun x u G i => (pays (string s) x u i).2 G) (X (string s))
    ((False, empty N, k, fun _ => none), state n s ⟨[], [], [], []⟩ false b fun _ => none) (owes_start h n).2
    fun r => final c (ending N D h r.1 r.2.1) r.2.2
  exact (mean_mono _ fun r _ => le_mul_of_one_le_left' (one_le_grown _)).trans (main.trans (mul_le_mul_left (owes_start h n).1 _))

/-! ## The static game -/
omit X in
attribute [local irreducible] Moulin.Engine.crs in
theorem chance_of (B : Attacker (Net.alone T N F c h) N N (Net.rivals N h) 0) :
    .ofReal (((afterwards T N F c h).real (rules N N (Net.rivals N h) 0 n)).chance B) = mean (stringP (Far N h)) fun s =>
      mean (Plays.Lone.law T N F) fun b => mean (lawWith (far T N F c n h) (B ((), s)) (state n s ⟨[], [], [], []⟩ false b fun _ => none))
        fun r => final c r.1 r.2 := by
  have e : ((afterwards T N F c h).real (rules N N (Net.rivals N h) 0 n)).play B =
      (Moulin.Engine.draws Moulin.Engine.crs >>= fun s => (solo T N h.party F c).init >>= fun y => (B ((), s)).serve
        (stat T N F c n h) (state n s ⟨[], [], [], []⟩ false y.2 fun _ => none).1 >>= fun r =>
          (decide ·) <$> (solo T N h.party F c).last r.1 r.2.2.2.1.2 : Keygen.Code Bool) := by
    simp only [Game.play, Moulin.Engine.After.real, Moulin.Engine.After.under, Hop.raise_lower, Hop.play]
    refine (LawfulMonad.bind_assoc ..).trans (congrArg (Moulin.Engine.draws Moulin.Engine.crs >>= ·) (funext fun s => ?_))
    refine (LawfulMonad.bind_assoc ..).trans ((bind_map_left ..).trans ((bind_map_left ..).trans ?_))
    refine congrArg (_ >>= ·) (funext fun y => ?_)
    exact congrArg ((B ((), s)).serve (stat T N F c n h)
      (state n s ⟨[], [], [], []⟩ false y.2 fun _ => none).1 >>= ·) (funext fun r => (Functor.map_map (fun x : Prop => decide x) _
        ((solo T N h.party F c).last r.1 r.2.2.2.1.2 : Keygen.Code Prop)).trans (congrArg (· <$> _) (funext fun x => by simp)))
  rw [Hop.chance_eq, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), lazy_eq_lawWith, ← mean_ind_eq, mean_map, e]
  refine (Net.mean_draws (ro dist) ..).trans ?_
  rw [lawM_string]
  refine congrArg _ (funext fun s => (Plays.mean_solo ..).trans (congrArg _ (funext fun b => (mean_lawWith_seq ..).trans ?_)))
  refine (mean_lawWith_serve ..).trans (congrArg _ (funext fun r => (mean_lawWith_map ..).trans (congrArg _ (funext fun y => ?_))))
  simp
omit X in
theorem cell_eq (A : Net.Padded.Adversary T N D F) (s : Crs (Far N h)) (b) :
    (mean (lawWith (far T N F c n h) (cell T N loads D F c n h A ((), s)) (state n s ⟨[], [], [], []⟩ false b fun _ => none)) fun r =>
      final c r.1 r.2) = mean (Back.fitted D) fun y => mean (unif _) fun x =>
        remote c n h (serving T N loads D F c n h) (Net.Padded.padding T N D F A) s (Back.Part.seated h.party y x) b := by
  iterate 2 refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun _ => ?_))
  exact (mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans (congrArg _ (funext fun r => mean_pure ..)))
omit X in
theorem cell_bound (A : Net.Padded.Adversary T N D F) (fit : Plays.Fit T N h.party) :
    (mean (stringP (Base N)) fun s => mean (Plays.Real.law T N D F) (share loads c n h (Net.Padded.padding T N D F A) s)) ≤
      .ofReal (Real.exp (N * n * 2 ^ (-75.79 : ℝ) + 2 ^ (-70 : ℝ))) *
        .ofReal (((afterwards T N F c h).real (rules N N (Net.rivals N h) 0 n)).chance (cell T N loads D F c n h A)) := by
  rw [chance_of, ← Net.string_law (Net.rivals N h) ∅, mean_map, ← mean_mul]
  refine mean_mono _ fun s _ => ?_
  let X := Net.Padded.padding T N D F A
  refine ((Plays.tied_start (h := h.party) (share loads c n h X (string s)) (fun u => remote c n h (tabled loads c n h) X s u.1 u.2)
    (fun _ => mean_le_one _ fun _ => mul_le_one' (ind_le_one _) (mean_le_one _ fun _ => ind_le_one _))
    fun a u e => share_le X fit s e.1 e.2).trans_eq (by rw [one_mul, add_zero])).trans ?_
  rw [funext (cell_eq A s), Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc, mean_comm (Plays.Lone.law T N F)]
  refine le_trans ?_ (mul_le_mul_right (Back.Part.fitted_le.mean_le _) _)
  rw [Desk.law]
  simp only [mean_bind', mean_pure', mean_bind, mean_map, ← mean_mul]
  refine mean_mono _ fun ω _ => ?_
  rw [mean_comm (Plays.Lone.law T N F)]
  exact mean_mono _ fun x _ => mean_mono _ fun b _ => remote_le X s _ b
end Graupel.Adaptive.Keygen.NetBack.Part
namespace Graupel.Adaptive.Keygen.NetBack
open Finset Common
theorem parts : Parts := fun T N loads D E F c n A pos room most => by
  have nonneg (h : Net.Seat N) : 0 ≤ ((Net.afterwards T N F c h).real (Keygen.Program.rules N N (Net.rivals N h) 0 n)).chance
    (cell T N loads D F c n h A) := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (sum_nonneg fun h _ => nonneg h)), ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_sum_of_nonneg fun h _ => nonneg h, mul_sum]
  exact (Net.forge_le _ room most pos).trans (sum_le_sum fun h hh =>
    Part.cell_bound A ⟨room, most, (Net.party_val most h).trans_lt (mem_filter.1 hh).2⟩)
end Graupel.Adaptive.Keygen.NetBack
