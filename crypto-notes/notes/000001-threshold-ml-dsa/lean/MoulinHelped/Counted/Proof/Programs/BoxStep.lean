import MoulinHelped.Counted.Proof.Programs.BoxUse
import MoulinHelped.Counted.Proof.Programs.SeatCode
open Cost Shared.Gauss Moulin.Proof Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs.Box
open Classical Finset Shared.Games Moulin.Proof Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora Output X Stage Run Caps forges Finds)
open scoped ENNReal
variable {Q α β : Type} {E : Library} {δ : ℝ≥0∞} {v : Val} {c c' c'' ct ch : Code}
  {a b m m' m'' n B f : ℕ}

variable {π : ℕ} {k : KeyState}
open MoulinMajority.IdealSigner (Step)
def holderParts (k : KeyState) := (k.cls, k.s, k.runs, k.shown, k.live, k.tries)
abbrev holderShape : Cost.Rep (Moulin.Proof.Class × Pair × List (ℕ × Box.Run) × Option (Moulin.Proof.Quotient × Vec 6 Moulin.Fp) × Option (PK × Vec 6 Fq) × Attempts) :=
  Cost.both (sized 2) (Cost.both secret (Cost.both runs (Cost.both (maybe any) (Cost.both alive tries))))
abbrev holder : Cost.Rep KeyState := via' holderParts holderShape
section
variable {ρ}
instance evHolder [h : Ev E v k (via' holderParts ρ) c m] : Ev E v (holderParts k) ρ c m := h.as fun _ => id
instance evHolderMk {x₁ x₂ x₃ x₄ x₅ x₆ r} [h : Ev E v (x₁, x₂, x₃, x₄, x₅, x₆) r c m] [s : Cost.Sub r holderShape] :
    Ev E v (⟨x₁, x₂, x₃, x₄, x₅, x₆⟩ : KeyState) holder c m := h.as fun _ g => s.out _ _ g
instance evCls {r} [h : Ev E v (holderParts k).1 r c m] : Ev E v k.cls r c m := h
instance evSecret {r} [h : Ev E v (holderParts k).2.1 r c m] : Ev E v k.s r c m := h
instance evRuns {r} [h : Ev E v (holderParts k).2.2.1 r c m] : Ev E v k.runs r c m := h
instance evShown {r} [h : Ev E v (holderParts k).2.2.2.1 r c m] : Ev E v k.shown r c m := h
instance evLive {r} [h : Ev E v (holderParts k).2.2.2.2.1 r c m] : Ev E v k.live r c m := h
instance evKeyTries {r} [h : Ev E v (holderParts k).2.2.2.2.2 r c m] : Ev E v k.tries r c m := h
end
def lone (x : Box.Run) : List (ℕ × Box.Run) := [(0, x)]
instance evLone {x} [h : Ev E v x aRun c m] : Ev E v (lone x) runs (.pair (.num 1) c) (m + 3) := ev_oneRun h
instance evOpenedKey {A s u ρ} [h : Ev E v (A, s, u) ρ c m] [t : Cost.Sub ρ (Cost.both mat (Cost.both secret (table (sized (wd (2 ^ 20))))))] :
    Ev E v (opened A s u) (table fp) (.comp opened_made.code c) (m + 2 ^ 35 + 1) := h.useAs' t (opened_made.spec E (A, s, u))
instance evBits {r s ρ} [h : Ev E v (r, s) ρ c m] [t : Cost.Sub ρ (Cost.both row secret)] :
    Ev E v (bits r s) (Cost.both (sized 2) (sized 2)) (.comp bits_made.code c) (m + 2 ^ 34 + 1) := h.useAs' t (bits_made.spec E (r, s))
instance evLiving {x ρ} [h : Ev E v x ρ c m] [t : Cost.Sub ρ (Cost.both (Cost.both bytes32 mat) (Cost.both (Cost.both (sized 2) (sized 2)) (table fp)))] :
    Ev E v (living x) alive (.comp living_made.code c) (m + 2 ^ 25 + 1) := h.useAs' t (living_made.spec E x)
instance evWeigh {g s ρ} [h : Ev E v (g, s) ρ c m] [t : Cost.Sub ρ (Cost.both (sized (2 ^ 18)) (table (sized 24)))] :
    Ev E v (weigh g s) (table (sized 64)) (.comp weigh_made.code c) (m + 2 ^ 31 + 1) := h.useAs' t (weigh_made.spec E (g, s))

theorem expand_made : Made (2 ^ 13) fun c => ∀ E δ b f (x : Key) w, bytes32 x w →
    Cost.Ex E δ (oraPort b f) w (call (Box.Ora.a x)) mat c (2 ^ 25 + f) :=
  ⟨_, fun E δ b f x w p => ((askOra (z := .a x) (a := 262) ((ev_id p).tag 1 fun u g => ⟨by rw [g.1]; rfl, by
      have := g.2; simp only [Val.size, Nat.size_one]; omega⟩) (by unfold big; omega)).recode
      fun z => loadMat_made.spec E z.a z.w z.ok.1).mono (fun _ _ => id) (by simp only [Nat.size_one]; omega),
    Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) exExpand {x : Key} [h : Ev E v x bytes32 c m] :
    Cost.Ex E δ (oraPort b f) v (call (Box.Ora.a x)) mat (.comp expand_made.code c) (m + (2 ^ 25 + f) + 1) :=
  Ex.from h (expand_made.spec E δ b f x)
theorem tie_made : Made (2 ^ 9) fun c => ∀ E δ b f (x : Common.Dig × Omega) w, Cost.both dig' (table fp) x w →
    Cost.Ex E δ (oraPort b f) w (call (Ora.tie x.1 x.2)) (sized (α := Weights) (2 ^ 18)) c (2 ^ 13 + f) :=
  ⟨_, fun E δ b f x w p => (askOra (z := .tie x.1 x.2) (a := 1200) (((ev_fst' p.1).two (ev_snd'' p.2).written).tag 2 (by
      rintro _ ⟨_, _, rfl, g, g'⟩
      have := g.2; have := g'.2
      exact ⟨by rw [g.1, g'.1]; rfl, by simp only [Val.size, sz]; omega⟩)) (by unfold big; omega)).mono (fun _ _ => id)
      (by norm_num [wd_eq, size_log']), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) exTie {x y ρ} [h : Ev E v (x, y) ρ c m] [t : Cost.Sub ρ (Cost.both dig' (table fp))] :
    Cost.Ex E δ (oraPort b f) v (call (Ora.tie x y)) (sized (α := Weights) (2 ^ 18)) (.comp tie_made.code c) (m + (2 ^ 13 + f) + 1) :=
  Ex.from h fun w p => tie_made.spec E δ b f (x, y) w (t.out _ _ p)

variable (C : Caps)
abbrev Plays {T : Type} (r : Cost.Rep T) (u : T → MoulinMajority.IdealSigner.Step) (b : ℕ) (n : ℕ → ℕ) (c : Code) (E : Library) (δ : ENNReal) : Prop :=
  ∀ f (y : T × KeyState) w, Cost.both r holder y w → Cost.Ex E δ (oraPort b f) w (MoulinMajority.IdealSigner.step C (u y.1) y.2) (maybe (Cost.both (stepValue (u y.1)) holder)) c (n f)
theorem step_move1 [B : Bounded C] {w} (h : runs k.runs w) (rid) : MoulinMajority.IdealSigner.step C (.mask 0 rid) k = if k.runs.lookup 0 = none then do
      let g ← sample (each (5 * 256) fun _ => gauss sW); let D ← pure (k.s.1 - g)
      pure (some (D, ⟨k.cls, k.s, lone ⟨rid, D, none, none⟩, k.shown, k.live, k.tries⟩))
    else pure none := by
  simp only [MoulinMajority.IdealSigner.step, B.handovers]
  by_cases e : k.runs.lookup 0 = none
  · rw [if_pos e, if_pos ⟨e, by simp [runs_nil h e], by simp⟩, runs_nil h e]; rfl
  · rw [if_neg e, if_neg fun g => e g.1]
theorem step_omega {w} (h : runs k.runs w) : MoulinMajority.IdealSigner.step C (.seed 0) k = (k.runs.lookup 0).elim (pure none) fun x => if x.ω = none then
      (fun ω => some (ω, ⟨k.cls, k.s, lone ⟨x.rid, x.D, some ω, x.Xi⟩, k.shown, k.live, k.tries⟩)) <$> sample (unif Omega)
    else pure none := by
  rcases e : k.runs.lookup 0 with _ | x
  · simp only [MoulinMajority.IdealSigner.step, e]; rfl
  · obtain ⟨_, _, _ | _, _⟩ := x <;> simp only [MoulinMajority.IdealSigner.step, e, put_one (runs_one h e)] <;> rfl
theorem step_move2 {w} (h : runs k.runs w) : MoulinMajority.IdealSigner.step C (.sums 0) k = (k.runs.lookup 0).elim (pure none) fun x =>
    x.ω.elim (pure none) fun ω => if x.Xi = none then do
      let g ← call (Ora.tie x.rid ω); let u ← sample (each 21 fun _ => gauss sW); let Xi ← pure (weigh g k.s.1 + u)
      pure (some (Xi, ⟨k.cls, k.s, lone ⟨x.rid, x.D, x.ω, some Xi⟩, k.shown, k.live, k.tries⟩))
    else pure none := by
  rcases e : k.runs.lookup 0 with _ | x
  · simp only [MoulinMajority.IdealSigner.step, e]; rfl
  · obtain ⟨_, _, _ | _, _ | _⟩ := x <;> simp only [MoulinMajority.IdealSigner.step, e, put_one (runs_one h e)] <;> rfl
theorem step_opens : MoulinMajority.IdealSigner.step C .publish k = (k.runs.lookup 0).elim (pure none) fun x =>
    x.ω.elim (pure none) fun ω => if k.shown = none then do
      let rho ← pure (rhoOf ω); let A ← call (Box.Ora.a rho); let qm ← sample (unif Moulin.Proof.Quotient)
      let y ← pure (bits k.cls.row k.s, opened A k.s qm)
      pure (some (y, ⟨k.cls, k.s, k.runs, some (qm, y.2), living ((rho, A), y), k.tries⟩))
    else pure none := by
  simp only [MoulinMajority.IdealSigner.step]
  rcases k.runs.lookup 0 with _ | ⟨_, _, _ | _, _⟩ <;> rcases k.shown with _ | _ <;>
    simp only [Option.elim, pure_bind, living, reduceCtorEq, if_true, if_false]
theorem move1_plays : Made (2 ^ 10) fun c => ∀ [Bounded C] (E : Library) δ π [Gauss E δ π] b,
    Plays C dig' (.mask 0) b (fun _ => 2 ^ 22 + 1280 * π) c E δ := by
  apply Exists.intro; refine ⟨fun E δ π _ b f y w h => ?_, ?_⟩
  · have : Has _ y w := ⟨h⟩
    simp only [step_move1 C h.2.2.2.1, stepValue]
    exact (widen inferInstance).mono (fun _ _ => id) (by simp only [wd_eq, sz, Nat.reduceMul]; norm_num only; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem omega_plays : Made (2 ^ 10) fun c => ∀ (E : Library) [Dice E] δ b,
    Plays C (any : Cost.Rep Unit) (fun _ => .seed 0) b (fun _ => 2 ^ 13) c E δ := by
  apply Exists.intro; refine ⟨fun E _ δ b f y w h => ?_, ?_⟩
  · have : Has _ y w := ⟨h⟩
    simp only [step_omega C h.2.2.2.1, stepValue]
    exact (widen inferInstance).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem move2_plays : Made (2 ^ 12) fun c => ∀ (E : Library) δ π [Gauss E δ π] b,
    Plays C (any : Cost.Rep Unit) (fun _ => .sums 0) b (fun f => 2 ^ 32 + 21 * π + f) c E δ := by
  apply Exists.intro; refine ⟨fun E δ π _ b f y w h => ?_, ?_⟩
  · have : Has _ y w := ⟨h⟩
    simp only [step_move2 C h.2.2.2.1, stepValue]
    exact (widen inferInstance).mono (fun _ _ => id) (by
      simp only [show wd 21 = 6 by norm_num [wd_eq, size_log'], Nat.reducePow]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem opens_plays : Made (2 ^ 15) fun c => ∀ (E : Library) [Dice E] δ b,
    Plays C (any : Cost.Rep Unit) (fun _ => .publish) b (fun f => 2 ^ 36 + f) c E δ := by
  apply Exists.intro; refine ⟨fun E _ δ b f y w h => ?_, ?_⟩
  · have : Has _ y w := ⟨h⟩
    simp only [step_opens, stepValue]
    exact (widen inferInstance).mono (fun _ _ => id) (by simp only [Nat.reducePow]; omega)
  · exact Sized.out.trans (by decide +kernel)
def kept' (k : KeyState) (o : Option (α × Attempts)) : Option (α × KeyState) :=
  o.elim none fun x => some (x.1, ⟨k.cls, k.s, k.runs, k.shown, k.live, x.2⟩)
theorem kept'_made : Made 100 fun c => ∀ E (α : Type) (r : Cost.Rep α) (k : KeyState) o t w, holder k t → maybe (Cost.both r tries) o w →
    Ev E (pair t w) (kept' k o) (maybe (Cost.both r holder)) c 100 := by
  apply Exists.intro; refine ⟨fun E α r k o t w ht hw => ?_, ?_⟩
  · have : Has _ k t := ⟨ht⟩
    exact (Ev.caseOption (kept' k) (ev_snd hw) evNone fun x =>
      (inferInstance : Ev E _ (some (x.a.1, (⟨k.cls, k.s, k.runs, k.shown, k.live, x.a.2⟩ : KeyState))) _ _ _)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem step_use (u) : MoulinMajority.IdealSigner.step C (.use u) k = k.live.elim (pure none) fun x =>
    kept' k <$> used C ((k.cls.row, k.s), x.1, k.tries) u := by
  simp only [MoulinMajority.IdealSigner.step]
  rcases e : k.live with _ | ⟨pk, T⟩
  · rfl
  · refine congrArg (· <$> _) (funext fun o => ?_); cases o <;> simp [kept', e]
theorem use_plays : Made (2 ^ 20 + 2 ^ 9) fun c => ∀ [Bounded C] (E : Library) [Dice E] [Flips E] δ π [Gauss E δ π] b,
    Plays C (useCall b) .use b (fun f => 2 ^ 43 + 2 ^ 9 + 2 ^ 7 * b + 11264 * π + 34 * f) c E δ := by
  apply Exists.intro; refine ⟨fun E _ _ δ π _ b f y w h => ?_, ?_⟩
  · have : Has _ y w := ⟨h⟩
    rw [step_use]
    exact (Ex.caseOption (fun o : Option (PK × Vec 6 Fq) => o.elim (pure none) fun x =>
        kept' y.2 <$> used C ((y.2.cls.row, y.2.s), x.1, y.2.tries) y.1) inferInstance refused fun z =>
      Ex.map (f := kept' y.2) (s := fun _ => maybe (Cost.both (useValue y.1) holder)) (e := ⟨rfl⟩)
        (h := Ex.from (x := (((y.2.cls.row, y.2.s), z.a.1, y.2.tries), y.1)) (Ev.into' inferInstance) ((used_made C).spec E δ π b f _))
        (h' := fun o => Ev.via (inferInstance : Ev E _ y.2 _ _ _) (ev_snd o.ok) (kept'_made.spec E _ _ y.2 o.a))).mono
      (fun _ _ => id) (by norm_num [wd_eq, size_log']; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem step_made : Made (2 ^ 21) fun c => ∀ [Bounded C] (E : Library) [Dice E] [Flips E] δ π [Gauss E δ π] b f x k p t,
    stepCall b x p → holder k t → Cost.Ex E δ (oraPort b f) (pair p t) (MoulinMajority.IdealSigner.step C x k) (maybe (Cost.both (stepValue x) holder)) c
      (2 ^ 43 + 2 ^ 10 + 2 ^ 7 * b + 11264 * π + 34 * f) := by
  refine ⟨Cost.pick (.comp .fst .fst) [.comp (move1_plays C).code (.pair (.comp .snd (.comp .snd .fst)) .snd), (omega_plays C).code,
    (move2_plays C).code, (opens_plays C).code, .comp (use_plays C).code (.pair (.comp .snd .fst) .snd)] 0,
    fun E _ _ δ π _ b f x k p t hp ht => ?_, Sized.out.trans (by decide +kernel)⟩
  cases x with
  | mask j rid =>
    obtain ⟨rfl, rfl⟩ := hp
    exact (Ex.pick (k := 0) rfl rfl (((move1_plays C).spec E δ π b f (rid, k) (pair (code rid) t) ⟨⟨rfl, Small.out _⟩, ht⟩).after
      (k := 7) rfl)).mono (fun _ _ => id) (by norm_num [size_log']; omega)
  | seed j =>
    obtain ⟨rfl, rfl⟩ := hp
    exact (Ex.pick (k := 1) rfl rfl ((omega_plays C).spec E δ b f ((), k) (pair _ t) ⟨trivial, ht⟩)).mono (fun _ _ => id)
      (by norm_num [size_log']; omega)
  | sums j =>
    obtain ⟨rfl, rfl⟩ := hp
    exact (Ex.pick (k := 2) rfl rfl ((move2_plays C).spec E δ π b f ((), k) (pair _ t) ⟨trivial, ht⟩)).mono (fun _ _ => id)
      (by norm_num [size_log']; omega)
  | publish =>
    obtain rfl := hp
    exact (Ex.pick (k := 3) rfl rfl ((opens_plays C).spec E δ b f ((), k) (pair _ t) ⟨trivial, ht⟩)).mono (fun _ _ => id)
      (by norm_num [size_log']; omega)
  | use u =>
    exact (Ex.pick (k := 4) (m := 3) (by rw [← hp.1]; rfl) rfl (((use_plays C).spec E δ π b f (u, k) (pair p.snd t) ⟨hp.2, ht⟩).after
      (k := 5) rfl)).mono (fun _ _ => id) (by norm_num [size_log']; omega)
end MoulinHelped.Counted.Programs.Box
