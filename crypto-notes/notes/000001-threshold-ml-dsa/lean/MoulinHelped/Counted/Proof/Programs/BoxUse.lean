import Cost.Proof.StepPick
import Moulin.Proof.Signer.Whole.LawSpec
import MoulinHelped.Counted.Proof.Programs.BoxCoreMove
import MoulinHelped.Counted.Proof.Programs.BoxOpen
import MoulinHelped.Counted.Proof.Programs.BoxTool
import MoulinHelped.Counted.Proof.Programs.SimDith
open Common Cost Moulin Moulin.Proof Moulin.Proof.Box MoulinMajority.IdealSigner MoulinHelped.Counted.Programs.Simulator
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
variable {Q α β : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {J : Port Q R} {v : Val} {c c' c'' ct ch : Code}
  {a b m m' m'' n B f : ℕ}
variable {π : ℕ}
abbrev Scene := (Row × Pair) × PK × Attempts
abbrev scene : Cost.Rep Scene := Cost.both (Cost.both row secret) (Cost.both pkey tries)
variable (C : Caps)
abbrev used (y : Scene) (u : MoulinMajority.IdealSigner.Use) : X (Option (u.Value × Attempts)) :=
  MoulinMajority.IdealSigner.use C (fun y => call (Ora.h y)) y.1.1 y.1.2 y.2.1 u y.2.2
abbrev Acts {T : Type} (r : Cost.Rep T) (u : T → MoulinMajority.IdealSigner.Use) (b : ℕ) (n : ℕ → ℕ) (c : Code) (E : Library) (δ : ENNReal) : Prop :=
  ∀ f (y : Scene × T) w, Cost.both scene r y w →
    Cost.Ex E δ (oraPort b f) w (used C y.1 (u y.2)) (maybe (Cost.both (useValue (u y.2)) tries)) c (n f)
def four (x : (Row × (Fin 11264 → ℤ)) × (Fin 4 → Coin × Fp) × (Fin 4 → Both Fp) × (Fin 4 → Pair)) (i : Fin 4) : Attempt :=
  fresh ((x.1.1, Proof.slice x.1.2 i), x.2.1 i, x.2.2.1 i, x.2.2.2 i)
abbrev fourBy : Cost.Rep ((Row × (Fin 11264 → ℤ)) × (Fin 4 → Coin × Fp) × (Fin 4 → Both Fp) × (Fin 4 → Pair)) :=
  Cost.both (Cost.both row (table (sized 48))) (Cost.both (table (Cost.both coins fp)) (Cost.both (table offset) (table (pairOf' 70))))
theorem four_made : Made (2 ^ 14) fun c => ∀ E x w, fourBy x w → Ev E w (four x) (table aTry) c (2 ^ 31) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.le (by unfold four; exact evTable) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evFour {x ρ} [h : Ev E v x ρ c m] [s : Cost.Sub ρ fourBy] :
    Ev E v (four x) (table aTry) (.comp four_made.code c) (m + 2 ^ 31 + 1) := h.useAs' s (four_made.spec E x)
def added (x : (Attempts × ℕ) × (Fin 4 → Attempt)) : Option ((Fin 4 → Pair) × Attempts) :=
  some (fun i => (x.2 i).e, ⟨x.1.1.blocks ++ [(x.1.2, x.2)], x.1.1.mus⟩)
theorem added_made : Made (2 ^ 8) fun c => ∀ E x w, x.1.1.blocks.lookup x.1.2 = none → x.1.1.blocks.length < 2 ^ 260 →
    Cost.both (Cost.both tries (sized 320)) (table aTry) x w → Ev E w (added x) (maybe (Cost.both (table (pairs 50)) tries)) c (2 ^ 12) :=
  ⟨_, fun E x w e e' p => by
    have : Has _ x w := ⟨p⟩; have := Fact.mk e; have := Fact.mk e'
    exact Ev.le (ev_both evTable inferInstance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evAdded {t : Attempts} {no τ ρ} [p : Fact (t.blocks.lookup no = none)] [p' : Fact (t.blocks.length < 2 ^ 260)]
    [h : Ev E v ((t, no), τ) ρ c m] [s : Cost.Sub ρ (Cost.both (Cost.both tries (sized 320)) (table aTry))] :
    Ev E v (added ((t, no), τ)) (maybe (Cost.both (table (pairs 50)) tries)) (.comp added_made.code c) (m + 2 ^ 12 + 1) :=
  h.useAs' s fun w => added_made.spec E ((t, no), τ) w p.out p'.out
instance exNormal [Gauss E δ π] {r : Row} [h : Ev E v r row c m] : Cost.Ex E δ J v (sample (normal (dev r.d1)
    (dev r.d2))) (pairs 70) (.comp normal_made.code c) (m + (2816 * π + 2 ^ 19) + 1) := Ex.from h (normal_made.spec E δ π Q R J r)
theorem block_eq (y no a) : used C y (.block no a) = if y.2.2.blocks.lookup no = none ∧ y.2.2.blocks.length < lim C.blocks then do
      let x ← sample (unif (Proof.Block × (Fin 4 → Coin × Fp))); let d ← sample (each 4 fun _ => normal (dev y.1.1.d1) (dev y.1.1.d2))
      pure (added ((y.2.2, no), four ((y.1.1, x.1.nonce), x.2, a, d)))
    else pure none := by
  simp only [used, MoulinMajority.IdealSigner.use]; unfold added four fresh lim; with_reducible rfl
theorem block_acts : Made (2 ^ 18) fun c => ∀ [Bounded C] (E : Library) [Dice E] [Flips E] δ π [Gauss E δ π] b,
    Acts C (Cost.both (sized 320) (table offset)) (fun x => .block x.1 x.2) b (fun _ => 2 ^ 43 + 11264 * π) c E δ := by
  apply Exists.intro; refine ⟨fun E _ _ δ π _ b f y w h => ?_, ?_⟩
  · have : Has _ y w := ⟨h⟩
    simp only [block_eq, useValue]
    exact (Chain.Ex.if (inferInstance : Ev E w (y.1.2.2.blocks.lookup y.2.1 = none ∧ y.1.2.2.blocks.length < lim C.blocks) _ _ _)
      (fun p => have := Fact.mk p.1; have := Fact.mk (p.2.trans_le Bounded.blocks); widen inferInstance) fun _ => refused).mono
      (fun _ _ => id) (by
        conv_lhs => norm_num only [wd_eq, size_log', ↓reduceIte]
        simp only [Nat.reducePow, if_false]; omega)
  · exact Sized.out.trans (by decide +kernel)
def closed (x : (Attempts × ℕ × Fin 4 × Attempt) × Vec 6 Fq × Bytes × Option Pick) : Option (Vec 6 Fq × Attempts) := let τ := x.1.2.2.2
  some (anew x.2.1, ⟨(x.1.1.put x.1.2.1 x.1.2.2.1 ⟨τ.x, τ.gn, τ.gr, τ.a, τ.e, τ.y, .opened x.2.2.1 x.2.1 x.2.2.2⟩).blocks, x.2.2.1 :: x.1.1.mus⟩)
abbrev closedBy : Cost.Rep ((Attempts × ℕ × Fin 4 × Attempt) × Vec 6 Fq × Bytes × Option Pick) :=
  Cost.both (Cost.both tries (Cost.both (sized 320) (Cost.both (sized 4) aTry))) (Cost.both (vec 6) (Cost.both (sized 514) (maybe pick)))
theorem closed_made : Made (2 ^ 10) fun c => ∀ E x w, x.1.1.mus.length < 2 ^ 260 → closedBy x w →
    Ev E w (closed x) (maybe (Cost.both vecQ tries)) c (2 ^ 19) :=
  ⟨_, fun E x w e p => by
    have : Has _ x w := ⟨p⟩; have := Fact.mk e
    exact Ev.le (by unfold closed; dsimp only; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evClosed {t : Attempts} {x y ρ} [p : Fact (t.mus.length < 2 ^ 260)] [h : Ev E v ((t, x), y) ρ c m] [s : Cost.Sub ρ closedBy] :
    Ev E v (closed ((t, x), y)) (maybe (Cost.both vecQ tries)) (.comp closed_made.code c) (m + 2 ^ 19 + 1) :=
  h.useAs' s fun w => closed_made.spec E ((t, x), y) w p.out
theorem next1_eq (y no i z W) : used C y (.commit no i z W) = (y.2.2.get no i).elim (pure none) fun τ =>
    if isMade τ.stage ∧ y.2.2.mus.length < lim C.opens then do
      let w ← pure (Common.image y.2.1.A τ.y); let mu ← digest (fun y => call (Ora.h y)) y.2.1 z
      let p ← pickOffset y.1.1 (fun y => call (Ora.h y)) y.2.1.A mu (enc' 14 (w + W))
      pure (closed ((y.2.2, no, i, τ), w, mu, p))
    else pure none := by
  simp only [used, MoulinMajority.IdealSigner.use]
  rcases y.2.2.get no i with _ | ⟨_, _, _, _, _, _, _ | _ | _ | _⟩
  · rfl
  · simp only [Option.elim, isMade, true_and]; rfl
  all_goals simp only [Option.elim, isMade, Bool.false_eq_true, false_and, if_false]
theorem next1_acts : Made (2 ^ 18) fun c => ∀ [Bounded C] (E : Library) δ b,
    Acts C (Cost.both (sized 320) (Cost.both (sized 4) (Cost.both (sized b) vecQ))) (fun x => .commit x.1 x.2.1 x.2.2.1 x.2.2.2) b
      (fun f => 2 ^ 43 + 2 ^ 7 * b + 34 * f) c E δ := by
  apply Exists.intro; refine ⟨fun E δ b f y w h => ?_, ?_⟩
  · have : Has _ y w := ⟨h⟩
    simp only [next1_eq, useValue]
    exact (Ex.caseOption (fun o : Option Attempt => o.elim (pure none) _) inferInstance refused fun z => Chain.Ex.if
      (inferInstance : Ev E _ (isMade z.a.stage ∧ y.1.2.2.mus.length < lim C.opens) _ _ _)
      (fun p => have := Fact.mk (p.2.trans_le Bounded.opens); inferInstance) fun _ => refused).mono (fun _ _ => id)
      (by
        conv_lhs => norm_num only [wd_eq, size_log', ↓reduceIte, Nat.mul_add]
        simp only [Nat.reducePow, if_false]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem next2_eq (y no i k) : used C y (.test no i k) = (y.2.2.get no i).elim (pure none) fun τ =>
    (openedOf τ.stage).elim (pure none) fun z => pure ((logRatio y.1.1 τ.x y.1.2 k : Fp) + τ.gn + τ.gr) >>= fun gv : Fp =>
      pure (some (gv, y.2.2.put no i ⟨τ.x, τ.gn, τ.gr, τ.a, τ.e, τ.y, .gated z.1 z.2.1 z.2.2 k gv⟩)) := by
  simp only [used, MoulinMajority.IdealSigner.use]; rcases y.2.2.get no i with _ | ⟨_, _, _, _, _, _, _ | _ | _ | _⟩ <;> rfl
theorem next2_acts : Made (2 ^ 16) fun c => ∀ (E : Library) δ b,
    Acts C (Cost.both (sized 320) (Cost.both (sized 4) chal)) (fun x => .test x.1 x.2.1 x.2.2) b (fun _ => 2 ^ 37) c E δ := by
  apply Exists.intro; refine ⟨fun E δ b f y w h => ?_, ?_⟩
  · have : Has _ y w := ⟨h⟩
    simp only [next2_eq, useValue]
    exact (widen inferInstance).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem next3_eq (y no i) : used C y (.release no i) = (y.2.2.get no i).elim (pure none) fun τ =>
    (gatedOf τ.stage).elim (pure none) fun z => z.1.2.2.elim (pure none) fun p => pure (if p.c = z.2.1 then
      some (if Accepts y.1.1 z.2.2 τ.gr then some (anew (modq (τ.y.1 + scale z.2.1 y.1.2.1))) else none,
        y.2.2.put no i ⟨τ.x, τ.gn, τ.gr, τ.a, τ.e, τ.y, .done⟩) else none) := by
  simp only [used, MoulinMajority.IdealSigner.use]; rcases y.2.2.get no i with _ | ⟨_, _, _, _, _, _, _ | _ | ⟨_, _, _ | _⟩ | _⟩ <;> rfl
theorem next3_acts : Made (2 ^ 13) fun c => ∀ (E : Library) δ b,
    Acts C (Cost.both (sized 320) (sized 4)) (fun x => .release x.1 x.2) b (fun _ => 2 ^ 32) c E δ := by
  apply Exists.intro; refine ⟨fun E δ b f y w h => ?_, ?_⟩
  · have : Has _ y w := ⟨h⟩
    simp only [next3_eq, useValue]
    exact (widen inferInstance).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def cell : ℕ → Code | 0 => .fst | i + 1 => .comp (cell i) .snd
abbrev arg (i : ℕ) : Code := .comp (cell i) .snd
theorem used_made : Made (2 ^ 20) fun c => ∀ [Bounded C] (E : Library) [Dice E] [Flips E] δ π [Gauss E δ π] b f (y : Scene × MoulinMajority.IdealSigner.Use) w,
    Cost.both scene (useCall b) y w →
    Cost.Ex E δ (oraPort b f) w (used C y.1 y.2) (maybe (Cost.both (useValue y.2) tries)) c (2 ^ 43 + 2 ^ 7 + 2 ^ 7 * b + 11264 * π + 34 * f) := by
  refine ⟨Cost.pick (.comp .fst .snd) [.comp (block_acts C).code (.pair .fst (.pair (arg 1) (arg 2))),
    .comp (next1_acts C).code (.pair .fst (.pair (arg 1) (.pair (arg 2) (.pair (arg 3) (arg 4))))),
    .comp (next2_acts C).code (.pair .fst (.pair (arg 1) (.pair (arg 2) (arg 3)))),
    .comp (next3_acts C).code (.pair .fst (.pair (arg 1) (arg 2)))] 0, fun E _ _ δ π _ b f y w h => ?_, ?_⟩
  · obtain ⟨s, u⟩ := y
    obtain ⟨hs, hu⟩ := h
    have tag (k : ℕ) (e : w.snd.fst = num k) : run E (.comp .fst .snd) w = pure (num k, 3) := e ▸ rfl
    cases u with
    | block no x =>
      obtain ⟨p, p', e, h1, h2⟩ := hu
      refine (Ex.pick (tag 0 (by rw [e]; rfl)) rfl (((block_acts C).spec E δ π b f (s, no, x) (pair w.fst (pair p p')) ⟨hs, h1, h2.1⟩).after
        (k := 15) (by simp only [run, cell, e]; rfl))).mono (fun _ _ => id) (by simp only [Nat.size_zero]; omega)
    | commit no i x W =>
      obtain ⟨p, p', p'', e, h1, h2, h3⟩ := hu
      refine (Ex.pick (tag 1 (by rw [e]; rfl)) rfl (((next1_acts C).spec E δ b f (s, no, i, x, W)
        (pair w.fst (pair p (pair (code i) (pair p' p'')))) ⟨hs, h1, ⟨rfl, size_four i⟩, h2, h3⟩).after
        (k := 37) (by simp only [run, cell, e]; rfl))).mono (fun _ _ => id) (by simp only [Nat.size_one]; omega)
    | test no i x =>
      obtain ⟨p, p', e, h1, h2⟩ := hu
      refine (Ex.pick (tag 2 (by rw [e]; rfl)) rfl (((next2_acts C).spec E δ b f (s, no, i, x)
        (pair w.fst (pair p (pair (code i) p'))) ⟨hs, h1, ⟨rfl, size_four i⟩, h2⟩).after
        (k := 25) (by simp only [run, cell, e]; rfl))).mono (fun _ _ => id) (by simp only [sz]; omega)
    | release no i =>
      obtain ⟨p, e, h1⟩ := hu
      refine (Ex.pick (tag 3 (by rw [e]; rfl)) rfl (((next3_acts C).spec E δ b f (s, no, i)
        (pair w.fst (pair p (code i))) ⟨hs, h1, rfl, size_four i⟩).after
        (k := 15) (by simp only [run, cell, e]; rfl))).mono (fun _ _ => id) (by simp only [szs]; omega)
  · have : ∀ i, Sized (cell i) (2 * i + 1) := fun i => ⟨by induction i with | zero => decide | succ i ih => simp only [cell, Code.size]; omega⟩
    exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Programs.Box
