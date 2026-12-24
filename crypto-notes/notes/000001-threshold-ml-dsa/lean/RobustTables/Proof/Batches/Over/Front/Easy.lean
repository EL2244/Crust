import RobustTables.Proof.Batches.Over.Basic
import MoulinTables.Proof.Engine.Late.Sends

/-! # Moves ahead of the message: oracles, keys, timers and audits -/
noncomputable section
namespace RobustTables.Batch.Over.Ahead
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {α β : Type}
  {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F} {ε : ℝ}
  {s : Home Y} {e : Eng E} {k : Copy Y E} {G : Y.firm.Front} {W : Y.firm.Held} {V : Vault p}

/-! ## Moves that are values on both sides -/
theorem agree_pure {x : Y.firm.Move} (h : Stays x) (H : ∀ s e k G W V, Rel X g key c υ ω (s, e) (k, G, W, V) → ∃ a s' k' w',
    runL X g (moved (C := C) (C' := C') N true key x s) e = .pure ((a, s'), e) ∧ runR N g key (k.moved x) (G, W, V) = .pure ((a, k'), w') ∧
      Rel X g key c υ ω (s', e) (k', w')) : Agree X N g key c υ ω (.move x) := by
  rintro ⟨s, e⟩ ⟨k, G, W, V⟩ R
  obtain ⟨a, s', k', w', l, r, R'⟩ := H s e k G W V R
  have e₁ : left X N g key υ (.move x) (s, e) = .pure (a, s', e) := by
    rw [left, turn, if_pos h, l, PMF.pure_map]
  have e₂ : ahead X N g key true ω (.move x) (k, G, W, V) = .pure (a, k', w') := by
    show right X N g key (.move x) (k, G, W, V) = _
    rw [right, Copy.move, if_pos h, r, PMF.pure_map]
  rw [e₁, e₂]
  exact Coupled.pure (.inr ⟨rfl, R'⟩)
theorem agree_gone {x : Y.firm.Move} (h : ¬ Stays x) : Agree X N g key c υ ω (.move x) := by
  rintro ⟨s, e⟩ ⟨k, w⟩ R
  have e₁ : left X N g key υ (.move x) (s, e) = .pure (none, s, e) := by
    rw [left, turn, if_neg h, runL_pure, PMF.pure_map]
  have e₂ : ahead X N g key true ω (.move x) (k, w) = .pure (none, k, w) := by
    show right X N g key (.move x) (k, w) = _
    rw [right, Copy.move, if_neg h, runR_pure, PMF.pure_map]
  rw [e₁, e₂]
  exact Coupled.pure (.inr ⟨rfl, R⟩)

/-! ## Oracles and keys -/
theorem keys_eq (sh : Shared g) (a : Name) : g.left.keys a = g.right.keys a := sh.same (.inr (.inr a)) id
theorem left_ask (z : Y.firm.Early) : runL X g (moved (C := C) (C' := C') N true key (.ask z) s) e =
    .pure ((some ((s.set z).getD (g.left.early z)), s), e) := by
  rw [moved, runL_map]
  cases s.set z with
  | none => rw [Option.elim_none, runL_party, fixed_early, PMF.pure_map, PMF.pure_map]; rfl
  | some v => rw [Option.elim_some, runL_pure, PMF.pure_map]; rfl
theorem relay_ask (z : Y.firm.Early) (w : Y.firm.State) : runR N g key (relay (.ask z)) w = .pure (g.right.early z, w) := by
  rw [runR_relay, Firm.move, fixed_map, fixed_early, PMF.pure_map]
theorem agree_ask (sh : Shared g) (z : Y.firm.Early) : Agree X N g key c υ ω (.move (.ask z)) := agree_pure trivial fun s e k G W V R => by
  refine ⟨_, s, k, _, left_ask z, ?_, R⟩
  have other (hz : ¬ Apart (Y := Y) (.inr (.inl z))) (n : ∀ a j t m, z ≠ .leaf a j t m) :
      runR N g key ((fun r => (some r, k.note (.ask z))) <$> relay (.ask z)) (G, W, V) =
        .pure ((some ((s.set z).getD (g.left.early z)), k), G, W, V) := by
    rw [runR_map, relay_ask, PMF.pure_map, show s.set z = none from R.copied.leaves z n, Option.getD_none,
      show g.left.early z = g.right.early z from sh.same _ hz]
    rfl
  cases z with
  | leaf a j t m =>
    rw [Copy.moved, runR_map, show k.home.set = s.set from R.copied.set]
    cases s.set (.leaf a j t m) with
    | none => rw [Option.elim_none, runR_own, PMF.pure_map, sh.leaf]; rfl
    | some v => rw [Option.elim_some, runR_pure, PMF.pure_map]; rfl
  | root b j l =>
    rw [Copy.moved, runR_map, runR_own, PMF.pure_map, sh.root, show s.set (.root b j l) = none from R.copied.leaves _ nofun]; rfl
  | noise => exact other id nofun
  | pad => exact other id nofun
  | blend => exact other id nofun
theorem agree_keys (sh : Shared g) (a : Name) : Agree X N g key c υ ω (.move (.keys a)) := agree_pure trivial fun s e k G W V R => by
  refine ⟨some fun o => if o.Known C then g.left.keys a o else 0, s, k, _, ?_, ?_, R⟩
  · rw [moved, runL_map, runL_party, fixed_keysOf, PMF.pure_map, PMF.pure_map]
  · show runR N g key ((fun r => (some r, k.note (.keys a))) <$> relay (.keys a)) _ = _
    rw [runR_map, runR_relay, Firm.move, fixed_map, fixed_keysOf, PMF.pure_map, PMF.pure_map, keys_eq sh]
    rfl

/-! ## Stages -/
variable (R : Rel X g key c υ ω (s, e) (k, G, W, V))
include R
theorem audits_iff (j a) : G.Audits j a ↔ s.front.Audits j a := by
  simp only [Front.Audits, (R.fronts.stage j _).2.2, show G.chosen = s.front.chosen from R.fronts.chosen]
theorem mayHold_iff (j y) : G.MayHold j y ↔ s.front.MayHold j y := by
  cases y <;> simp only [Front.MayHold, (R.fronts.stage j _).2.2, (R.fronts.stage j _).2.1, audits_iff R]
theorem audits_has {j a} (h : s.front.Audits j a) : .attempt a ∈ s.has j := by
  obtain ⟨st, K, hK, ha⟩ := h
  exact R.fronts.audits j _ K a st hK ha
omit R
theorem agree_dismiss (j b) : Agree X N g key c υ ω (.move (.dismiss j b)) := agree_pure trivial fun s e k G W V R => by
  refine ⟨some (), { s with front := s.front.move j b .gone }, k.note (.dismiss j b), (G.move j b .gone, W, V), rfl, ?_, ?_⟩
  · show runR N g key ((fun r => (some r, k.note (.dismiss j b))) <$> relay (.dismiss j b)) _ = _
    rw [runR_map, runR_relay, Firm.move, fixed_pure, PMF.pure_map]; rfl
  have st (H : Y.firm.Front) (l d) : (H.move j b .gone).stage l d = if l = j ∧ d = b then .gone else H.stage l d := by
    by_cases h : l = j
    · subst h; simp [Front.move, update_apply]
    · simp [Front.move, h]
  refine ⟨R.linked, R.sim, R.sound, R.twin, { R.copied with stage := ?_ }, { R.noted with }, { R.stocked with },
    { R.fronts with stage := fun l d => ?_, audits := fun l d K a h => ?_, chose := fun l d h => ?_, has := fun l y hy => ?_ }, { R.desks with }⟩
  · exact congrArg (fun t => update t j (update (t j) b Stage.gone)) R.copied.stage
  · dsimp only
    rw [st, st]
    split_ifs
    · simp
    · exact R.fronts.stage l d
  · dsimp only at h
    rw [st] at h
    split_ifs at h
    exact R.fronts.audits l d K a h
  · dsimp only at h
    rw [st] at h
    split_ifs at h
    exact R.fronts.chose l d h
  · obtain ⟨a, b', c₁, c₂, n, hn, m, r⟩ := R.fronts.has l y hy
    dsimp only
    rw [st]
    refine ⟨a, b', by split_ifs <;> simp [c₁], by split_ifs <;> simp [c₂], n, hn, m, fun u hu => ⟨fun h => (r u hu).1 (h.imp_left fun h => ?_), (r u hu).2⟩⟩
    split_ifs at h
    exact h

end RobustTables.Batch.Over.Ahead
