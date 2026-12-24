import Freshet.Proof.Core.Guess.StepA
/-! # The blanked game is the core game against the simulating adversary

Run in the core game, the simulating adversary with slot `n`'s point drawn as the signer draws it makes the same draws
and calls as the blanked game makes for the adversary, and the blanked game's state is a function of its states: slot `n`
from what the simulating adversary kept, and the other slots renumbered. A win that reuses slot `n` is then a win of the
simulating adversary that reuses no binding, unless another slot drew the same salt as slot `n` for the same message. -/
noncomputable section
namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The simulating adversary run by the core game, as one host. -/
def cB (n : ℕ) (a : Rho × Mat) (x : Move S.X S.Off) (u : WS × State S) : Prg (x.Reply × (WS × State S)) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (wrap S n a (realD S a) x u.1).serve (step S a) u.2

/-- The blanked game's state, from the simulating adversary's and the core game's. -/
def ψ (n : ℕ) (u : WS × State S) : State S :=
  ⟨u.2.s, u.2.t, u.2.r, fun k => if k = n then (u.1.nG.map fun g => ⟨0, g, u.1.nB.map fun b => ⟨b.1, 0, b.2, [], 0⟩,
    u.1.stop⟩) else u.2.slots (idx n k)⟩

/-- What lasts along the run. -/
def InvB (S : Signer) (n : ℕ) (u : WS × State S) : Prop :=
  (∀ j, S.cap - 1 ≤ j → u.2.slots j = none) ∧ u.1.key = u.2.t ∧
  (∀ k, k ≠ n → k < S.cap → u.1.shown k = (u.2.slots (idx n k)).isSome) ∧ (∀ k, S.cap ≤ k → u.1.shown k = false) ∧
  (u.1.nB.isSome → u.1.nG.isSome) ∧ (u.1.stop → u.1.nB.isSome)

/-- The output of the simulating adversary. -/
def outW (r : (Bytes × Salt × Sig) × WS × State S) : Bytes × Salt × Sig := if r.2.1.stop then junk else r.1

/-- **The core game against the simulating adversary, as one host.** -/
theorem odds_gameE_advN (n : ℕ) (𝒜 : Adversary S) (E : (ℕ → Option Slot) → Bytes × Salt × Sig → Prop) :
    oddsAt (gameE S E (advN S n 𝒜 (realD S))) (fun _ => none) =
      mean (unif (Rho × Mat)) fun a => mean S.share fun s =>
        oddsAt ((𝒜 a).serve (cB n a) (WS.start, ⟨s, none, 0, fun _ => none⟩) >>= fun r =>
          winsE E a (outW r) r.2.2) (fun _ => none) := by
  unfold gameE
  rw [oddsAt_sample]
  refine congrArg _ (funext fun a => ?_)
  rw [oddsAt_sample]
  refine congrArg _ (funext fun s => ?_)
  unfold advN
  simp only [serve_seq, serve_pure, LawfulMonad.bind_assoc, pure_bind]
  rw [serve_serve_pair]
  simp only [bind_map_left]
  rfl
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem ψ_slots_ne {n k : ℕ} (hk : k ≠ n) (u : WS × State S) : (ψ n u).slots k = u.2.slots (idx n k) := by
  simp [ψ, hk]
theorem ψ_slots_n (n : ℕ) (u : WS × State S) :
    (ψ n u).slots n = u.1.nG.map fun g => ⟨0, g, u.1.nB.map fun b => ⟨b.1, 0, b.2, [], 0⟩, u.1.stop⟩ := by simp [ψ]
@[simp] theorem ψ_t (n : ℕ) (u : WS × State S) : (ψ n u).t = u.2.t := rfl
@[simp] theorem ψ_s (n : ℕ) (u : WS × State S) : (ψ n u).s = u.2.s := rfl
@[simp] theorem ψ_r (n : ℕ) (u : WS × State S) : (ψ n u).r = u.2.r := rfl

theorem ψ_upd {n k : ℕ} (hk : k ≠ n) (w : WS) (s : Pair) (t : Option (Vec 6 Fq)) (r : ZMod 512)
    (sl : ℕ → Option Slot) (e : Option Slot) :
    ψ n (w, (⟨s, t, r, update sl (idx n k) e⟩ : State S)) =
      ⟨s, t, r, update (ψ n (w, (⟨s, t, r, sl⟩ : State S))).slots k e⟩ := by
  simp only [ψ, State.mk.injEq, true_and]
  funext j
  by_cases hj : j = n
  · subst hj; simp [hk.symm]
  · simp only [if_neg hj]
    by_cases c : j = k
    · subst c; simp
    · rw [update_of_ne c, update_of_ne (fun e => c (idx_inj hj hk e))]; simp [hj]

theorem ψ_w (n : ℕ) (w w' : WS) (st : State S) (hg : w'.nG = w.nG) (hb : w'.nB = w.nB) (hs : w'.stop = w.stop) :
    ψ n (w', st) = ψ n (w, st) := by simp [ψ, hg, hb, hs]

theorem pB_hash {n : ℕ} {a : Rho × Mat} (u : WS × State S) (y : Bytes) :
    stepN S n false a (.hash y) (ψ n u) = (fun r => (r.1, ψ n r.2)) <$> cB n a (.hash y) u := by
  simp only [stepN, step, cB, wrap, serve_map, serve_call, Functor.map_map]

theorem pB_key {n : ℕ} {a : Rho × Mat} (u : WS × State S) (r : ZMod 512) (o : Vec 6 Fq) :
    stepN S n false a (.key r o) (ψ n u) = (fun r => (r.1, ψ n r.2)) <$> cB n a (.key r o) u := by
  simp only [stepN, step, cB, wrap, serve_seq, serve_call, serve_pure, map_eq_bind_pure_comp, LawfulMonad.bind_assoc,
    pure_bind, Function.comp, ψ_t]
  rcases ht : u.2.t with _ | t
  · simp only [pure_bind]; rfl
  · simp only [pure_bind]
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem pB_show {n : ℕ} {a : Rho × Mat} {u : WS × State S} (hI : InvB S n u) (hn : n < S.cap) (k : ℕ)
    (g : ZMod 512) (hx : ¬ IsDraw (S := S) n (.show k g) u.1) :
    stepN S n false a (.show k g) (ψ n u) = (fun r => (r.1, ψ n r.2)) <$> cB n a (.show k g) u := by
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI
  by_cases hkn : k = n
  · subst hkn
    have hc : ¬ (u.1.key.isSome ∧ u.1.nG = none) := fun c => hx ⟨g, rfl, c.1, c.2⟩
    have hw : wrap S k a (realD S a) (.show k g) u.1 = pure (none, u.1) := by
      rcases hkey : u.1.key with _ | t <;> rcases hg : u.1.nG with _ | g0
      · simp [wrap, hkey, hg]
      · simp [wrap, hkey, hg]
      · exact absurd ⟨by simp [hkey], hg⟩ hc
      · simp [wrap, hkey, hg]
    simp only [cB, hw, serve_pure, map_pure]
    simp only [stepN, if_true, ψ_t, ψ_slots_n]
    rcases ht : u.2.t with _ | t
    · rfl
    · have hkey : u.1.key = some t := i2.trans ht
      rcases hg : u.1.nG with _ | g0
      · exact absurd ⟨by simp [hkey], hg⟩ hc
      · rfl
  · by_cases hck : S.cap ≤ k
    · have hw : wrap S n a (realD S a) (.show k g) u.1 = pure (none, u.1) := by simp [wrap, hkn, hck]
      simp only [cB, hw, serve_pure, map_pure]
      simp only [stepN, if_neg hkn, step, ψ_t, ψ_slots_ne hkn]
      have hs : u.2.slots (idx n k) = none := i1 _ (by unfold idx; split_ifs <;> omega)
      rw [hs]
      rcases u.2.t with _ | t
      · rfl
      · simp [not_lt.2 hck]
    · push Not at hck
      have hidx := idx_lt hkn hck hn
      simp only [cB, wrap, if_neg hkn, if_neg (not_le.2 hck), serve_seq, serve_call, serve_pure,
        map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp]
      simp only [stepN, if_neg hkn, step, ψ_t, ψ_slots_ne hkn]
      rcases ht : u.2.t with _ | t
      · simp
      rcases hs : u.2.slots (idx n k) with _ | e
      · have h1 : idx n k < S.cap := by omega
        simp only [if_pos hck, if_pos h1, LawfulMonad.bind_assoc, pure_bind]
        refine congrArg _ (funext fun y => ?_)
        simp only [Option.isSome_some, if_true]
        congr 2
        rw [ψ_w n _ u.1 _ rfl rfl rfl, ψ_upd hkn]
        rfl
      · simp
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem pB_bind {n : ℕ} {a : Rho × Mat} {u : WS × State S} (hI : InvB S n u) (k : ℕ) (msg : Bytes)
    (w1 : Vec 6 (ZMod 16)) :
    stepN S n false a (.bind k msg w1) (ψ n u) = (fun r => (r.1, ψ n r.2)) <$> cB n a (.bind k msg w1) u := by
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI
  by_cases hkn : k = n
  · subst hkn
    simp only [stepN, if_true, ψ_t, ψ_slots_n, cB, wrap]
    rw [← i2]
    rcases hkey : u.1.key with _ | t
    · simp
    rcases hg : u.1.nG with _ | g0
    · simp
    rcases hb : u.1.nB with _ | bb
    swap
    · simp
    simp only [Option.map_some, Option.map_none, serve_seq, serve_sample, serve_call, serve_pure, step,
      map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp, digest, Bool.false_eq_true, if_false]
    have ht : u.2.t = some t := i2 ▸ hkey
    refine congrArg _ (funext fun salt => congrArg _ (funext fun h0 => congrArg _ (funext fun hX => ?_)))
    congr 2
    simp only [ψ, State.mk.injEq, true_and, ht]
    funext j
    by_cases hj : j = k
    · subst hj; simp [hg]
    · simp [hj]
  · simp only [stepN, if_neg hkn, cB, wrap, serve_seq, serve_call, serve_pure, map_eq_bind_pure_comp,
      LawfulMonad.bind_assoc, pure_bind, Function.comp]
    simp only [step, ψ_t, ψ_slots_ne hkn]
    rcases ht : u.2.t with _ | t
    · simp
    rcases hs : u.2.slots (idx n k) with _ | e
    · simp
    rcases hb : e.bound with _ | b
    · simp only [hb, LawfulMonad.bind_assoc, pure_bind]
      refine congrArg _ (funext fun salt => congrArg _ (funext fun mu => congrArg _ (funext fun c => ?_)))
      congr 2
      rw [ψ_upd hkn]
      rfl
    · simp [hb]
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem ψ_shown_equiv {n k : ℕ} (hk : k ≠ n) (u : WS × State S) :
    (ψ n u).shownTo k ↔ (n < k → u.1.nG.isSome) ∧ ∀ j ≤ idx n k, (u.2.slots j).isSome := by
  unfold State.shownTo
  constructor
  · intro h
    refine ⟨fun hnk => ?_, fun j hj => ?_⟩
    · have := h n (by omega); rw [ψ_slots_n] at this; simpa using this
    · have hu : unidx n j ≠ n := unidx_ne n j
      have hle : unidx n j ≤ k := by unfold unidx; unfold idx at hj; split_ifs at hj ⊢ <;> omega
      have := h (unidx n j) hle
      rwa [ψ_slots_ne hu, idx_unidx] at this
  · rintro ⟨h1, h2⟩ i hi
    by_cases c : i = n
    · subst c; rw [ψ_slots_n]; have := h1 (by omega); simpa using this
    · rw [ψ_slots_ne c]
      exact h2 _ (by unfold idx; split_ifs <;> omega)

theorem pB_answer {n : ℕ} {a : Rho × Mat} {u : WS × State S} (hI : InvB S n u) (hn : n < S.cap) (k : ℕ) :
    stepN S n false a (.answer k) (ψ n u) = (fun r => (r.1, ψ n r.2)) <$> cB n a (.answer k) u := by
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI
  by_cases hkn : k = n
  · subst hkn
    simp only [stepN, if_true, ψ_slots_n, cB, wrap, map_pure]
    have hc : (ψ k u).shownTo k ↔ u.1.nG.isSome ∧ ∀ i < k, u.1.shown i = true := by
      unfold State.shownTo
      constructor
      · intro h
        refine ⟨by have := h k le_rfl; rw [ψ_slots_n] at this; simpa using this, fun i hi => ?_⟩
        have := h i hi.le
        rwa [ψ_slots_ne (by omega), ← i3 i (by omega) (by omega)] at this
      · rintro ⟨h1, h2⟩ i hi
        by_cases c : i = k
        · subst c; rw [ψ_slots_n]; simpa using h1
        · rw [ψ_slots_ne c, ← i3 i c (by omega)]; exact h2 i (by omega)
    rcases hg : u.1.nG with _ | g0
    · simp [serve_pure]
    · rcases hb : u.1.nB with _ | bb
      · simp [serve_pure, hb]
      · simp only [Option.map_some, Option.isSome_some, true_and]
        by_cases hs : ∀ i < k, u.1.shown i = true
        · rw [if_pos ((hc.2 ⟨by simp [hg], hs⟩)), if_pos hs]
          simp only [serve_pure, map_pure]
          congr 2
          simp only [ψ, State.mk.injEq, true_and]
          funext j
          by_cases hj : j = k
          · subst hj; simp [hg, hb]
          · simp [hj]
        · rw [if_neg (fun c => hs (hc.1 c).2), if_neg hs]
          simp [serve_pure]
  · have heq := ψ_shown_equiv hkn u
    simp only [stepN, if_neg hkn, step, ψ_slots_ne hkn, cB, wrap, if_neg hkn, map_pure]
    rcases hs : u.2.slots (idx n k) with _ | e
    · split_ifs <;> simp [serve_seq, serve_call, serve_pure, step, hs]
    · rcases hb : e.bound with _ | b
      · split_ifs <;> simp [serve_seq, serve_call, serve_pure, step, hs, hb]
      · by_cases c1 : n < k ∧ u.1.nG.isNone
        · rw [if_pos c1]
          have : ¬ (ψ n u).shownTo k := fun c => by have := (heq.1 c).1 c1.1; simp_all
          simp [hb, this, serve_pure]
        · rw [if_neg c1]
          simp only [serve_seq, serve_call, serve_pure, step, hs, hb, map_eq_bind_pure_comp, LawfulMonad.bind_assoc,
            pure_bind, Function.comp]
          by_cases c2 : u.2.shownTo (idx n k)
          · have c3 : (ψ n u).shownTo k := by
              refine heq.2 ⟨fun h => ?_, c2⟩
              by_contra hh; exact c1 ⟨h, by simpa using hh⟩
            rw [if_pos c3, if_pos c2]
            simp only [pure_bind]
            congr 2
            rw [ψ_upd hkn]
            rfl
          · have c3 : ¬ (ψ n u).shownTo k := fun c => c2 (heq.1 c).2
            rw [if_neg c3, if_neg c2]
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem pB_draw {n : ℕ} {a : Rho × Mat} {u : WS × State S} (hI : InvB S n u) (hn : n < S.cap) (g : ZMod 512)
    (hx : IsDraw (S := S) n (.show n g) u.1) (T : Tab fun _ : Bytes => Out) :
    lawWith roH (stepN S n false a (.show n g) (ψ n u)) T =
      (lawWith roH (cB n a (.show n g) u) T).map fun r => ((r.1.1, ψ n r.1.2), r.2) := by
  obtain ⟨g', hg', hkey, hnG⟩ := hx
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hkey
  have hnB : u.1.nB = none := by
    by_contra c; have := i5 (Option.isSome_iff_ne_none.2 c); rw [hnG] at this; simp at this
  have hstop : u.1.stop = false := by
    by_contra c; have := i6 (by simpa using c); rw [hnB] at this; simp at this
  have hL : stepN S n false a (.show n g) (ψ n u) = sample S.nonce >>= fun y =>
      pure (some (S.form (image a.2 (rotP g y))),
        ({ ψ n u with slots := update (ψ n u).slots n (some ⟨0, g, none, false⟩) } : State S)) := by
    have hsn : (ψ n u).slots n = none := by rw [ψ_slots_n, hnG]; rfl
    simp only [stepN, if_true, ψ_t, ← i2, ht, hsn, if_pos hn]
  have hR : cB n a (.show n g) u =
      sample (realD S a g) >>= fun x => pure (some x, ({ u.1 with nG := some g } : WS), u.2) := by
    simp only [cB, wrap, if_true, ht, hnG, serve_seq, serve_sample, serve_pure, map_eq_bind_pure_comp,
      LawfulMonad.bind_assoc, pure_bind, Function.comp]
  rw [hL, hR, lawWith_sample_seq, lawWith_sample_seq, realD, PMF.map_bind, PMF.bind_map]
  refine congrArg _ (funext fun y => ?_)
  simp only [Function.comp, lawWith_pure, PMF.pure_map]
  congr 1
  simp only [Prod.mk.injEq, true_and]
  simp only [ψ, State.mk.injEq, true_and, and_true]
  funext j
  by_cases hj : j = n
  · subst hj; simp [hnB, hstop]
  · simp [hj]
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- Slots keep whether they are shown, and the key stays. -/
def CoreKeep (st st' : State S) : Prop := (∀ j, (st'.slots j).isSome = (st.slots j).isSome) ∧ st'.t = st.t

theorem invB_keep {n : ℕ} {w : WS} {st st' : State S} (hI : InvB S n (w, st)) (hk : CoreKeep st st') :
    InvB S n (w, st') := by
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI
  refine ⟨fun j hj => ?_, by rw [hk.2]; exact i2, fun k hk' hc => by rw [hk.1, i3 k hk' hc], i4, i5, i6⟩
  have := hk.1 j; rw [i1 j hj] at this; simpa using this

theorem coreKeep_refl (st : State S) : CoreKeep st st := ⟨fun _ => rfl, rfl⟩

theorem coreKeep_upd {st : State S} {j : ℕ} {e : Slot} (hj : (st.slots j).isSome) :
    CoreKeep st ({ st with slots := update st.slots j (some e) } : State S) :=
  ⟨fun i => by by_cases c : i = j <;> simp_all [update_of_ne], rfl⟩

theorem step_bind_keep (a : Rho × Mat) (j : ℕ) (msg : Bytes) (w1 : Vec 6 (ZMod 16)) (st : State S) :
    Leaves (fun r => CoreKeep st r.2) (step S a (.bind j msg w1) st) := by
  simp only [step]
  split
  · rename_i t e ht hs
    split
    · exact ShortLived.Steps.leaves_seq' _ fun salt => ShortLived.Steps.leaves_seq' _ fun mu =>
        ShortLived.Steps.leaves_seq' _ fun c => coreKeep_upd (by simp [hs])
    · exact coreKeep_refl st
  · exact coreKeep_refl st

theorem step_answer_keep (a : Rho × Mat) (j : ℕ) (st : State S) :
    Leaves (fun r => CoreKeep st r.2) (step S a (.answer j) st) := by
  show Leaves _ (pure _)
  split
  · rename_i e hs
    split
    · split_ifs
      · exact coreKeep_upd (by simp [hs])
      · exact coreKeep_refl st
    · exact coreKeep_refl st
  · exact coreKeep_refl st

/-- **The invariant lasts along the simulating adversary's steps, run by the core game.** -/
theorem invB_step (n : ℕ) (a : Rho × Mat) (hn : n < S.cap) (D : ZMod 512 → PMF S.X) (x : Move S.X S.Off)
    (w : WS) (st : State S) (hI : InvB S n (w, st)) :
    Leaves (fun r => InvB S n (r.1.2, r.2)) ((wrap S n a D x w).serve (step S a) st) := by
  cases x with
  | hash y =>
    show Leaves _ (((·, w) <$> call (Move.hash (X := S.X) (Off := S.Off) y)).serve (step S a) st)
    rw [serve_map, serve_call]
    simp only [step, Functor.map_map]
    exact leaves_map _ fun _ => hI
  | key r o =>
    show Leaves _ ((call (Move.key (X := S.X) (Off := S.Off) r o) >>= _).serve (step S a) st)
    rw [serve_seq, serve_call]
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI
    rcases ht : st.t with _ | t
    · simp only [step, ht, pure_bind, serve_pure]
      exact ⟨i1, rfl, i3, i4, i5, i6⟩
    · simp only [step, ht, pure_bind, serve_pure]
      exact ⟨i1, i2, i3, i4, i5, i6⟩
  | «show» k g =>
    simp only [wrap]
    by_cases hkn : k = n
    · subst hkn
      simp only [if_true]
      split
      · simp only [serve_seq, serve_sample, serve_pure, map_eq_bind_pure_comp]
        refine fun x => ?_
        obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI
        exact ⟨i1, i2, i3, i4, fun _ => rfl, i6⟩
      · simp only [serve_pure]; exact hI
    · simp only [if_neg hkn]
      split_ifs with hck
      · simp only [serve_pure]; exact hI
      · push Not at hck
        rw [serve_seq, serve_call]
        obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI
        have hj := idx_lt hkn hck hn
        simp only [step]
        split
        · rename_i t0 hts hs
          split_ifs with hc
          · simp only [LawfulMonad.bind_assoc, pure_bind, serve_pure, Option.isSome_some, if_true]
            refine fun y => ⟨fun j' hj' => ?_, i2, fun k' hk' hc' => ?_, fun k' hk' => ?_, i5, i6⟩
            · have : j' ≠ idx n k := by omega
              dsimp only; rw [update_of_ne this]; exact i1 j' hj'
            · dsimp only
              by_cases c : k' = k
              · subst c; simp
              · rw [update_of_ne c, update_of_ne (fun e => c (idx_inj hk' hkn e))]; exact i3 k' hk' hc'
            · dsimp only; rw [update_of_ne (by omega)]; exact i4 k' hk'
          · simp only [pure_bind, serve_pure]; exact ⟨i1, i2, i3, i4, i5, i6⟩
        · simp only [pure_bind, serve_pure]; exact ⟨i1, i2, i3, i4, i5, i6⟩
  | bind k msg w1 =>
    simp only [wrap]
    by_cases hkn : k = n
    · subst hkn
      simp only [if_true]
      split
      · simp only [serve_seq, serve_sample, serve_call, serve_pure, step, map_eq_bind_pure_comp,
          LawfulMonad.bind_assoc, pure_bind, Function.comp]
        refine ShortLived.Steps.leaves_seq' _ fun salt => ShortLived.Steps.leaves_seq' _ fun h0 =>
          ShortLived.Steps.leaves_seq' _ fun _ => ?_
        obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI
        exact ⟨i1, i2, i3, i4, fun _ => by simp_all, fun _ => rfl⟩
      · simp only [serve_pure]; exact hI
    · simp only [if_neg hkn, serve_seq, serve_call, serve_pure]
      exact ShortLived.Steps.leaves_seq (step_bind_keep a _ msg w1 st) fun r h => invB_keep hI h
  | answer k =>
    simp only [wrap]
    by_cases hkn : k = n
    · subst hkn
      simp only [if_true]
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI
      split_ifs with hc
      · simp only [serve_pure]; exact ⟨i1, i2, i3, i4, i5, fun _ => hc.1⟩
      · simp only [serve_pure]; exact ⟨i1, i2, i3, i4, i5, i6⟩
    · simp only [if_neg hkn]
      split_ifs
      · simp only [serve_pure]; exact hI
      · simp only [serve_seq, serve_call, serve_pure]
        exact ShortLived.Steps.leaves_seq (step_answer_keep a _ st) fun r h => invB_keep hI h
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem lawWith_support_inv {Q α σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {Inv : σ → Prop}
    (hi : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    ∀ r ∈ (lawWith h p s).support, Inv r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; simp [lawWith] at hr; subst hr; exact hs
  | draw l k ih =>
    intro r hr
    simp only [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hr⟩ := hr
    exact ih b hs r hr
  | ask x k ih =>
    intro r hr
    simp only [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨r0, hr0, hr⟩ := hr
    exact ih r0.1 (hi x s hs r0 hr0) r hr

/-- Another slot below `cap - 1` was bound to the message and salt of slot `n`'s binding. -/
def CollS (S : Signer) (u : WS × State S) : Prop :=
  ∃ j e b, j < S.cap - 1 ∧ u.2.slots j = some e ∧ e.bound = some b ∧ u.1.nB = some (b.msg, b.salt)

theorem oddsAt_winsE_mono {E E' : (ℕ → Option Slot) → Bytes × Salt × Sig → Prop} (a : Rho × Mat)
    (out : Bytes × Salt × Sig) (st st' : State S) (ht : st.t = st'.t) (hE : E st.slots out → E' st'.slots out)
    (T : Tab fun _ : Bytes => Out) : oddsAt (winsE E a out st) T ≤ oddsAt (winsE E' a out st') T := by
  unfold winsE
  rw [ht]
  cases st'.t with
  | none => exact le_rfl
  | some t =>
    simp only
    rw [oddsAt_seq, oddsAt_seq]
    refine mean_mono _ fun r _ => ?_
    simp only [oddsAt, lawWith_pure, mean_pure]
    exact ind_mono fun h => ⟨h.1, hE h.2⟩

/-- **At the end**, a win that reuses slot `n` in the blanked game is a win that reuses no binding against the simulating
adversary, unless another slot has slot `n`'s message and salt. -/
theorem end_B (n : ℕ) (a : Rho × Mat) (out : Bytes × Salt × Sig) (u : WS × State S) (hI : InvB S n u)
    (T : Tab fun _ : Bytes => Out) :
    oddsAt (winsE (reuseAt n) a out (ψ n u)) T ≤ oddsAt (winsE noReuse a (outW (out, u)) u.2) T + ind (CollS S u) := by
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI
  by_cases hs : u.1.stop = true
  · have hb := i6 hs
    have hg := i5 hb
    obtain ⟨g, hgg⟩ := Option.isSome_iff_exists.1 hg
    rw [winsE_answered n a out (ψ n u) ⟨_, by rw [ψ_slots_n, hgg]; rfl, hs⟩]
    exact bot_le
  · have ho : outW (out, u) = out := by simp [outW, hs]
    rw [ho]
    by_cases hc : CollS S u
    · rw [ind_pos hc]
      exact le_trans (mean_le_one _ fun _ => ind_le_one _) le_add_self
    · refine le_trans (oddsAt_winsE_mono a out (ψ n u) u.2 rfl ?_ T) le_self_add
      rintro ⟨e, he, ha, b, hb, hm⟩ j e' he' b' hb' hm'
      rw [ψ_slots_n] at he
      rcases hg : u.1.nG with _ | g
      · rw [hg] at he; cases he
      rw [hg] at he
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at he
      subst he
      simp only [Option.mem_def, Option.map_eq_some_iff] at hb
      obtain ⟨bb, hbb, rfl⟩ := hb
      by_cases hj : j < S.cap - 1
      · refine hc ⟨j, e', b', hj, Option.mem_def.1 he', Option.mem_def.1 hb', ?_⟩
        rw [hbb, hm'.1, hm'.2, ← hm.1, ← hm.2]
      · rw [i1 j (by omega)] at he'; cases he'
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem cB_law (n : ℕ) (a : Rho × Mat) (hn : n < S.cap) (x : Move S.X S.Off) (u : WS × State S) (hI : InvB S n u)
    (T : Tab fun _ : Bytes => Out) :
    lawWith roH (stepN S n false a x (ψ n u)) T = (lawWith roH (cB n a x u) T).map fun r => ((r.1.1, ψ n r.1.2), r.2) := by
  by_cases hd : IsDraw (S := S) n x u.1
  · obtain ⟨g, rfl, h1, h2⟩ := hd
    exact pB_draw hI hn g ⟨g, rfl, h1, h2⟩ T
  · have h : stepN S n false a x (ψ n u) = (fun r => (r.1, ψ n r.2)) <$> cB n a x u := by
      cases x with
      | hash y => exact pB_hash u y
      | key r o => exact pB_key u r o
      | «show» k g => exact pB_show hI hn k g hd
      | bind k msg w1 => exact pB_bind hI k msg w1
      | answer k => exact pB_answer hI hn k
    rw [h, lawWith_map]

theorem cB_inv (n : ℕ) (a : Rho × Mat) (hn : n < S.cap) (x : Move S.X S.Off) (u : WS × State S) (hI : InvB S n u)
    (T : Tab fun _ : Bytes => Out) : ∀ r ∈ (lawWith roH (cB n a x u) T).support, InvB S n r.1.2 := by
  intro r hr
  have hl := leaves_map_of (P := fun r : x.Reply × (WS × State S) => InvB S n r.2)
    (fun r : (x.Reply × WS) × State S => (r.1.1, r.1.2, r.2)) _ (invB_step n a hn (realD S a) x u.1 u.2 hI)
  exact lawWith_leaves hl T r hr

/-- The chance that another slot has slot `n`'s message and salt, at the end of the core game against the simulating
adversary. -/
def collB (n : ℕ) (𝒜 : Adversary S) : ℝ≥0∞ :=
  mean (unif (Rho × Mat)) fun a => mean S.share fun s =>
    mean (lawWith (under roH (cB n a)) (𝒜 a) ((WS.start, ⟨s, none, 0, fun _ => none⟩), fun _ => none))
      fun r => ind (CollS S r.2.1)

theorem invB_start (n : ℕ) (s : Pair) : InvB S n (WS.start, ⟨s, none, 0, fun _ => none⟩) :=
  ⟨fun _ _ => rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun h => by simp [WS.start] at h,
    fun h => by simp [WS.start] at h⟩

/-- **The blanked game wins at most as often as the core game against the simulating adversary, plus the chance of a
shared message and salt.** -/
theorem pr_gameN_le (n : ℕ) (𝒜 : Adversary S) (hn : n < S.cap) :
    Pr (gameN S n false 𝒜) ≤ Pr (gameE S noReuse (advN S n 𝒜 (realD S))) + (collB n 𝒜).toReal := by
  have hc1 : collB n 𝒜 ≤ 1 := mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _
  have hne1 : oddsAt (gameE S noReuse (advN S n 𝒜 (realD S))) (fun _ => none) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (oddsAt_le_one' _ _)
  have hne2 : collB n 𝒜 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc1
  rw [pr_eq, pr_eq, ← ENNReal.toReal_add hne1 hne2]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne1, hne2⟩) ?_
  rw [odds_gameE_advN]
  unfold gameN collB
  rw [oddsAt_sample, ← mean_add]
  refine mean_mono _ fun a _ => ?_
  rw [oddsAt_sample, ← mean_add]
  refine mean_mono _ fun s _ => ?_
  rw [oddsAt_serve_eq, oddsAt_serve_eq, ← mean_add]
  have hstart : ((⟨s, none, 0, fun _ => none⟩ : State S), (fun _ => none : Tb)) =
      (fun v : (WS × State S) × Tb => (ψ n v.1, v.2)) ((WS.start, ⟨s, none, 0, fun _ => none⟩), fun _ => none) := by
    simp only [ψ, WS.start, Prod.mk.injEq, State.mk.injEq, true_and, and_true]
    funext k; split <;> rfl
  rw [hstart, lawWith_map_host (h := under roH (cB n a)) (h' := under roH (stepN S n false a))
    (fun v : (WS × State S) × Tb => (ψ n v.1, v.2)) (fun v => InvB S n v.1) ?step ?inv (𝒜 a) _ (invB_start n s),
    mean_map]
  · have hinv := lawWith_support_inv (h := under roH (cB n a)) (Inv := fun v => InvB S n v.1) ?inv (𝒜 a)
      (s := ((WS.start, ⟨s, none, 0, fun _ => none⟩), fun _ => none)) (invB_start n s)
    refine mean_mono _ fun r hr => ?_
    exact end_B n a r.1 r.2.1 (hinv r hr) r.2.2
  case step =>
    intro x v hv
    obtain ⟨u, T⟩ := v
    unfold under
    dsimp only
    rw [cB_law n a hn x u hv T, PMF.map_comp, PMF.map_comp]
    rfl
  case inv =>
    intro x v hv r hr
    obtain ⟨u, T⟩ := v
    unfold under at hr
    rw [PMF.mem_support_map_iff] at hr
    obtain ⟨r0, hr0, rfl⟩ := hr
    exact cB_inv n a hn x u hv T r0 hr0
end Freshet.Core.Guess
