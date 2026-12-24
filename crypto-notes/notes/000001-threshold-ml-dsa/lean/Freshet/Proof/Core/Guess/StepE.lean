import Freshet.Proof.Core.Guess.Ratio
/-! # The reduction without a guess, against the simulating adversary with a uniform point, is the reduction that
guesses slot `n`

Run by the reduction without a guess, the simulating adversary with a uniform point makes the same calls, in the same
order, as the reduction that guesses `n` makes for the adversary itself. The reductions' state of the second is a function
of the states of the first: slot `n` from what the simulating adversary kept, and the other slots renumbered. So the two
chances are equal. -/
noncomputable section
namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- **A host that is a function of another**, on a part of the states that lasts, gives the image of its law. -/
theorem lawWith_map_host {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)}
    {h' : (x : Q) → τ → PMF (R x × τ)} (φ : σ → τ) (Inv : σ → Prop)
    (step : ∀ x s, Inv s → h' x (φ s) = (h x s).map fun r => (r.1, φ r.2))
    (inv : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (p : Prog Q R α) (s : σ) (hs : Inv s) : lawWith h' p (φ s) = (lawWith h p s).map fun r => (r.1, φ r.2) := by
  induction p generalizing s with
  | ret a => simp [lawWith, PMF.pure_map]
  | draw l k ih =>
    show l.bind (fun b => lawWith h' (k b) (φ s)) = (l.bind fun b => lawWith h (k b) s).map _
    rw [PMF.map_bind]
    exact congrArg _ (funext fun b => ih b s hs)
  | ask x k ih =>
    show (h' x (φ s)).bind (fun r => lawWith h' (k r.1) r.2) = ((h x s).bind fun r => lawWith h (k r.1) r.2).map _
    rw [step x s hs, PMF.bind_map, PMF.map_bind]
    ext c
    simp only [PMF.bind_apply, Function.comp]
    refine tsum_congr fun r => ?_
    by_cases hr : r ∈ (h x s).support
    · rw [ih r.1 r.2 (inv x s hs r hr)]
    · rw [PMF.apply_eq_zero_iff _ _ |>.2 hr, zero_mul, zero_mul]

/-- The reductions' state of the reduction that guesses `n`, from the state of the reduction without a guess and what the
simulating adversary kept. -/
def simOf (n : ℕ) (w : WS) (sim : Sim) : Sim :=
  ⟨sim.table, sim.own, sim.t, fun k => if k = n then (if w.nG.isSome then some ⟨none, [], 0, w.nB, false⟩ else none)
    else sim.slots (idx n k), w.stop⟩

/-- What lasts along the run: the reduction without a guess never stops; its slots are numbered as their `ShortLived`
slots and lie below `cap - 1`; the simulating adversary's key and shown slots match it; slot `n` is bound only once shown.
-/
def InvL (S : Signer) (n : ℕ) (w : WS) (sim : Sim) : Prop :=
  sim.stopped = false ∧ (∀ j, S.cap - 1 ≤ j → sim.slots j = none) ∧ w.key = sim.t ∧
  (∀ k, k ≠ n → k < S.cap → w.shown k = (sim.slots (idx n k)).isSome) ∧ (∀ k, S.cap ≤ k → w.shown k = false) ∧
  (w.nB.isSome → w.nG.isSome) ∧ (∀ j e, sim.slots j = some e → e.inShort = some j)
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem simOf_hides {n : ℕ} {w : WS} {sim : Sim} (hI : ∀ j, S.cap - 1 ≤ j → sim.slots j = none) (hn : n < S.cap)
    (y : Bytes) :
    (simOf n w sim).Hides y ↔ sim.Hides y := by
  unfold Sim.Hides simOf
  constructor
  · rintro ⟨k, e, hk, hy⟩
    by_cases c : k = n
    · subst c; simp only [if_true] at hk
      split at hk
      · cases hk; simp at hy
      · cases hk
    · simp only [if_neg c] at hk; exact ⟨_, e, hk, hy⟩
  · rintro ⟨j, e, hj, hy⟩
    have hjc : j < S.cap - 1 := by
      by_contra c; push Not at c; rw [hI j c] at hj; cases hj
    refine ⟨unidx n j, e, ?_, hy⟩
    simp only [if_neg (unidx_ne n j), idx_unidx]; exact hj

theorem lookBelow_simOf {n : ℕ} {w : WS} {sim : Sim} (hI : ∀ j, S.cap - 1 ≤ j → sim.slots j = none) (hn : n < S.cap)
    (y : Bytes) :
    lookBelow (S := S) (simOf n w sim) y = (fun r => (r.1, simOf n w r.2)) <$> lookBelow sim y := by
  have hH := simOf_hides (w := w) hI hn y
  unfold lookBelow
  have ht : (simOf n w sim).table = sim.table := rfl
  have ho : (simOf n w sim).own = sim.own := rfl
  rw [ht, ho]
  rcases htb : sim.table y with _ | v
  · simp only
    by_cases hh : sim.Hides y
    · rw [if_pos (hH.2 hh), if_pos hh]
      rcases hown : sim.own y with _ | v
      · simp only [map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp]
        rfl
      · simp only [map_pure]
    · rw [if_neg (fun c => hh (hH.1 c)), if_neg hh]
      simp only [Functor.map_map]
  · simp only [map_pure]
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The step of the reduction that guesses `n` on the mapped state, and the simulating adversary's step run by the
reduction without a guess, followed by the state map. -/
abbrev Lhs (a : Rho × Mat) (o₀ : S.Off) (n : ℕ) (x : Move S.X S.Off) (w : WS) (sim : Sim) :=
  simHost a o₀ (some n) x (simOf n w sim)
abbrev Rhs (a : Rho × Mat) (o₀ : S.Off) (n : ℕ) (D : ZMod 512 → PMF S.X) (x : Move S.X S.Off) (w : WS) (sim : Sim) :=
  (fun r => (r.1.1, simOf n r.1.2 r.2)) <$> (wrap S n a D x w).serve (simHost a o₀ none) sim

theorem sh_hash {a : Rho × Mat} {o₀ : S.Off} {n : ℕ} {D : ZMod 512 → PMF S.X} {w : WS} {sim : Sim}
    (hI : InvL S n w sim) (hn : n < S.cap) (y : Bytes) : Lhs a o₀ n (.hash y) w sim = Rhs a o₀ n D (.hash y) w sim := by
  simp only [Lhs, Rhs, simHost, wrap, serve_map, serve_call, Functor.map_map]
  rw [lookBelow_simOf hI.2.1 hn]

theorem sh_key {a : Rho × Mat} {o₀ : S.Off} {n : ℕ} {D : ZMod 512 → PMF S.X} {w : WS} {sim : Sim}
    (r : ZMod 512) (o : Vec 6 Fq) : Lhs a o₀ n (.key r o) w sim = Rhs a o₀ n D (.key r o) w sim := by
  simp only [Lhs, Rhs, simHost, wrap, serve_seq, serve_call, serve_pure, map_eq_bind_pure_comp,
    LawfulMonad.bind_assoc, pure_bind, Function.comp]
  refine congrArg _ (funext fun rep => ?_)
  cases rep <;> rfl
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

@[simp] theorem simOf_t (n : ℕ) (w : WS) (sim : Sim) : (simOf n w sim).t = sim.t := rfl
@[simp] theorem simOf_table (n : ℕ) (w : WS) (sim : Sim) : (simOf n w sim).table = sim.table := rfl
@[simp] theorem simOf_own (n : ℕ) (w : WS) (sim : Sim) : (simOf n w sim).own = sim.own := rfl
theorem simOf_slots_ne {n k : ℕ} (hk : k ≠ n) (w : WS) (sim : Sim) : (simOf n w sim).slots k = sim.slots (idx n k) := by
  simp [simOf, hk]
theorem simOf_slots_n (n : ℕ) (w : WS) (sim : Sim) :
    (simOf n w sim).slots n = if w.nG.isSome then some ⟨none, [], 0, w.nB, false⟩ else none := by simp [simOf]
theorem index_some {n k : ℕ} (hk : k ≠ n) : Sim.index (some n) k = some (idx n k) := by
  unfold Sim.index idx; split_ifs <;> simp_all
theorem idx_inj {n j k : ℕ} (hj : j ≠ n) (hk : k ≠ n) (h : idx n j = idx n k) : j = k := by
  unfold idx at h; split_ifs at h <;> omega
theorem idx_lt {n k : ℕ} (hk : k ≠ n) (hc : k < S.cap) (hn : n < S.cap) : idx n k < S.cap - 1 := by
  unfold idx; split_ifs <;> omega

theorem simOf_slot {n k : ℕ} (hk : k ≠ n) (w : WS) (sim : Sim) (e : Option SimSlot) :
    simOf n w { sim with slots := update sim.slots (idx n k) e } =
      { simOf n w sim with slots := update (simOf n w sim).slots k e } := by
  simp only [simOf, Sim.mk.injEq, true_and, and_true]
  funext j
  by_cases hj : j = n
  · subst hj; simp [hk.symm]
  · simp only [if_neg hj]
    by_cases c : j = k
    · subst c; simp
    · rw [update_of_ne c, update_of_ne (fun e => c (idx_inj hj hk e))]; simp [hj]

theorem simOf_upd {n k : ℕ} (hk : k ≠ n) (w : WS) (tb ow : Bytes → Option Out) (tt : Option (Vec 6 Fq))
    (sl : ℕ → Option SimSlot) (st : Bool) (e : Option SimSlot) :
    simOf n w ⟨tb, ow, tt, update sl (idx n k) e, st⟩ =
      ⟨tb, ow, tt, update (simOf n w ⟨tb, ow, tt, sl, st⟩).slots k e, w.stop⟩ := by
  simp only [simOf, Sim.mk.injEq, true_and, and_true]
  funext j
  by_cases hj : j = n
  · subst hj; simp [hk.symm]
  · simp only [if_neg hj]
    by_cases c : j = k
    · subst c; simp
    · rw [update_of_ne c, update_of_ne (fun e => c (idx_inj hj hk e))]; simp [hj]

theorem simOf_shown (n : ℕ) (w : WS) (f : ℕ → Bool) (sim : Sim) : simOf n { w with shown := f } sim = simOf n w sim := rfl

theorem sh_show {a : Rho × Mat} {o₀ : S.Off} {n : ℕ} {D : ZMod 512 → PMF S.X} {w : WS} {sim : Sim}
    (hI : InvL S n w sim) (hn : n < S.cap) (k : ℕ) (g : ZMod 512) (hx : ¬ IsDraw (S := S) n (.show k g) w) :
    Lhs a o₀ n (.show k g) w sim = Rhs a o₀ n D (.show k g) w sim := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hI
  by_cases hkn : k = n
  · subst hkn
    have hc : ¬ (w.key.isSome ∧ w.nG = none) := fun c => hx ⟨g, rfl, c.1, c.2⟩
    have hw : wrap S k a D (.show k g) w = pure (none, w) := by
      rcases hkey : w.key with _ | t <;> rcases hg : w.nG with _ | g0
      · simp [wrap, hkey, hg]
      · simp [wrap, hkey, hg]
      · exact absurd ⟨by simp [hkey], hg⟩ hc
      · simp [wrap, hkey, hg]
    simp only [Rhs, hw, serve_pure, map_pure]
    simp only [Lhs, simHost, simOf_t]
    rcases ht : sim.t with _ | t
    · rfl
    · have hkey : w.key = some t := i3.trans ht
      have hg : w.nG.isSome := by
        by_contra c; exact hc ⟨by simp [hkey], by simpa using c⟩
      simp only [simOf_slots_n, hg, if_true, Option.isSome_some, true_or, if_true]
  · by_cases hck : S.cap ≤ k
    · have hw : wrap S n a D (.show k g) w = pure (none, w) := by simp [wrap, hkn, hck]
      simp only [Rhs, hw, serve_pure, map_pure]
      simp only [Lhs, simHost, simOf_t]
      rcases ht : sim.t with _ | t
      · rfl
      · simp [hck]
    · push Not at hck
      have hidx := idx_lt hkn hck hn
      simp only [Rhs, Lhs, wrap, if_neg hkn, if_neg (not_le.2 hck), serve_seq, serve_call, serve_pure,
        map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp]
      simp only [simHost, simOf_t, simOf_slots_ne hkn, index_some hkn]
      rcases ht : sim.t with _ | t
      · simp
      · have hc1 : ¬ S.cap ≤ idx n k := by omega
        simp only [hc1, or_false, not_le.2 hck]
        split_ifs with hs
        · simp
        · simp only [Sim.index, LawfulMonad.bind_assoc]
          refine congrArg _ (funext fun d => congrArg _ (funext fun rep => ?_))
          cases rep
          · simp
          · simp only [bind_pure_comp, map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp,
              Option.isSome_some, if_true, simOf_shown, simOf_upd hkn]
            rfl
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem bind_congr_leaves {Q α β : Type} {R : Q → Type} {p : Prog Q R α} {f g : α → Prog Q R β} {P : α → Prop}
    (hp : Leaves P p) (h : ∀ a, P a → f a = g a) : p >>= f = p >>= g := by
  induction p with
  | ret a => exact h a hp
  | draw l k ih => show Prog.draw l _ = Prog.draw l _; congr 1; funext b; exact ih b (hp b)
  | ask x k ih => show Prog.ask x _ = Prog.ask x _; congr 1; funext r; exact ih r (hp r)

theorem lookBelow_keeps (st : Sim) (y : Bytes) :
    Leaves (fun r : Out × Sim => r.2.slots = st.slots ∧ r.2.table = st.table ∧ r.2.t = st.t ∧ r.2.stopped = st.stopped)
      (lookBelow (S := S) st y) := by
  unfold lookBelow
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split
    · split
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact fun v => ⟨rfl, rfl, rfl, rfl⟩
    · exact leaves_map _ fun _ => ⟨rfl, rfl, rfl, rfl⟩

theorem sh_bind {a : Rho × Mat} {o₀ : S.Off} {n : ℕ} {D : ZMod 512 → PMF S.X} {w : WS} {sim : Sim}
    (hI : InvL S n w sim) (hn : n < S.cap) (k : ℕ) (msg : Bytes) (w1 : Vec 6 (ZMod 16)) :
    Lhs a o₀ n (.bind k msg w1) w sim = Rhs a o₀ n D (.bind k msg w1) w sim := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hI
  by_cases hkn : k = n
  · subst hkn
    simp only [Lhs, Rhs, wrap, if_true, simHost, simOf_t, simOf_slots_n]
    rw [← i3]
    rcases hkey : w.key with _ | t
    · simp
    rcases hg : w.nG with _ | g0
    · simp
    rcases hb : w.nB with _ | bb
    swap
    · simp
    simp only [Option.isSome_some, if_true, serve_seq, serve_sample, serve_call, serve_pure, map_eq_bind_pure_comp,
      LawfulMonad.bind_assoc, pure_bind, Function.comp]
    refine congrArg _ (funext fun salt => ?_)
    simp only [simHost]
    rw [lookBelow_simOf i2 hn]
    simp only [map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp]
    refine bind_congr_leaves (lookBelow_keeps sim _) fun r1 h1 => ?_
    obtain ⟨r1v, sim1⟩ := r1
    dsimp only at h1 ⊢
    rw [lookBelow_simOf (fun j hj => by rw [h1.1]; exact i2 j hj) hn]
    simp only [map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp]
    refine bind_congr_leaves (lookBelow_keeps sim1 _) fun r2 h2 => ?_
    obtain ⟨r2v, sim2⟩ := r2
    dsimp only
    congr 2
    simp only [simOf, Sim.mk.injEq, true_and, and_true]
    funext j
    by_cases hj : j = k
    · subst hj; simp [hg]
    · simp [update_of_ne hj, hj]
  · simp only [Lhs, Rhs, wrap, if_neg hkn, serve_seq, serve_call, serve_pure, map_eq_bind_pure_comp,
      LawfulMonad.bind_assoc, pure_bind, Function.comp]
    simp only [simHost, simOf_t, simOf_slots_ne hkn]
    rcases ht : sim.t with _ | t
    · simp
    rcases hs : sim.slots (idx n k) with _ | e
    · simp
    rcases hb : e.bound with _ | bb
    swap
    · simp only [hb]; simp
    simp only [hb, serve_seq, serve_sample, serve_call, serve_pure, map_eq_bind_pure_comp, LawfulMonad.bind_assoc,
      pure_bind, Function.comp]
    refine congrArg _ (funext fun salt => ?_)
    rw [lookBelow_simOf i2 hn]
    simp only [map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp]
    refine bind_congr_leaves (lookBelow_keeps sim _) fun r1 h1 => ?_
    obtain ⟨r1v, sim1⟩ := r1
    dsimp only at h1 ⊢
    rw [lookBelow_simOf (fun j hj => by rw [h1.1]; exact i2 j hj) hn]
    simp only [map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp]
    refine bind_congr_leaves (lookBelow_keeps sim1 _) fun r2 h2 => ?_
    obtain ⟨r2v, sim2⟩ := r2
    dsimp only
    congr 2
    rcases hin : e.inShort with _ | k'
    · simp only [simOf_upd hkn]
      rfl
    · simp only [simOf_upd hkn]
      rfl
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem shown_equiv {n k : ℕ} (hk : k ≠ n) (w : WS) (sim : Sim) :
    (∀ i ≤ k, ((simOf n w sim).slots i).isSome) ↔ (n < k → w.nG.isSome) ∧ ∀ j ≤ idx n k, (sim.slots j).isSome := by
  constructor
  · intro h
    refine ⟨fun hnk => ?_, fun j hj => ?_⟩
    · have := h n (by omega); rw [simOf_slots_n] at this; split at this <;> simp_all
    · have hu : unidx n j ≠ n := unidx_ne n j
      have hle : unidx n j ≤ k := by unfold unidx; unfold idx at hj; split_ifs at hj ⊢ <;> omega
      have := h (unidx n j) hle
      rwa [simOf_slots_ne hu, idx_unidx] at this
  · rintro ⟨h1, h2⟩ i hi
    by_cases c : i = n
    · subst c; rw [simOf_slots_n]; have := h1 (by omega); simp [this]
    · rw [simOf_slots_ne c]
      exact h2 _ (by unfold idx; split_ifs <;> omega)

theorem sh_answer {a : Rho × Mat} {o₀ : S.Off} {n : ℕ} {D : ZMod 512 → PMF S.X} {w : WS} {sim : Sim}
    (hI : InvL S n w sim) (hn : n < S.cap) (k : ℕ) :
    Lhs a o₀ n (.answer k) w sim = Rhs a o₀ n D (.answer k) w sim := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hI
  by_cases hkn : k = n
  · subst hkn
    simp only [Lhs, Rhs, wrap, if_true, simHost, simOf_slots_n]
    rcases hg : w.nG with _ | g0
    · simp
    · simp only [Option.isSome_some, if_true]
      have hc : (∀ i ≤ k, ((simOf k w sim).slots i).isSome) ↔ ∀ i < k, w.shown i = true := by
        constructor
        · intro h i hi
          have := h i hi.le
          rwa [simOf_slots_ne (by omega), ← i4 i (by omega) (by omega)] at this
        · intro h i hi
          by_cases c : i = k
          · subst c; rw [simOf_slots_n, hg]; simp
          · rw [simOf_slots_ne c, ← i4 i c (by omega)]; exact h i (by omega)
      by_cases hb : w.nB.isSome ∧ ∀ i < k, w.shown i = true
      · rw [if_pos ⟨hb.1, hc.2 hb.2⟩, if_pos ⟨hb.1, trivial, hb.2⟩]
        simp [serve_pure, simOf, hg]
      · rw [if_neg (fun c => hb ⟨c.1, hc.1 c.2⟩), if_neg (fun c => hb ⟨c.1, c.2.2⟩)]
        simp [serve_pure, simOf, hg]
  · simp only [Lhs, Rhs, wrap, if_neg hkn, simHost, simOf_slots_ne hkn]
    rcases hs : sim.slots (idx n k) with _ | e
    · split_ifs <;> simp [serve_seq, serve_call, serve_pure, simHost, hs]
    · have hin := i7 _ e hs
      have heq := shown_equiv hkn w sim
      by_cases c1 : n < k ∧ w.nG.isNone
      · rw [if_pos c1]
        have : ¬ (e.bound.isSome ∧ ∀ i ≤ k, ((simOf n w sim).slots i).isSome) := fun c => by
          have := (heq.1 c.2).1 c1.1; simp_all
        dsimp only
        rw [if_neg this]; simp [serve_pure]
      · rw [if_neg c1]
        simp only [serve_seq, serve_call, serve_pure, simHost, hs, map_eq_bind_pure_comp, LawfulMonad.bind_assoc,
          pure_bind, Function.comp]
        by_cases c2 : e.bound.isSome ∧ ∀ j ≤ idx n k, (sim.slots j).isSome
        · have c3 : e.bound.isSome ∧ ∀ i ≤ k, ((simOf n w sim).slots i).isSome := by
            refine ⟨c2.1, heq.2 ⟨fun h => ?_, c2.2⟩⟩
            by_contra hh
            exact c1 ⟨h, by simpa using hh⟩
          rw [if_pos c3, if_pos c2, hin]
          simp only [bind_pure_comp, map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp]
          congr 1
          funext rep
          cases rep
          · rfl
          · simp only [Function.comp_apply]
            rw [simOf_slot hkn]
        · have c3 : ¬ (e.bound.isSome ∧ ∀ i ≤ k, ((simOf n w sim).slots i).isSome) := fun c =>
            c2 ⟨c.1, (heq.1 c.2).2⟩
          rw [if_neg c3, if_neg c2]; simp
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The reduction that guesses `n`, run by the signer of `ShortLived`, as one host. -/
def compAt (n : ℕ) (a : Rho × Mat) (o₀ : S.Off) (x : Move S.X S.Off) (u : Sim × ShortLived.State S) :
    Prg (x.Reply × (Sim × ShortLived.State S)) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (simHost a o₀ (some n) x u.1).serve (ShortLived.step S a) u.2

/-- The state map. -/
def φn (n : ℕ) (u : WS × (Sim × ShortLived.State S)) : Sim × ShortLived.State S := (simOf n u.1 u.2.1, u.2.2)

/-- The simulating adversary's step, run by the reduction without a guess and then by the signer, in the other order. -/
theorem c2_eq (n : ℕ) (a : Rho × Mat) (o₀ : S.Off) (D : ZMod 512 → PMF S.X) (x : Move S.X S.Off)
    (u : WS × (Sim × ShortLived.State S)) :
    c2 n a o₀ D x u = (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$>
      ((wrap S n a D x u.1).serve (simHost a o₀ none) u.2.1).serve (ShortLived.step S a) u.2.2 := by
  unfold c2 Games.comp
  rw [serve_serve_pair]
  simp only [Functor.map_map]

/-- **At every step but slot `n`'s draw, the reduction that guesses `n` is the image of the other run.** -/
theorem compAt_eq (n : ℕ) (a : Rho × Mat) (o₀ : S.Off) (hn : n < S.cap) (x : Move S.X S.Off)
    (u : WS × (Sim × ShortLived.State S)) (hI : InvL S n u.1 u.2.1) (hx : ¬ IsDraw (S := S) n x u.1) :
    compAt n a o₀ x (φn n u) = (fun r => (r.1, φn n r.2)) <$> c2 n a o₀ (unifD S a) x u := by
  have h : simHost a o₀ (some n) x (simOf n u.1 u.2.1) =
      (fun r => (r.1.1, simOf n r.1.2 r.2)) <$> (wrap S n a (unifD S a) x u.1).serve (simHost a o₀ none) u.2.1 := by
    cases x with
    | hash y => exact sh_hash hI hn y
    | key r o => exact sh_key r o
    | «show» k g => exact sh_show hI hn k g hx
    | bind k msg w1 => exact sh_bind hI hn k msg w1
    | answer k => exact sh_answer hI hn k
  unfold compAt φn
  rw [c2_eq, h, serve_map]
  simp only [Functor.map_map]
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- **At slot `n`'s draw the laws agree too**: a uniform vector's form, against a draw from the law of that form. -/
theorem compAt_draw (n : ℕ) (a : Rho × Mat) (o₀ : S.Off) (hn : n < S.cap) (g : ZMod 512)
    (u : WS × (Sim × ShortLived.State S)) (hI : InvL S n u.1 u.2.1) (hx : IsDraw (S := S) n (.show n g) u.1)
    (T : Tab fun _ : Bytes => Out) :
    lawWith roH (compAt n a o₀ (.show n g) (φn n u)) T =
      (lawWith roH (c2 n a o₀ (unifD S a) (.show n g) u) T).map fun r => ((r.1.1, φn n r.1.2), r.2) := by
  obtain ⟨g', hg', hkey, hnG⟩ := hx
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hI
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hkey
  have hnB : u.1.nB = none := by
    by_contra c; have := i6 (Option.isSome_iff_ne_none.2 c); rw [hnG] at this; simp at this
  have hL : compAt n a o₀ (.show n g) (φn n u) = sample (unif (Vec 6 Fq)) >>= fun v =>
      pure (some (S.form v), ({ simOf n u.1 u.2.1 with
        slots := update (simOf n u.1 u.2.1).slots n (some ⟨none, [], 0, none, false⟩) } : Sim), u.2.2) := by
    unfold compAt φn
    have hsn : (simOf n u.1 u.2.1).slots n = none := by rw [simOf_slots_n, hnG]; rfl
    simp only [simHost, simOf_t, ← i3, ht, hsn, Option.isSome_none, Bool.false_eq_true, false_or,
      not_le.2 hn, if_false, Sim.index, lt_irrefl, if_true, serve_seq, serve_sample, serve_pure,
      map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp]
  have hR : c2 n a o₀ (unifD S a) (.show n g) u =
      sample (unifD S a g) >>= fun x => pure (some x, ({ u.1 with nG := some g } : WS), u.2) := by
    simp only [c2, wrap, if_true, ht, hnG, serve_seq, serve_sample, serve_pure, map_eq_bind_pure_comp,
      LawfulMonad.bind_assoc, pure_bind, Function.comp]
  rw [hL, hR, lawWith_sample_seq, lawWith_sample_seq, unifD, PMF.map_bind, PMF.bind_map]
  refine congrArg _ (funext fun v => ?_)
  simp only [Function.comp, lawWith_pure, PMF.pure_map]
  simp only [φn, simOf]
  congr 1
  simp only [Prod.mk.injEq, Sim.mk.injEq, true_and, and_true]
  funext j
  by_cases hj : j = n
  · subst hj; simp [hnB]
  · simp [hj]
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- Slots keep whether they are shown, their number, and the key and the stop stay. -/
def SimKeep (sim sim' : Sim) : Prop :=
  (∀ j, (sim'.slots j).isSome = (sim.slots j).isSome) ∧ (∀ j e', sim'.slots j = some e' → ∃ e, sim.slots j = some e ∧
    e'.inShort = e.inShort) ∧ sim'.t = sim.t ∧ sim'.stopped = sim.stopped

theorem invL_keep {n : ℕ} {w : WS} {sim sim' : Sim} (hI : InvL S n w sim) (hk : SimKeep sim sim') :
    InvL S n w sim' := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hI
  obtain ⟨k1, k2, k3, k4⟩ := hk
  refine ⟨by rw [k4, i1], fun j hj => ?_, by rw [k3, i3], fun k hk hc => by rw [k1, i4 k hk hc], i5, i6,
    fun j e' he' => ?_⟩
  · have := k1 j; rw [i2 j hj] at this; simpa using this
  · obtain ⟨e, he, hin⟩ := k2 j e' he'; rw [hin, i7 j e he]

theorem simKeep_refl (sim : Sim) : SimKeep sim sim := ⟨fun _ => rfl, fun j e h => ⟨e, h, rfl⟩, rfl, rfl⟩

theorem lookBelow_simKeep (st : Sim) (y : Bytes) : Leaves (fun r : Out × Sim => SimKeep st r.2) (lookBelow (S := S) st y) :=
  leaves_weaken' (lookBelow_keeps st y) fun r h => ⟨fun j => by rw [h.1], fun j e' he' => ⟨e', by rw [← h.1]; exact he', rfl⟩,
    h.2.2.1, h.2.2.2⟩
where
  leaves_weaken' {α : Type} {P P' : α → Prop} {p : Prog (ShortLived.Move S.X S.Off) ShortLived.Move.Reply α}
      (h : Leaves P p) (hw : ∀ a, P a → P' a) : Leaves P' p := by
    induction p with
    | ret a => exact hw a h
    | draw l k ih => exact fun b => ih b (h b)
    | ask x k ih => exact fun r => ih r (h r)

end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem simKeep_of {sim : Sim} {j : ℕ} {e e' : SimSlot} (hj : sim.slots j = some e) (hi : e'.inShort = e.inShort)
    (tb ow : Bytes → Option Out) (tt : Option (Vec 6 Fq)) (sl : ℕ → Option SimSlot) (st : Bool) (hsl : sl = sim.slots)
    (htt : tt = sim.t) (hst : st = sim.stopped) : SimKeep sim ⟨tb, ow, tt, update sl j (some e'), st⟩ := by
  subst hsl htt hst
  refine ⟨fun i => ?_, fun i e2 h2 => ?_, rfl, rfl⟩
  · by_cases c : i = j
    · subst c; simp [hj]
    · simp [update_of_ne c]
  · by_cases c : i = j
    · subst c; simp at h2; subst h2; exact ⟨e, hj, hi⟩
    · simp only [update_of_ne c] at h2; exact ⟨e2, h2, rfl⟩

theorem simHost_bind_simKeep (a : Rho × Mat) (o₀ : S.Off) (j : ℕ) (msg : Bytes) (w1 : Vec 6 (ZMod 16)) (sim : Sim) :
    Leaves (fun r => SimKeep sim r.2) (simHost (S := S) a o₀ none (.bind j msg w1) sim) := by
  simp only [simHost]
  split
  · rename_i t e ht hs
    split
    · refine ShortLived.Steps.leaves_seq' _ fun salt => ?_
      refine ShortLived.Steps.leaves_seq (lookBelow_keeps sim _) fun r1 h1 => ?_
      obtain ⟨h0, st1⟩ := r1
      refine ShortLived.Steps.leaves_seq (lookBelow_keeps st1 _) fun r2 h2 => ?_
      obtain ⟨hX, st2⟩ := r2
      dsimp only at h1 h2 ⊢
      split
      · show SimKeep sim _
        refine simKeep_of hs ?_ _ _ _ _ _ (h2.1.trans h1.1) (h2.2.2.1.trans h1.2.2.1) (h2.2.2.2.trans h1.2.2.2)
        rfl
      · show SimKeep sim _
        refine simKeep_of hs ?_ _ _ _ _ _ (h2.1.trans h1.1) (h2.2.2.1.trans h1.2.2.1) (h2.2.2.2.trans h1.2.2.2)
        rfl
    · exact simKeep_refl sim
  · exact simKeep_refl sim

theorem simHost_answer_simKeep (a : Rho × Mat) (o₀ : S.Off) (j : ℕ) (sim : Sim)
    (h7 : ∀ i e, sim.slots i = some e → e.inShort = some i) :
    Leaves (fun r => SimKeep sim r.2) (simHost (S := S) a o₀ none (.answer j) sim) := by
  simp only [simHost]
  split
  · rename_i e hs
    split_ifs
    · rw [h7 j e hs]
      refine ShortLived.Steps.leaves_seq' _ fun rep => ?_
      cases rep
      · exact simKeep_refl sim
      · show SimKeep sim _
        refine simKeep_of hs ?_ _ _ _ _ _ rfl rfl rfl
        exact (h7 j e hs).symm
    · exact simKeep_refl sim
  · exact simKeep_refl sim
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- **The invariant lasts along the simulating adversary's steps, run by the reduction without a guess.** -/
theorem invL_step (n : ℕ) (a : Rho × Mat) (o₀ : S.Off) (hn : n < S.cap) (D : ZMod 512 → PMF S.X)
    (x : Move S.X S.Off) (w : WS) (sim : Sim) (hI : InvL S n w sim) :
    Leaves (fun r => InvL S n r.1.2 r.2) ((wrap S n a D x w).serve (simHost a o₀ none) sim) := by
  cases x with
  | hash y =>
    show Leaves _ (((·, w) <$> call (Move.hash (X := S.X) (Off := S.Off) y)).serve (simHost a o₀ none) sim)
    rw [serve_map, serve_call]
    exact leaves_map_of _ _ (lookBelow_simKeep.leaves_weaken' (lookBelow_simKeep sim y) fun r h => invL_keep hI h)
  | key r o =>
    show Leaves _ ((call (Move.key (X := S.X) (Off := S.Off) r o) >>= _).serve (simHost a o₀ none) sim)
    rw [serve_seq, serve_call]
    simp only [simHost, LawfulMonad.bind_assoc, pure_bind, serve_pure]
    refine ShortLived.Steps.leaves_seq' _ fun rep => ?_
    obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hI
    cases rep with
    | none => exact ⟨i1, i2, i3, i4, i5, i6, i7⟩
    | some t => exact ⟨i1, i2, rfl, i4, i5, i6, i7⟩
  | «show» k g =>
    simp only [wrap]
    by_cases hkn : k = n
    · subst hkn
      simp only [if_true]
      split
      · simp only [serve_seq, serve_sample, serve_pure, map_eq_bind_pure_comp]
        refine fun x => ?_
        obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hI
        exact ⟨i1, i2, i3, i4, i5, fun _ => rfl, i7⟩
      · simp only [serve_pure]; exact hI
    · simp only [if_neg hkn]
      split_ifs with hck
      · simp only [serve_pure]; exact hI
      · push Not at hck
        rw [serve_seq, serve_call]
        obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hI
        have hj := idx_lt hkn hck hn
        simp only [simHost]
        split
        · simp only [pure_bind, serve_pure]; exact ⟨i1, i2, i3, i4, i5, i6, i7⟩
        · rename_i t _
          split_ifs with hs
          · simp only [pure_bind, serve_pure]; exact ⟨i1, i2, i3, i4, i5, i6, i7⟩
          · simp only [Sim.index, LawfulMonad.bind_assoc]
            refine ShortLived.Steps.leaves_seq' _ fun d => ShortLived.Steps.leaves_seq' _ fun rep => ?_
            cases rep with
            | none => simp only [pure_bind, serve_pure]; exact ⟨i1, i2, i3, i4, i5, i6, i7⟩
            | some x =>
              simp only [LawfulMonad.bind_assoc, pure_bind]
              refine ShortLived.Steps.leaves_seq' _ fun h0 => ShortLived.Steps.leaves_seq' _ fun hD =>
                ShortLived.Steps.leaves_seq' _ fun v => ?_
              simp only [serve_pure, Option.isSome_some, if_true]
              refine ⟨i1, fun j' hj' => ?_, i3, fun k' hk' hc' => ?_, fun k' hk' => ?_, i6, fun j' e' he' => ?_⟩
              · have : j' ≠ idx n k := by omega
                dsimp only; simp only [update_of_ne this]; exact i2 j' hj'
              · dsimp only
                by_cases c : k' = k
                · subst c; simp
                · rw [update_of_ne c, update_of_ne (fun e => c (idx_inj hk' hkn e))]; exact i4 k' hk' hc'
              · dsimp only; rw [update_of_ne (by omega)]; exact i5 k' hk'
              · dsimp only at he'
                by_cases c : j' = idx n k
                · subst c; simp at he'; subst he'; rfl
                · simp only [update_of_ne c] at he'; exact i7 j' e' he'
  | bind k msg w1 =>
    simp only [wrap]
    by_cases hkn : k = n
    · subst hkn
      simp only [if_true]
      split
      · rename_i t g0 hmatch
        simp only [serve_seq, serve_sample, serve_call, serve_pure, simHost, map_eq_bind_pure_comp,
          LawfulMonad.bind_assoc, pure_bind, Function.comp]
        refine ShortLived.Steps.leaves_seq' _ fun salt => ?_
        refine ShortLived.Steps.leaves_seq (lookBelow_simKeep sim _) fun r1 h1 => ?_
        refine ShortLived.Steps.leaves_seq (lookBelow_simKeep r1.2 _) fun r2 h2 => ?_
        have hk : SimKeep sim r2.2 := ⟨fun j => by rw [h2.1, h1.1], fun j e' he' => by
            obtain ⟨e1, he1, hi1⟩ := h2.2.1 j e' he'
            obtain ⟨e0, he0, hi0⟩ := h1.2.1 j e1 he1
            exact ⟨e0, he0, hi1.trans hi0⟩, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
        obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := invL_keep hI hk
        exact ⟨i1, i2, i3, i4, i5, fun _ => by simp_all, i7⟩
      · simp only [serve_pure]; exact hI
    · simp only [if_neg hkn, serve_seq, serve_call, serve_pure]
      exact ShortLived.Steps.leaves_seq (simHost_bind_simKeep a o₀ _ msg w1 sim) fun r h => invL_keep hI h
  | answer k =>
    simp only [wrap]
    by_cases hkn : k = n
    · subst hkn
      simp only [if_true]
      obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hI
      split_ifs <;> simp only [serve_pure] <;> exact ⟨i1, i2, i3, i4, i5, i6, i7⟩
    · simp only [if_neg hkn]
      split_ifs
      · simp only [serve_pure]; exact hI
      · simp only [serve_seq, serve_call, serve_pure]
        exact ShortLived.Steps.leaves_seq (simHost_answer_simKeep a o₀ _ sim hI.2.2.2.2.2.2) fun r h => invL_keep hI h
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- **The reduction that guesses `n`, as one host on both states.** -/
theorem odds_embedAt (n : ℕ) (o₀ : S.Off) (𝒜 : Adversary S) :
    oddsAt (ShortLived.game S (embedAt o₀ n 𝒜)) (fun _ => none) =
      mean (unif (Rho × Mat)) fun a => mean S.share fun s =>
        mean (lawWith (under roH (compAt n a o₀)) (𝒜 a) ((Sim.start, ⟨s, none, 0, fun _ => none⟩), fun _ => none))
          fun r => oddsAt (winsWith S call a (outOf (r.1, r.2.1.1)) r.2.1.2.t r.2.1.2.sessions) r.2.2 := by
  unfold ShortLived.game
  rw [oddsAt_sample]
  refine congrArg _ (funext fun a => ?_)
  rw [oddsAt_sample]
  refine congrArg _ (funext fun s => ?_)
  unfold embedAt embedWith
  rw [serve_seq, serve_serve_pair]
  simp only [serve_pure, LawfulMonad.bind_assoc, bind_map_left, pure_bind]
  rw [oddsAt_serve_eq]
  rfl

/-- The invariant lasts on the law of a step. -/
theorem c2_inv (n : ℕ) (a : Rho × Mat) (o₀ : S.Off) (hn : n < S.cap) (x : Move S.X S.Off)
    (u : WS × (Sim × ShortLived.State S)) (hI : InvL S n u.1 u.2.1) (T : Tab fun _ : Bytes => Out) :
    ∀ r ∈ (lawWith roH (c2 n a o₀ (unifD S a) x u) T).support, InvL S n r.1.2.1 r.1.2.2.1 := by
  intro r hr
  rw [c2_eq] at hr
  have hl := leaves_serve_fst' (ShortLived.step S a) _ (invL_step n a o₀ hn (unifD S a) x u.1 u.2.1 hI) u.2.2
  have hl' := leaves_map_of (P := fun r : x.Reply × (WS × (Sim × ShortLived.State S)) => InvL S n r.2.1 r.2.2.1)
    (fun r : ((x.Reply × WS) × Sim) × ShortLived.State S => (r.1.1.1, r.1.1.2, r.1.2, r.2)) _ hl
  exact lawWith_leaves hl' T r hr

/-- The law of each step of the reduction that guesses `n` is the image of the other's. -/
theorem compAt_law (n : ℕ) (a : Rho × Mat) (o₀ : S.Off) (hn : n < S.cap) (x : Move S.X S.Off)
    (u : WS × (Sim × ShortLived.State S)) (hI : InvL S n u.1 u.2.1) (T : Tab fun _ : Bytes => Out) :
    lawWith roH (compAt n a o₀ x (φn n u)) T =
      (lawWith roH (c2 n a o₀ (unifD S a) x u) T).map fun r => ((r.1.1, φn n r.1.2), r.2) := by
  by_cases hd : IsDraw (S := S) n x u.1
  · obtain ⟨g, rfl, _, _⟩ := hd
    exact compAt_draw n a o₀ hn g u hI ⟨g, rfl, by assumption, by assumption⟩ T
  · rw [compAt_eq n a o₀ hn x u hI hd, lawWith_map]

theorem simOf_start (n : ℕ) : simOf n WS.start Sim.start = Sim.start := by
  simp only [simOf, WS.start, Sim.start, Sim.mk.injEq, true_and, and_true]
  funext k; split <;> rfl

theorem invL_start (n : ℕ) : InvL S n WS.start Sim.start :=
  ⟨rfl, fun _ _ => rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun h => by simp [WS.start] at h,
    fun _ _ h => by simp [Sim.start] at h⟩
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem oddsAt_zero_of_leaves {p : P Prop} (h : Leaves (fun b : Prop => ¬ b) p) (T : Tab fun _ : Bytes => Out) :
    oddsAt p T = 0 := by
  unfold oddsAt
  refine ENNReal.tsum_eq_zero.2 fun r => ?_
  by_cases hr : r ∈ (lawWith roH p T).support
  · dsimp only; rw [ind_neg (lawWith_leaves h T r hr), mul_zero]
  · rw [PMF.apply_eq_zero_iff _ _ |>.2 hr, zero_mul]

theorem winsWith_nil (a : Rho × Mat) (t : Option (Vec 6 Fq)) (sess : ℕ → Option Session) (T : Tab fun _ : Bytes => Out) :
    oddsAt (winsWith S call a ([], []) t sess) T = 0 := by
  refine oddsAt_zero_of_leaves ?_ T
  unfold winsWith
  split
  · exact not_false
  · refine ShortLived.Steps.leaves_seq' _ fun ok => ShortLived.Steps.leaves_seq' _ fun ws =>
      ShortLived.Steps.leaves_seq' _ fun mu => ?_
    rintro ⟨-, -, h⟩
    simp at h

theorem winsWith_junk (a : Rho × Mat) (t : Option (Vec 6 Fq)) (sess : ℕ → Option Session) (T : Tab fun _ : Bytes => Out) :
    oddsAt (winsWith S call a (formatted junk.2.1 junk.1, [junk.2.2]) t sess) T = 0 := by
  refine oddsAt_zero_of_leaves ?_ T
  unfold winsWith
  split
  · exact not_false
  · simp only [List.mapM_cons, List.mapM_nil, LawfulMonad.bind_assoc, pure_bind]
    unfold accepts verify
    simp only [LawfulMonad.bind_assoc, pure_bind]
    refine ShortLived.Steps.leaves_seq' _ fun rc => ShortLived.Steps.leaves_seq' _ fun v => ?_
    refine ShortLived.Steps.leaves_seq' _ fun ws => ShortLived.Steps.leaves_seq' _ fun mu => ?_
    rintro ⟨h, -, -⟩
    have := h _ (List.mem_singleton_self _)
    obtain ⟨⟨-, hct⟩, -⟩ := this
    have := congrArg List.length hct
    simp [junk, length_take48] at this
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- **The reduction without a guess against the simulating adversary with a uniform point wins at most as often as the
reduction that guesses `n`.** -/
theorem chance_unif_le (n : ℕ) (o₀ : S.Off) (𝒜 : Adversary S) (hn : n < S.cap) :
    ShortLived.chance S (embed o₀ (advN S n 𝒜 (unifD S))) ≤ ShortLived.chance S (embedAt o₀ n 𝒜) := by
  unfold ShortLived.chance
  rw [pr_eq, pr_eq]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le_one _ fun _ => ind_le_one _)) ?_
  rw [odds_embed_advN, odds_embedAt]
  refine mean_mono _ fun a _ => mean_mono _ fun s _ => ?_
  rw [oddsAt_serve_eq]
  have hstart : ((Sim.start, (⟨s, none, 0, fun _ => none⟩ : ShortLived.State S)), (fun _ => none : Tb)) =
      (fun v : (WS × (Sim × ShortLived.State S)) × Tb => (φn n v.1, v.2))
        ((WS.start, Sim.start, ⟨s, none, 0, fun _ => none⟩), fun _ => none) := by
    simp [φn, simOf_start]
  rw [hstart, lawWith_map_host (h := under roH (c2 n a o₀ (unifD S a))) (h' := under roH (compAt n a o₀))
    (fun v : (WS × (Sim × ShortLived.State S)) × Tb => (φn n v.1, v.2))
    (fun v => InvL S n v.1.1 v.1.2.1) ?step ?inv (𝒜 a) _ (invL_start n), mean_map]
  · refine mean_mono _ fun r _ => ?_
    obtain ⟨out, ⟨w, sim, sk⟩, T⟩ := r
    dsimp only [φn, outN, outOf, Function.comp]
    have hst : (simOf n w sim).stopped = w.stop := rfl
    rw [hst]
    by_cases hw : w.stop = true
    · rw [if_pos hw]
      split
      · rw [winsWith_nil]; try exact bot_le
      · rw [winsWith_junk]; try exact bot_le
    · rw [if_neg hw]
      split
      · rw [winsWith_nil]; try exact bot_le
      · exact le_rfl
  case step =>
    intro x v hv
    obtain ⟨u, T⟩ := v
    unfold under
    dsimp only
    rw [compAt_law n a o₀ hn x u hv T, PMF.map_comp, PMF.map_comp]
    rfl
  case inv =>
    intro x v hv r hr
    obtain ⟨u, T⟩ := v
    unfold under at hr
    rw [PMF.mem_support_map_iff] at hr
    obtain ⟨r0, hr0, rfl⟩ := hr
    exact c2_inv n a o₀ hn x u hv T r0 hr0
end Freshet.Core.Guess
