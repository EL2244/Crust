import Nunatak.Proof.Mask.Plan
import Nunatak.Proof.Runs
import Common.Tools.Given
/-! # A nonce's hidden piece may be drawn at its first attempt

Before a nonce's first attempt, the adversary sees of its hidden piece only the rounding. So a run in which the piece is
drawn when the nonce is made has the law of a run in which it is drawn, given the rounding, when the first attempt comes.
The proof redraws, given the rounding, the hidden piece of every nonce that has had no attempt (`redrawState`), and shows
that a redraw followed by a step of the one game has the law of a step of the other followed by a redraw
(`lawWith_defer`). The redraw takes the set of redrawn nonces as a parameter. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-! ## Redraws -/

/-- Redraw the hidden piece of a nonce that meets `c`, keeping its rounding. -/
def redrawIf (c : NonceRec → Prop) (r : NonceRec) : PMF NonceRec :=
  if c r then (redrawn r.J r.X).map fun x => { r with X := update r.X r.J x } else PMF.pure r
/-- Redraw each nonce of a list that meets `c`, independently. -/
def redrawList (c : NonceRec → Prop) : List NonceRec → PMF (List NonceRec)
  | [] => PMF.pure []
  | r :: l => (redrawIf c r).bind fun r' => (redrawList c l).map fun l' => r' :: l'
/-- The same on a state. -/
def redrawState (c : NonceRec → Prop) (s : State) : PMF State :=
  (redrawList c s.nonces).map fun l => { s with nonces := l }

section Redraw
variable (c : NonceRec → Prop)

theorem redrawIf_neg {r : NonceRec} (h : ¬ c r) : redrawIf c r = PMF.pure r := if_neg h

theorem redrawIf_alike {r r' : NonceRec} (h : r' ∈ (redrawIf c r).support) :
    r'.J = r.J ∧ r'.spent = r.spent ∧ r'.last = r.last := by
  unfold redrawIf at h
  split_ifs at h
  · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact ⟨rfl, rfl, rfl⟩
  · rw [PMF.support_pure, Set.mem_singleton_iff] at h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem redrawList_length {l l' : List NonceRec} (h : l' ∈ (redrawList c l).support) : l'.length = l.length := by
  induction l generalizing l' with
  | nil => simp only [redrawList, PMF.support_pure, Set.mem_singleton_iff] at h; subst h; rfl
  | cons r l ih =>
    simp only [redrawList, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨r', -, l'', hl, rfl⟩ := h
    simp [ih hl]

theorem redrawList_append (l : List NonceRec) (r : NonceRec) :
    redrawList c (l ++ [r]) = (redrawList c l).bind fun l' => (redrawIf c r).map fun r' => l' ++ [r'] := by
  induction l with
  | nil =>
    simp only [List.nil_append, redrawList, PMF.pure_bind, List.nil_append]
    refine ext_mean fun g => ?_
    simp [mean_bind, mean_map]
  | cons a l ih =>
    simp only [List.cons_append, redrawList, ih]
    refine ext_mean fun g => ?_
    simp only [mean_bind, mean_map]
    rfl

theorem redrawList_split {l : List NonceRec} {n : ℕ} (hn : n < l.length) {r0 : NonceRec} (h0 : ¬ c r0) :
    redrawList c l = (redrawIf c l[n]).bind fun r' => (redrawList c (l.set n r0)).map (·.set n r') := by
  induction l generalizing n with
  | nil => exact absurd hn (Nat.not_lt_zero _)
  | cons a l ih =>
    cases n with
    | zero =>
      simp only [List.getElem_cons_zero, List.set_cons_zero, redrawList, redrawIf_neg c h0, PMF.pure_bind]
      refine ext_mean fun g => ?_
      simp only [mean_bind, mean_map, List.set_cons_zero]
    | succ k =>
      have hk : k < l.length := by simpa using hn
      simp only [List.getElem_cons_succ, List.set_cons_succ, redrawList, ih hk]
      refine ext_mean fun g => ?_
      simp only [mean_bind, mean_map, List.set_cons_succ]
      exact mean_comm _ _ _
end Redraw

/-! ## The rounding and a fresh draw given it -/

/-- A draw splits into its value under `f` and a draw given that value. -/
theorem bind_given_fiber {β γ : Type} (p : PMF β) (f : β → γ) :
    (p.map f).bind (fun v => given p fun x => f x = v) = p := by
  refine PMF.ext fun x => ?_
  rw [← mean_ind_eq, mean_bind, ← mean_ind_eq p]
  have e (v : γ) : p.map f v * mean (given p fun y => f y = v) (fun b => ind (b = x)) =
      mean p fun y => if f y = v then ind (y = x) else 0 := by
    have := mul_mean_given p (fun y => f y = v) (fun b => ind (b = x))
    convert this using 2
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
  rw [mean, tsum_congr e]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (f y) fun v hv => if_neg (Ne.symm hv), if_pos rfl]

theorem redrawn_update (J : Piece) (X : Piece → NoncePiece) (x : NoncePiece) :
    redrawn J (update X J x) = given (unif NoncePiece) fun y => gOf (update X J y) = gOf (update X J x) := by
  simp only [redrawn, update_idem]

/-- A uniform hidden piece, with its rounding, has the law of the rounding beside a fresh draw given it. -/
theorem redrawn_bayes (J : Piece) (X : Piece → NoncePiece) (φ : Vec 5 (ZMod 8) × NoncePiece → ℝ≥0∞) :
    mean (unif NoncePiece) (fun x => mean (redrawn J (update X J x)) fun x' => φ (gOf (update X J x), x')) =
      mean (unif NoncePiece) fun x => φ (gOf (update X J x), x) := by
  have h1 : (fun x => mean (redrawn J (update X J x)) fun x' => φ (gOf (update X J x), x')) = fun x =>
      mean (given (unif NoncePiece) fun y => gOf (update X J y) = gOf (update X J x)) fun x' =>
        φ (gOf (update X J x'), x') := funext fun x => by
    rw [redrawn_update]
    refine mean_congr _ fun x' hx' => ?_
    have hz : (unif NoncePiece).toOuterMeasure {y | gOf (update X J y) = gOf (update X J x)} ≠ 0 :=
      event_ne_zero_iff.2 ⟨x, rfl, by simp⟩
    rw [given_passes hz hx']
  have key := bind_given_fiber (unif NoncePiece) fun x => gOf (update X J x)
  rw [PMF.bind_map] at key
  rw [h1, ← mean_bind]
  exact congrArg (mean · _) key

/-! ## Supports of redraws -/
section Support
variable (c : NonceRec → Prop)

theorem redrawList_get {l l' : List NonceRec} (h : l' ∈ (redrawList c l).support) (n : ℕ) :
    (∃ r r', l[n]? = some r ∧ l'[n]? = some r' ∧ r' ∈ (redrawIf c r).support) ∨ (l[n]? = none ∧ l'[n]? = none) := by
  induction l generalizing l' n with
  | nil =>
    simp only [redrawList, PMF.support_pure, Set.mem_singleton_iff] at h; subst h
    right; simp
  | cons r l ih =>
    simp only [redrawList, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨r', hr', l'', hl, rfl⟩ := h
    cases n with
    | zero => left; exact ⟨r, r', rfl, rfl, hr'⟩
    | succ k => simpa using ih hl k

theorem redrawState_get {s s' : State} (h : s' ∈ (redrawState c s).support) (n : ℕ) :
    s'.attempts = s.attempts ∧ s'.log = s.log ∧ s'.stopped = s.stopped ∧
    ((∃ r r', s.nonces[n]? = some r ∧ s'.nonces[n]? = some r' ∧ r' ∈ (redrawIf c r).support) ∨
      (s.nonces[n]? = none ∧ s'.nonces[n]? = none)) := by
  obtain ⟨l', hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨rfl, rfl, rfl, redrawList_get c hl n⟩

theorem redrawList_alike {l l' : List NonceRec} (h : l' ∈ (redrawList c l).support) : NoncesAlike l' l := by
  induction l generalizing l' with
  | nil => simp only [redrawList, PMF.support_pure, Set.mem_singleton_iff] at h; subst h; rfl
  | cons r l ih =>
    simp only [redrawList, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨r', hr', l'', hl, rfl⟩ := h
    obtain ⟨e1, e2, e3⟩ := redrawIf_alike c hr'
    have := ih hl
    simp only [NoncesAlike, List.map_cons, e1, e2, e3] at this ⊢
    rw [this]

/-- The mean over a redraw, split at one place. -/
theorem mean_redrawState_split {s : State} {n : ℕ} {r : NonceRec} (hr : s.nonces[n]? = some r) {r0 : NonceRec}
    (h0 : ¬ c r0) (g : State → ℝ≥0∞) : mean (redrawState c s) g =
      mean (redrawIf c r) fun r' => mean (redrawList c (s.nonces.set n r0)) fun l' => g { s with nonces := l'.set n r' } := by
  obtain ⟨hn, e⟩ := List.getElem?_eq_some_iff.1 hr
  rw [redrawState, mean_map, redrawList_split c hn h0, mean_bind, e]
  simp only [mean_map]
end Support

/-! ## One step, and the whole run -/

/-- A nonce that has had no attempt. -/
def Fresh (r : NonceRec) : Prop := r.last = none

section Step
variable (H : Bytes → Out) (pk : PK) (F : Body)

theorem law_eagerAll (j : ℕ) (J : Piece) (X : Piece → NoncePiece) (prev : Option ℕ) (P : Piece → AttemptPiece)
    (msg mu : Bytes) : law (eagerAll F j J X prev P msg mu) =
      if prev.isSome then (redrawn J X).bind fun x => law (F j J (update X J x) P msg mu) else law (F j J X P msg mu) := by
  unfold eagerAll
  split_ifs
  · rw [Gyre.Online.law_bind, Gyre.Online.law_map, Gyre.Online.law_sample, PMF.bind_map]; rfl
  · rw [Gyre.Online.law_bind, Gyre.Online.law_pure, PMF.pure_bind]

theorem law_lazy (j : ℕ) (J : Piece) (X : Piece → NoncePiece) (prev : Option ℕ) (P : Piece → AttemptPiece)
    (msg mu : Bytes) : law (lazy F j J X prev P msg mu) = (redrawn J X).bind fun x => law (F j J (update X J x) P msg mu) := by
  unfold lazy
  rw [Gyre.Online.law_bind, Gyre.Online.law_sample]

/-- The place of a nonce that a redraw leaves alone. -/
theorem redrawState_keep {s s' : State} (h : s' ∈ (redrawState Fresh s).support) {n : ℕ} {r : NonceRec}
    (hr : s.nonces[n]? = some r) (hf : ¬ Fresh r) : s'.nonces[n]? = some r := by
  rcases (redrawState_get Fresh h n).2.2.2 with ⟨r1, r', e1, e2, e3⟩ | ⟨e1, -⟩
  · rw [hr] at e1; cases e1
    rw [redrawIf_neg Fresh hf, PMF.support_pure, Set.mem_singleton_iff] at e3
    rwa [e3] at e2
  · rw [hr] at e1; cases e1


theorem afterAttempt_set (s : State) {n : ℕ} {r r' : NonceRec} (ha : r'.J = r.J ∧ r'.spent = r.spent)
    (l' : List NonceRec) (msg : Bytes)
    (res : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool) :
    ({ s with nonces := l'.set n r' } : State).afterAttempt n r' msg res = ({ s with nonces := l' } : State).afterAttempt n r msg res := by
  obtain ⟨J, X, sp, la⟩ := r
  obtain ⟨J', X', sp', la'⟩ := r'
  obtain ⟨e1, e2⟩ := ha
  simp only at e1 e2
  subst e1 e2
  simp only [State.afterAttempt, List.set_set]

theorem host_attempt_set (ans : Ans) (P : Piece → AttemptPiece) (msg : Bytes) {s : State} {n : ℕ} {r : NonceRec}
    (hr : s.nonces[n]? = some r) (hs : r.spent = false) {l' : List NonceRec} (hl : l'.length = s.nonces.length)
    {r' : NonceRec} (ha : r'.J = r.J ∧ r'.spent = r.spent ∧ r'.last = r.last) :
    host H pk ans (.inr (.attempt n P msg)) { s with nonces := l'.set n r' } =
      (law (ans s.attempts.length r.J r'.X r.last P msg (Gyre.Online.muOf H pk msg))).map fun res =>
        (some (replyOf res), ({ s with nonces := l' } : State).afterAttempt n r msg res) := by
  have hn : n < l'.length := by rw [hl]; exact (List.getElem?_eq_some_iff.1 hr).1
  rw [host_attempt]
  simp only [List.getElem?_set_self hn]
  rw [ha.2.1, hs]
  simp only [Bool.false_eq_true, if_false, ha.1, ha.2.2]
  refine congrArg (PMF.map · _) (funext fun res => ?_)
  rw [afterAttempt_set s ⟨ha.1, ha.2.1⟩]

theorem step_defer (x : Empty ⊕ Ask) (s : State) :
    (redrawState Fresh s).bind (host H pk (eagerAll F) x) =
      (host H pk (lazy F) x s).bind fun r => (redrawState Fresh r.2).map fun t => (r.1, t) := by
  refine ext_mean fun φ => ?_
  rw [mean_bind, mean_bind]
  simp only [mean_map]
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce J X =>
    simp only [host_nonce, mean_map]
    rw [redrawState, mean_map]
    conv_rhs =>
      enter [2, x]
      rw [redrawState, mean_map, redrawList_append, mean_bind]
    conv_rhs => rw [mean_comm]
    refine congrArg _ (funext fun l' => ?_)
    have e (x x' : NoncePiece) : ({ (⟨J, update X J x, false, none⟩ : NonceRec) with X := update (update X J x) J x' } : NonceRec)
        = ⟨J, update X J x', false, none⟩ := by simp only [update_idem]
    simp only [redrawIf, Fresh, if_true, mean_map, e]
    exact (redrawn_bayes J X fun z => φ (z.1, { s with nonces := l' ++ [⟨J, update X J z.2, false, none⟩] })).symm
  | attempt n P msg =>
    rw [host_attempt H pk (lazy F) n P msg s]
    rcases hr : s.nonces[n]? with _ | r
    · simp only [mean_pure]
      refine mean_congr _ fun s' hs' => ?_
      rw [host_attempt]
      rcases (redrawState_get Fresh hs' n).2.2.2 with ⟨r1, r', e1, -, -⟩ | ⟨-, e2⟩
      · rw [hr] at e1; cases e1
      · simp only [e2, mean_pure]
    · dsimp only
      by_cases hs : r.spent = true
      · simp only [hs, if_true, mean_pure]
        refine mean_congr _ fun s' hs' => ?_
        rw [host_attempt]
        rcases (redrawState_get Fresh hs' n).2.2.2 with ⟨r1, r', e1, e2, e3⟩ | ⟨e1, -⟩
        · rw [hr] at e1; cases e1
          simp only [e2, (redrawIf_alike Fresh e3).2.1, hs, if_true, mean_pure]
        · rw [hr] at e1; cases e1
      · have hs' : r.spent = false := by simpa using hs
        simp only [hs', Bool.false_eq_true, if_false, mean_map]
        have h0 : ¬ Fresh { r with last := some 0 } := by simp [Fresh]
        rw [mean_redrawState_split Fresh hr h0]
        have hL : ∀ r' ∈ (redrawIf Fresh r).support, ∀ l' ∈ (redrawList Fresh (s.nonces.set n { r with last := some 0 })).support,
            mean (host H pk (eagerAll F) (.inr (.attempt n P msg)) { s with nonces := l'.set n r' }) φ =
              mean (law (eagerAll F s.attempts.length r.J r'.X r.last P msg (Gyre.Online.muOf H pk msg))) fun res =>
                φ (some (replyOf res), ({ s with nonces := l' } : State).afterAttempt n r msg res) := by
          intro r' hr' l' hl'
          rw [host_attempt_set H pk (eagerAll F) P msg hr hs' (by rw [redrawList_length Fresh hl', List.length_set])
            (redrawIf_alike Fresh hr'), mean_map]
        rw [mean_congr _ fun r' hr' => mean_congr _ fun l' hl' => hL r' hr' l' hl']
        have hn : n < s.nonces.length := (List.getElem?_eq_some_iff.1 hr).1
        have hR (res : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool) :
            mean (redrawState Fresh (s.afterAttempt n r msg res)) (fun t => φ (some (replyOf res), t)) =
              mean (redrawList Fresh (s.nonces.set n { r with last := some 0 })) fun l' =>
                φ (some (replyOf res), ({ s with nonces := l' } : State).afterAttempt n r msg res) := by
          have e : (s.afterAttempt n r msg res).nonces[n]? = some { r with X := res.1, last := some s.attempts.length } := by
            simp only [State.afterAttempt, List.getElem?_set_self hn]
          rw [mean_redrawState_split Fresh e h0, redrawIf_neg Fresh (by simp [Fresh]), mean_pure]
          simp only [State.afterAttempt, List.set_set]
        simp only [hR, law_eagerAll, law_lazy]
        by_cases hf : Fresh r
        · have hl : r.last = none := hf
          simp only [redrawIf, hf, if_true, mean_map, hl, Option.isSome_none, Bool.false_eq_true, if_false, mean_bind]
          refine congrArg _ (funext fun x => ?_)
          exact mean_comm _ _ _
        · have hl : r.last.isSome = true := Option.isSome_iff_ne_none.2 hf
          simp only [redrawIf_neg Fresh hf, mean_pure, hl, if_true, mean_bind]
          rw [mean_comm]
          refine congrArg _ (funext fun x => ?_)
          exact mean_comm _ _ _
  | reveal a =>
    simp only [host_reveal, mean_pure]
    rcases ht : s.attempts[a]? with _ | t
    · have e : s.reveal a = (none, s) := by simp only [State.reveal, ht]
      rw [e]
      refine mean_congr _ fun s' hs' => ?_
      have e' : s'.reveal a = (none, s') := by
        simp only [State.reveal, (redrawState_get Fresh hs' 0).1, ht]
      rw [e']
    · rcases hr : s.nonces[t.nonce]? with _ | r
      · have e : s.reveal a = (none, s) := by simp only [State.reveal, ht, hr]
        rw [e]
        refine mean_congr _ fun s' hs' => ?_
        have e' : s'.reveal a = (none, s') := by
          rcases (redrawState_get Fresh hs' t.nonce).2.2.2 with ⟨r1, r', e1, -, -⟩ | ⟨-, e2⟩
          · rw [hr] at e1; cases e1
          · simp only [State.reveal, (redrawState_get Fresh hs' 0).1, ht, e2]
        rw [e']
      · by_cases hc : r.spent = false ∧ r.last = some a
        · have hf : ¬ Fresh r := by simp [Fresh, hc.2]
          have h0 : ¬ Fresh { r with last := some 0 } := by simp [Fresh]
          have hm : t.nonce < s.nonces.length := (List.getElem?_eq_some_iff.1 hr).1
          set rs : NonceRec := { r with spent := true }
          have e : s.reveal a = (some (t.view.2.2, t.rel), { s with
              nonces := s.nonces.set t.nonce rs
              log := (if t.rel.isSome then [(t.msg, t.sig)] else []) ++ s.log
              stopped := s.stopped || t.stops }) := by
            simp only [State.reveal, ht, hr, hc, and_self, if_true, rs]
          rw [e, mean_redrawState_split Fresh hr h0, redrawIf_neg Fresh hf, mean_pure]
          have e2 : ({ s with
              nonces := s.nonces.set t.nonce rs
              log := (if t.rel.isSome then [(t.msg, t.sig)] else []) ++ s.log
              stopped := s.stopped || t.stops } : State).nonces[t.nonce]? = some rs := by
            simp only [List.getElem?_set_self hm]
          rw [mean_redrawState_split Fresh e2 h0, redrawIf_neg Fresh (by simp [Fresh, rs, hc.2]), mean_pure]
          simp only [List.set_set]
          refine mean_congr _ fun l' hl' => ?_
          have hl : t.nonce < l'.length := by rw [redrawList_length Fresh hl', List.length_set]; exact hm
          simp only [State.reveal, ht, List.getElem?_set_self hl, hc, and_self, if_true, List.set_set, rs]
        · have e : s.reveal a = (none, s) := by simp only [State.reveal, ht, hr, hc, if_false]
          rw [e]
          refine mean_congr _ fun s' hs' => ?_
          have e' : s'.reveal a = (none, s') := by
            rcases (redrawState_get Fresh hs' t.nonce).2.2.2 with ⟨r1, r', e1, e2, e3⟩ | ⟨e1, -⟩
            · rw [hr] at e1; cases e1
              obtain ⟨-, a2, a3⟩ := redrawIf_alike Fresh e3
              simp only [State.reveal, (redrawState_get Fresh hs' 0).1, ht, e2, a2, a3, hc, if_false]
            · rw [hr] at e1; cases e1
          rw [e']
end Step

/-- **Step 2.** -/
theorem defers : Defers := by
  intro H pk F last hlast p
  unfold val
  refine mean_lawWith_defer (redrawState Fresh) (Inv := fun _ => True) (fun x s _ => step_defer H pk F x s)
    (fun _ _ _ _ _ => trivial) p trivial ?_ _ ?_
  · simp only [redrawState, redrawList, PMF.pure_map, State.empty]
  · intro o t
    rw [mean_congr _ fun t' ht' => ?_, mean_const]
    obtain ⟨l', hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ht'
    exact hlast o t l' (redrawList_alike Fresh hl)

/-! ## Step 1: the cap -/

/-- Two hosts that agree on the states of an invariant with a budget of marked calls give one run. -/
theorem lawWith_congr_calls {Q σ α : Type} {R : Q → Type} {h h' : (x : Q) → σ → PMF (R x × σ)} {o : Q → Bool}
    {Inv : ℕ → σ → Prop} (e : ∀ x s n, (o x).toNat ≤ n → Inv n s → h x s = h' x s)
    (hi : ∀ x s n, (o x).toNat ≤ n → Inv n s → ∀ r ∈ (h x s).support, Inv (n - (o x).toNat) r.2)
    (p : Prog Q R α) {n : ℕ} (hp : p.Calls o n) {s : σ} (hs : Inv n s) : lawWith h p s = lawWith h' p s := by
  induction p generalizing n s with
  | ret a => rfl
  | draw q k ih =>
    show (q.bind fun b => lawWith h (k b) s) = q.bind fun b => lawWith h' (k b) s
    exact congrArg q.bind (funext fun b => ih b (hp b) hs)
  | ask x k ih =>
    show ((h x s).bind fun r => lawWith h (k r.1) r.2) = (h' x s).bind fun r => lawWith h' (k r.1) r.2
    rw [← e x s n hp.1 hs]
    exact bind_congr_support _ fun r hr => ih r.1 (hp.2 r.1) (hi x s n hp.1 hs r hr)

/-- Every nonce's newest attempt is below the count of attempts, and the count with the budget is at most `N`. -/
def Capped (N n : ℕ) (s : State) : Prop :=
  (∀ r ∈ s.nonces, ∀ j, r.last = some j → j < s.attempts.length) ∧ s.attempts.length + n ≤ N

theorem capped_step (H : Bytes → Out) (pk : PK) (ans : Ans) (N : ℕ) (x : Empty ⊕ Ask) (s : State) (n : ℕ)
    (hx : (Sum.elim (fun _ => false) Ask.isAttempt x).toNat ≤ n) (hs : Capped N n s) :
    ∀ r ∈ (host H pk ans x s).support, Capped N (n - (Sum.elim (fun _ => false) Ask.isAttempt x).toNat) r.2 := by
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce J X =>
    intro r hr
    rw [host_nonce, PMF.mem_support_map_iff] at hr
    obtain ⟨x, -, rfl⟩ := hr
    refine ⟨fun r' hr' j hj => ?_, by simpa [Ask.isAttempt] using hs.2⟩
    rcases List.mem_append.1 hr' with h | h
    · exact hs.1 r' h j hj
    · simp at h; subst h; simp at hj
  | attempt m P msg =>
    simp only [Sum.elim_inr, Ask.isAttempt, Bool.toNat_true] at hx ⊢
    intro r hr
    rw [host_attempt] at hr
    rcases e : s.nonces[m]? with _ | rec
    · rw [e] at hr; simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr
      refine ⟨hs.1, ?_⟩
      show s.attempts.length + (n - 1) ≤ N
      have := hs.2; omega
    · rw [e] at hr; dsimp only at hr
      split_ifs at hr
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr
        refine ⟨hs.1, ?_⟩
        show s.attempts.length + (n - 1) ≤ N
        have := hs.2; omega
      · obtain ⟨res, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        refine ⟨fun r' hr' j hj => ?_, ?_⟩
        · simp only [State.afterAttempt, List.length_append, List.length_singleton] at hr' ⊢
          obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hr'
          by_cases hi' : i = m
          · subst hi'
            simp only [List.getElem_set_self] at hri
            subst hri; simp at hj; omega
          · rw [List.getElem_set_ne (Ne.symm hi')] at hri
            have := hs.1 _ (List.getElem_mem _) j (hri ▸ hj)
            omega
        · simp only [State.afterAttempt, List.length_append, List.length_singleton]
          have := hs.2; omega
  | reveal a =>
    intro r hr
    rw [host_reveal, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    simp only [Sum.elim_inr, Ask.isAttempt, Bool.toNat_false, Nat.sub_zero]
    unfold State.reveal
    rcases s.attempts[a]? with _ | t
    · exact hs
    · dsimp only
      rcases e : s.nonces[t.nonce]? with _ | rec
      · exact hs
      · dsimp only
        by_cases hc : rec.spent = false ∧ rec.last = some a
        · rw [if_pos hc]
          dsimp only
          refine ⟨fun r' hr' j hj => ?_, hs.2⟩
          obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hr'
          by_cases hi' : i = t.nonce
          · subst hi'
            simp only [List.getElem_set_self] at hri
            subst hri
            exact hs.1 rec (List.mem_of_getElem? e) j hj
          · rw [List.getElem_set_ne (Ne.symm hi')] at hri
            exact hs.1 _ (List.getElem_mem _) j (hri ▸ hj)
        · rw [if_neg hc]; exact hs

theorem host_eager_capped (H : Bytes → Out) (pk : PK) (F : Body) (N : ℕ) (x : Empty ⊕ Ask) (s : State) (n : ℕ)
    (hx : (Sum.elim (fun _ => false) Ask.isAttempt x).toNat ≤ n) (hs : Capped N n s) :
    host H pk (eager N F) x s = host H pk (eagerAll F) x s := by
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce J X => rw [host_nonce, host_nonce]
  | attempt m P msg =>
    rw [host_attempt, host_attempt]
    rcases e : s.nonces[m]? with _ | rec
    · rfl
    · dsimp only
      split_ifs
      · rfl
      · refine congrArg (PMF.map _) (congrArg LowerBounds.Exact.law ?_)
        have hk : ∀ k, rec.last = some k → k < N := fun k hk => by
          have := hs.1 rec (List.mem_of_getElem? e) k hk
          simp only [Sum.elim_inr, Ask.isAttempt, Bool.toNat_true] at hx
          have := hs.2; omega
        unfold eager eagerAll refresh
        rcases hl : rec.last with _ | k
        · rfl
        · simp only [Option.elim_some, hk k hl, if_true, Option.isSome_some]
          rfl
  | reveal a => rw [host_reveal, host_reveal]

/-- **Step 1.** -/
theorem capAll : CapAll := by
  intro H pk F last N p hp
  unfold val
  rw [lawWith_congr_calls (o := Sum.elim (fun _ => false) Ask.isAttempt) (Inv := Capped N)
    (fun x s n hx hs => host_eager_capped H pk F N x s n hx hs) (fun x s n hx hs => capped_step H pk _ N x s n hx hs) p hp
    (s := State.empty) ⟨by simp [State.empty], by simp [State.empty]⟩]

end Nunatak
