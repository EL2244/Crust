import Nunatak.Proof.Detach.Opened
import Nunatak.Proof.Mask.Defer
/-! # Deferred hidden pieces on the cut state

The redraw draws afresh, with the same rounding, the hidden piece of every nonce that has had no attempt, and of the nonce
whose newest attempt is τ. Let one kernel read the piece where the other draws it afresh (`K2`), let both agree at every
other nonce (`K1`), and let attempt τ show nothing that depends on the piece (`K3`). Then a redraw followed by a step of
the first kernel has the law of a step of the second followed by a redraw, and the two give one mean to a test that reads
only the log and the flag (`defer_eq`). -/
noncomputable section
namespace Nunatak.Detach
open Classical Finset Function Common Cut
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- The nonces whose hidden piece the redraw draws afresh: those with no attempt yet, and the nonce whose newest attempt
is τ. -/
def Open (τ : ℕ) (r : NonceRec) : Prop := r.last = none ∨ r.last = some τ

/-- The redraw on the cut state. -/
def redrawSt (c : NonceRec → Prop) (s : St) : PMF St := (redrawList c s.nonces).map fun l => { s with nonces := l }

section Redraw
variable (c : NonceRec → Prop)

theorem redrawSt_get {s s' : St} (h : s' ∈ (redrawSt c s).support) (n : ℕ) :
    s'.attempts = s.attempts ∧ s'.log = s.log ∧ s'.stopped = s.stopped ∧
    ((∃ r r', s.nonces[n]? = some r ∧ s'.nonces[n]? = some r' ∧ r' ∈ (redrawIf c r).support) ∨
      (s.nonces[n]? = none ∧ s'.nonces[n]? = none)) := by
  obtain ⟨l', hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨rfl, rfl, rfl, redrawList_get c hl n⟩

theorem mean_redrawSt_split {s : St} {n : ℕ} {r : NonceRec} (hr : s.nonces[n]? = some r) {r0 : NonceRec}
    (h0 : ¬ c r0) (g : St → ℝ≥0∞) : mean (redrawSt c s) g =
      mean (redrawIf c r) fun r' => mean (redrawList c (s.nonces.set n r0)) fun l' => g { s with nonces := l'.set n r' } := by
  obtain ⟨hn, e⟩ := List.getElem?_eq_some_iff.1 hr
  rw [redrawSt, mean_map, redrawList_split c hn h0, mean_bind, e]
  simp only [mean_map]
end Redraw

theorem redrawn_same {J : Piece} {X : Piece → NoncePiece} {x : NoncePiece} (hx : x ∈ (redrawn J X).support) :
    redrawn J (update X J x) = redrawn J X := by
  have hz : (unif NoncePiece).toOuterMeasure {y | gOf (update X J y) = gOf X} ≠ 0 :=
    event_ne_zero_iff.2 ⟨X J, by simp, by simp⟩
  have := given_passes hz hx
  simp only [redrawn, update_idem, this]

/-- The step of an attempt on a nonce that is not spent, from a state whose nonces are `l'` with `r'` at place `n`. -/
theorem host_attempt_at (quiet : Bool) (mu : Bytes → Bytes) (k : Kern) (P : Piece → AttemptPiece) (msg : Bytes) {s : St}
    {n : ℕ} {r : NonceRec} (hr : s.nonces[n]? = some r) (hs : r.spent = false) {l' : List NonceRec}
    (hl : l'.length = s.nonces.length) {r' : NonceRec} (ha : r'.J = r.J ∧ r'.spent = r.spent ∧ r'.last = r.last) :
    Cut.host quiet mu k (.inr (.attempt n P msg)) { s with nonces := l'.set n r' } =
      (k s.attempts.length r.J r'.X r.last P msg (mu msg)).map fun g =>
        (some g.reply, ({ s with nonces := l' } : St).addAttempt n r msg g) := by
  have hn : n < l'.length := by rw [hl]; exact (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨J, X, sp, la⟩ := r
  obtain ⟨J', X', sp', la'⟩ := r'
  obtain ⟨e1, e2, e3⟩ := ha
  simp only at e1 e2 e3 hs
  subst e1 e2 e3 hs
  simp only [Cut.host, List.getElem?_set_self hn, Bool.false_eq_true, if_false]
  refine congrArg (PMF.map · _) (funext fun g => ?_)
  simp only [St.addAttempt, List.set_set]

/-- The core of the step on an attempt: a redraw of the nonce then the first kernel, against the second kernel then a
redraw of the nonce with its new newest attempt `j`. -/
theorem attempt_core {τ : ℕ} {k k' : Kern}
    (K1 : ∀ j J X p P msg mu, p ≠ τ → k j J X (some p) P msg mu = k' j J X (some p) P msg mu)
    (K2 : ∀ j J X prev P msg mu, (prev = none ∨ prev = some τ) →
      (redrawn J X).bind (fun x => k j J (update X J x) prev P msg mu) = k' j J X prev P msg mu)
    (K3 : ∀ J X (prev : Option ℕ) P msg mu, prev.elim True (· ≤ τ) →
      (k' τ J X prev P msg mu).bind (fun g => (redrawn J g.X).map fun x => { g with X := update g.X J x }) =
        k' τ J X prev P msg mu)
    (r : NonceRec) (j : ℕ) (hj : ∀ p, r.last = some p → p < j) (P : Piece → AttemptPiece) (msg mu : Bytes)
    (Φ : Gives → ℝ≥0∞) :
    mean (redrawIf (Open τ) r) (fun r' => mean (k j r.J r'.X r.last P msg mu) Φ) =
      mean (k' j r.J r.X r.last P msg mu) fun g =>
        mean (redrawIf (Open τ) { r with X := g.X, last := some j }) fun r2 => Φ { g with X := r2.X } := by
  have hR : (mean (k' j r.J r.X r.last P msg mu) fun g =>
      mean (redrawIf (Open τ) { r with X := g.X, last := some j }) fun r2 => Φ { g with X := r2.X }) =
      mean (k' j r.J r.X r.last P msg mu) Φ := by
    by_cases hjτ : j = τ
    · subst hjτ
      have ho : ∀ X : Piece → NoncePiece, Open j { r with X := X, last := some j } := fun X => Or.inr rfl
      simp only [redrawIf, ho, if_true, mean_map]
      have := K3 r.J r.X r.last P msg mu (by
        rcases hl : r.last with _ | p
        · trivial
        · exact Nat.le_of_lt (hj p hl))
      conv_rhs => rw [← this]
      rw [mean_bind]
      simp only [mean_map]
    · have ho : ∀ X : Piece → NoncePiece, ¬ Open τ { r with X := X, last := some j } := fun X => by
        simp [Open, hjτ]
      simp only [redrawIf_neg _ (ho _), mean_pure]
  rw [hR]
  by_cases ho : Open τ r
  · simp only [redrawIf, ho, if_true, mean_map]
    rw [← mean_bind, K2 j r.J r.X r.last P msg mu ho]
  · rw [redrawIf_neg _ ho, mean_pure]
    rcases hl : r.last with _ | p
    · exact absurd (Or.inl hl) ho
    · rw [K1 j r.J r.X p P msg mu fun e => ho (Or.inr (hl.trans (congrArg some e)))]

theorem redrawIf_spent (c : NonceRec → Prop) (hc : ∀ r : NonceRec, c { r with spent := true } ↔ c r) (r : NonceRec)
    (G : NonceRec → ℝ≥0∞) :
    mean (redrawIf c r) (fun r' => G { r' with spent := true }) = mean (redrawIf c { r with spent := true }) G := by
  by_cases h : c r
  · simp only [redrawIf, h, (hc r).2 h, if_true, mean_map]
  · simp only [redrawIf_neg c h, redrawIf_neg c (fun h' => h ((hc r).1 h')), mean_pure]

theorem step_defer {τ : ℕ} {mu : Bytes → Bytes} {k k' : Kern}
    (K1 : ∀ j J X p P msg mu, p ≠ τ → k j J X (some p) P msg mu = k' j J X (some p) P msg mu)
    (K2 : ∀ j J X prev P msg mu, (prev = none ∨ prev = some τ) →
      (redrawn J X).bind (fun x => k j J (update X J x) prev P msg mu) = k' j J X prev P msg mu)
    (K3 : ∀ J X (prev : Option ℕ) P msg mu, prev.elim True (· ≤ τ) →
      (k' τ J X prev P msg mu).bind (fun g => (redrawn J g.X).map fun x => { g with X := update g.X J x }) =
        k' τ J X prev P msg mu)
    (x : Empty ⊕ Ask) (s : St) (hw : s.Wf) :
    (redrawSt (Open τ) s).bind (Cut.host false mu k x) =
      (Cut.host false mu k' x s).bind fun r => (redrawSt (Open τ) r.2).map fun t => (r.1, t) := by
  refine ext_mean fun φ => ?_
  rw [mean_bind, mean_bind]
  simp only [mean_map]
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce J X =>
    simp only [Cut.host, mean_map]
    rw [redrawSt, mean_map]
    conv_rhs =>
      enter [2, x]
      rw [redrawSt, mean_map, St.addNonce, redrawList_append, mean_bind]
    conv_rhs => rw [mean_comm]
    refine congrArg _ (funext fun l' => ?_)
    have e (x x' : NoncePiece) : ({ (⟨J, update X J x, false, none⟩ : NonceRec) with X := update (update X J x) J x' } :
        NonceRec) = ⟨J, update X J x', false, none⟩ := by simp only [update_idem]
    simp only [redrawIf, Open, true_or, if_true, mean_map, e]
    exact (redrawn_bayes J X fun z => φ (z.1, { s with nonces := l' ++ [⟨J, update X J z.2, false, none⟩] })).symm
  | attempt n P msg =>
    rcases hr : s.nonces[n]? with _ | r
    · simp only [Cut.host, hr, mean_pure]
      refine mean_congr _ fun s' hs' => ?_
      rcases (redrawSt_get (Open τ) hs' n).2.2.2 with ⟨r1, r', e1, -, -⟩ | ⟨-, e2⟩
      · rw [hr] at e1; cases e1
      · simp only [Cut.host, e2, mean_pure]
    · by_cases hs : r.spent = true
      · simp only [Cut.host, hr, hs, if_true, mean_pure]
        refine mean_congr _ fun s' hs' => ?_
        rcases (redrawSt_get (Open τ) hs' n).2.2.2 with ⟨r1, r', e1, e2, e3⟩ | ⟨e1, -⟩
        · rw [hr] at e1; cases e1
          simp only [Cut.host, e2, (redrawIf_alike (Open τ) e3).2.1, hs, if_true, mean_pure]
        · rw [hr] at e1; cases e1
      · have hs' : r.spent = false := by simpa using hs
        set r0 : NonceRec := { r with last := some (τ + 1) } with hr0
        have h0 : ¬ Open τ r0 := by simp [Open, hr0]
        rw [mean_redrawSt_split (Open τ) hr h0]
        have hL : ∀ r' ∈ (redrawIf (Open τ) r).support,
            ∀ l' ∈ (redrawList (Open τ) (s.nonces.set n r0)).support,
            mean (Cut.host false mu k (.inr (.attempt n P msg)) { s with nonces := l'.set n r' }) φ =
              mean (k s.attempts.length r.J r'.X r.last P msg (mu msg)) fun g =>
                φ (some g.reply, ({ s with nonces := l' } : St).addAttempt n r msg g) := by
          intro r' hr' l' hl'
          rw [host_attempt_at false mu k P msg hr hs' (by rw [redrawList_length (Open τ) hl', List.length_set])
            (redrawIf_alike (Open τ) hr'), mean_map]
        rw [mean_congr _ fun r' hr' => mean_congr _ fun l' hl' => hL r' hr' l' hl']
        have hn : n < s.nonces.length := (List.getElem?_eq_some_iff.1 hr).1
        simp only [Cut.host, hr, hs', Bool.false_eq_true, if_false, mean_map]
        have hR (g : Gives) : mean (redrawSt (Open τ) (s.addAttempt n r msg g)) (fun t => φ (some g.reply, t)) =
            mean (redrawIf (Open τ) { r with X := g.X, last := some s.attempts.length }) fun r2 =>
              mean (redrawList (Open τ) (s.nonces.set n r0)) fun l' =>
                φ (some g.reply, ({ s with nonces := l' } : St).addAttempt n r msg { g with X := r2.X }) := by
          have e : (s.addAttempt n r msg g).nonces[n]? = some { r with X := g.X, last := some s.attempts.length } := by
            simp only [St.addAttempt, List.getElem?_set_self hn]
          rw [mean_redrawSt_split (Open τ) e h0]
          have e2 : (s.addAttempt n r msg g).nonces.set n r0 = s.nonces.set n r0 := by
            simp only [St.addAttempt, List.set_set]
          rw [e2]
          refine mean_congr _ fun r2 hr2 => mean_congr _ fun l' _ => ?_
          obtain ⟨a1, a2, a3⟩ := redrawIf_alike (Open τ) hr2
          obtain ⟨J2, X2, sp2, la2⟩ := r2
          simp only at a1 a2 a3
          subst a1 a2 a3
          simp only [St.addAttempt, List.set_set]
        simp only [hR]
        have hj : ∀ p, r.last = some p → p < s.attempts.length := fun p hp => by
          obtain ⟨t, ht, -⟩ := hw n r p hr hp
          exact (List.getElem?_eq_some_iff.1 ht).1
        calc _ = mean (redrawList (Open τ) (s.nonces.set n r0)) (fun l' =>
              mean (redrawIf (Open τ) r) fun r' => mean (k s.attempts.length r.J r'.X r.last P msg (mu msg)) fun g =>
                φ (some g.reply, ({ s with nonces := l' } : St).addAttempt n r msg g)) := mean_comm _ _ _
          _ = mean (redrawList (Open τ) (s.nonces.set n r0)) (fun l' =>
              mean (k' s.attempts.length r.J r.X r.last P msg (mu msg)) fun g =>
                mean (redrawIf (Open τ) { r with X := g.X, last := some s.attempts.length }) fun r2 =>
                  φ (some g.reply, ({ s with nonces := l' } : St).addAttempt n r msg { g with X := r2.X })) :=
              congrArg _ (funext fun l' => attempt_core K1 K2 K3 r _ hj P msg (mu msg)
                fun g => φ (some g.reply, ({ s with nonces := l' } : St).addAttempt n r msg g))
          _ = _ := by
              rw [mean_comm]
              refine congrArg _ (funext fun g => ?_)
              exact mean_comm _ _ _
  | reveal a =>
    rcases ht : s.attempts[a]? with _ | t
    · simp only [Cut.host, ht, mean_pure]
      refine mean_congr _ fun s' hs' => ?_
      simp only [Cut.host, (redrawSt_get (Open τ) hs' 0).1, ht, mean_pure]
    · rcases hr : s.nonces[t.nonce]? with _ | r
      · simp only [Cut.host, ht, hr, mean_pure]
        refine mean_congr _ fun s' hs' => ?_
        rcases (redrawSt_get (Open τ) hs' t.nonce).2.2.2 with ⟨r1, r', e1, -, -⟩ | ⟨-, e2⟩
        · rw [hr] at e1; cases e1
        · simp only [Cut.host, (redrawSt_get (Open τ) hs' 0).1, ht, e2, mean_pure]
      · by_cases hc : r.spent = false ∧ r.last = some a
        · have h0 : ¬ Open τ { r with last := some (τ + 1) } := by simp [Open]
          have hm : t.nonce < s.nonces.length := (List.getElem?_eq_some_iff.1 hr).1
          simp only [Cut.host, ht, hr, if_pos hc, Bool.false_and, Bool.false_eq_true, if_false, mean_pure]
          rw [mean_redrawSt_split (Open τ) hr h0]
          have e2 : (s.reveal t r).nonces[t.nonce]? = some { r with spent := true } := by
            simp only [St.reveal, List.getElem?_set_self hm]
          rw [mean_redrawSt_split (Open τ) e2 h0]
          have e3 : (s.reveal t r).nonces.set t.nonce { r with last := some (τ + 1) } =
              s.nonces.set t.nonce { r with last := some (τ + 1) } := by simp only [St.reveal, List.set_set]
          rw [e3, ← redrawIf_spent (Open τ) (fun r => Iff.rfl) r]
          refine mean_congr _ fun r' hr' => mean_congr _ fun l' hl' => ?_
          have hl : t.nonce < l'.length := by rw [redrawList_length (Open τ) hl', List.length_set]; exact hm
          obtain ⟨a1, a2, a3⟩ := redrawIf_alike (Open τ) hr'
          have hc' : r'.spent = false ∧ r'.last = some a := by rw [a2, a3]; exact hc
          simp only [Cut.host, ht, List.getElem?_set_self hl, if_pos hc', Bool.false_and, Bool.false_eq_true, if_false,
            mean_pure, St.reveal, List.set_set]
        · simp only [Cut.host, ht, hr, if_neg hc, mean_pure]
          refine mean_congr _ fun s' hs' => ?_
          rcases (redrawSt_get (Open τ) hs' t.nonce).2.2.2 with ⟨r1, r', e1, e2, e3⟩ | ⟨e1, -⟩
          · rw [hr] at e1; cases e1
            obtain ⟨-, a2, a3⟩ := redrawIf_alike (Open τ) e3
            have hc' : ¬ (r'.spent = false ∧ r'.last = some a) := by rw [a2, a3]; exact hc
            simp only [Cut.host, (redrawSt_get (Open τ) hs' 0).1, ht, e2, if_neg hc', mean_pure]
          · rw [hr] at e1; cases e1

/-- **Deferred hidden pieces.** Under `K1` to `K3`, the two kernels give one mean to a test that reads only the log and the
flag at the end. -/
theorem defer_eq {τ : ℕ} (mu : Bytes → Bytes) {k k' : Kern}
    (K1 : ∀ j J X p P msg mu, p ≠ τ → k j J X (some p) P msg mu = k' j J X (some p) P msg mu)
    (K2 : ∀ j J X prev P msg mu, (prev = none ∨ prev = some τ) →
      (redrawn J X).bind (fun x => k j J (update X J x) prev P msg mu) = k' j J X prev P msg mu)
    (K3 : ∀ J X (prev : Option ℕ) P msg mu, prev.elim True (· ≤ τ) →
      (k' τ J X prev P msg mu).bind (fun g => (redrawn J g.X).map fun x => { g with X := update g.X J x }) =
        k' τ J X prev P msg mu)
    (f : Bytes × Sig → Log → Bool → ℝ≥0∞) (p : Run) :
    mean (lawWith (Cut.host false mu k) p St.empty) (fun r => f r.1 r.2.log r.2.stopped) =
      mean (lawWith (Cut.host false mu k') p St.empty) (fun r => f r.1 r.2.log r.2.stopped) := by
  refine mean_lawWith_defer (redrawSt (Open τ)) (Inv := St.Wf) (fun x s hw => step_defer K1 K2 K3 x s hw)
    (fun x s hw r hr => host_wf hw r hr) p wf_empty ?_ _ ?_
  · simp only [redrawSt, redrawList, PMF.pure_map, St.empty]
  · intro o t
    rw [mean_congr _ fun t' ht' => ?_, mean_const]
    obtain ⟨-, e1, e2, -⟩ := redrawSt_get (Open τ) ht' 0
    simp only [e1, e2]
end Nunatak.Detach
