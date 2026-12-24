import Nunatak.Proof.Protocol.Hosts
import Nunatak.Proof.Protocol.Bound
import Nunatak.Proof.Runs
/-! # The hidden attempt piece drawn when the attempt is prepared

`hostP` draws the hidden piece of each attempt when the attempt is prepared, and the online game reads it when it answers
that attempt. `hostO` draws it when the online game answers. An attempt is answered at most once, and its piece is read
nowhere else, so the two give one mean to every test that ignores the drawn pieces (`hostP_mean`). The proof redraws the
piece of every attempt that has not started (`Runs.lawWith_defer`). -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open LowerBounds.Exact (law)
open scoped ENNReal

/-! ## Redrawing some entries of a list -/

section Redraw
variable (S : ℕ → Prop)

/-- Draws afresh the entries of the list whose index, counted from `i`, meets `S`. -/
def redrawFrom : ℕ → List AttemptPiece → PMF (List AttemptPiece)
  | _, [] => PMF.pure []
  | i, x :: l => (if S i then unif AttemptPiece else PMF.pure x).bind fun y => (redrawFrom (i + 1) l).map (y :: ·)

theorem redrawFrom_nil (i : ℕ) : redrawFrom S i [] = PMF.pure [] := rfl
theorem redrawFrom_cons (i : ℕ) (x : AttemptPiece) (l : List AttemptPiece) :
    redrawFrom S i (x :: l) =
      (if S i then unif AttemptPiece else PMF.pure x).bind fun y => (redrawFrom S (i + 1) l).map (y :: ·) := rfl

theorem redrawFrom_congr {S S' : ℕ → Prop} (i : ℕ) (l : List AttemptPiece) (h : ∀ k, i ≤ k → (S k ↔ S' k)) :
    redrawFrom S i l = redrawFrom S' i l := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    rw [redrawFrom_cons, redrawFrom_cons, ih (i + 1) fun k hk => h k (by omega)]
    by_cases e : S i
    · rw [if_pos e, if_pos ((h i le_rfl).1 e)]
    · rw [if_neg e, if_neg fun e' => e ((h i le_rfl).2 e')]

theorem redrawFrom_append (i : ℕ) (l : List AttemptPiece) (p : AttemptPiece) :
    redrawFrom S i (l ++ [p]) =
      (redrawFrom S i l).bind fun l' => (if S (i + l.length) then unif AttemptPiece else PMF.pure p).map (l' ++ [·]) := by
  induction l generalizing i with
  | nil =>
    simp only [List.nil_append, redrawFrom_cons, redrawFrom_nil, PMF.pure_map, List.length_nil, add_zero, PMF.pure_bind,
      List.nil_append]
    rfl
  | cons x l ih =>
    rw [List.cons_append, redrawFrom_cons, redrawFrom_cons, PMF.bind_bind]
    refine congrArg _ (funext fun y => ?_)
    rw [ih, PMF.map_bind, PMF.bind_map]
    simp only [List.length_cons, show i + 1 + l.length = i + (l.length + 1) by omega, PMF.map_comp]
    rfl

theorem redrawFrom_length {i : ℕ} {l l' : List AttemptPiece} (h : l' ∈ (redrawFrom S i l).support) :
    l'.length = l.length := by
  induction l generalizing i l' with
  | nil => simpa [redrawFrom_nil] using h
  | cons x l ih =>
    rw [redrawFrom_cons, PMF.mem_support_bind_iff] at h
    obtain ⟨y, -, hy⟩ := h
    obtain ⟨l2, h2, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    simp [ih h2]

theorem redrawFrom_get {i : ℕ} {l l' : List AttemptPiece} (h : l' ∈ (redrawFrom S i l).support) (k : ℕ)
    (hk : ¬ S (i + k)) : l'[k]? = l[k]? := by
  induction l generalizing i l' k with
  | nil => simp_all [redrawFrom_nil]
  | cons x l ih =>
    rw [redrawFrom_cons, PMF.mem_support_bind_iff] at h
    obtain ⟨y, hy0, hy⟩ := h
    obtain ⟨l2, h2, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    cases k with
    | zero =>
      rw [add_zero] at hk
      rw [if_neg hk, PMF.support_pure, Set.mem_singleton_iff] at hy0
      simp [hy0]
    | succ k =>
      simp only [List.getElem?_cons_succ]
      exact ih h2 k (by rwa [show i + 1 + k = i + (k + 1) by omega])

/-- Splitting off a redrawn entry: the entry is uniform, and the rest is redrawn around it. -/
theorem redrawFrom_split (i k : ℕ) (l : List AttemptPiece) (hk : k < l.length) (hS : S (i + k)) :
    redrawFrom S i l = (unif AttemptPiece).bind fun p => redrawFrom (fun m => S m ∧ m ≠ i + k) i (l.set k p) := by
  induction l generalizing i k with
  | nil => simp at hk
  | cons x l ih =>
    cases k with
    | zero =>
      rw [add_zero] at hS
      simp only [List.set_cons_zero, redrawFrom_cons, if_pos hS, add_zero]
      refine congrArg _ (funext fun p => ?_)
      rw [if_neg (fun h => h.2 rfl), PMF.pure_bind]
      rw [redrawFrom_congr (i := i + 1) (S := fun m => S m ∧ m ≠ i) (S' := S) l fun m hm => ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩]
    | succ k =>
      simp only [List.length_cons] at hk
      rw [show i + (k + 1) = i + 1 + k by omega] at hS ⊢
      simp only [List.set_cons_succ, redrawFrom_cons]
      rw [PMF.bind_comm]
      by_cases e : S i
      · rw [if_pos e, if_pos ⟨e, by omega⟩]
        refine congrArg _ (funext fun y => ?_)
        rw [ih (i + 1) k (by omega) hS, PMF.map_bind]
      · rw [if_neg e, if_neg fun h => e h.1, PMF.pure_bind, PMF.pure_bind, ih (i + 1) k (by omega) hS, PMF.map_bind]
end Redraw

/-! ## The online game under two ways of answering an attempt -/

section Online
variable (H : Bytes → Out) (E : Rho → Mat) (a : Rho × Mat) (s : Pair)

/-- A program of the world runs under any host of the online game with the host's state unchanged. -/
theorem serve_liftP {β σ : Type} (p : (PW H E).Prog β)
    (h : (x : Empty ⊕ Nunatak.Ask) → σ → (PW H E).Prog (Two (fun _ : Empty => Unit) Nunatak.Ask.Reply x × σ)) (t : σ) :
    (lift (PW H E) p).serve h t = (·, t) <$> p := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b)
  | ask y k ih => exact y.elim

/-- A program that starts no attempt runs alike whatever answers attempts. -/
theorem serve_indep {β : Type} (q : Online (PW H E) β) (hq : q.Calls (startsAttempt (W := PW H E)) 0)
    (ans ans' : Nunatak.Answer Empty fun _ => Unit) (t : Nunatak.State) :
    q.serve (onlineHost H E a s ans) t = q.serve (onlineHost H E a s ans') t := by
  induction q generalizing t with
  | ret b => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b (hq b) t)
  | ask y k ih =>
    obtain ⟨h0, hk⟩ := hq
    rcases y with e | y
    · exact e.elim
    cases y with
    | nonce J X =>
      have e : onlineHost H E a s ans (.inr (.nonce J X)) t = onlineHost H E a s ans' (.inr (.nonce J X)) t := rfl
      show Prog.bind _ _ = Prog.bind _ _
      rw [e]; exact congrArg _ (funext fun r => ih r.1 (by simpa using hk r.1) r.2)
    | attempt n P msg => exact absurd h0 (by simp [startsAttempt, Nunatak.Ask.isAttempt])
    | reveal j =>
      have e : onlineHost H E a s ans (.inr (.reveal j)) t = onlineHost H E a s ans' (.inr (.reveal j)) t := rfl
      show Prog.bind _ _ = Prog.bind _ _
      rw [e]; exact congrArg _ (funext fun r => ih r.1 (by simpa using hk r.1) r.2)

theorem law_mix_inner {β γ δ : Type} (d : LowerBounds.Exact.Plain β) (g : AttemptPiece → β → LowerBounds.Exact.Plain γ)
    (k : γ → LowerBounds.Exact.Plain δ) :
    law (d >>= fun mu => (sample (unif AttemptPiece) >>= fun p => g p mu) >>= k) =
      (unif AttemptPiece).bind fun p => law (d >>= fun mu => g p mu >>= k) := by
  rw [LowerBounds.Exact.law_bind]
  have e : ∀ mu, law ((sample (unif AttemptPiece) >>= fun p => g p mu) >>= k) =
      (unif AttemptPiece).bind fun p => law (g p mu >>= k) := fun mu => by
    rw [LowerBounds.Exact.prog_bind_assoc, LowerBounds.Exact.law_sample_bind]
  simp only [e]
  rw [PMF.bind_comm]
  exact congrArg _ (funext fun p => (LowerBounds.Exact.law_bind _ _).symm)

/-- The true answer to an attempt is the answer with a uniform piece. -/
theorem law_attempt_mix (n : ℕ) (P : Piece → AttemptPiece) (msg : Bytes) (t : Nunatak.State) :
    law (onlineHost H E a s (trueAnswer (PW H E) a.2 s) (.inr (.attempt n P msg)) t) =
      (unif AttemptPiece).bind fun p => law (onlineHost H E a s (answerWith H E a s p) (.inr (.attempt n P msg)) t) := by
  simp only [onlineHost, Nunatak.parties]
  rcases h : t.nonces[n]? with _ | r
  · simp
  · by_cases e : r.spent = true
    · simp [e]
    · simp only [e, if_false, Bool.false_eq_true]
      have e2 : ∀ mu, trueAnswer (PW H E) a.2 s t.attempts.length r.J r.X r.last P msg mu =
          sample (unif AttemptPiece) >>= fun p => answerWith H E a s p t.attempts.length r.J r.X r.last P msg mu :=
        fun _ => rfl
      simp only [e2]
      exact law_mix_inner _ _ _
end Online

/-! ## Leaves of programs and of their runs -/

section Leaves
variable {Q α β σ : Type} {R : Q → Type}

theorem leaves_pure' {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h

theorem leaves_bind' {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact fun b => ih b
  | ask x k ih => exact fun v => ih v

theorem leaves_map' {P : β → Prop} (p : Prog Q R α) {f : α → β} (h : Leaves (fun a => P (f a)) p) :
    Leaves P (f <$> p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)

theorem leaves_serve' {Q' : Type} {R' : Q' → Type} {P : α → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (p : Prog Q R α) (hp : Leaves P p) (t : σ) : Leaves (fun r => P r.1) (p.serve h t) := by
  induction p generalizing t with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b (hp b) t
  | ask x k ih => exact leaves_bind' _ fun r => ih r.1 (hp r.1) r.2

/-- A result of a program of this world meets what all its leaves meet. -/
theorem law_leaves {P : α → Prop} (p : LowerBounds.Exact.Plain α) (hp : Leaves P p) : ∀ a ∈ (law p).support, P a := by
  induction p with
  | ret b => intro a ha; simp only [LowerBounds.Exact.law_ret, PMF.support_pure, Set.mem_singleton_iff] at ha; exact ha ▸ hp
  | draw q k ih =>
    intro a ha
    rw [LowerBounds.Exact.law_draw, PMF.mem_support_bind_iff] at ha
    obtain ⟨b, -, hb⟩ := ha
    exact ih b (hp b) a hb
  | ask y k ih => exact y.elim
end Leaves

/-! ## The simulator's attempts start once -/

section Started
variable {M : EtaMac} (c : Corruption)

/-- An attempt that has started in the online game has taken its message at the step that started it: step 1 if the second
signer is corrupt, and step 2 otherwise. -/
def Started2 (z : SimState M) : Prop :=
  ∀ j, z.started j ≠ none → ∃ t n, z.st.find j = some (t, n) ∧ (if c.At n.roles 2 then t.message 0 else t.message 1) ≠ none

theorem find_put {st : State M} {j : ℕ} {t : AttemptRec M} {n : NonceRec} (hf : st.find j = some (t, n))
    (t' : AttemptRec M) (ht : t'.nonce = t.nonce) (n' : NonceRec) (more : Log) (j' : ℕ) :
    (st.put j t' n' more).find j' =
      if j' = j then some (t', n') else (st.find j').map fun p => (p.1, if p.1.nonce = t.nonce then n' else p.2) := by
  simp only [State.find, State.put, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hf ⊢
  obtain ⟨t0, h0, n0, h1, e⟩ := hf
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hj : j < st.attempts.length := (List.getElem?_eq_some_iff.1 h0).1
  have hn : t0.nonce < st.nonces.length := (List.getElem?_eq_some_iff.1 h1).1
  by_cases e : j' = j
  · subst e
    simp [List.getElem?_set_self hj, ht, List.getElem?_set_self hn]
  · rw [if_neg e, List.getElem?_set_ne (Ne.symm e)]
    rcases h2 : st.attempts[j']? with _ | t2
    · simp
    · simp only [Option.bind_some]
      by_cases e2 : t2.nonce = t0.nonce
      · simp [e2, ht, List.getElem?_set_self hn, h1]
      · rw [ht, List.getElem?_set_ne (Ne.symm e2)]
        rcases st.nonces[t2.nonce]? with _ | x <;> simp [e2]
end Started

section Started
variable {M : EtaMac} (c : Corruption)

theorem started2_of_find {z : SimState M} (h : Started2 c z) (z' : SimState M)
    (hs : ∀ k, z'.started k ≠ none → z.started k ≠ none)
    (hfind : ∀ k t n, z.st.find k = some (t, n) → z'.st.find k = some (t, n)) : Started2 c z' := by
  intro k hk
  obtain ⟨t, n, hf, hm⟩ := h k (hs k hk)
  exact ⟨t, n, hfind k t n hf, hm⟩

theorem started2_put {z : SimState M} (h : Started2 c z) {j : ℕ} {t : AttemptRec M} {n : NonceRec}
    (hf : z.st.find j = some (t, n)) (t' : AttemptRec M) (ht : t'.nonce = t.nonce)
    (hm : ∀ i, t.message i ≠ none → t'.message i ≠ none) (n' : NonceRec) (hr : n'.roles = n.roles) (more : Log)
    (started' : ℕ → Option (ℕ × Vec 6 (ZMod 16) × Vec 6 Fq)) (opening' : ℕ → Option (Vec 5 Fq × Option Rel))
    (count' : ℕ)
    (hs : ∀ k, started' k ≠ none →
      z.started k ≠ none ∨ (k = j ∧ (if c.At n.roles 2 then t'.message 0 else t'.message 1) ≠ none)) :
    Started2 c ⟨z.st.put j t' n' more, started', opening', count'⟩ := by
  intro k hk
  show ∃ t2 n2, (z.st.put j t' n' more).find k = some (t2, n2) ∧ _
  rw [find_put hf t' ht n' more k]
  rcases hs k hk with h0 | ⟨rfl, hmsg⟩
  · obtain ⟨t2, n2, hf2, hm2⟩ := h k h0
    by_cases e : k = j
    · subst e
      rw [hf] at hf2
      simp only [Option.some.injEq, Prod.mk.injEq] at hf2
      obtain ⟨rfl, rfl⟩ := hf2
      refine ⟨t', n', if_pos rfl, ?_⟩
      rw [hr]
      split_ifs at hm2 ⊢
      · exact hm 0 hm2
      · exact hm 1 hm2
    · rw [if_neg e, hf2]
      by_cases e2 : t2.nonce = t.nonce
      · have : n2 = n := by
          simp only [State.find, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hf hf2
          obtain ⟨_, h0, _, h1, e1⟩ := hf
          obtain ⟨_, h0', _, h1', e1'⟩ := hf2
          simp only [Prod.mk.injEq] at e1 e1'
          obtain ⟨rfl, rfl⟩ := e1
          obtain ⟨rfl, rfl⟩ := e1'
          rw [e2, h1] at h1'
          exact (Option.some.inj h1').symm
        subst this
        refine ⟨t2, n', by simp [e2], ?_⟩
        rwa [hr]
      · exact ⟨t2, n2, by simp [e2], hm2⟩
  · exact ⟨t', n', if_pos rfl, by rwa [hr]⟩

theorem find_nonces_append {st : State M} {k : ℕ} {t : AttemptRec M} {n : NonceRec} (hf : st.find k = some (t, n))
    (l : List NonceRec) : ({ st with nonces := st.nonces ++ l } : State M).find k = some (t, n) := by
  simp only [State.find, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hf ⊢
  obtain ⟨t0, h0, n0, h1, e⟩ := hf
  exact ⟨t0, h0, n0, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1, h1], e⟩

theorem find_attempts_append {st : State M} {k : ℕ} {t : AttemptRec M} {n : NonceRec} (hf : st.find k = some (t, n))
    (l : List (AttemptRec M)) : ({ st with attempts := st.attempts ++ l } : State M).find k = some (t, n) := by
  simp only [State.find, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hf ⊢
  obtain ⟨t0, h0, n0, h1, e⟩ := hf
  exact ⟨t0, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h0).1, h0], n0, h1, e⟩

theorem msg_update (m : Signer → Option Bytes) (k : Signer) (v : Bytes) :
    ∀ i, m i ≠ none → (update m k (some v)) i ≠ none := by
  intro i hi
  by_cases e : i = k
  · subst e; simp
  · rwa [update_of_ne e]

theorem hs_keep (st : ℕ → Option (ℕ × Vec 6 (ZMod 16) × Vec 6 Fq)) (P : ℕ → Prop) :
    ∀ k, st k ≠ none → st k ≠ none ∨ P k := fun _ h => Or.inl h

theorem hs_update (st : ℕ → Option (ℕ × Vec 6 (ZMod 16) × Vec 6 Fq)) (j : ℕ) (v : ℕ × Vec 6 (ZMod 16) × Vec 6 Fq)
    (q : Prop) (hq : q) : ∀ k, update st j (some v) k ≠ none → st k ≠ none ∨ (k = j ∧ q) := by
  intro k hk
  by_cases e : k = j
  · exact Or.inr ⟨e, hq⟩
  · rw [update_of_ne e] at hk; exact Or.inl hk

theorem length_put (st : State M) (j : ℕ) (t : AttemptRec M) (n : NonceRec) (more : Log) :
    (st.put j t n more).attempts.length = st.attempts.length := by simp [State.put]

/-- An abort changes no attempt. -/
theorem abort_length (st : State M) (c : Corruption) (roles : Roles) (i : Signer) :
    (st.abort c roles i).attempts.length = st.attempts.length := by
  unfold State.abort; split <;> rfl

/-- Ending a session changes the marks of nonces alone, so every attempt that has started keeps its message. -/
theorem started2_endSession {z : SimState M} (h : Started2 c z) (p : Party) :
    Started2 c { z with st := z.st.endSession p } := by
  intro k hk
  obtain ⟨t, n, hf, hm⟩ := h k hk
  refine ⟨t, n.endBy p, ?_, hm⟩
  simp only [State.find, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hf
  obtain ⟨t0, h0, n0, h1, e⟩ := hf
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  show (z.st.attempts[k]?).bind (fun t => ((z.st.nonces.map (·.endBy p))[t.nonce]?).map (t, ·)) = some (t0, n0.endBy p)
  rw [h0, Option.bind_some, List.getElem?_map, h1]
  rfl

theorem started2_abort {z : SimState M} (h : Started2 c z) (roles : Roles) (i : Signer) :
    Started2 c { z with st := z.st.abort c roles i } := by
  unfold State.abort
  split
  · exact h
  · exact started2_endSession c h _

theorem started2_abort_mk {st : State M} {started : ℕ → Option (ℕ × Vec 6 (ZMod 16) × Vec 6 Fq)}
    {opening : ℕ → Option (Vec 5 Fq × Option Rel)} {count : ℕ} (h : Started2 c ⟨st, started, opening, count⟩)
    (roles : Roles) (i : Signer) : Started2 c ⟨st.abort c roles i, started, opening, count⟩ :=
  started2_abort c h roles i
end Started

section Started
variable {M : EtaMac} (c : Corruption)
/-- A step that changes one attempt and its nonce and then aborts, as a failed step 2 does. -/
theorem started2_put_abort {z : SimState M} (h : Started2 c z) {j : ℕ} {t : AttemptRec M} {n : NonceRec}
    (hf : z.st.find j = some (t, n)) (t' : AttemptRec M) (ht : t'.nonce = t.nonce)
    (hm : ∀ i, t.message i ≠ none → t'.message i ≠ none) (n' : NonceRec) (hr : n'.roles = n.roles) (roles : Roles)
    (i : Signer) : Started2 c { z with st := (z.st.put j t' n' []).abort c roles i } :=
  started2_abort_mk c (started2_put c h hf t' ht hm n' hr [] z.started z.opening z.count (hs_keep _ _)) roles i
end Started

section Sim
variable (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair)
  (named : Party → ModPair)

theorem sim_leaves (x : Empty ⊕ Ask M) (z : SimState M) (h : Started2 c z) :
    Leaves (fun r => Started2 c r.2 ∧
      (r.2.st.attempts.length = z.st.attempts.length ∨ r.2.st.attempts.length = z.st.attempts.length + 1))
      (simulator (PW H E) c a (image a.2 s) named x z) := by
  rcases x with y | x
  · exact y.elim
  cases x <;> simp only [simulator]
  all_goals repeat' (first
    | split
    | refine leaves_bind' _ fun _ => ?_
    | refine leaves_map' _ ?_
    | refine leaves_pure' ?_)
  all_goals dsimp only
  all_goals (refine ⟨?_, ?_⟩
             · first
                | exact h
                | exact started2_of_find c h _ (fun k hk => hk) (fun k t n hf => hf)
                | exact started2_of_find c h _ (fun k hk => hk) (fun k t n hf => find_nonces_append hf _)
                | exact started2_of_find c h _ (fun k hk => hk) (fun k t n hf => find_attempts_append hf _)
                | exact started2_abort c h _ _
                | exact started2_endSession c h _
                | (refine started2_put_abort c h (by assumption) _ ?_ ?_ _ ?_ _ _
                   · rfl
                   · exact msg_update _ _ _
                   · rfl)
                | (refine started2_put c h (by assumption) _ ?_ ?_ _ ?_ _ _ _ _ ?_
                   · rfl
                   · first | exact fun _ h => h | exact msg_update _ _ _
                   · rfl
                   · first
                      | exact hs_keep _ _
                      | exact hs_update _ _ _ _ (by rw [if_pos (by assumption)]; simp)
                      | exact hs_update _ _ _ _ (by rw [if_neg (by tauto)]; simp))
             · first
                | exact Or.inl rfl
                | exact Or.inl (length_put _ _ _ _ _)
                | exact Or.inl (abort_length _ _ _ _)
                | exact Or.inl ((abort_length _ _ _ _).trans (length_put _ _ _ _ _))
                | (right; simp))
end Sim

/-! ## The redraw of the pieces of attempts that have not started -/

section Defer
variable (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair)
  (named : Party → ModPair)

/-- The state of `hostP`. -/
abbrev PState (M : EtaMac) := (SimState M × Nunatak.State) × List AttemptPiece

/-- The attempts that have not started in the online game. -/
def FreshP (u : PState M) (j : ℕ) : Prop := u.1.1.started j = none

/-- The redraw of the drawn pieces of the attempts that have not started. -/
def redrawP (u : PState M) : PMF (PState M) := (redrawFrom (FreshP u) 0 u.2).map fun l => (u.1, l)

/-- The attempt whose drawn piece a step reads. -/
def pickIdx : Empty ⊕ Ask M → Option ℕ
  | .inr (.step1 j _) => some j
  | .inr (.step2 j _ _) => some j
  | _ => none

/-- The hidden attempt piece of the newest attempt of the online game, if a step started one. -/
def usedPiece (t t' : Nunatak.State) : Option AttemptPiece :=
  (t'.attempts[t.attempts.length]?).bind fun r => (t'.nonces[r.nonce]?).map fun n => r.P n.J

/-- After a step, the drawn piece of the attempt that started is the one that the online game used. -/
def sync (x : Empty ⊕ Ask M) (t t' : Nunatak.State) (l : List AttemptPiece) : List AttemptPiece :=
  match pickIdx x, usedPiece t t' with
  | some j, some p => l.set j p
  | _, _ => l

/-- `hostO` on the state of `hostP`: a new attempt gets a drawn piece, and an attempt that starts keeps the piece that the
online game used. -/
def hostL (x : Empty ⊕ Ask M) (u : PState M) : PMF (PReply M x × PState M) :=
  (hostO H E c a s named x u.1).bind fun r =>
    (grow u.1.1 r.2.1 u.2).map fun l => (r.1, (r.2.1, r.2.2), sync x u.1.2 r.2.2 l)

/-- The invariant: one drawn piece for each attempt of the simulator, and started attempts have taken their message. -/
def InvP (u : PState M) : Prop := u.2.length = u.1.1.st.attempts.length ∧ Started2 c u.1.1

variable {H E c a s named}

theorem hostL_abs (x : Empty ⊕ Ask M) (u : PState M) :
    (hostL H E c a s named x u).map (fun r => (r.1, r.2.1)) = hostO H E c a s named x u.1 := by
  rw [hostL, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (hostO H E c a s named x u.1)]
  refine congrArg _ (funext fun r => ?_)
  rw [PMF.map_comp]
  show PMF.map (fun _ => r) _ = _
  exact PMF.map_const _ _

theorem fresh_len {u : PState M} (hu : InvP c u) : FreshP u u.2.length := by
  by_contra e
  obtain ⟨t, n, hf, -⟩ := hu.2 _ e
  simp only [State.find, Option.bind_eq_some_iff] at hf
  obtain ⟨t0, h0, -⟩ := hf
  have := (List.getElem?_eq_some_iff.1 h0).1
  rw [hu.1] at this
  exact lt_irrefl _ this

theorem grow_redraw {u : PState M} (hu : InvP c u) (z' : SimState M) {β : Type} (f : List AttemptPiece → β) :
    (redrawFrom (FreshP u) 0 u.2).bind (fun l' => (grow u.1.1 z' l').map f) =
      (grow u.1.1 z' u.2).bind fun l2 => (redrawFrom (FreshP u) 0 l2).map f := by
  by_cases g : u.1.1.st.attempts.length < z'.st.attempts.length
  · simp only [grow, if_pos g, PMF.bind_map, PMF.map_comp]
    have e : ∀ p, redrawFrom (FreshP u) 0 (u.2 ++ [p]) =
        (redrawFrom (FreshP u) 0 u.2).bind fun l' => (unif AttemptPiece).map (l' ++ [·]) := fun p => by
      rw [redrawFrom_append, zero_add, if_pos (fresh_len hu)]
    simp only [Function.comp_def, e, PMF.map_bind, PMF.map_comp]
    rw [PMF.bind_const]
  · simp only [grow, if_neg g, PMF.pure_bind, PMF.pure_map]
    rfl

theorem hc_none (x : Empty ⊕ Ask M) (u : PState M) (hu : InvP c u)
    (hA : ∀ l, hostP H E c a s named x (u.1, l) =
      (hostO H E c a s named x u.1).bind fun r => (grow u.1.1 r.2.1 l).map fun l2 => (r.1, (r.2.1, r.2.2), l2))
    (hB : ∀ r ∈ (hostO H E c a s named x u.1).support,
      r.2.1.started = u.1.1.started ∧ ∀ l, sync x u.1.2 r.2.2 l = l) :
    (redrawP u).bind (hostP H E c a s named x) =
      (hostL H E c a s named x u).bind fun r => (redrawP r.2).map fun t => (r.1, t) := by
  rw [redrawP, PMF.bind_map]
  simp only [Function.comp_def, hA]
  rw [PMF.bind_comm, hostL, PMF.bind_bind]
  refine bind_congr_support _ fun r hr => ?_
  obtain ⟨h1, h2⟩ := hB r hr
  rw [grow_redraw hu, PMF.bind_map]
  refine congrArg _ (funext fun l2 => ?_)
  simp only [Function.comp_def, h2, redrawP, PMF.map_comp]
  have : FreshP ((r.2.1, r.2.2), l2) = FreshP u := funext fun j => by simp [FreshP, h1]
  rw [this]
end Defer

section Defer
variable {H : Bytes → Out} {E : Rho → Mat} {M : EtaMac} {c : Corruption} {a : Rho × Mat} {s : Pair}
  {named : Party → ModPair}

theorem grow_same_len {z z' : SimState M} (h : z'.st.attempts.length = z.st.attempts.length) (l : List AttemptPiece) :
    grow z z' l = PMF.pure l := by
  rw [grow, if_neg (by omega)]

theorem hc_call (x : Empty ⊕ Ask M) (u : PState M) (j : ℕ) (hx : pickIdx x = some j)
    (hS : u.1.1.started j = none) (hj : j < u.2.length) (D : AttemptPiece → PMF (PReply M x × SimState M × Nunatak.State))
    (hA : ∀ l, hostP H E c a s named x (u.1, l) =
      (D (l.getD j default)).bind fun r => (grow u.1.1 r.2.1 l).map fun l2 => (r.1, (r.2.1, r.2.2), l2))
    (hO : hostO H E c a s named x u.1 = (unif AttemptPiece).bind D)
    (hC : ∀ p, ∀ r ∈ (D p).support, (∀ m, r.2.1.started m = none ↔ (u.1.1.started m = none ∧ m ≠ j)) ∧
      usedPiece u.1.2 r.2.2 = some p ∧ r.2.1.st.attempts.length = u.1.1.st.attempts.length) :
    (redrawP u).bind (hostP H E c a s named x) =
      (hostL H E c a s named x u).bind fun r => (redrawP r.2).map fun t => (r.1, t) := by
  have hF : FreshP u (0 + j) := by simpa [FreshP] using hS
  rw [redrawP, PMF.bind_map, redrawFrom_split _ 0 j u.2 hj hF, PMF.bind_bind, hostL, hO, PMF.bind_bind, PMF.bind_bind]
  refine congrArg _ (funext fun p => ?_)
  simp only [Function.comp_def, hA]
  have e1 : ∀ l' ∈ (redrawFrom (fun m => FreshP u m ∧ m ≠ 0 + j) 0 (u.2.set j p)).support, l'.getD j default = p := by
    intro l' hl'
    have := redrawFrom_get _ hl' j (by simp)
    rw [List.getElem?_set_self hj] at this
    simp [List.getD_eq_getElem?_getD, this]
  rw [show ((redrawFrom (fun m => FreshP u m ∧ m ≠ 0 + j) 0 (u.2.set j p)).bind fun l' =>
      (D (l'.getD j default)).bind fun r => (grow u.1.1 r.2.1 l').map fun l2 => (r.1, (r.2.1, r.2.2), l2)) =
      (redrawFrom (fun m => FreshP u m ∧ m ≠ 0 + j) 0 (u.2.set j p)).bind fun l' =>
      (D p).bind fun r => PMF.pure (r.1, (r.2.1, r.2.2), l') from
    bind_congr_support _ fun l' hl' => by
      rw [e1 l' hl']
      refine bind_congr_support _ fun r hr => ?_
      rw [grow_same_len (hC p r hr).2.2, PMF.pure_map]]
  rw [PMF.bind_comm]
  refine bind_congr_support _ fun r hr => ?_
  obtain ⟨h1, h2, h3⟩ := hC p r hr
  rw [grow_same_len h3, PMF.pure_map, PMF.pure_bind]
  simp only [sync, hx, h2, redrawP, PMF.map_comp]
  have : FreshP ((r.2.1, r.2.2), u.2.set j p) = fun m => FreshP u m ∧ m ≠ 0 + j := funext fun m => by
    simp [FreshP, h1 m]
  rw [this]
  rfl
end Defer

/-! ## Steps of the online game at an attempt -/

section OnlineSteps
variable {H : Bytes → Out} {E : Rho → Mat} {a : Rho × Mat} {s : Pair}

/-- The mark of every ask to the online game. -/
abbrev asksOnline : Empty ⊕ Nunatak.Ask → Bool := Sum.isRight

theorem quiet_serve {β σ : Type} (q : Online (PW H E) β) (hq : q.Calls asksOnline 0)
    (h h' : (x : Empty ⊕ Nunatak.Ask) → σ → (PW H E).Prog (Two (fun _ : Empty => Unit) Nunatak.Ask.Reply x × σ)) (t : σ) :
    q.serve h t = q.serve h' t ∧ Leaves (fun r => r.2 = t) (q.serve h t) := by
  induction q with
  | ret b => exact ⟨rfl, rfl⟩
  | draw p k ih => exact ⟨congrArg (Prog.draw p) (funext fun b => (ih b (hq b)).1), fun b => (ih b (hq b)).2⟩
  | ask y k ih =>
    rcases y with e | y
    · exact e.elim
    · exact (Nat.not_succ_le_zero 0 hq.1).elim

theorem onl_attempt_none (ans : Nunatak.Answer Empty fun _ => Unit) (n : ℕ) (P : Piece → AttemptPiece) (msg : Bytes)
    (t : Nunatak.State) (h : ∀ r, t.nonces[n]? = some r → r.spent = true) :
    onlineHost H E a s ans (.inr (.attempt n P msg)) t = pure (none, t) := by
  simp only [onlineHost, Nunatak.parties]
  rcases e : t.nonces[n]? with _ | r
  · rfl
  · simp [h r e]

theorem leaves_bind_of {Q α β : Type} {R : Q → Type} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α}
    {f : α → Prog Q R β} (hp : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret b => exact hf b hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun v => ih v (hp v)

theorem onl_attempt_leaves (p : AttemptPiece) (n : ℕ) (P : Piece → AttemptPiece) (msg : Bytes) (t : Nunatak.State)
    {r0 : Nunatak.NonceRec} (h0 : t.nonces[n]? = some r0) (hs : r0.spent = false) :
    Leaves (fun r => r.1.isSome ∧ usedPiece t r.2 = some p)
      (onlineHost H E a s (answerWith H E a s p) (.inr (.attempt n P msg)) t) := by
  have hn : n < t.nonces.length := (List.getElem?_eq_some_iff.1 h0).1
  simp only [onlineHost, Nunatak.parties, h0, hs, Bool.false_eq_true, if_false]
  refine leaves_bind' _ fun mu => ?_
  refine leaves_bind_of (P := fun v : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool =>
    v.2.1 = update P r0.J p) ?_ fun v hv => ?_
  · simp only [answerWith]
    exact leaves_bind' _ fun _ => rfl
  · refine leaves_pure' ⟨rfl, ?_⟩
    simp [usedPiece, List.getElem?_set_self hn, hv]

theorem law_call_mix_gen {β γ : Type}
    (h : AttemptPiece → (x : Empty ⊕ Nunatak.Ask) → Nunatak.State →
      LowerBounds.Exact.Plain (Two (fun _ : Empty => Unit) Nunatak.Ask.Reply x × Nunatak.State))
    (h0 : (x : Empty ⊕ Nunatak.Ask) → Nunatak.State →
      LowerBounds.Exact.Plain (Two (fun _ : Empty => Unit) Nunatak.Ask.Reply x × Nunatak.State))
    (x : Empty ⊕ Nunatak.Ask) (t : Nunatak.State) (hmix : law (h0 x t) = (unif AttemptPiece).bind fun p => law (h p x t))
    (f : Two (fun _ : Empty => Unit) Nunatak.Ask.Reply x →
      Prog (Empty ⊕ Nunatak.Ask) (Two (fun _ : Empty => Unit) Nunatak.Ask.Reply) β)
    (hf : ∀ p o t', (f o).serve h0 t' = (f o).serve (h p) t') (g : β × Nunatak.State → γ) :
    law (g <$> (call x >>= f).serve h0 t) = (unif AttemptPiece).bind fun p => law (g <$> (call x >>= f).serve (h p) t) := by
  simp only [serve_seq, serve_call, map_bind, LowerBounds.Exact.law_bind]
  rw [hmix, PMF.bind_bind]
  refine congrArg _ (funext fun p => ?_)
  refine congrArg _ (funext fun r => ?_)
  rw [hf p r.1 r.2]

theorem law_call_mix {β γ : Type} (n : ℕ) (P : Piece → AttemptPiece) (msg : Bytes)
    (f : Nunatak.Ask.Reply (.attempt n P msg) → Online (PW H E) β) (hf : ∀ o, (f o).Calls asksOnline 0)
    (g : β × Nunatak.State → γ) (t : Nunatak.State) :
    law (g <$> (askOnline (PW H E) (.attempt n P msg) >>= f).serve (onlineHost H E a s (trueAnswer (PW H E) a.2 s)) t) =
      (unif AttemptPiece).bind fun p =>
        law (g <$> (askOnline (PW H E) (.attempt n P msg) >>= f).serve (onlineHost H E a s (answerWith H E a s p)) t) :=
  law_call_mix_gen (fun p => onlineHost H E a s (answerWith H E a s p)) (onlineHost H E a s (trueAnswer (PW H E) a.2 s))
    (.inr (.attempt n P msg)) t (law_attempt_mix H E a s n P msg t) f
    (fun _ o t' => (quiet_serve (f o) (hf o) _ _ t').1) g
end OnlineSteps

/-! ## Each step commutes with the redraw -/

section Steps
variable {H : Bytes → Out} {E : Rho → Mat} {M : EtaMac} {c : Corruption} {a : Rho × Mat} {s : Pair}
  {named : Party → ModPair}

theorem run_leaves (ans : Nunatak.Answer Empty fun _ => Unit) (x : Empty ⊕ Ask M) (z : SimState M) (t : Nunatak.State)
    {P : PReply M x × SimState M → Prop} (hl : Leaves P (simulator (PW H E) c a (image a.2 s) named x z)) :
    ∀ r ∈ (law ((fun r => (r.1.1, r.1.2, r.2)) <$>
      (simulator (PW H E) c a (image a.2 s) named x z).serve (onlineHost H E a s ans) t)).support, P (r.1, r.2.1) :=
  law_leaves _ (leaves_map' _ (leaves_serve' _ _ hl t))

/-- The steps that take no message leave the started attempts alone. -/
theorem sim_started (x : Empty ⊕ Ask M) (hx : pickIdx x = none) (z : SimState M) :
    Leaves (fun r => r.2.started = z.started) (simulator (PW H E) c a (image a.2 s) named x z) := by
  rcases x with y | x
  · exact y.elim
  cases x <;> simp only [pickIdx, reduceCtorEq] at hx <;> simp only [simulator]
  all_goals repeat' (first
    | split
    | refine leaves_bind' _ fun _ => ?_
    | refine leaves_map' _ ?_
    | refine leaves_pure' ?_)
  all_goals rfl

theorem sim_quiet (x : Empty ⊕ Ask M) (hx : pickIdx x = none) (z : SimState M) :
    (simulator (PW H E) c a (image a.2 s) named x z).Calls (startsAttempt (W := PW H E)) 0 := by
  have := @simulator_calls _ (PW H E) M c a (image a.2 s) named x z
  rcases x with y | x
  · exact y.elim
  cases x <;> simp only [pickIdx, reduceCtorEq] at hx <;> exact this

/-- A step that starts no attempt commutes with the redraw, if it leaves the started attempts alone and the drawn pieces
unchanged. -/
theorem hc_quiet (x : Empty ⊕ Ask M) (u : PState M) (hu : InvP c u)
    (hq : (simulator (PW H E) c a (image a.2 s) named x u.1.1).Calls (startsAttempt (W := PW H E)) 0)
    (hl : Leaves (fun r => r.2.started = u.1.1.started) (simulator (PW H E) c a (image a.2 s) named x u.1.1))
    (hs : ∀ r ∈ (hostO H E c a s named x u.1).support, ∀ l, sync x u.1.2 r.2.2 l = l) :
    (redrawP u).bind (hostP H E c a s named x) =
      (hostL H E c a s named x u).bind fun r => (redrawP r.2).map fun t => (r.1, t) := by
  refine hc_none x u hu (fun l => ?_) (fun r hr => ⟨?_, hs r hr⟩)
  · have e := serve_indep H E a s _ hq (answerWith H E a s (pick x l)) (trueAnswer (PW H E) a.2 s) u.1.2
    exact congrArg (fun q => (law ((fun r => (r.1.1, r.1.2, r.2)) <$> q)).bind fun r =>
      (grow u.1.1 r.2.1 l).map fun l2 => (r.1, (r.2.1, r.2.2), l2)) e
  · exact run_leaves _ x u.1.1 u.1.2 hl r hr
end Steps

/-! ## The steps that take a message -/

section Taking
variable {H : Bytes → Out} {E : Rho → Mat} {M : EtaMac} {c : Corruption} {a : Rho × Mat} {s : Pair}
  {named : Party → ModPair}

theorem started_update (st : ℕ → Option (ℕ × Vec 6 (ZMod 16) × Vec 6 Fq)) (j : ℕ) (v : ℕ × Vec 6 (ZMod 16) × Vec 6 Fq) :
    ∀ m, update st j (some v) m = none ↔ (st m = none ∧ m ≠ j) := by
  intro m
  by_cases e : m = j
  · subst e; simp
  · simp [e]

theorem calls_lift_online {β : Type} (p : (PW H E).Prog β) (m : ℕ) :
    (lift (PW H E) p).Calls asksOnline m := by
  have h := Prog.Calls.via (o := fun _ : Empty => false) (o' := asksOnline) (k := 0)
    (g := fun y => call (R := Two (PW H E).R Nunatak.Ask.Reply) (Sum.inl y)) (fun _ => Prog.Calls.call_zero rfl _)
    (Prog.Calls.none p 0)
  exact h.mono (Nat.zero_le _)

theorem sim_step1 (j : ℕ) (msg : Bytes) (z : SimState M) :
    (∃ r0, simulator (PW H E) c a (image a.2 s) named (.inr (.step1 j msg)) z = pure r0 ∧ r0.2.started = z.started) ∨
    (∃ t n f, z.st.find j = some (t, n) ∧ t.message 0 = none ∧ c.At n.roles 2 ∧
      simulator (PW H E) c a (image a.2 s) named (.inr (.step1 j msg)) z =
        askOnline (PW H E) (.attempt t.nonce t.P msg) >>= f ∧
      (∀ o, (f o).Calls asksOnline 0) ∧ Leaves (fun r => r.2.started = z.started) (f none) ∧
      ∀ v, Leaves (fun r => (∀ m, r.2.started m = none ↔ (z.started m = none ∧ m ≠ j)) ∧
        r.2.st.attempts.length = z.st.attempts.length) (f (some v))) := by
  simp only [simulator]
  rcases hf : z.st.find j with _ | ⟨t, n⟩
  · exact Or.inl ⟨_, rfl, rfl⟩
  · dsimp only
    by_cases hg : ¬c.At n.roles 1 ∧ t.message 0 = none ∧ n.spent 0 = false ∧ n.live 0 = none
    · rw [if_pos hg]
      by_cases h2 : c.At n.roles 2
      · rw [if_pos h2]
        refine Or.inr ⟨t, n, _, rfl, hg.2.1, h2, rfl, ?_, rfl, ?_⟩
        · intro o; rcases o with _ | ⟨w1, psi'⟩ <;> exact Prog.Calls.pure _ _
        · intro v
          exact ⟨started_update _ _ _, length_put _ _ _ _ _⟩
      · rw [if_neg h2]
        exact Or.inl ⟨_, rfl, rfl⟩
    · rw [if_neg hg]
      exact Or.inl ⟨_, rfl, rfl⟩

theorem sim_step2 (j : ℕ) (msg : Bytes) (claimed : Msg1 M) (z : SimState M) :
    (∃ r0, simulator (PW H E) c a (image a.2 s) named (.inr (.step2 j msg claimed)) z = pure r0 ∧
      r0.2.started = z.started) ∨
    (∃ t n f, z.st.find j = some (t, n) ∧ t.message 1 = none ∧ ¬ c.At n.roles 2 ∧
      simulator (PW H E) c a (image a.2 s) named (.inr (.step2 j msg claimed)) z =
        askOnline (PW H E) (.attempt t.nonce t.P msg) >>= f ∧
      (∀ o, (f o).Calls asksOnline 0) ∧ Leaves (fun r => r.2.started = z.started) (f none) ∧
      ∀ v, Leaves (fun r => (∀ m, r.2.started m = none ↔ (z.started m = none ∧ m ≠ j)) ∧
        r.2.st.attempts.length = z.st.attempts.length) (f (some v))) := by
  simp only [simulator]
  rcases hf : z.st.find j with _ | ⟨t, n⟩
  · exact Or.inl ⟨_, rfl, rfl⟩
  · dsimp only
    by_cases hg : ¬c.At n.roles 2 ∧ t.message 1 = none ∧ n.spent 1 = false
    · rw [if_pos hg]
      rcases hr : received (c.At n.roles 1) claimed t.sent1 with _ | m
      · exact Or.inl ⟨_, rfl, rfl⟩
      · dsimp only
        by_cases hc : (c.At n.roles 1 ∨ t.message 0 = some msg) ∧ m.2 = M.tag (t.key 0).2.2 m.1 ∧ m.1 = t.eta 0
        · rw [if_pos hc]
          refine Or.inr ⟨t, n, _, rfl, hg.2.1, hg.1, rfl, ?_, rfl, ?_⟩
          · intro o
            rcases o with _ | ⟨w1, psi'⟩
            · exact Prog.Calls.pure _ _
            · exact Prog.Calls.bind_le (calls_lift_online _ 0) (fun _ => Prog.Calls.pure _ 0) (by omega)
          · intro v
            exact leaves_bind' _ fun _ => ⟨started_update _ _ _, length_put _ _ _ _ _⟩
        · rw [if_neg hc]
          exact Or.inl ⟨_, rfl, rfl⟩
    · rw [if_neg hg]
      exact Or.inl ⟨_, rfl, rfl⟩
end Taking

section Taking2
variable {H : Bytes → Out} {E : Rho → Mat} {M : EtaMac} {c : Corruption} {a : Rho × Mat} {s : Pair}
  {named : Party → ModPair}

theorem leaves_and {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h1 : Leaves P p)
    (h2 : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret b => exact ⟨h1, h2⟩
  | draw q k ih => exact fun b => ih b (h1 b) (h2 b)
  | ask x k ih => exact fun v => ih v (h1 v) (h2 v)

theorem leaves_mono' {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h1 : Leaves P p)
    (h : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret b => exact h b h1
  | draw q k ih => exact fun b => ih b (h1 b)
  | ask x k ih => exact fun v => ih v (h1 v)

variable (H E a s) in
/-- An attempt on a nonce that the online game does not have, or has spent, starts nothing, whatever answers attempts. -/
theorem serve_call_none {β : Type} (ans ans' : Nunatak.Answer Empty fun _ => Unit) (N : ℕ) (P : Piece → AttemptPiece)
    (msg : Bytes) (f : Nunatak.Ask.Reply (.attempt N P msg) → Online (PW H E) β) (hfc : ∀ o, (f o).Calls asksOnline 0)
    (t : Nunatak.State) (hsp : ∀ r, t.nonces[N]? = some r → r.spent = true) :
    (askOnline (PW H E) (.attempt N P msg) >>= f).serve (onlineHost H E a s ans) t =
      (f none).serve (onlineHost H E a s ans') t := by
  show (onlineHost H E a s ans (.inr (.attempt N P msg)) t).bind (fun r => (f r.1).serve _ r.2) = _
  rw [onl_attempt_none _ N P msg t hsp]
  exact (quiet_serve (f none) (hfc none) _ _ t).1

variable (H E a s) in
theorem serve_call_leaves {β : Type} (p : AttemptPiece) (N : ℕ) (P : Piece → AttemptPiece) (msg : Bytes)
    (f : Nunatak.Ask.Reply (.attempt N P msg) → Online (PW H E) β) (hfc : ∀ o, (f o).Calls asksOnline 0)
    {Pf : β → Prop} (hfs : ∀ v, Leaves Pf (f (some v))) (t : Nunatak.State) {r0 : Nunatak.NonceRec}
    (h0 : t.nonces[N]? = some r0) (hs : r0.spent = false) :
    Leaves (fun r => Pf r.1 ∧ usedPiece t r.2 = some p)
      ((askOnline (PW H E) (.attempt N P msg) >>= f).serve (onlineHost H E a s (answerWith H E a s p)) t) := by
  show Leaves _ ((onlineHost H E a s (answerWith H E a s p) (.inr (.attempt N P msg)) t).bind
    (fun r => (f r.1).serve _ r.2))
  refine leaves_bind_of (onl_attempt_leaves p N P msg t h0 hs) fun r1 hr1 => ?_
  obtain ⟨h1, h2⟩ := hr1
  rcases e : r1.1 with _ | v
  · rw [e] at h1; exact absurd h1 (by simp)
  · refine leaves_mono' (leaves_and (leaves_serve' _ _ (hfs v) r1.2) (quiet_serve _ (hfc _) (onlineHost H E a s (answerWith H E a s p))
      (onlineHost H E a s (answerWith H E a s p)) r1.2).2) ?_
    intro r hr
    exact ⟨hr.1, by rw [hr.2]; exact h2⟩

theorem pick_eq {x : Empty ⊕ Ask M} {j : ℕ} (hx : pickIdx x = some j) (l : List AttemptPiece) :
    pick x l = l.getD j default := by
  rcases x with y | x
  · exact y.elim
  cases x <;> simp_all [pickIdx, pick]

theorem usedPiece_same (t : Nunatak.State) : usedPiece t t = none := by
  simp [usedPiece]

theorem sync_none {x : Empty ⊕ Ask M} {t t' : Nunatak.State} (h : usedPiece t t' = none) (l : List AttemptPiece) :
    sync x t t' l = l := by
  simp only [sync, h]
  split <;> simp_all
end Taking2

section Taking3
variable (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair)
  (named : Party → ModPair)

/-- A step of `hostP` before the new drawn piece: the simulator above the online game, with attempts answered with the
piece `p`. -/
def stepWith (p : AttemptPiece) (x : Empty ⊕ Ask M) (u : SimState M × Nunatak.State) :
    PMF (PReply M x × SimState M × Nunatak.State) :=
  law ((fun r => (r.1.1, r.1.2, r.2)) <$>
    (simulator (PW H E) c a (image a.2 s) named x u.1).serve (onlineHost H E a s (answerWith H E a s p)) u.2)

variable {H E c a s named}

set_option maxHeartbeats 2000000 in
theorem hc_taking (x : Empty ⊕ Ask M) (j : ℕ) (hx : pickIdx x = some j) (u : PState M) (hu : InvP c u)
    (hcase : (∃ r0, simulator (PW H E) c a (image a.2 s) named x u.1.1 = pure r0 ∧ r0.2.started = u.1.1.started) ∨
      (∃ t n N P msg f, u.1.1.st.find j = some (t, n) ∧
        (if c.At n.roles 2 then t.message 0 else t.message 1) = none ∧
        simulator (PW H E) c a (image a.2 s) named x u.1.1 = askOnline (PW H E) (.attempt N P msg) >>= f ∧
        (∀ o, (f o).Calls asksOnline 0) ∧ Leaves (fun r => r.2.started = u.1.1.started) (f none) ∧
        ∀ v, Leaves (fun r => (∀ m, r.2.started m = none ↔ (u.1.1.started m = none ∧ m ≠ j)) ∧
          r.2.st.attempts.length = u.1.1.st.attempts.length) (f (some v)))) :
    (redrawP u).bind (hostP H E c a s named x) =
      (hostL H E c a s named x u).bind fun r => (redrawP r.2).map fun t => (r.1, t) := by
  rcases hcase with ⟨r0, he, hs0⟩ | ⟨t, n, N, P, msg, f, hf, hm, he, hfc, hfn, hfs⟩
  · have hq : (simulator (PW H E) c a (image a.2 s) named x u.1.1).Calls asksOnline 0 :=
      (congrArg (fun q => Prog.Calls asksOnline q 0) he).mpr (Prog.Calls.pure _ _)
    refine hc_quiet x u hu (hq.of_le fun y hy => ?_)
      ((congrArg (fun q => Leaves (fun r : PReply M x × SimState M => r.2.started = u.1.1.started) q) he).mpr hs0) ?_
    · rcases y with e | y
      · exact e.elim
      · rfl
    · intro r hr l
      apply sync_none
      have h2 := law_leaves (P := fun r' : PReply M x × SimState M × Nunatak.State => r'.2.2 = u.1.2) _
        (leaves_map' _ (quiet_serve _ hq (onlineHost H E a s (trueAnswer (PW H E) a.2 s))
          (onlineHost H E a s (trueAnswer (PW H E) a.2 s)) u.1.2).2) r hr
      rw [h2]; exact usedPiece_same _
  · have hj : j < u.2.length := by
      rw [hu.1]
      simp only [State.find, Option.bind_eq_some_iff] at hf
      obtain ⟨t0, h0, -⟩ := hf
      exact (List.getElem?_eq_some_iff.1 h0).1
    have hS : u.1.1.started j = none := by
      by_contra hne
      obtain ⟨t', n', hf', hm'⟩ := hu.2 j hne
      rw [hf] at hf'
      simp only [Option.some.injEq, Prod.mk.injEq] at hf'
      obtain ⟨rfl, rfl⟩ := hf'
      exact hm' hm
    by_cases hsp : ∀ r, u.1.2.nonces[N]? = some r → r.spent = true
    · have e1 : ∀ ans, (simulator (PW H E) c a (image a.2 s) named x u.1.1).serve (onlineHost H E a s ans) u.1.2 =
          (f none).serve (onlineHost H E a s (trueAnswer (PW H E) a.2 s)) u.1.2 := fun ans =>
        (congrArg (fun q => q.serve (onlineHost H E a s ans) u.1.2) he).trans
          (serve_call_none H E a s ans _ N P msg f hfc u.1.2 hsp)
      refine hc_none x u hu (fun l => ?_) (fun r hr => ?_)
      · exact congrArg (fun q => (law ((fun r => (r.1.1, r.1.2, r.2)) <$> q)).bind fun r =>
          (grow u.1.1 r.2.1 l).map fun l2 => (r.1, (r.2.1, r.2.2), l2))
          ((e1 (answerWith H E a s (pick x l))).trans (e1 (trueAnswer (PW H E) a.2 s)).symm)
      · have hl := leaves_and (leaves_serve' _ _ hfn u.1.2) (quiet_serve (f none) (hfc none)
          (onlineHost H E a s (trueAnswer (PW H E) a.2 s)) (onlineHost H E a s (trueAnswer (PW H E) a.2 s)) u.1.2).2
        have hr' := (congrArg (fun q => r ∈ (law ((fun r => (r.1.1, r.1.2, r.2)) <$> q)).support)
          (e1 (trueAnswer (PW H E) a.2 s))).mp hr
        obtain ⟨h1, h2⟩ := law_leaves (P := fun r' : PReply M x × SimState M × Nunatak.State =>
          r'.2.1.started = u.1.1.started ∧ r'.2.2 = u.1.2) _ (leaves_map' _ hl) r hr'
        exact ⟨h1, sync_none (by rw [h2]; exact usedPiece_same _)⟩
    · simp only [not_forall] at hsp
      obtain ⟨r0, h0, hs⟩ := hsp
      have hs' : r0.spent = false := by simpa using hs
      refine hc_call x u j hx hS hj (fun p => stepWith H E c a s named p x u.1) (fun l => ?_) ?_ ?_
      · exact congrArg (fun p => (stepWith H E c a s named p x u.1).bind fun r =>
          (grow u.1.1 r.2.1 l).map fun l2 => (r.1, (r.2.1, r.2.2), l2)) (pick_eq hx l)
      · have e2 := congrArg (fun q => Prog.serve (onlineHost H E a s (trueAnswer (PW H E) a.2 s)) q u.1.2) he
        have e3 : ∀ p, Prog.serve (onlineHost H E a s (answerWith H E a s p)) (askOnline (PW H E) (.attempt N P msg) >>= f)
            u.1.2 = Prog.serve (onlineHost H E a s (answerWith H E a s p))
              (simulator (PW H E) c a (image a.2 s) named x u.1.1) u.1.2 := fun p =>
          congrArg (fun q => Prog.serve (onlineHost H E a s (answerWith H E a s p)) q u.1.2) he.symm
        have e4 := law_call_mix N P msg f hfc (fun r => (r.1.1, r.1.2, r.2)) u.1.2 (a := a) (s := s)
        refine ((congrArg (fun q => LowerBounds.Exact.law ((fun r => (r.1.1, r.1.2, r.2)) <$> q)) e2).trans e4).trans ?_
        exact congrArg (fun D => (unif AttemptPiece).bind D) (funext fun p =>
          congrArg (fun q => LowerBounds.Exact.law ((fun r => (r.1.1, r.1.2, r.2)) <$> q)) (e3 p))
      · intro p r hr
        have hl := serve_call_leaves H E a s p N P msg f hfc hfs u.1.2 h0 hs'
        have hr' := (congrArg (fun q => r ∈ (law ((fun r => (r.1.1, r.1.2, r.2)) <$>
          q.serve (onlineHost H E a s (answerWith H E a s p)) u.1.2)).support) he).mp hr
        obtain ⟨⟨h1, h3⟩, h2⟩ := law_leaves (P := fun r' : PReply M x × SimState M × Nunatak.State =>
          ((∀ m, r'.2.1.started m = none ↔ (u.1.1.started m = none ∧ m ≠ j)) ∧
            r'.2.1.st.attempts.length = u.1.1.st.attempts.length) ∧ usedPiece u.1.2 r'.2.2 = some p) _
          (leaves_map' _ hl) r hr'
        exact ⟨h1, h2, h3⟩
end Taking3

/-! ## The whole run -/

section Run
variable {H : Bytes → Out} {E : Rho → Mat} {M : EtaMac} {c : Corruption} {a : Rho × Mat} {s : Pair}
  {named : Party → ModPair}

theorem hc_all (x : Empty ⊕ Ask M) (u : PState M) (hu : InvP c u) :
    (redrawP u).bind (hostP H E c a s named x) =
      (hostL H E c a s named x u).bind fun r => (redrawP r.2).map fun t => (r.1, t) := by
  rcases x with y | x
  · exact y.elim
  cases x
  case step1 j msg =>
    refine hc_taking _ j rfl u hu ?_
    rcases sim_step1 (H := H) (E := E) (c := c) (a := a) (s := s) (named := named) j msg u.1.1 with h | h
    · exact Or.inl h
    · obtain ⟨t, n, f, hf, hm, h2, he, hfc, hfn, hfs⟩ := h
      exact Or.inr ⟨t, n, _, _, _, f, hf, by rw [if_pos h2]; exact hm, he, hfc, hfn, hfs⟩
  case step2 j msg m =>
    refine hc_taking _ j rfl u hu ?_
    rcases sim_step2 (H := H) (E := E) (c := c) (a := a) (s := s) (named := named) j msg m u.1.1 with h | h
    · exact Or.inl h
    · obtain ⟨t, n, f, hf, hm, h2, he, hfc, hfn, hfs⟩ := h
      exact Or.inr ⟨t, n, _, _, _, f, hf, by rw [if_neg h2]; exact hm, he, hfc, hfn, hfs⟩
  all_goals
    refine hc_quiet _ u hu (sim_quiet _ (by rfl) _) (sim_started _ (by rfl) _) ?_
    intro r _ l
    simp [sync, pickIdx]

theorem invP_step (x : Empty ⊕ Ask M) (u : PState M) (hu : InvP c u) :
    ∀ r ∈ (hostL H E c a s named x u).support, InvP c r.2 := by
  intro r hr
  rw [hostL, PMF.mem_support_bind_iff] at hr
  obtain ⟨r1, h1, hr⟩ := hr
  rw [PMF.mem_support_map_iff] at hr
  obtain ⟨l2, hl2, rfl⟩ := hr
  obtain ⟨hst, hlen⟩ := run_leaves _ x u.1.1 u.1.2 (sim_leaves H E c a s named x u.1.1 hu.2) r1 h1
  simp only at hst hlen
  refine ⟨?_, hst⟩
  have hs : (sync x u.1.2 r1.2.2 l2).length = l2.length := by
    simp only [sync]; split <;> simp
  rw [hs]
  by_cases g : u.1.1.st.attempts.length < r1.2.1.st.attempts.length
  · rw [grow, if_pos g, PMF.mem_support_map_iff] at hl2
    obtain ⟨p, -, rfl⟩ := hl2
    simp only [List.length_append, List.length_singleton, hu.1]
    omega
  · rw [grow, if_neg g, PMF.support_pure, Set.mem_singleton_iff] at hl2
    subst hl2
    simp only
    rw [hu.1]
    omega

/-- **The piece drawn at preparation.** From the empty start, `hostP` and `hostO` give one mean to every test that ignores
the drawn pieces. -/
theorem hostP_mean {α : Type} (p : Prog (Empty ⊕ Ask M) (PReply M) α)
    (F : α × (SimState M × Nunatak.State) → ℝ≥0∞) :
    mean (lawWith (hostO H E c a s named) p (⟨⟨[], [], [], []⟩, fun _ => none, fun _ => none, 0⟩, Nunatak.State.empty)) F =
      mean (lawWith (hostP H E c a s named) p
        ((⟨⟨[], [], [], []⟩, fun _ => none, fun _ => none, 0⟩, Nunatak.State.empty), [])) fun r => F (r.1, r.2.1) := by
  set u0 : PState M := ((⟨⟨[], [], [], []⟩, fun _ => none, fun _ => none, 0⟩, Nunatak.State.empty), [])
  have h0 : InvP c u0 := ⟨rfl, fun j hj => absurd rfl hj⟩
  have hd := mean_lawWith_defer (h := hostP H E c a s named) (h' := hostL H E c a s named) redrawP (Inv := InvP c)
    (fun x u hu => hc_all x u hu) (fun x u hu => invP_step x u hu) p h0 (by show (redrawFrom _ 0 []).map _ = _; rw [redrawFrom_nil, PMF.pure_map])
    (fun r => F (r.1, r.2.1)) (fun b t => by simp [redrawP, mean_map])
  rw [hd]
  have habs := lawWith_abs (fun u : PState M => u.1) (h := hostL H E c a s named) (h' := hostO H E c a s named)
    (fun x u => hostL_abs x u) p u0
  rw [← habs, mean_map]
end Run
end Nunatak.Protocol
