import Nunatak.Proof.Run
import Nunatak.Proof.Runs
/-! # A run on a smaller state

The parties keep, for each attempt, the nonce pieces, the attempt pieces and the whole view that it used. A later step
reads only the attempt's nonce, its message, ψ, what it releases, its signature and whether opening it stops the run. This
file states the parties as a kernel on that smaller state (`Cut.host`) and shows that a run against the parties is a run
against it (`Cut.host_of`, `Cut.play_cut`). If the flag `quiet` is set, opening an attempt that stops the run shows nothing
and leaves the log as it was; a final test that is zero once the run has stopped cannot tell the two apart
(`Cut.quiet_eq`). -/
noncomputable section
namespace Nunatak.Cut
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- What a later step reads of an attempt: its nonce, its message, ψ, the hidden piece's dither and attempt piece if it
passed, its signature if it passed, and whether opening it stops the run. -/
structure Rec where
  (nonce : ℕ) (msg : Bytes) (psi : Vec 5 Fq) (rel : Option Rel) (sig : Option Sig) (stops : Bool)
/-- What a later step reads of the parties' state. -/
structure St where
  (nonces : List NonceRec) (attempts : List Rec) (log : Log) (stopped : Bool)
/-- The record of an attempt, cut to what a later step reads. -/
def Rec.of (t : AttemptRec) : Rec := ⟨t.nonce, t.msg, t.view.2.2, t.rel, t.sig, t.stops⟩
/-- The state, cut to what a later step reads. -/
def St.of (st : State) : St := ⟨st.nonces, st.attempts.map Rec.of, st.log, st.stopped⟩
/-- The empty state. -/
def St.empty : St := ⟨[], [], [], false⟩
theorem St.of_empty : St.of State.empty = St.empty := rfl

/-- What an answer gives, cut to what a later step reads: the nonce's pieces from then on, the reply w₁ and ψ', and the
attempt's record. -/
structure Gives where
  (X : Piece → NoncePiece) (reply : Vec 6 (ZMod 16) × Vec 6 Fq) (psi : Vec 5 Fq) (rel : Option Rel) (sig : Option Sig)
  (stops : Bool)
/-- The result of an answer, cut. -/
def Gives.of (r : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool) : Gives :=
  ⟨r.1, (r.2.2.1.1.1.1, r.2.2.1.1.1.2.1), r.2.2.1.1.1.2.2, r.2.2.1.1.2, r.2.2.1.2, r.2.2.2⟩
/-- An answer as a kernel: from the attempt's index, the hidden piece, the nonce's pieces, the previous attempt on the
nonce, the adversary's attempt pieces, the message and μ, the distribution of what the answer gives. -/
abbrev Kern := ℕ → Piece → (Piece → NoncePiece) → Option ℕ → (Piece → AttemptPiece) → Bytes → Bytes → PMF Gives
/-- The kernel of an answer that makes no calls. -/
def Kern.of (ans : Ans) : Kern := fun j J X prev P msg mu => (law (ans j J X prev P msg mu)).map Gives.of

/-- The replies of the parties. -/
abbrev Rp := Two (fun _ : Empty => Unit) Ask.Reply

/-- A new nonce. -/
def St.addNonce (s : St) (J : Piece) (X : Piece → NoncePiece) : St :=
  { s with
    nonces := s.nonces ++ [⟨J, X, false, none⟩] }
/-- A new attempt on nonce `n`, whose record is `nr`, with what its answer gives. -/
def St.addAttempt (s : St) (n : ℕ) (nr : NonceRec) (msg : Bytes) (g : Gives) : St :=
  { s with
    nonces := s.nonces.set n { nr with X := g.X, last := some s.attempts.length }
    attempts := s.attempts ++ [⟨n, msg, g.psi, g.rel, g.sig, g.stops⟩]
    log := (msg, none) :: s.log }
/-- The opening of the attempt `t`, whose nonce's record is `nr`. -/
def St.reveal (s : St) (t : Rec) (nr : NonceRec) : St :=
  { s with
    nonces := s.nonces.set t.nonce { nr with spent := true }
    log := (if t.rel.isSome then [(t.msg, t.sig)] else []) ++ s.log
    stopped := s.stopped || t.stops }
/-- The opening of an attempt that stops the run, in the quiet kernel. -/
def St.revealQuiet (s : St) (t : Rec) (nr : NonceRec) : St :=
  { s with
    nonces := s.nonces.set t.nonce { nr with spent := true }
    stopped := true }

/-- The parties as a kernel on the cut state, with μ from the message by `mu`. -/
def host (quiet : Bool) (mu : Bytes → Bytes) (ans : Kern) : (x : Empty ⊕ Ask) → St → PMF (Rp x × St)
  | .inl y, _ => y.elim
  | .inr (.nonce J X), st => (unif NoncePiece).map fun x => (gOf (update X J x), st.addNonce J (update X J x))
  | .inr (.attempt n P msg), st =>
    match st.nonces[n]? with
    | some r => if r.spent then PMF.pure (none, st) else
      (ans st.attempts.length r.J r.X r.last P msg (mu msg)).map fun g => (some g.reply, st.addAttempt n r msg g)
    | none => PMF.pure (none, st)
  | .inr (.reveal a), st =>
    match st.attempts[a]? with
    | some t => match st.nonces[t.nonce]? with
      | some r => if r.spent = false ∧ r.last = some a then
          if quiet && t.stops then PMF.pure (some (0, none), st.revealQuiet t r)
          else PMF.pure (some (t.psi, t.rel), st.reveal t r)
        else PMF.pure (none, st)
      | none => PMF.pure (none, st)
    | none => PMF.pure (none, st)

theorem digest_fixed (H : Bytes → Out) (pk : PK) (msg : Bytes) :
    digest (fixedHash H) pk msg = pure (Gyre.Online.muOf H pk msg) := rfl

/-- One step of the parties, cut, is one step of the kernel. -/
theorem host_of (H : Bytes → Out) (pk : PK) (ans : Ans) (x : Empty ⊕ Ask) (st : State) :
    (Nunatak.host H pk ans x st).map (fun r => (r.1, St.of r.2)) =
      host false (Gyre.Online.muOf H pk) (Kern.of ans) x (St.of st) := by
  rcases x with y | x
  · exact y.elim
  rcases x with ⟨J, X⟩ | ⟨n, P, msg⟩ | a
  · simp only [Nunatak.host, parties, host, Gyre.Online.law_bind, Gyre.Online.law_sample, Gyre.Online.law_pure,
      PMF.map_bind, PMF.pure_map]
    rw [← PMF.bind_pure_comp]; rfl
  · simp only [Nunatak.host, parties, host]
    rcases h : st.nonces[n]? with _ | r
    · simp only [St.of, h, Gyre.Online.law_pure, PMF.pure_map]
    · simp only [St.of, h]
      by_cases hs : r.spent
      · simp only [hs, if_true, Gyre.Online.law_pure, PMF.pure_map]
      · simp only [hs, if_false, Bool.false_eq_true, digest_fixed, List.length_map, Kern.of, PMF.map_comp]
        rw [pure_bind, Gyre.Online.law_bind, PMF.map_bind, ← PMF.bind_pure_comp]
        refine congrArg _ (funext fun g => ?_)
        obtain ⟨X', P', ⟨⟨v, rel⟩, σ⟩, stops⟩ := g
        have hs' : r.spent = false := by simpa using hs
        simp only [Gyre.Online.law_pure, PMF.pure_map, Function.comp, Gives.of, List.map_append, List.map_cons,
          List.map_nil, St.addAttempt, List.length_map, hs']
        rfl
  · simp only [Nunatak.host, parties, host, St.of, List.getElem?_map]
    rcases h : st.attempts[a]? with _ | t
    · simp only [Option.map_none, Gyre.Online.law_pure, PMF.pure_map]
    · simp only [Option.map_some]
      rcases h2 : st.nonces[t.nonce]? with _ | r
      · simp only [Rec.of, h2, Gyre.Online.law_pure, PMF.pure_map]
      · simp only [Rec.of, h2]
        by_cases hc : r.spent = false ∧ r.last = some a
        · rw [if_pos hc, if_pos hc]
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Gyre.Online.law_pure, PMF.pure_map, St.reveal]
        · rw [if_neg hc, if_neg hc]; simp only [Gyre.Online.law_pure, PMF.pure_map]

/-! ## Runs, cut -/

/-- The win at the end of a run, on the cut state. -/
def wins (H : Bytes → Out) (pk : PK) (strong : Bool) (r : (Bytes × Sig) × St) : ℝ≥0∞ :=
  valid H pk r.1 * ind ((if strong then (r.1.1, some r.1.2) ∉ r.2.log else r.1.1 ∉ r.2.log.map Prod.fst) ∧
    r.2.stopped = false)

/-- A test of the end of a run against the parties that reads the cut state alone is the test against the kernel. -/
theorem mean_host (H : Bytes → Out) (pk : PK) (ans : Ans) (F : (Bytes × Sig) × St → ℝ≥0∞) (p : Run) (st : State) :
    mean (lawWith (Nunatak.host H pk ans) p st) (fun r => F (r.1, St.of r.2)) =
      mean (lawWith (host false (Gyre.Online.muOf H pk) (Kern.of ans)) p (St.of st)) F := by
  rw [← lawWith_abs St.of (host_of H pk ans) p st, mean_map]

/-- The game `play` is a run against the kernel with the win at the end. -/
theorem play_cut (H : Bytes → Out) (expandA : Rho → Mat) (strong : Bool) (B : Forger (.plain H expandA))
    (a : Rho × Mat) (s : Pair) (ans : Ans) :
    law (play (.plain H expandA) strong B a s ans) True =
      mean (lawWith (host false (Gyre.Online.muOf H (PK.of a (image a.2 s))) (Kern.of ans)) (B (a, image a.2 s))
        St.empty) (wins H (PK.of a (image a.2 s)) strong) := by
  rw [play_eq]; unfold val; exact mean_host H _ ans (wins H _ strong) _ State.empty

/-- The states that one step can reach. -/
theorem host_step {quiet : Bool} {mu : Bytes → Bytes} {k : Kern} {x : Empty ⊕ Ask} {s : St} {r : Rp x × St}
    (hr : r ∈ (host quiet mu k x s).support) :
    r.2 = s ∨ (∃ J X', r.2 = s.addNonce J X') ∨
    (∃ (n : ℕ) (nr : NonceRec) (P : Piece → AttemptPiece) (msg : Bytes),
      ∃ g ∈ (k s.attempts.length nr.J nr.X nr.last P msg (mu msg)).support,
      s.nonces[n]? = some nr ∧ nr.spent = false ∧ r.2 = s.addAttempt n nr msg g) ∨
    (∃ (a : ℕ) (t : Rec) (nr : NonceRec), s.attempts[a]? = some t ∧ s.nonces[t.nonce]? = some nr ∧
      nr.spent = false ∧ nr.last = some a ∧
      (((quiet && t.stops) = true ∧ r.2 = s.revealQuiet t nr) ∨ r.2 = s.reveal t nr)) := by
  rcases x with y | x; · exact y.elim
  rcases x with ⟨J, X⟩ | ⟨n, P, msg⟩ | a
  · right; left
    simp only [host, PMF.mem_support_map_iff] at hr
    obtain ⟨x', -, rfl⟩ := hr
    exact ⟨J, update X J x', rfl⟩
  · simp only [host] at hr
    rcases h : s.nonces[n]? with _ | nr
    · simp only [h, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; left; rfl
    · simp only [h] at hr
      by_cases hs : nr.spent = true
      · simp only [hs, if_true, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; left; rfl
      · simp only [hs, Bool.false_eq_true, if_false, PMF.mem_support_map_iff] at hr
        obtain ⟨g, hg, rfl⟩ := hr
        right; right; left
        exact ⟨n, nr, P, msg, g, hg, h, by simpa using hs, rfl⟩
  · simp only [host] at hr
    rcases h : s.attempts[a]? with _ | t
    · simp only [h, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; left; rfl
    · rcases h2 : s.nonces[t.nonce]? with _ | nr
      · simp only [h, h2, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; left; rfl
      · simp only [h, h2] at hr
        by_cases hc : nr.spent = false ∧ nr.last = some a
        · rw [if_pos hc] at hr
          right; right; right
          refine ⟨a, t, nr, h, h2, hc.1, hc.2, ?_⟩
          by_cases hq : (quiet && t.stops) = true
          · rw [if_pos hq, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact Or.inl ⟨hq, rfl⟩
          · rw [if_neg hq, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact Or.inr rfl
        · rw [if_neg hc, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; left; rfl

/-- A stopped run stays stopped. -/
theorem host_stopped {quiet : Bool} {mu : Bytes → Bytes} {k : Kern} {x : Empty ⊕ Ask} {s : St} (hs : s.stopped = true) :
    ∀ r ∈ (host quiet mu k x s).support, r.2.stopped = true := by
  intro r hr
  rcases host_step hr with e | ⟨J, X', e⟩ | ⟨n, nr, P, msg, g, -, -, -, e⟩ | ⟨a, t, nr, -, -, -, -, ⟨-, e⟩ | e⟩ <;>
    rw [e] <;> simp [St.addNonce, St.addAttempt, St.reveal, St.revealQuiet, hs]

/-- With a test that is zero once the run has stopped, the quiet kernel gives the same mean. -/
theorem quiet_eq (mu : Bytes → Bytes) (k : Kern) (f : Bytes × Sig → Log → Bool → ℝ≥0∞) (hf : ∀ o l, f o l true = 0)
    (p : Run) (s : St) : mean (lawWith (host false mu k) p s) (fun r => f r.1 r.2.log r.2.stopped) =
      mean (lawWith (host true mu k) p s) (fun r => f r.1 r.2.log r.2.stopped) := by
  refine mean_lawWith_dead (Inv := fun _ => True) (Dead := fun s : St => s.stopped = true) ?_ ?_
    (fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩) ?_ p trivial
  · intro x s _ hs r hr
    rcases x with y | x; · exact y.elim
    rcases x with ⟨J, X⟩ | ⟨n, P, msg⟩ | a
    · rfl
    · rfl
    · simp only [host]
      rcases h : s.attempts[a]? with _ | t
      · rfl
      · dsimp only
        rcases h2 : s.nonces[t.nonce]? with _ | nr
        · rfl
        · dsimp only
          by_cases hc : nr.spent = false ∧ nr.last = some a
          · rw [if_pos hc, if_pos hc]
            by_cases ht : t.stops = true
            · simp only [ht, Bool.and_self, Bool.and_true, Bool.false_eq_true, if_true, if_false, PMF.pure_apply]
              rw [if_neg, if_neg] <;> rintro rfl <;> exact hr (by simp [St.reveal, St.revealQuiet, ht])
            · simp only [ht, Bool.and_false, Bool.false_eq_true, if_false]
          · rw [if_neg hc, if_neg hc]
  · intro x s _ hs
    exact ⟨host_stopped hs, host_stopped hs⟩
  · intro r hr
    show f r.1 r.2.log r.2.stopped = 0
    rw [hr]; exact hf _ _

/-! ## What a stopping attempt would show -/

/-- A record that stops the run, with what opening it would show taken out. -/
def Rec.erase (t : Rec) : Rec := if t.stops then ⟨t.nonce, t.msg, 0, none, none, true⟩ else t
/-- The state with what opening a stopping attempt would show taken out. -/
def St.erase (s : St) : St := { s with attempts := s.attempts.map Rec.erase }
/-- An answer that stops the run, with what opening it would show taken out. -/
def Gives.erase (g : Gives) : Gives := if g.stops then { g with psi := 0, rel := none, sig := none } else g
/-- The kernel with what opening a stopping attempt would show taken out. -/
def Kern.erase (k : Kern) : Kern := fun j J X prev P msg mu => (k j J X prev P msg mu).map Gives.erase

theorem host_erase (mu : Bytes → Bytes) (k : Kern) (x : Empty ⊕ Ask) (s : St) :
    (host true mu k x s).map (fun r => (r.1, r.2.erase)) = host true mu k.erase x s.erase := by
  rcases x with y | x; · exact y.elim
  rcases x with ⟨J, X⟩ | ⟨n, P, msg⟩ | a
  · simp only [host, PMF.map_comp]; rfl
  · simp only [host, St.erase]
    rcases h : s.nonces[n]? with _ | nr
    · simp only [PMF.pure_map]
    · by_cases hs : nr.spent = true
      · simp only [hs, if_true, PMF.pure_map]
      · simp only [hs, Bool.false_eq_true, if_false, Kern.erase, PMF.map_comp, List.length_map]
        congr 1; funext g
        simp only [Function.comp]
        by_cases hg : g.stops = true <;> simp [hg, Gives.erase, Rec.erase, St.addAttempt]
  · simp only [host, St.erase, List.getElem?_map]
    rcases h : s.attempts[a]? with _ | t
    · simp only [Option.map_none, PMF.pure_map]
    · simp only [Option.map_some]
      have hn : (Rec.erase t).nonce = t.nonce := by unfold Rec.erase; split_ifs <;> rfl
      rw [hn]
      rcases h2 : s.nonces[t.nonce]? with _ | nr
      · simp only [PMF.pure_map]
      · by_cases hc : nr.spent = false ∧ nr.last = some a
        · simp only [if_pos hc]
          by_cases ht : t.stops = true
          · have he : Rec.erase t = ⟨t.nonce, t.msg, 0, none, none, true⟩ := by simp [Rec.erase, ht]
            simp [he, ht, St.revealQuiet, PMF.pure_map]
          · have he : Rec.erase t = t := by simp [Rec.erase, ht]
            simp [he, ht, St.reveal, PMF.pure_map]
        · simp only [if_neg hc, PMF.pure_map]

/-- **What a stopping attempt would show is never read**, by a test that is zero once the run has stopped and reads only
the log and the flag: two kernels that agree once that is taken out give the same mean. -/
theorem erase_eq (mu : Bytes → Bytes) {k k' : Kern} (e : k.erase = k'.erase) (f : Bytes × Sig → Log → Bool → ℝ≥0∞)
    (hf : ∀ o l, f o l true = 0) (p : Run) : mean (lawWith (host false mu k) p St.empty) (fun r => f r.1 r.2.log r.2.stopped) =
      mean (lawWith (host false mu k') p St.empty) (fun r => f r.1 r.2.log r.2.stopped) := by
  have one (k : Kern) : mean (lawWith (host false mu k) p St.empty) (fun r => f r.1 r.2.log r.2.stopped) =
      mean (lawWith (host true mu k.erase) p St.empty) (fun r => f r.1 r.2.log r.2.stopped) := by
    rw [quiet_eq mu k f hf p, ← show St.empty.erase = St.empty from rfl, ← lawWith_abs St.erase (host_erase mu k) p,
      mean_map]
    rfl
  rw [one k, one k', e]

/-! ## Invariants -/

/-- Each nonce's newest attempt exists and is on that nonce. -/
def St.Wf (s : St) : Prop := ∀ (n : ℕ) (nr : NonceRec) (i : ℕ), s.nonces[n]? = some nr → nr.last = some i →
  ∃ t, s.attempts[i]? = some t ∧ t.nonce = n
theorem wf_empty : St.empty.Wf := fun n nr i h _ => by simp [St.empty] at h

theorem host_wf {quiet : Bool} {mu : Bytes → Bytes} {k : Kern} {x : Empty ⊕ Ask} {s : St} (hs : s.Wf) :
    ∀ r ∈ (host quiet mu k x s).support, r.2.Wf := by
  intro r hr
  rcases host_step hr with e | ⟨J, X', e⟩ | ⟨n, nr, P, msg, g, -, h, -, e⟩ | ⟨a, t, nr, h, h2, -, hl, ⟨-, e⟩ | e⟩ <;>
    rw [e]
  · exact hs
  · intro m nr' i hm hl
    simp only [St.addNonce, List.getElem?_append] at hm ⊢
    split_ifs at hm with hlt
    · exact hs m nr' i hm hl
    · obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hm
      simp at hl
  · intro m nr' i hm hl
    simp only [St.addAttempt, List.getElem?_set] at hm ⊢
    split_ifs at hm with hnm hlt
    · obtain rfl := Option.some.inj hm
      obtain rfl := Option.some.inj hl
      exact ⟨_, List.getElem?_concat_length, hnm⟩
    · obtain ⟨t, ht, htn⟩ := hs m nr' i hm hl
      refine ⟨t, ?_, htn⟩
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 ht).1, ht]
  all_goals
    intro m nr' i hm hl
    simp only [St.reveal, St.revealQuiet, List.getElem?_set] at hm ⊢
    split_ifs at hm with hnm hlt
    · obtain rfl := Option.some.inj hm
      obtain ⟨t', ht', htn'⟩ := hs t.nonce nr i h2 hl
      exact ⟨t', ht', htn'.trans hnm⟩
    · exact hs m nr' i hm hl
end Nunatak.Cut
