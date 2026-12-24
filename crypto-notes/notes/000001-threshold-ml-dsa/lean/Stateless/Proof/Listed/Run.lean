import Stateless.Statement
import Nunatak.Proof.Runs
import Gyre.Online.Proof.Plan
/-! # A run of the game of listed values as a recursion

With fixed functions in place of the hash and of ExpandA, no program of the game makes a call, so each step of the parties
has a distribution. This file writes the parties as a host whose answers are distributions (`kHost`), on the game's state
beside the list of the nonces' places in the order in which they were made. An attempt is answered by a kernel, which sees
the nonce's whole record. A run against the game's parties is a run against this host (`host_of`, `play_eq`). -/
noncomputable section
namespace Stateless.Listed
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open Nunatak (NoncePiece View cOf)
open scoped BigOperators ENNReal

/-- The place of a nonce: its `μ` and its index. -/
abbrev Key := Bytes × ℕ
/-- The game's state beside the places of the nonces, in the order in which they were made. -/
abbrev St := State × List Key
/-- What an answer gives: the nonce's pieces from then on, the outcome, and whether the run stops. -/
abbrev Res := (Party → NoncePiece) × Outcome × Bool
/-- An answer as a kernel: from the attempt's index in the run, whether it is late, the nonce's record, the adversary's
attempt pieces, the message and `μ`, the distribution of what the answer gives. -/
abbrev Kern := ℕ → Prop → NonceRec → (Party → AttemptPiece) → Bytes → Bytes → PMF Res
/-- The kernel of an answer that makes no calls. -/
def Kern.of (ans : Answer Empty fun _ => Unit) : Kern := fun j late r P msg mu => law (ans j late r.X r.last P msg mu)

section Host
variable (H : Bytes → Out) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq)

/-- What the parties show of an attempt whose answer gives `res`. -/
def shownOf (mu : Bytes) (r : NonceRec) (late : Prop) [Decidable late] (res : Res) : Shown :=
  ((res.2.1.1.1.1, res.2.1.1.1.2.1),
    if r.found = none ∧ PassesLow t (cOf H mu res.2.1.1.1.1) res.2.1.1.1.1 res.2.1.1.1.2.1 then some res.2.1.1.1.2.2 else none,
    if late then none else res.2.1.1.2)

/-- The state after an attempt whose answer gives `res`, on the nonce at `(μ, ν)` with record `r`. -/
def next (st : State) (mu : Bytes) (ν : ℕ) (r : NonceRec) (late : Prop) [Decidable late] (res : Res) : State :=
  { st with
    nonces := update st.nonces (mu, ν) (some ⟨res.1, r.count + 1, some st.settled,
      if r.found = none ∧ PassesLow t (cOf H mu res.2.1.1.1.1) res.2.1.1.1.1 res.2.1.1.1.2.1 then some (decide (∀ i, InResponseWindow (res.2.1.1.1.2.2 i))) else r.found⟩)
    settled := st.settled + 1
    given := (if late ∨ res.2.1.1.2 = none then [] else res.2.1.2.toList.map (mu, ·)) ++ st.given
    stopped := st.stopped || res.2.2 }

/-- The state once a nonce with pieces `X` is made at the place `k`. -/
def made (st : State) (k : Key) (X : Party → NoncePiece) : State :=
  { st with nonces := update st.nonces k (some ⟨X, 0, none, none⟩) }

/-- The parties as a host whose answers are distributions, with attempts answered by the kernel `k`. -/
def kHost (k : Kern) : (x : Ask) → St → PMF (x.Reply × St)
  | .nonce msg ν X, (st, ks) =>
    if ν < 1024 ∧ st.nonces (muOf H pk msg, ν) = none then
      (unif NoncePiece).map fun x => (some (gOf (update X J x)),
        (made { st with approved := msg :: st.approved } (muOf H pk msg, ν) (update X J x), ks ++ [(muOf H pk msg, ν)]))
    else PMF.pure (none, ({ st with approved := msg :: st.approved }, ks))
  | .attempt msg ν P, (st, ks) =>
    match st.nonces (muOf H pk msg, ν) with
    | some r =>
      if st.settled < N ∧ r.count < 1024 ∧ st.ResolvedBelow (muOf H pk msg) ν then
        (k st.settled (r.found.isSome ∨ st.SignedBelow (muOf H pk msg) ν) r P msg (muOf H pk msg)).map fun res =>
          (some (shownOf H t (muOf H pk msg) r (r.found.isSome ∨ st.SignedBelow (muOf H pk msg) ν) res),
            (next H t { st with approved := msg :: st.approved } (muOf H pk msg) ν r
              (r.found.isSome ∨ st.SignedBelow (muOf H pk msg) ν) res, ks))
      else PMF.pure (none, ({ st with approved := msg :: st.approved }, ks))
    | none => PMF.pure (none, ({ st with approved := msg :: st.approved }, ks))

theorem resolved_approved (st : State) (a : List Bytes) (mu : Bytes) (ν : ℕ) :
    ({ st with approved := a } : State).ResolvedBelow mu ν ↔ st.ResolvedBelow mu ν := Iff.rfl
theorem signed_approved (st : State) (a : List Bytes) (mu : Bytes) (ν : ℕ) :
    ({ st with approved := a } : State).SignedBelow mu ν ↔ st.SignedBelow mu ν := Iff.rfl

/-- One step of the parties is one step of the host, with the list of places forgotten. -/
theorem host_of (ans : Answer Empty fun _ => Unit) (x : Ask) (s : St) :
    (kHost H J N pk t (Kern.of ans) x s).map (fun r => (r.1, r.2.1)) = law (host H J N pk t ans x s.1) := by
  obtain ⟨st, ks⟩ := s
  cases x with
  | nonce msg ν X =>
    simp only [kHost, host]
    by_cases hc : ν < 1024 ∧ st.nonces (muOf H pk msg, ν) = none
    · rw [if_pos hc, if_pos hc, Gyre.Online.law_bind, Gyre.Online.law_sample, PMF.map_comp, ← PMF.bind_pure_comp]
      refine congrArg _ (funext fun x => ?_)
      rw [Gyre.Online.law_pure]; rfl
    · rw [if_neg hc, if_neg hc, Gyre.Online.law_pure, PMF.pure_map]
  | attempt msg ν P =>
    simp only [kHost, host, resolved_approved, signed_approved]
    rcases h : st.nonces (muOf H pk msg, ν) with _ | r
    · rw [Gyre.Online.law_pure, PMF.pure_map]
    · dsimp only
      by_cases hc : st.settled < N ∧ r.count < 1024 ∧ st.ResolvedBelow (muOf H pk msg) ν
      · rw [if_pos hc, if_pos hc, Gyre.Online.law_bind, PMF.map_comp, ← PMF.bind_pure_comp]
        refine congrArg _ (funext fun res => ?_)
        rw [Gyre.Online.law_pure]; rfl
      · rw [if_neg hc, if_neg hc, Gyre.Online.law_pure, PMF.pure_map]
end Host

section Run
variable (H : Bytes → Out) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq)

/-- A forger once it has its key. -/
abbrev Run := Prog Ask Ask.Reply (Bytes × Sig)
/-- The stock verifier's verdict under a fixed hash. -/
def valid (o : Bytes × Sig) : ℝ≥0∞ := law (accepts (fixedHash H) 55 pk o.1 o.2) True
/-- The game's win at the end of a run. -/
def wins (o : Bytes × Sig) (s : St) : ℝ≥0∞ :=
  valid H pk o * ind ((o.1 ∉ s.1.approved ∨ (muOf H pk o.1, o.2) ∉ s.1.given) ∧ s.1.stopped = false)
/-- The mean of `last` at the end of a run from the state `s`, with attempts answered by the kernel `k`. -/
def val (k : Kern) (last : Bytes × Sig → St → ℝ≥0∞) (p : Run) (s : St) : ℝ≥0∞ :=
  mean (lawWith (kHost H J N pk t k) p s) fun r => last r.1 r.2

theorem valid_le_one (o : Bytes × Sig) : valid H pk o ≤ 1 := PMF.coe_le_one _ _
theorem wins_le_one (o : Bytes × Sig) (s : St) : wins H pk o s ≤ 1 := mul_le_one' (valid_le_one H pk o) (ind_le_one _)
theorem wins_stopped (o : Bytes × Sig) (s : St) (h : s.1.stopped = true) : wins H pk o s = 0 := by
  simp [wins, h]
theorem val_le_one (k : Kern) {last : Bytes × Sig → St → ℝ≥0∞} (h : ∀ o s, last o s ≤ 1) (p : Run) (s : St) :
    val H J N pk t k last p s ≤ 1 := mean_le_one _ fun r => h r.1 r.2
end Run

/-- A served run followed by any last step is the mean over `lawWith` of that step. -/
theorem serve_law {Q α β σ : Type} {R : Q → Type} (h : (x : Q) → σ → Gyre.Online.Closed (R x × σ))
    (fin : α × σ → Gyre.Online.Closed β) (φ : β → ℝ≥0∞) (p : Prog Q R α) (st : σ) :
    mean (law (p.serve h st >>= fin)) φ = mean (lawWith (fun x s => law (h x s)) p st) fun r => mean (law (fin r)) φ := by
  induction p generalizing st with
  | ret o => simp only [Prog.serve, lawWith, mean_pure]; rfl
  | draw q k ih =>
    refine (congrArg (mean · φ) (Gyre.Online.law_draw q _)).trans ?_
    simp only [lawWith, mean_bind]
    exact congrArg _ (funext fun b => ih b st)
  | ask x k ih =>
    simp only [Prog.serve, bind_eq, Law.bind_assoc]
    rw [Gyre.Online.law_bind', mean_bind]
    simp only [lawWith, mean_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)

/-- The game `play` is the recursion `val` with the win at the end. -/
theorem play_eq (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ) (B : Forger) (a : Rho × Mat) (s : Pair)
    (ans : Answer Empty fun _ => Unit) :
    law (play H expandA J N B a s ans) True =
      val H J N (PK.of a (image a.2 s)) (image a.2 s) (Kern.of ans) (wins H (PK.of a (image a.2 s)))
        (B (a, image a.2 s)) (State.empty, []) := by
  rw [← mean_ind_true]
  refine (serve_law _ _ ind (B (a, image a.2 s)) State.empty).trans ?_
  have e := lawWith_abs (h := kHost H J N (PK.of a (image a.2 s)) (image a.2 s) (Kern.of ans)) Prod.fst
    (h' := fun x st => law (host H J N (PK.of a (image a.2 s)) (image a.2 s) ans x st))
    (fun x s => host_of H J N _ _ ans x s) (B (a, image a.2 s)) (State.empty, [])
  refine (congrArg (fun d => mean d _) e.symm).trans ?_
  rw [mean_map]
  unfold val
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨⟨m, σ⟩, st, ks⟩ := r
  refine (congrArg (mean · ind) (Gyre.Online.law_bind' (accepts (fixedHash H) 55 (PK.of a (image a.2 s)) m σ) _)).trans ?_
  rw [mean_bind, wins, valid, ← mean_ind_true, ← mean_mul_const]
  exact congrArg _ (funext fun b => by
    rw [← ind_and]; exact (congrArg (mean · ind) (Gyre.Online.law_ret _)).trans (mean_pure _ _))

/-! ## One step of the host -/
section Steps
variable (H : Bytes → Out) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq)

/-- The state after one step of the host: the same state, a new nonce, or an attempt answered by the kernel. -/
theorem host_step {k : Kern} {x : Ask} {s : St} {r : x.Reply × St} (hr : r ∈ (kHost H J N pk t k x s).support) :
    (r.2.1.settled = s.1.settled ∧ r.2.1.given = s.1.given ∧ r.2.1.stopped = s.1.stopped) ∨
    ∃ (msg : Bytes) (ν : ℕ) (P : Party → AttemptPiece) (nr : NonceRec), ∃ res ∈ (k s.1.settled
      (nr.found.isSome ∨ s.1.SignedBelow (muOf H pk msg) ν) nr P msg (muOf H pk msg)).support,
      x = .attempt msg ν P ∧ s.1.nonces (muOf H pk msg, ν) = some nr ∧ s.1.settled < N ∧ nr.count < 1024 ∧
      s.1.ResolvedBelow (muOf H pk msg) ν ∧
      r.2 = (next H t { s.1 with approved := msg :: s.1.approved } (muOf H pk msg) ν nr
        (nr.found.isSome ∨ s.1.SignedBelow (muOf H pk msg) ν) res, s.2) := by
  obtain ⟨st, ks⟩ := s
  cases x with
  | nonce msg ν X =>
    left
    simp only [kHost] at hr
    split_ifs at hr
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨rfl, rfl, rfl⟩
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨rfl, rfl, rfl⟩
  | attempt msg ν P =>
    simp only [kHost] at hr
    rcases h : st.nonces (muOf H pk msg, ν) with _ | nr
    · rw [h] at hr; left; rw [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨rfl, rfl, rfl⟩
    · rw [h] at hr
      dsimp only at hr
      by_cases hc : st.settled < N ∧ nr.count < 1024 ∧ st.ResolvedBelow (muOf H pk msg) ν
      · rw [if_pos hc] at hr
        obtain ⟨res, hres, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        right
        exact ⟨msg, ν, P, nr, res, hres, rfl, h, hc.1, hc.2.1, hc.2.2, rfl⟩
      · rw [if_neg hc, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; left; exact ⟨rfl, rfl, rfl⟩

theorem host_settled {k : Kern} {x : Ask} {s : St} {r : x.Reply × St} (hr : r ∈ (kHost H J N pk t k x s).support) :
    s.1.settled ≤ r.2.1.settled := by
  rcases host_step H J N pk t hr with ⟨e, -, -⟩ | ⟨msg, ν, P, nr, res, -, -, -, -, -, -, e⟩
  · rw [e]
  · rw [e]; simp [next]

theorem host_stopped {k : Kern} {x : Ask} {s : St} (hs : s.1.stopped = true) :
    ∀ r ∈ (kHost H J N pk t k x s).support, r.2.1.stopped = true := by
  intro r hr
  rcases host_step H J N pk t hr with ⟨-, -, e⟩ | ⟨msg, ν, P, nr, res, -, -, -, -, -, -, e⟩
  · rw [e, hs]
  · rw [e]; simp [next, hs]

theorem host_congr {k k' : Kern} (x : Ask) (s : St) (h : k s.1.settled = k' s.1.settled) :
    kHost H J N pk t k x s = kHost H J N pk t k' x s := by
  obtain ⟨st, ks⟩ := s
  cases x with
  | nonce msg ν X => rfl
  | attempt msg ν P => simp only [kHost]; rw [show k st.settled = k' st.settled from h]

/-- A run reads only the answers to attempts still to come. -/
theorem val_later {F F' : Kern} {last : Bytes × Sig → St → ℝ≥0∞} (p : Run) (s : St)
    (h : ∀ j, s.1.settled ≤ j → F j = F' j) : val H J N pk t F last p s = val H J N pk t F' last p s := by
  unfold val
  rw [lawWith_congr (Inv := fun u : St => s.1.settled ≤ u.1.settled)
    (fun x u hu => host_congr H J N pk t x u (h _ hu))
    (fun x u hu r hr => le_trans hu (host_settled H J N pk t hr)) p le_rfl]

/-- From a stopped state, a last value that is zero on stopped states has mean zero. -/
theorem val_stopped (k : Kern) {last : Bytes × Sig → St → ℝ≥0∞} (hl : ∀ o s, s.1.stopped = true → last o s = 0)
    (p : Run) {s : St} (hs : s.1.stopped = true) : val H J N pk t k last p s = 0 :=
  Nunatak.mean_lawWith_of_dead (Inv := fun _ => True) (Dead := fun u : St => u.1.stopped = true)
    (fun _ _ _ hu r hr => ⟨trivial, host_stopped H J N pk t hu r hr⟩) (fun r hr => hl r.1 r.2 hr) p trivial hs
end Steps

/-! ## Four answers to one attempt, and a value that one attempt reads -/
section Hop
variable (H : Bytes → Out) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq)

/-- Two answers give the same to the rest of a run: the same nonce pieces, view and stop, and if the attempt is not late
the same release, and the same signature where something is released. -/
def Alike (late : Prop) (z z' : Res) : Prop :=
  z.1 = z'.1 ∧ z.2.1.1.1 = z'.2.1.1.1 ∧ z.2.2 = z'.2.2 ∧
    (¬ late → z.2.1.1.2 = z'.2.1.1.2 ∧ (z.2.1.1.2 ≠ none → z.2.1.2 = z'.2.1.2))

/-- What the rest of a run reads of an answer. -/
def keyOf (late : Prop) (z : Res) : (Party → NoncePiece) × View × Option Rel × Option Sig × Bool :=
  (z.1, z.2.1.1.1, if late then none else z.2.1.1.2, if late ∨ z.2.1.1.2 = none then none else z.2.1.2, z.2.2)

theorem alike_of_key {late : Prop} {z z' : Res} (h : keyOf late z = keyOf late z') : Alike late z z' := by
  simp only [keyOf, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h5, fun hl => ?_⟩
  simp only [hl, if_false, false_or] at h3 h4
  refine ⟨h3, fun hn => ?_⟩
  rw [if_neg hn, if_neg (h3 ▸ hn)] at h4
  exact h4

theorem shown_alike (mu : Bytes) (r : NonceRec) (late : Prop) [Decidable late] {z z' : Res} (h : Alike late z z') :
    shownOf H t mu r late z = shownOf H t mu r late z' := by
  obtain ⟨-, h2, -, h4⟩ := h
  unfold shownOf
  rw [h2]
  by_cases hl : late
  · simp only [hl, if_true]
  · simp only [hl, if_false, (h4 hl).1]

theorem next_alike (st : State) (mu : Bytes) (ν : ℕ) (r : NonceRec) (late : Prop) [Decidable late] {z z' : Res}
    (h : Alike late z z') : next H t st mu ν r late z = next H t st mu ν r late z' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold next
  rw [h1, h2, h3]
  by_cases hl : late
  · simp only [hl, true_or, if_true]
  · obtain ⟨e1, e2⟩ := h4 hl
    by_cases hn : z.2.1.1.2 = none
    · simp only [hl, false_or, hn, ← e1, if_true]
    · simp only [hl, false_or, hn, ← e1, if_false, e2 hn]

/-- **One hop.** An inequality between four answers to attempt `τ`, for every test of the rest of the run that reads an
answer as the run does and is zero once the run stops, carries over to the four runs. -/
theorem hop {F1 F2 F3 F4 : Kern} {τ : ℕ} {δ : ℝ≥0∞} {last : Bytes × Sig → St → ℝ≥0∞}
    (hl1 : ∀ o s, last o s ≤ 1) (hls : ∀ o s, s.1.stopped = true → last o s = 0)
    (hF : ∀ j, j ≠ τ → F2 j = F1 j ∧ F3 j = F1 j ∧ F4 j = F1 j)
    (hs : ∀ late r P msg (ψ : Res → ℝ≥0∞), (∀ z, ψ z ≤ 1) → (∀ z z', Alike late z z' → ψ z = ψ z') →
      (∀ z, z.2.2 = true → ψ z = 0) →
      mean (F1 τ late r P msg (muOf H pk msg)) ψ + mean (F2 τ late r P msg (muOf H pk msg)) ψ ≤
        mean (F3 τ late r P msg (muOf H pk msg)) ψ + mean (F4 τ late r P msg (muOf H pk msg)) ψ + δ) (p : Run) (s : St) :
    val H J N pk t F1 last p s + val H J N pk t F2 last p s ≤
      val H J N pk t F3 last p s + val H J N pk t F4 last p s + δ := by
  induction p generalizing s with
  | ret o => simp only [val, lawWith, mean_pure]; exact le_self_add
  | draw q k ih =>
    simp only [val, lawWith, mean_bind] at ih ⊢
    rw [← mean_add, ← mean_add, ← mean_add_const]
    exact mean_mono q fun b _ => ih b s
  | ask x k ih =>
    have vask (F : Kern) : val H J N pk t F last (.ask x k) s =
        mean (kHost H J N pk t F x s) fun r => val H J N pk t F last (k r.1) r.2 := by
      simp only [val, lawWith, mean_bind]
    rw [vask, vask, vask, vask]
    have same (h2 : kHost H J N pk t F2 x s = kHost H J N pk t F1 x s)
        (h3 : kHost H J N pk t F3 x s = kHost H J N pk t F1 x s)
        (h4 : kHost H J N pk t F4 x s = kHost H J N pk t F1 x s) :
        (mean (kHost H J N pk t F1 x s) fun r => val H J N pk t F1 last (k r.1) r.2) +
          (mean (kHost H J N pk t F2 x s) fun r => val H J N pk t F2 last (k r.1) r.2) ≤
        (mean (kHost H J N pk t F3 x s) fun r => val H J N pk t F3 last (k r.1) r.2) +
          (mean (kHost H J N pk t F4 x s) fun r => val H J N pk t F4 last (k r.1) r.2) + δ := by
      rw [h2, h3, h4, ← mean_add, ← mean_add, ← mean_add_const]
      exact mean_mono _ fun r _ => ih r.1 r.2
    by_cases hτ : s.1.settled = τ
    swap
    · exact same (host_congr H J N pk t x s (hF _ hτ).1) (host_congr H J N pk t x s (hF _ hτ).2.1)
        (host_congr H J N pk t x s (hF _ hτ).2.2)
    obtain ⟨st, ks⟩ := s
    cases x with
    | nonce msg ν X => exact same rfl rfl rfl
    | attempt msg ν P =>
      simp only [kHost]
      rcases hn : st.nonces (muOf H pk msg, ν) with _ | r
      · simp only [mean_pure]; exact ih _ _
      · dsimp only
        by_cases hc : st.settled < N ∧ r.count < 1024 ∧ st.ResolvedBelow (muOf H pk msg) ν
        swap
        · simp only [if_neg hc, mean_pure]; exact ih _ _
        simp only [if_pos hc, mean_map]
        have hτ' : st.settled = τ := hτ
        set mu := muOf H pk msg
        set late := r.found.isSome ∨ st.SignedBelow mu ν
        have later (F : Kern) (hF' : ∀ j, j ≠ τ → F j = F1 j) (res : Res) :
            val H J N pk t F last (k (some (shownOf H t mu r late res)))
              (next H t { st with approved := msg :: st.approved } mu ν r late res, ks) =
            val H J N pk t F1 last (k (some (shownOf H t mu r late res)))
              (next H t { st with approved := msg :: st.approved } mu ν r late res, ks) :=
          val_later H J N pk t _ _ fun j hj => hF' j (by simp only [next] at hj; omega)
        have eF (F : Kern) : F st.settled = F τ := by rw [hτ']
        set ψ : Res → ℝ≥0∞ := fun res => val H J N pk t F1 last (k (some (shownOf H t mu r late res)))
          (next H t { st with approved := msg :: st.approved } mu ν r late res, ks) with hψ
        have e (F : Kern) (hF' : ∀ j, j ≠ τ → F j = F1 j) :
            (mean (F st.settled late r P msg mu) fun res => val H J N pk t F last (k (some (shownOf H t mu r late res)))
              (next H t { st with approved := msg :: st.approved } mu ν r late res, ks)) =
            mean (F τ late r P msg mu) ψ := by
          rw [eF F]; exact congrArg _ (funext fun res => later F hF' res)
        rw [e F1 (fun _ _ => rfl), e F2 (fun j hj => (hF j hj).1), e F3 (fun j hj => (hF j hj).2.1),
          e F4 (fun j hj => (hF j hj).2.2)]
        refine hs late r P msg ψ (fun z => val_le_one H J N pk t _ hl1 _ _) (fun z z' hz => ?_) (fun z hz => ?_)
        · simp only [hψ, shown_alike H t mu r late hz, next_alike H t _ mu ν r late hz]
        · exact val_stopped H J N pk t F1 hls _ (by simp [next, hz])

/-- **A draw moved into the one attempt that reads it.** -/
theorem mix {β : Type} (ν : PMF β) (G : β → Kern) (Fm : Kern) (τ : ℕ) (hj : ∀ b j, j ≠ τ → G b j = Fm j)
    (hτ : ∀ late r P msg mu, Fm τ late r P msg mu = ν.bind fun b => G b τ late r P msg mu)
    (last : Bytes × Sig → St → ℝ≥0∞) (p : Run) (s : St) :
    mean ν (fun b => val H J N pk t (G b) last p s) = val H J N pk t Fm last p s := by
  unfold val
  rw [← mean_bind]
  refine congrArg (mean · _) (Nunatak.lawWith_mix ν (Used := fun u : St => τ < u.1.settled)
    (fun x u b hu => host_congr H J N pk t x u (hj b _ (Nat.ne_of_gt hu)))
    (fun x u hu r hr => lt_of_lt_of_le hu (host_settled H J N pk t hr)) (fun x u hu => ?_) p s)
  by_cases hu' : u.1.settled = τ
  swap
  · exact Or.inl fun b => host_congr H J N pk t x u (hj b _ hu')
  obtain ⟨st, ks⟩ := u
  cases x with
  | nonce msg ν' X => exact Or.inl fun b => rfl
  | attempt msg ν' P =>
    rcases hn : st.nonces (muOf H pk msg, ν') with _ | r
    · exact Or.inl fun b => by simp only [kHost, hn]
    · by_cases hc : st.settled < N ∧ r.count < 1024 ∧ st.ResolvedBelow (muOf H pk msg) ν'
      swap
      · exact Or.inl fun b => by simp only [kHost, hn, if_neg hc]
      refine Or.inr ⟨?_, fun b r' hr' => ?_⟩
      · simp only [kHost, hn, if_pos hc]
        dsimp only at hu'
        rw [hu', hτ, PMF.map_bind]
      · simp only [kHost, hn, if_pos hc] at hr'
        obtain ⟨res, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr'
        dsimp only at hu' ⊢
        simp only [next]
        omega
end Hop

/-! ## Places, and hosts that agree -/
section Wf
variable (H : Bytes → Out) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq)

/-- Each nonce's newest attempt comes before the count of settled attempts. -/
def Wf (s : St) : Prop := ∀ (key : Key) (r : NonceRec) (p : ℕ), s.1.nonces key = some r → r.last = some p → p < s.1.settled

theorem wf_empty : Wf ((State.empty, []) : St) := fun _ _ _ h _ => by simp [State.empty] at h

theorem host_wf {k : Kern} {x : Ask} {s : St} (hs : Wf s) : ∀ r ∈ (kHost H J N pk t k x s).support, Wf r.2 := by
  intro r hr
  obtain ⟨st, ks⟩ := s
  cases x with
  | nonce msg ν X =>
    simp only [kHost] at hr
    split_ifs at hr
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      intro key r' p h hl
      simp only [made] at h ⊢
      by_cases e : key = (muOf H pk msg, ν)
      · rw [update_apply, if_pos e] at h
        obtain rfl := Option.some.inj h
        simp at hl
      · rw [update_apply, if_neg e] at h
        exact hs key r' p h hl
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hs
  | attempt msg ν P =>
    simp only [kHost] at hr
    rcases h : st.nonces (muOf H pk msg, ν) with _ | nr
    · rw [h] at hr; rw [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hs
    · rw [h] at hr
      dsimp only at hr
      by_cases hc : st.settled < N ∧ nr.count < 1024 ∧ st.ResolvedBelow (muOf H pk msg) ν
      · rw [if_pos hc] at hr
        obtain ⟨res, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        intro key r' p h' hl
        simp only [next] at h' ⊢
        by_cases e : key = (muOf H pk msg, ν)
        · rw [update_apply, if_pos e] at h'
          obtain rfl := Option.some.inj h'
          simp only [Option.some.injEq] at hl
          omega
        · rw [update_apply, if_neg e] at h'
          exact Nat.lt_succ_of_lt (hs key r' p h' hl)
      · rw [if_neg hc, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hs

/-- Two kernels that agree wherever the host may call them from the state `s` give one step there. -/
theorem host_congr' {k k' : Kern} (x : Ask) (s : St)
    (h : ∀ msg ν P r, s.1.nonces (muOf H pk msg, ν) = some r →
      k s.1.settled (r.found.isSome ∨ s.1.SignedBelow (muOf H pk msg) ν) r P msg (muOf H pk msg) =
        k' s.1.settled (r.found.isSome ∨ s.1.SignedBelow (muOf H pk msg) ν) r P msg (muOf H pk msg)) :
    kHost H J N pk t k x s = kHost H J N pk t k' x s := by
  obtain ⟨st, ks⟩ := s
  cases x with
  | nonce msg ν X => rfl
  | attempt msg ν P =>
    simp only [kHost]
    rcases hn : st.nonces (muOf H pk msg, ν) with _ | r
    · rfl
    · dsimp only
      rw [h msg ν P r hn]
end Wf
end Stateless.Listed
