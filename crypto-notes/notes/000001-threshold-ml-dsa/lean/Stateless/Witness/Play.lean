import Stateless.Statement
import Gyre.Online.Proof.Plan
/-! # The games can be played and won

Controls for the claims of `Statement.Sessions` and `Statement.Listed`. Under a constant hash a forger that asks nothing wins
both games with certainty, so no claim is empty (`listed_won`, `sessions_won`). The cap on the count of attempts is a condition
of winning: a forger that runs one session that lists one attempt, and then forges, loses the game with cap 0 and wins it
with cap 1 (`busy_loses`, `busy_wins`). Step 9 refuses an entry on an opened attempt that shows neither a failure of (T3) nor
a final claim (`empty_refused`). -/
noncomputable section
namespace Stateless.Witness
open Classical Function Common Stateless
open Nunatak (G NoncePiece View cOf ctOf dither signature top)
open scoped BigOperators

theorem law_of_leaves (c : Prop) (p : Prog Empty (fun _ => Unit) Prop) (h : Leaves (· = c) p) :
    LowerBounds.Exact.law p = PMF.pure c := by
  induction p with
  | ret a => cases (show a = c from h); exact Gyre.Online.law_pure _
  | draw p k ih => rw [Gyre.Online.law_draw, funext fun b => ih b (h b), PMF.bind_const]
  | ask x k ih => exact x.elim
theorem pr_of_leaves_true (H E) (p : (World.plain H E).Prog Prop) (h : Leaves (· = True) p) :
    (World.plain H E).Pr p = 1 := by
  have := law_of_leaves True p h
  show (LowerBounds.Exact.law p True).toReal = 1
  rw [this]; simp
theorem pr_of_leaves_false (H E) (p : (World.plain H E).Prog Prop) (h : Leaves (· = False) p) :
    (World.plain H E).Pr p = 0 := by
  have := law_of_leaves False p h
  show (LowerBounds.Exact.law p True).toReal = 0
  rw [this]; simp [PMF.pure_apply]

/-- A hash whose every answer is zero. -/
def H0 : Bytes → Out := fun _ _ => 0
/-- A signature that the stock verifier accepts under `H0` on every message. -/
def sig0 : Sig := ⟨take 48 (H0 []), 0, fun _ => false⟩
theorem valid0 (x : Bytes) : (size (centred sig0.z) < 524288 - 196 ∧ sig0.ct = take 48 (H0 x)) ∧ weight sig0.h ≤ 55 := by
  refine ⟨⟨?_, congrArg (take 48) rfl⟩, by simp [weight, sig0]⟩
  have : centred sig0.z = 0 := by funext k; simp [centred, sig0]
  rw [this]; simp [size]

/-- **The game of listed values can be won.** -/
theorem listed_won (E : Rho → Mat) (J : Party) :
    (World.plain H0 E).Pr (Listed.game H0 E J 0 fun _ => pure ([], sig0)) = 1 :=
  pr_of_leaves_true _ _ _ fun rho s => eq_true ⟨valid0 _, Or.inl (by simp [Listed.State.empty]), rfl⟩

open Sessions
/-- The adversary's named values, all zero. -/
def named0 : Named := ⟨0, fun _ _ => (0, fun _ _ => (0, 0, 0)), 0⟩
/-- A forger that asks nothing and outputs `sig0` on the empty message. -/
def silent : Forger := ⟨Unit, fun _ => pure (named0, ()), fun _ _ => pure ([], sig0)⟩
/-- **The game of sessions can be won**, at the cap 0. -/
theorem sessions_won (E : Rho → Mat) (J : Party) : (World.plain H0 E).Pr (game H0 E J 0 silent) = 1 :=
  pr_of_leaves_true _ _ _ fun rho s ⟨n, x⟩ own κ => eq_true ⟨valid0 _, Or.inl (by simp), by simp [settledCount]⟩

/-- A session on another message that lists attempt 0 of nonce 0. -/
def S0 : Session := ⟨[1], 0, 1, 2, fun ν => if ν = 0 then some (0, 1) else none⟩
/-- A forger that runs `S0` for nonces and for attempts, and then forges. -/
def busy : Forger := ⟨Unit, fun _ => pure (named0, ()), fun _ _ => do
  let _ ← call (Ask.nonces S0); let _ ← call (Ask.attempts S0); pure ([], sig0)⟩
theorem starts0 (A pk t V held) : Starts H0 pk 3 (respond H0 A pk t 3 V held (.nonces S0) ⟨∅, ∅, ∅⟩).2 S0 := by
  have hD : S0.Distinct := by simp [Session.Distinct, S0]
  refine ⟨hD, fun e he heJ ν => ⟨fun rr hr => ⟨Or.inl ?_, fun x hx => ?_⟩, fun hn ⟨ν', hν', h⟩ => ?_⟩⟩
  · simp only [respond, if_pos hD, Set.empty_union, Set.mem_setOf_eq]
    refine ⟨by simpa using he, heJ, trivial, ν, rfl, ?_⟩
    rw [Option.mem_def] at hr; simp [hr]
  · by_cases hν : ν = 0
    · simp only [S0, hν, if_true, Option.mem_def, Option.some.injEq] at hr; subst hr; simp at hx
    · simp [S0, hν] at hr
  · have : ν' = 0 := by by_contra hne; simp [S0, hne] at h
    subst this; exact absurd hν' (by simp)
theorem book_step (A pk t V held b) (h : Starts H0 pk 3 b S0) : (respond H0 A pk t 3 V held (.attempts S0) b).2 =
    { b with passed := insert S0 b.passed, approved := insert S0.msg b.approved } := by
  simp only [respond]; rw [if_pos h]
theorem book0 (A pk t V held) :
    let b := (respond H0 A pk t 3 V held (.attempts S0) (respond H0 A pk t 3 V held (.nonces S0) ⟨∅, ∅, ∅⟩).2).2
    b.passed = {S0} ∧ [] ∉ b.approved := by
  have hD : S0.Distinct := by simp [Session.Distinct, S0]
  intro b
  simp only [b]
  rw [book_step _ _ _ _ _ _ (starts0 ..)]
  simp only [respond, if_pos hD]
  simp [S0]
theorem count_pos (A pk s F) (b : Book) (hb : b.passed = {S0}) : ¬ settledCount H0 A pk s F b ≤ 0 := by
  unfold settledCount
  rw [not_le, Set.ncard_pos (Set.toFinite _)]
  exact ⟨(S0.label H0 pk, (0, 0)), S0, hb ▸ rfl, rfl, Or.inr ⟨(0, 1), by simp [S0], by simp⟩⟩
theorem count_le (A pk s F) (b : Book) (hb : b.passed = {S0}) : settledCount H0 A pk s F b ≤ 1 := by
  unfold settledCount
  refine (Set.ncard_le_ncard (t := {(S0.label H0 pk, ((0 : Index), (0 : Index)))}) ?_ (Set.toFinite _)).trans
    (by rw [Set.ncard_singleton])
  rintro ⟨l, ν, a⟩ ⟨S, hS, hl, h⟩
  rw [hb] at hS; obtain rfl : S = S0 := hS
  rw [Set.mem_singleton_iff]
  rcases h with ⟨⟨ν', hν', h⟩, -⟩ | ⟨r, hr, ha⟩
  · have : ν' = 0 := by by_contra hne; simp [S0, hne] at h
    subst this; exact absurd hν' (by simp)
  · have hν : ν = 0 := by by_contra hne; simp [S0, hne] at hr
    subst hν
    simp only [S0, if_true, Option.mem_def, Option.some.injEq] at hr; subst hr
    have : a = 0 := Fin.ext (by simpa using ha)
    subst this; rw [hl]
/-- **The cap is a condition of winning.** The forger `busy` loses the game with cap 0. -/
theorem busy_loses (E : Rho → Mat) : (World.plain H0 E).Pr (game H0 E 3 0 busy) = 0 :=
  pr_of_leaves_false _ _ _ fun rho s ⟨n, x⟩ own κ => eq_false fun h => count_pos _ _ _ _ _ (book0 ..).1 h.2.2
/-- The same forger wins the game with cap 1. -/
theorem busy_wins (E : Rho → Mat) : (World.plain H0 E).Pr (game H0 E 3 1 busy) = 1 :=
  pr_of_leaves_true _ _ _ fun rho s ⟨n, x⟩ own κ => eq_true ⟨valid0 _, Or.inl (book0 ..).2, count_le _ _ _ _ _ (book0 ..).1⟩

/-- An entry with an empty claim on every attempt. -/
def emptyFinals : Finals := fun _ => some (⟨∅, 0, 0⟩, none)
/-- **Step 9 tests each entry.** If an attempt is opened as `E₁` finds it, an empty entry there is refused. -/
theorem empty_refused (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (V : Values) (S : Session) (m6 : Claims) (i : Item)
    (hu : UpTo S (Pass7 H pk t V S m6) i) (hp : Pass7 H pk t V S m6 i) : ¬ Takes8 H pk t V S m6 emptyFinals := by
  intro h
  obtain ⟨h1, -⟩ := h i hu hp
  obtain ⟨-, h2⟩ := h1 _ rfl
  rcases h2 with ⟨e, he, k, hk, -⟩ | ⟨hps, -⟩
  · obtain rfl := Option.some.inj he
    simp at hk
  · have : (Sum.inl 0 : Poly) ∈ respPolys := by simp [respPolys]
    rw [← hps] at this
    simp at this
end Stateless.Witness
