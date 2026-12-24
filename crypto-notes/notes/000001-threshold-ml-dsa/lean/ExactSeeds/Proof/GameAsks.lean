import ExactSeeds.Statement.Carried
import ExactSeeds.Proof.FactorTools
import LowerBounds.Exact.Proof.Asks
/-! # What the reduction asks of the stock signer and of the hash

An attempt takes one message at most. So the number of attempts that are ready for a message is a potential that pays for
the calls of the step that takes it. -/
noncomputable section
namespace ExactSeeds
open Classical Common

namespace Proof
open Online
variable {Q₀ Q δ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {o : Q → Bool}

/-- The attempt has taken no message and is not closed. -/
def isReady (r : Rec δ) : Bool := match r.stage with | .ready => true | _ => false
/-- The number of attempts that are ready. -/
def readyCount (st : State δ) : ℕ := st.attempts.countP isReady

theorem countP_set_le {β : Type} {p : β → Bool} (l : List β) (a : ℕ) {r : β} (hr : p r = false) :
    (l.set a r).countP p ≤ l.countP p := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    cases a with
    | zero => simp only [List.set_cons_zero, List.countP_cons, hr]; simp
    | succ a => simp only [List.set_cons_succ, List.countP_cons]; have := ih a; omega
theorem countP_set_lt {β : Type} {p : β → Bool} {l : List β} {a : ℕ} {x r : β} (hx : l[a]? = some x) (hp : p x = true)
    (hr : p r = false) : (l.set a r).countP p + 1 ≤ l.countP p := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y l ih =>
    cases a with
    | zero =>
      obtain rfl : y = x := by simpa using hx
      simp [hp, hr]
    | succ a => simp only [List.set_cons_succ, List.countP_cons]; have := ih (a := a) (by simpa using hx); omega
theorem readyCount_put (st : State δ) (a : ℕ) {r : Rec δ} (hr : isReady r = false) (more : Log) :
    readyCount (st.put a r more) ≤ readyCount st := countP_set_le _ _ hr

theorem pays_ite {β : Type} {φ : β → ℕ} {c : Prop} {_ : Decidable c} {p p' : Prog Q R β} {n : ℕ} (h : Pays o φ p n)
    (h' : Pays o φ p' n) : Pays o φ (if c then p else p') n := by split <;> assumption

/-- The answers make at most `k` marked calls at the step that takes a message, and none at another step. -/
structure Costs (o : Q → Bool) (core : Core Q R δ) (k : ℕ) : Prop where
  make : ∀ j old, (core.make j old).Calls o 0
  spoil : ∀ h, (core.spoil h).Calls o 0
  top : ∀ h m, (core.top h m).Calls o k
  low : ∀ h lie, (core.low h lie).Calls o 0
  nonce : ∀ h c lie, (core.nonce h c lie).Calls o 0
  window : ∀ h c named, (core.window h c named).Calls o 0

theorem host_pays {S : Setting} {up : (y : Q₀) → Prog Q R (R₀ y)} {core : Core Q R δ} {k k' : ℕ}
    (hup : ∀ y, (up y).Calls o k') (hc : Costs o core k) (x : Q₀ ⊕ Ask) (st : State δ) :
    Pays o (fun r => k * readyCount r.2) (host S up core x st)
      (k * readyCount st + k * (Sum.elim (fun _ => false) Ask.isAttempt x).toNat + k' * (Sum.isLeft x).toNat) := by
  have keep {a : ℕ} {r : Rec δ} (hr : isReady r = false) (more : Log) :
      k * readyCount (st.put a r more) ≤ k * readyCount st := Nat.mul_le_mul_left _ (readyCount_put st a hr more)
  rcases x with y | ((_ | a) | a | ⟨a, msg⟩ | ⟨a, lie⟩ | ⟨a, lie⟩ | ⟨a, named⟩ | a)
  · exact Pays.map (b := k * readyCount st) (hup y) (fun _ => le_rfl) (by simp; omega)
  · refine Pays.after (b := k * readyCount st + k) (hc.make _ _) (fun h => Pays.pure ?_) (by simp [Ask.isAttempt])
    simp [readyCount, isReady, Nat.mul_add]
  · simp only [host]
    split
    · split
      · refine Pays.after (b := k * readyCount st + k) (hc.make _ _) (fun h => Pays.pure ?_) (by simp [Ask.isAttempt])
        rename_i r _ _
        have := countP_set_le (p := isReady) st.attempts a (r := { r with stage := .closed }) rfl
        simp only [readyCount, List.countP_append, List.countP_singleton, ← Nat.mul_add_one]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add this (by split <;> omega))
      · exact Pays.pure (by simp only; omega)
    · exact Pays.pure (by simp only; omega)
  · simp only [host]
    split
    · exact Pays.after (hc.spoil _) (fun _ => Pays.pure (keep rfl _)) (by omega)
    · exact Pays.pure (by simp only; omega)
  · simp only [host]
    split
    · rename_i h m hx
      refine Pays.after (b := k * (readyCount st - 1)) (hc.top _ _) (fun r => Pays.pure ?_) ?_
      · have := countP_set_lt (p := isReady) (r := ⟨r.2, .topped, msg⟩) hx rfl rfl
        exact Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt this)
      · have := countP_set_lt (p := isReady) (r := ⟨h, .topped, msg⟩) hx rfl rfl
        have e : k + k * (readyCount st - 1) = k * readyCount st := by
          have e' : readyCount st = readyCount st - 1 + 1 := by unfold readyCount; omega
          conv_rhs => rw [e', Nat.mul_add_one]
          omega
        omega
    · exact Pays.pure (by simp only; omega)
  · simp only [host]
    split
    · exact Pays.after (hc.low _ _) (fun _ => Pays.pure (keep rfl _)) (by omega)
    · exact Pays.pure (by simp only; omega)
  · simp only [host]
    split
    · exact Pays.after (hc.nonce _ _ _) (fun _ => Pays.pure (keep rfl _)) (by omega)
    · exact Pays.pure (by simp only; omega)
  · simp only [host]
    split
    · refine pays_ite ?_ ?_
      · exact Pays.after (hc.window _ _ _) (fun _ => Pays.pure (keep rfl _)) (by omega)
      · exact Pays.pure (by simp only; omega)
    · exact Pays.pure (by simp only; omega)
  · simp only [host]
    split
    · exact Pays.pure ((keep rfl _).trans (by omega))
    · exact Pays.pure (by simp only; omega)

/-- A run that starts `N` attempts and makes `n` oracle calls costs `k N + k' n` marked calls. -/
theorem host_calls {α : Type} {S : Setting} {up : (y : Q₀) → Prog Q R (R₀ y)} {core : Core Q R δ} {k k' N n : ℕ}
    (hup : ∀ y, (up y).Calls o k') (hc : Costs o core k) {P : Prog (Q₀ ⊕ Ask) (Two R₀ Ask.Reply) α}
    (hN : P.Calls (Sum.elim (fun _ => false) Ask.isAttempt) N) (hn : P.Calls Sum.isLeft n) :
    (P.serve (host S up core) ⟨[], []⟩).Calls o (k * N + k' * n) := by
  simpa [readyCount] using serve_pays_two (φ := fun st => k * readyCount st) (host_pays hup hc) hN hn ⟨[], []⟩

section Simulated
variable {hash : Bytes → Prog Q R Out} {k : ℕ} (hh : ∀ x, (hash x).Calls o k) (S : Setting) (t : Vec 6 Fq) (mu : Bytes)
include hh

theorem allFail_calls (n : ℕ) : (LowerBounds.Exact.allFail hash t mu n).Calls o (n * (2 * k)) :=
  (Prog.Calls.firstSome (Prog.Calls.map (Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ =>
    Prog.Calls.bind_le (b := 0) (Prog.Calls.challengeOf hh _ _) (fun _ => Prog.Calls.pure _ _) le_rfl)) n).map
theorem round_calls (L : ℕ) : (LowerBounds.Exact.round hash L t mu).Calls o ((2 * L + 2) * k) := by
  refine Prog.Calls.sample_bind fun b => Prog.Calls.ite ?_ (Prog.Calls.sample_bind fun i => ?_)
  · exact Prog.Calls.bind_le (b := L * (2 * k)) (allFail_calls hh t mu 1)
      (fun _ => Prog.Calls.ite (allFail_calls hh t mu L).map (Prog.Calls.pure _ _)) (le_of_eq (by ring))
  · refine (allFail_calls hh t mu i).map.mono ?_
    calc (i : ℕ) * (2 * k) ≤ (L + 1) * (2 * k) := Nat.mul_le_mul_right _ i.2.le
      _ = (2 * L + 2) * k := by ring
theorem refused_calls : (refused hash S t mu).Calls o (420 * (2 * k)) :=
  (Prog.Calls.firstSome (Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (b := 0) (Prog.Calls.challengeOf hh _ _)
    (fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _) le_rfl) 420).map
/-- The simulated answers call the hash and the signer only at the step that takes a message. -/
theorem simulated_costs (L : ℕ) (a : Rho × Mat) {signer : Bytes → Prog Q R (Option Sig)} {j : ℕ}
    (hs : ∀ m, (signer m).Calls o j) : Costs o (simulated hash S L a t signer) ((600 * L + 1442) * k + j) where
  make _ _ := Prog.Calls.pure _ _
  spoil _ := Prog.Calls.sample _ _
  top _ msg := by
    have last (mu : Bytes) (x : Option Sig) :
        (x.elim (refused hash S t mu) (accepted hash a.2 t) >>= fun p => (pure (p.w1, p) : Prog Q R _)).Calls o (840 * k) := by
      refine Prog.Calls.bind_le (a := 840 * k) (b := 0) ?_ (fun _ => Prog.Calls.pure _ _) le_rfl
      cases x with
      | none => exact (refused_calls hh S t mu).mono (le_of_eq (by ring))
      | some σ => exact Prog.Calls.bind_le (b := 0) (hh _) (fun _ => Prog.Calls.pure _ _) (by omega)
    refine Prog.Calls.bind_le (b := 300 * ((2 * L + 2) * k) + (j + 840 * k)) (Prog.Calls.digest hh _ _) (fun mu => ?_)
      (le_of_eq (by ring))
    refine Prog.Calls.bind (Prog.Calls.firstSome (round_calls hh t mu L) 300) fun z => ?_
    dsimp only
    split
    · exact Prog.Calls.bind (hs msg) (last mu)
    · exact (last mu none).mono (by omega)
  low p lie := Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.sample _ _).map
  nonce p c lie := Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.sample _ _).map
  window p c named := by
    have last (u : Vec 6 ℤ) : (opening (Q := Q) (R := R) S t p.w1 p.c u c named).Calls o 0 :=
      Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
    show Prog.Calls o (if c = true then _ else _) 0
    split
    · exact last _
    · exact Prog.Calls.sample_bind last
end Simulated

/-- The same where oracle calls cost no marked call, so that their number does not count. -/
theorem host_calls_zero {α : Type} {S : Setting} {up : (y : Q₀) → Prog Q R (R₀ y)} {core : Core Q R δ} {k N : ℕ}
    (hup : ∀ y, (up y).Calls o 0) (hc : Costs o core k) {P : Prog (Q₀ ⊕ Ask) (Two R₀ Ask.Reply) α}
    (hN : P.Calls (Sum.elim (fun _ => false) Ask.isAttempt) N) : (P.serve (host S up core) ⟨[], []⟩).Calls o (k * N) := by
  simpa [readyCount] using serve_pays (φ := fun st => k * readyCount st)
    (fun x st => by simpa using host_pays (S := S) hup hc x st) hN ⟨[], []⟩

/-- **The reduction asks for at most one signature for each attempt.** -/
theorem asks : Asks := by
  intro W S L N B hB pk
  have := host_calls_zero (S := S) (o := Sum.isRight)
    (up := fun y => call (R := Two W.R fun _ => Option Sig) (Sum.inl y)) (fun y => Prog.Calls.call_zero rfl _)
    (simulated_costs (k := 0) (fun x => LowerBounds.Exact.up_calls W (W.hash x) 0) S pk.2 L pk.1
      (signer := fun m => call (R := Two W.R fun _ => Option Sig) (Sum.inr m)) fun m => Prog.Calls.call_one _) (hB pk)
  exact (Prog.Calls.map (f := Prod.fst) this).mono (by simp)

/-- **The oracle calls of the reduction.** -/
theorem hashes : Hashes := by
  intro W S L N n B hh hB hn pk
  have := host_calls (S := S) (o := Sum.isLeft)
    (up := fun y => call (R := Two W.R fun _ => Option Sig) (Sum.inl y)) (fun y => Prog.Calls.call_one _)
    (simulated_costs (k := 1) (fun x => (LowerBounds.Exact.up_hashes W (hh x)).of_le fun y => by cases y <;> simp) S pk.2 L pk.1
      (signer := fun m => call (R := Two W.R fun _ => Option Sig) (Sum.inr m)) fun m => Prog.Calls.call_zero rfl 0)
    (hB pk) (hn pk)
  exact (Prog.Calls.map (f := Prod.fst) this).mono (by simp)
end Proof
end ExactSeeds
