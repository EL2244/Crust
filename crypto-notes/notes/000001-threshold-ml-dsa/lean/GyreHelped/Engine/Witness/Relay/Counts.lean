import GyreHelped.Engine.Witness.Relay.Rounds
import GyreHelped.Engine.Witness.Relay.Chance
/-! # How many moves the relay makes

One count serves for each kind of move (`Tally`): the relay of an attempt reads 10 coins, starts one process at each honest helper,
calls `G` once for each signer and once more for each corrupt signer, and asks each honest signer for round 3 once. So the signer and
the forger that is built on it lie within the counts of `Realizes` (`relaySigner_bounded`, `relayThenForge_bounded`). -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Luck
open Finset hiding image

variable {p : Setup} {L : Layer.LockField} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {w : Own p L}

theorem calls_of_bind {Q α β : Type} {R : Q → Type} {o : Q → Bool} {q : Prog Q R α} {f : α → Prog Q R β} {n : ℕ}
    (h : (q >>= f).Calls o n) : q.Calls o n := by
  induction q generalizing n with
  | ret x => trivial
  | draw l k ih => exact fun x => ih x (h x)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

/-- The moves that `o` marks are at most: coins (weight `a`), tosses (`b`), calls of `G` (`c`), moves of round 3 (`e`), starts of batches
and helpers' starts of key generation. -/
structure Tally (o : Move p L → Bool) (a b c e : ℕ) : Prop where
  step : ∀ (st : Step p) n, st ≠ .toss → o (st.move n) = false
  coin : ∀ x, (o (.coin x)).toNat ≤ a
  toss : ∀ n, (o (.toss n)).toNat ≤ b
  g : ∀ x, (o (.oracle x)).toNat ≤ c
  three : ∀ x j u v, (o (.round3 x j u v)).toNat ≤ e
  rest : ∀ mv, (match mv with
    | .keygen (.inr _) _ | .receive .. | .join .. | .nonce _ | .handoff .. | .accept .. | .round1 .. | .round2 .. => True
    | _ => False) → o mv = false

section Counts
variable {o : Move p L → Bool} {a b c e : ℕ}
theorem pure_zero {β : Type} (x : β) : (pure x : Prg p L β).Calls o 0 := Prog.Calls.pure _ _
theorem move_le {mv : Move p L} {n : ℕ} (h : (o mv).toNat ≤ n) : (move mv : Prg p L _).Calls o n := (Prog.Calls.call mv).mono h
theorem move_zero {mv : Move p L} (h : o mv = false) : (move mv : Prg p L _).Calls o 0 := Prog.Calls.call_zero h 0
theorem relayKey_calls (h1 : ∀ (st : Step p) n, st ≠ .toss → o (st.move n) = false) (h2 : ∀ x, (o (.coin x)).toNat ≤ a)
    (h3 : ∀ n, (o (.toss n)).toNat ≤ b) (r : Run p) (h4 : ∀ i, o (.keygen (.inr i) r) = false)
    (h5 : ∀ i rc, o (.receive i r rc) = false) :
    (relayKey E sl w r).Calls o (∑ j, (o (.keygen (.inl j) r)).toNat + 21 * (a + p.M * b)) := by
  have h := relayForger_calls (H := fun _ _ => 0) (E := E) (sl := sl) (w := w) h1 h2 h3 coins_key r h4 h5
  unfold relayForger at h
  exact calls_of_bind h
attribute [local irreducible] Circuit.groups Circuit.size Circuit.shows batch in
theorem batch_coins (t : TaskNo p) (A : Mat) : Coins (signOn (0 : _ →ₗ[Fq] Unit) t A 0 0) 10 := by
  unfold signOn; exact coins_batch (g := p.toGeometry) _ _ _ _ _

variable (h : Tally o a b c e)
include h
attribute [local irreducible] Circuit.groups Circuit.size Circuit.shows batch in
theorem relayBatch_calls (r : Run p) (t : TaskNo p) (pk : Rho × Vec 6 Fq) :
    (relayBatch E sl w r t pk).Calls o (∑ j, (o (.start j r t)).toNat + 10 * (a + p.M * b)) := by
  have hc := batch_coins t (E pk.1)
  unfold relayBatch
  generalize signOn (0 : _ →ₗ[Fq] Unit) t (E pk.1) 0 0 = c at hc ⊢
  refine Prog.Calls.bind (each_sum fun j => (Prog.Calls.pure _ _).ite (Prog.Calls.call _)) fun ns => Prog.Calls.bind_le (a := 0)
    (c0_each fun j => (pure_zero _).ite (move_zero (h.rest _ trivial))) (fun _ => ?_) (Nat.zero_add _).le
  exact Prog.Calls.bind_le (b := 0) (drive_calls h.step h.coin h.toss _ _ _ 10 hc) (fun _ => pure_zero _) le_rfl
theorem relayRounds_calls (pk : Rho × Vec 6 Fq) (x : Name p) (own : Layer.Share L p.N) (ks : Fin p.N → Layer.KeyShare L p.N)
    (msg : Bytes) : (relayRounds H E w pk x own ks msg).Calls o
      (∑ j ∈ x.1.req.signers, (if j ∈ p.Cs then c else e) + #x.1.req.signers * c) := by
  unfold relayRounds
  refine Prog.Calls.bind_le (a := 0) (c0_each fun j => ((pure_zero _).ite (move_zero (h.rest _ trivial))).ite (pure_zero _))
    (fun _ => Prog.Calls.bind_le (a := 0) (c0_each fun j => ((pure_zero _).ite (move_zero (h.rest _ trivial))).ite (pure_zero _))
      (fun _ => ?_) (Nat.zero_add _).le) (Nat.zero_add _).le
  refine Prog.Calls.bind ((each_sum (a := fun j => if j ∈ x.1.req.signers then (if j ∈ p.Cs then c else e) else 0)
    fun j => ?_).mono (by rw [Fintype.sum_ite_mem])) fun _ => Prog.Calls.bind_le (b := 0) ((each_sum
      (a := fun j => if j ∈ x.1.req.signers then c else 0) fun j => ?_).mono (by rw [Fintype.sum_ite_mem]; simp))
      (fun _ => pure_zero _) le_rfl
  · split_ifs
    · exact (move_le (h.g _)).bind_le (b := 0) (fun _ => pure_zero _) le_rfl
    · exact Prog.Calls.pure _ _
    · exact move_le (h.three ..)
    · exact pure_zero _
  · split_ifs
    exacts [move_le (h.g _), pure_zero _]
variable (r : Run p) (t : TaskNo p) (S : Finset (Fin p.N)) (level : ℕ) (senders : Finset (Fin p.M)) (l : Fin p.κ) (msg : Bytes)
theorem relayAttempt_calls (K : KeyEnd p) : (relayAttempt H E sl w r t S level senders l msg K).Calls o
    (∑ j, (o (.start j r t)).toNat + 10 * (a + p.M * b) + (∑ j ∈ S, (if j ∈ p.Cs then c else e) + #S * c)) := by
  unfold relayAttempt
  refine (relayBatch_calls h r t K.pk).bind fun B => ?_
  refine Prog.Calls.bind_le (a := 0) (c0_each fun j => (pure_zero _).ite (move_zero (h.rest _ trivial))) (fun hn => ?_)
    (Nat.zero_add _).le
  refine Prog.Calls.bind_le (a := 0) (c0_each fun j => ((pure_zero _).ite (move_zero (h.rest _ trivial))).ite (pure_zero _))
    (fun _ => ?_) (Nat.zero_add _).le
  exact Prog.Calls.bind_le (a := 0) (c0_each fun j => (move_zero (h.rest _ trivial)).ite (pure_zero _))
    (fun _ => relayRounds_calls h _ _ _ _ _) (Nat.zero_add _).le
variable (o a b c e) in
/-- The count of the whole relay. -/
def total : ℕ := ∑ j, (o (.keygen (.inl j) r)).toNat + ∑ j, (o (.start j r t)).toNat + 31 * (a + p.M * b) +
  (∑ j ∈ S, (if j ∈ p.Cs then c else e) + #S * c)
theorem relaySigner_calls : (relaySigner H E sl w r t S level senders l msg).Calls o (total o a b c e r t S) :=
  (relayKey_calls h.step h.coin h.toss r (fun _ => h.rest _ trivial) fun _ _ => h.rest _ trivial).bind_le
    (fun K => (relayAttempt_calls h r t S level senders l msg K).bind_le (b := 0) (fun _ => pure_zero _) le_rfl) (by unfold total; omega)
theorem relayThenForge_calls (out : Bytes) : (relayThenForge H E sl w r t S level senders l msg out).Calls o (total o a b c e r t S) :=
  (relayKey_calls h.step h.coin h.toss r (fun _ => h.rest _ trivial) fun _ _ => h.rest _ trivial).bind_le
    (fun K => (watch_calls (relayAttempt_calls h r t S level senders l msg K)).bind_le (b := 0) (fun _ => pure_zero _) le_rfl)
    (by unfold total; omega)
end Counts

/-- The moves that may call `G`. -/
def readsG : Move p L → Bool | .oracle _ => true | .round3 .. => true | _ => false

theorem tally_tosses : Tally (tosses (p := p) (L := L)) 1 1 0 0 :=
  ⟨fun st n h => by cases st <;> first | rfl | exact (h rfl).elim, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl,
    fun _ _ _ _ => le_rfl, fun mv h => by cases mv <;> first | rfl | exact h.elim⟩
theorem tally_readsG : Tally (readsG (p := p) (L := L)) 0 0 1 1 :=
  ⟨fun st n _ => by cases st <;> rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl,
    fun _ _ _ _ => le_rfl, fun mv h => by cases mv <;> first | rfl | exact h.elim⟩
theorem total_tosses (r : Run p) (t : TaskNo p) (S : Finset (Fin p.N)) :
    total (tosses (p := p) (L := L)) 1 1 0 0 r t S = 31 * (1 + p.M) := by simp [total, tosses]
theorem total_readsG (r : Run p) (t : TaskNo p) (S : Finset (Fin p.N)) :
    total (readsG (p := p) (L := L)) 0 0 1 1 r t S = 2 * #S := by simp [total, readsG]; omega

theorem first_sum : ∑ j : Fin p.M, (decide (j ∈ p.first)).toNat ≤ 1 := by
  refine le_trans (le_of_eq ?_) (card_first (p := p))
  rw [card_eq_sum_ones, ← filter_mem_eq_inter.trans (univ_inter p.first), sum_filter]
  exact sum_congr rfl fun j _ => by by_cases h : j ∈ p.first <;> simp [h]

/-- An adversary whose moves the count `total` bounds lies within the counts of `Realizes`. -/
theorem bounded_of_total (hp : p.Ok) {𝒜 : Adversary p L} {r : Run p} {t : TaskNo p} {S : Finset (Fin p.N)} (hS : #S = p.T)
    (h : ∀ o a b c e, Tally o a b c e → 𝒜.Calls o (total o a b c e r t S)) : Bounded 𝒜 31 (2 * p.T - 1) 1 1 := by
  refine ⟨(h _ 1 0 0 0 ⟨fun st n _ => by cases st <;> rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ _ => le_rfl,
      fun mv h => by cases mv <;> first | rfl | exact h.elim⟩).mono (by simp [total]),
    (h _ 0 0 1 0 ⟨fun st n _ => by cases st <;> rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ _ => le_rfl,
      fun mv h => by cases mv <;> first | rfl | exact h.elim⟩).mono ?_,
    (h _ 0 0 0 0 ⟨fun st n _ => by cases st <;> rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ _ => le_rfl,
      fun mv h => by cases mv <;> first | rfl | exact h.elim⟩).mono (by simpa [total] using first_sum),
    (h _ 0 0 0 0 ⟨fun st n _ => by cases st <;> rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ _ => le_rfl,
      fun mv h => by rcases mv with _ | _ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        first | rfl | exact h.elim⟩).mono (by simpa [total] using first_sum)⟩
  have hc : #{j ∈ S | j ∈ p.Cs} ≤ #p.Cs := card_le_card fun j hj => (mem_filter.1 hj).2
  have := hp.2.2.2.2.2.1
  simp only [total, Bool.toNat_false, sum_const_zero, mul_zero, add_zero, zero_add, mul_one, sum_boole, Nat.cast_id]
  omega
theorem relaySigner_bounded (hp : p.Ok) (r : Run p) (t : TaskNo p) {S : Finset (Fin p.N)} (hS : #S = p.T) (level : ℕ)
    (senders : Finset (Fin p.M)) (l : Fin p.κ) (msg : Bytes) :
    Bounded (relaySigner H E sl w r t S level senders l msg) 31 (2 * p.T - 1) 1 1 :=
  bounded_of_total hp hS fun _ _ _ _ _ h => relaySigner_calls h r t S level senders l msg
theorem relayThenForge_bounded (hp : p.Ok) (r : Run p) (t : TaskNo p) {S : Finset (Fin p.N)} (hS : #S = p.T) (level : ℕ)
    (senders : Finset (Fin p.M)) (l : Fin p.κ) (msg out : Bytes) :
    Bounded (relayThenForge H E sl w r t S level senders l msg out) 31 (2 * p.T - 1) 1 1 :=
  bounded_of_total hp hS fun _ _ _ _ _ h => relayThenForge_calls h r t S level senders l msg out
end GyreHelped.Engine.Witness
