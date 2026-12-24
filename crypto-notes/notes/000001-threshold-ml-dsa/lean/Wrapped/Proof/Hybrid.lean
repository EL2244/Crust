import Wrapped.Proof.Run
import Nunatak.Proof.Runs
/-! # The hybrid over the attempts of the abstract game -/
noncomputable section
namespace Wrapped
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

namespace Prep
variable (P : Prep)

/-! ## What the ordinary win never reads -/

/-- An attempt with its signature forgotten. -/
def AttemptRec.erase {P : Prep} (t : P.AttemptRec) : P.AttemptRec := { t with sig := none }
/-- The state with every signature forgotten. -/
def State.erase {P : Prep} (s : P.State) : P.State :=
  { s with attempts := s.attempts.map AttemptRec.erase, log := s.log.map fun e => (e.1, none) }

theorem State.erase_erase {P : Prep} (s : P.State) : s.erase.erase = s.erase := by
  simp only [State.erase, List.map_map]; rfl

theorem State.erase_afterAttempt {P : Prep} (s : P.State) (n : ℕ) (r : P.NonceRec) (msg : Bytes)
    (res : (P.View × Option P.Rel) × Option Sig × Bool) :
    (s.erase.afterAttempt n r msg res).erase = (s.afterAttempt n r msg res).erase := by
  simp only [State.erase, State.afterAttempt, List.map_map, List.map_append, List.map_cons, List.map_nil,
    List.length_map]
  rfl

theorem State.afterAttempt_erase {P : Prep} (s : P.State) (n : ℕ) (r : P.NonceRec) (msg : Bytes)
    (res : (P.View × Option P.Rel) × Option Sig × Bool) :
    (s.afterAttempt n r msg res).erase = (s.afterAttempt n r msg (res.1, none, res.2.2)).erase := by
  simp only [State.erase, State.afterAttempt, List.map_append, List.map_cons, List.map_nil]
  rfl

theorem State.erase_reveal {P : Prep} (s : P.State) (i : ℕ) :
    ((s.erase.reveal i).1, (s.erase.reveal i).2.erase) = ((s.reveal i).1, (s.reveal i).2.erase) := by
  unfold State.reveal
  have ea : s.erase.attempts[i]? = s.attempts[i]?.map AttemptRec.erase := List.getElem?_map ..
  rw [ea]
  rcases s.attempts[i]? with _ | t
  · simp only [Option.map_none, State.erase_erase]
  · simp only [Option.map_some]
    rw [show t.erase.nonce = t.nonce from rfl, show s.erase.nonces = s.nonces from rfl]
    rcases s.nonces[t.nonce]? with _ | r
    · simp only [State.erase_erase]
    · dsimp only
      by_cases hc : r.spent = false ∧ r.last = some i
      · rw [if_pos hc, if_pos hc]
        simp only [Prod.mk.injEq]
        refine ⟨rfl, ?_⟩
        simp only [State.erase, AttemptRec.erase, List.map_map, List.map_append]
        by_cases h : t.rel.isSome = true <;> simp [h] <;> intro _ _ <;> rfl
      · rw [if_neg hc, if_neg hc]
        simp only [State.erase_erase]

section Erase
variable (H : Bytes → Out) (pk : PK) (ans : P.Ans)

theorem erase_step (x : Empty ⊕ P.Ask) (s : P.State) :
    (P.host H pk ans x s).map (fun r => (r.1, r.2.erase)) = (P.host H pk ans x s.erase).map (fun r => (r.1, r.2.erase)) := by
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce k =>
    rw [host_nonce, host_nonce, PMF.map_comp, PMF.map_comp]
    congr 1
    funext g
    simp only [Function.comp, State.erase, List.map_map]
    rfl
  | attempt n a msg =>
    rw [host_attempt, host_attempt, show s.erase.nonces = s.nonces from rfl]
    rcases s.nonces[n]? with _ | r
    · simp only [PMF.pure_map, State.erase_erase]
    · dsimp only
      split_ifs
      · simp only [PMF.pure_map, State.erase_erase]
      · rw [PMF.map_comp, PMF.map_comp, show s.erase.attempts.length = s.attempts.length from List.length_map _]
        congr 1
        funext res
        simp only [Function.comp, State.erase_afterAttempt]
  | reveal i =>
    rw [host_reveal, host_reveal, PMF.pure_map, PMF.pure_map]
    exact congrArg PMF.pure (State.erase_reveal s i).symm

/-- The ordinary win never reads a signature. -/
theorem val_erase {last : Bytes × Sig → P.State → ℝ≥0∞} (hl : ∀ o s, last o s.erase = last o s) (p : P.Run)
    (s : P.State) : P.val H pk ans last p s = P.val H pk ans last p s.erase := by
  have e1 := lawWith_abs (h := P.host H pk ans) State.erase (h' := fun x t => (P.host H pk ans x t).map
    fun r => (r.1, r.2.erase)) (fun x t => P.erase_step H pk ans x t) p s
  have e2 := lawWith_abs (h := P.host H pk ans) State.erase (h' := fun x t => (P.host H pk ans x t).map
    fun r => (r.1, r.2.erase)) (fun x t => P.erase_step H pk ans x t) p s.erase
  rw [State.erase_erase] at e2
  unfold val
  rw [← mean_congr _ fun r _ => hl r.1 r.2, ← mean_congr (lawWith _ p s.erase) fun r _ => hl r.1 r.2]
  have m1 := congrArg (mean · fun r => last r.1 r.2) e1
  have m2 := congrArg (mean · fun r => last r.1 r.2) e2
  simp only [mean_map] at m1 m2
  rw [m1, m2]

theorem wins_erase (o : Bytes × Sig) (s : P.State) : P.wins H pk o s.erase = P.wins H pk o s := by
  simp only [wins, State.erase, List.map_map]
  rfl
end Erase

/-! ## Later attempts, and four answers to one attempt -/
section Hop
variable (H : Bytes → Out) (pk : PK)

theorem State.reveal_attempts {P : Prep} (s : P.State) (i : ℕ) : (s.reveal i).2.attempts = s.attempts := by
  unfold State.reveal
  rcases s.attempts[i]? with _ | t
  · rfl
  · dsimp only
    rcases s.nonces[t.nonce]? with _ | r
    · rfl
    · dsimp only; split_ifs <;> rfl

theorem host_length (ans : P.Ans) (x : Empty ⊕ P.Ask) (s : P.State) :
    ∀ r ∈ (P.host H pk ans x s).support, s.attempts.length ≤ r.2.attempts.length := by
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce k =>
    intro r hr; rw [host_nonce, PMF.mem_support_map_iff] at hr; obtain ⟨g, -, rfl⟩ := hr; exact le_rfl
  | attempt n a msg =>
    intro r hr; rw [host_attempt] at hr
    rcases e : s.nonces[n]? with _ | rec
    · rw [e] at hr; simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; rw [hr]
    · rw [e] at hr; dsimp only at hr; split_ifs at hr
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; rw [hr]
      · obtain ⟨res, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        simp [State.afterAttempt]
  | reveal i =>
    intro r hr; rw [host_reveal, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr
    rw [State.reveal_attempts]

theorem host_step_length (ans : P.Ans) (x : Empty ⊕ P.Ask) (s : P.State) :
    ∀ r ∈ (P.host H pk ans x s).support,
      r.2.attempts.length ≤ s.attempts.length + (Sum.elim (fun _ => false) Ask.isAttempt x).toNat := by
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce k =>
    intro r hr; rw [host_nonce, PMF.mem_support_map_iff] at hr; obtain ⟨g, -, rfl⟩ := hr
    simp [Ask.isAttempt]
  | attempt n a msg =>
    intro r hr; rw [host_attempt] at hr
    simp only [Sum.elim_inr, Ask.isAttempt, Bool.toNat_true]
    rcases e : s.nonces[n]? with _ | rec
    · rw [e] at hr; simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; rw [hr]; dsimp only; omega
    · rw [e] at hr; dsimp only at hr; split_ifs at hr
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; rw [hr]; dsimp only; omega
      · obtain ⟨res, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        simp [State.afterAttempt]
  | reveal i =>
    intro r hr; rw [host_reveal, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr
    rw [State.reveal_attempts]; simp [Ask.isAttempt]

theorem host_congr {ans ans' : P.Ans} (x : Empty ⊕ P.Ask) (s : P.State)
    (h : ans s.attempts.length = ans' s.attempts.length) : P.host H pk ans x s = P.host H pk ans' x s := by
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce k => rw [host_nonce, host_nonce]
  | attempt n a msg => rw [host_attempt, host_attempt, h]
  | reveal i => rw [host_reveal, host_reveal]

/-- A run reads only the answers to attempts that are still to come. -/
theorem val_later {F F' : P.Ans} {last : Bytes × Sig → P.State → ℝ≥0∞} (p : P.Run) (s : P.State)
    (h : ∀ j, s.attempts.length ≤ j → F j = F' j) : P.val H pk F last p s = P.val H pk F' last p s := by
  unfold val
  rw [lawWith_congr (Inv := fun t => s.attempts.length ≤ t.attempts.length)
    (fun x t ht => P.host_congr H pk x t (h _ ht))
    (fun x t ht r hr => le_trans ht (P.host_length H pk _ x t r hr)) p le_rfl]

/-- A forger that starts at most `N` attempts reads only the answers to the first `N`. -/
theorem val_capped {F F' : P.Ans} {last : Bytes × Sig → P.State → ℝ≥0∞} {N : ℕ} (p : P.Run)
    (hp : p.Calls (Sum.elim (fun _ => false) Ask.isAttempt) N) (h : ∀ j, j < N → F j = F' j) :
    P.val H pk F last p State.empty = P.val H pk F' last p State.empty := by
  unfold val
  rw [Nunatak.lawWith_congr_calls (h := P.host H pk F) (h' := P.host H pk F') (o := Sum.elim (fun _ => false) Ask.isAttempt)
    (Inv := fun n t => t.attempts.length + n ≤ N) (fun x t n hx ht => by
      rcases x with y | x; · exact y.elim
      cases x with
      | nonce k => rw [host_nonce, host_nonce]
      | reveal i => rw [host_reveal, host_reveal]
      | attempt m a msg =>
        exact P.host_congr H pk _ t (h _ (by simp only [Sum.elim_inr, Ask.isAttempt, Bool.toNat_true] at hx; omega)))
    (fun x t n hx ht r hr => by have := P.host_step_length H pk F x t r hr; omega) p hp (by simp [State.empty])]

theorem val_ask (ans : P.Ans) (last : Bytes × Sig → P.State → ℝ≥0∞) (x : P.Ask) (k : Ask.Reply x → P.Run)
    (s : P.State) : P.val H pk ans last (.ask (.inr x) k) s =
      mean (P.host H pk ans (.inr x) s) fun r => P.val H pk ans last (k r.1) r.2 := by
  simp only [val, lawWith, mean_bind]

theorem val_draw (ans : P.Ans) (last : Bytes × Sig → P.State → ℝ≥0∞) {β : Type} (q : PMF β) (k : β → P.Run)
    (s : P.State) : P.val H pk ans last (.draw q k) s = mean q fun b => P.val H pk ans last (k b) s := by
  simp only [val, lawWith, mean_bind]

/-- **One hop.** An inequality between four answers to attempt `τ`, for every test of what the attempt shows and whether
opening it stops the run, carries over to the four runs of the ordinary game. -/
theorem hop {F1 F2 F3 F4 : P.Ans} {τ : ℕ} {δ : ℝ≥0∞}
    (hF : ∀ j, j ≠ τ → F2 j = F1 j ∧ F3 j = F1 j ∧ F4 j = F1 j)
    (hs : ∀ k g a msg (ψ : (P.View × Option P.Rel) × Bool → ℝ≥0∞), (∀ z, ψ z ≤ 1) →
      let onF (F : P.Ans) := mean (law (F τ k g a msg (Gyre.Online.muOf H pk msg))) fun r => ψ (r.1, r.2.2)
      onF F1 + onF F2 ≤ onF F3 + onF F4 + δ) (p : P.Run) (s : P.State) :
    P.val H pk F1 (P.wins H pk) p s + P.val H pk F2 (P.wins H pk) p s ≤
      P.val H pk F3 (P.wins H pk) p s + P.val H pk F4 (P.wins H pk) p s + δ := by
  induction p generalizing s with
  | ret o => simp only [val, lawWith, mean_pure]; exact le_self_add
  | draw q k ih =>
    simp only [val_draw, ← mean_add]
    exact (mean_mono q fun b _ => ih b s).trans_eq (by rw [mean_add_const, mean_add])
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    simp only [val_ask]
    have same (h2 : P.host H pk F2 (.inr x) s = P.host H pk F1 (.inr x) s)
        (h3 : P.host H pk F3 (.inr x) s = P.host H pk F1 (.inr x) s)
        (h4 : P.host H pk F4 (.inr x) s = P.host H pk F1 (.inr x) s) :
        (mean (P.host H pk F1 (.inr x) s) fun r => P.val H pk F1 (P.wins H pk) (k r.1) r.2) +
          (mean (P.host H pk F2 (.inr x) s) fun r => P.val H pk F2 (P.wins H pk) (k r.1) r.2) ≤
        (mean (P.host H pk F3 (.inr x) s) fun r => P.val H pk F3 (P.wins H pk) (k r.1) r.2) +
          (mean (P.host H pk F4 (.inr x) s) fun r => P.val H pk F4 (P.wins H pk) (k r.1) r.2) + δ := by
      rw [h2, h3, h4, ← mean_add, ← mean_add]
      exact (mean_mono _ fun r _ => ih r.1 r.2).trans_eq (by rw [mean_add_const])
    by_cases hτ : s.attempts.length = τ
    swap
    · exact same (P.host_congr H pk _ s (hF _ hτ).1) (P.host_congr H pk _ s (hF _ hτ).2.1)
        (P.host_congr H pk _ s (hF _ hτ).2.2)
    cases x with
    | nonce k' =>
      exact same (by rw [host_nonce, host_nonce]) (by rw [host_nonce, host_nonce]) (by rw [host_nonce, host_nonce])
    | reveal i =>
      exact same (by rw [host_reveal, host_reveal]) (by rw [host_reveal, host_reveal]) (by rw [host_reveal, host_reveal])
    | attempt n a msg =>
      simp only [host_attempt]
      rcases hr : s.nonces[n]? with _ | r
      · simp only [mean_pure]; exact ih _ s
      · dsimp only
        by_cases hsp : r.spent = true
        · simp only [hsp, if_true, mean_pure]; exact ih _ s
        simp only [if_neg hsp, mean_map]
        set mu := Gyre.Online.muOf H pk msg
        have later (F : P.Ans) (hF' : ∀ j, j ≠ τ → F j = F1 j) (res : (P.View × Option P.Rel) × Option Sig × Bool) :
            P.val H pk F (P.wins H pk) (k (some (P.early res.1.1))) (s.afterAttempt n r msg res) =
              P.val H pk F1 (P.wins H pk) (k (some (P.early res.1.1))) (s.afterAttempt n r msg (res.1, none, res.2.2)).erase := by
          have hlen : (s.afterAttempt n r msg res).attempts.length = τ + 1 := by
            simp only [State.afterAttempt, List.length_append, List.length_singleton, hτ]
          rw [P.val_later H pk _ _ fun j hj => hF' j (by rw [hlen] at hj; omega),
            P.val_erase H pk F1 (P.wins_erase H pk) _ _, State.afterAttempt_erase]
        set ψ : (P.View × Option P.Rel) × Bool → ℝ≥0∞ := fun z => P.val H pk F1 (P.wins H pk)
          (k (some (P.early z.1.1))) (s.afterAttempt n r msg (z.1, none, z.2)).erase
        have onKey (F : P.Ans) (hF' : ∀ j, j ≠ τ → F j = F1 j) :
            (mean (law (F s.attempts.length r.k r.pub a msg mu)) fun res =>
              P.val H pk F (P.wins H pk) (k (some (P.early res.1.1))) (s.afterAttempt n r msg res)) =
            mean (law (F τ r.k r.pub a msg mu)) fun res => ψ (res.1, res.2.2) := by
          rw [hτ]
          exact congrArg _ (funext fun res => later F hF' res)
        rw [onKey F1 (fun _ _ => rfl), onKey F2 (fun j hj => (hF j hj).1), onKey F3 (fun j hj => (hF j hj).2.1),
          onKey F4 (fun j hj => (hF j hj).2.2)]
        exact hs r.k r.pub a msg ψ fun z => P.val_le_one H pk _ (fun o t => P.wins_le_one H pk o t) _ _
end Hop

/-! ## A value that one attempt reads -/
section Mix
variable (H : Bytes → Out) (pk : PK)

/-- **A draw moved into the one attempt that reads it.** -/
theorem mix {β : Type} (ν : PMF β) (G : β → P.Ans) (Fm : P.Ans) (τ : ℕ) (hj : ∀ b j, j ≠ τ → G b j = Fm j)
    (hτ : ∀ k g a msg mu, law (Fm τ k g a msg mu) = ν.bind fun b => law (G b τ k g a msg mu))
    (last : Bytes × Sig → P.State → ℝ≥0∞) (p : P.Run) (s : P.State) :
    mean ν (fun b => P.val H pk (G b) last p s) = P.val H pk Fm last p s := by
  unfold val
  rw [← mean_bind]
  refine congrArg (mean · _) (Nunatak.lawWith_mix ν (Used := fun t => τ < t.attempts.length)
    (fun x t b ht => P.host_congr H pk x t (hj b _ (Nat.ne_of_gt ht)))
    (fun x t ht r hr => lt_of_lt_of_le ht (P.host_length H pk _ x t r hr)) (fun x t ht => ?_) p s)
  by_cases ht' : t.attempts.length = τ
  swap
  · exact Or.inl fun b => P.host_congr H pk x t (hj b _ ht')
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce k => exact Or.inl fun b => by rw [host_nonce, host_nonce]
  | reveal i => exact Or.inl fun b => by rw [host_reveal, host_reveal]
  | attempt n a msg =>
    rcases e : t.nonces[n]? with _ | r
    · exact Or.inl fun b => by rw [host_attempt, host_attempt, e]
    · by_cases hsp : r.spent = true
      · exact Or.inl fun b => by rw [host_attempt, host_attempt, e]; simp only [hsp, if_true]
      refine Or.inr ⟨?_, fun b r' hr' => ?_⟩
      · simp only [host_attempt, e, if_neg hsp]
        refine ext_mean fun g' => ?_
        simp only [mean_bind, mean_map, ht', hτ]
      · rw [host_attempt, e] at hr'
        dsimp only at hr'
        rw [if_neg hsp] at hr'
        obtain ⟨res, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr'
        simp only [State.afterAttempt, List.length_append, List.length_singleton, ht']
        omega
end Mix
end Prep
end Wrapped
