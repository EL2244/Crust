import Nunatak.Band.Statement.Total
import Common.Tools.Calls
import Nunatak.Band.Proof.Bound
/-! # The simulator calls the hash four times for each signing request and each request to the dealer

A signer that has taken a message and has no challenge yet is *pending*. A request makes at most one signer pending, and
the four calls of step 2 end this state. A request to the dealer takes four calls at once. So the calls so far and four
times the pending signers stay under four times the requests of both kinds. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair)

namespace Pend
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- On each path the marked calls and the weight of the result sum to at most `b`. -/
def Pays (o : Q → Bool) (Φ : α → ℕ) : Prog Q R α → ℕ → Prop
  | .ret a, b => Φ a ≤ b
  | .draw _ k, b => ∀ x, Pays o Φ (k x) b
  | .ask x k, b => (o x).toNat ≤ b ∧ ∀ r, Pays o Φ (k r) (b - (o x).toNat)
variable {o : Q → Bool}
theorem Pays.mono {Φ : α → ℕ} {p : Prog Q R α} {a b : ℕ} (h : Pays o Φ p a) (l : a ≤ b) : Pays o Φ p b := by
  induction p generalizing a b with
  | ret x => exact le_trans h l
  | draw q k ih => exact fun x => ih x (h x) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem pays_pure {Φ : α → ℕ} {x : α} {b : ℕ} (h : Φ x ≤ b) : Pays o Φ (pure x : Prog Q R α) b := h
theorem pays_bind {Φ : β → ℕ} {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hp : p.Calls o a)
    (hf : ∀ x, Pays o Φ (f x) b) : Pays o Φ (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact (hf x).mono (Nat.le_add_left _ _)
  | draw q k ih => exact fun x => ih x (hp x)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => (ih r (hp.2 r)).mono ?_⟩
    have := hp.1
    omega
theorem pays_bind0 {Φ : β → ℕ} {p : Prog Q R α} {f : α → Prog Q R β} {b : ℕ} (hp : p.Calls o 0)
    (hf : ∀ x, Pays o Φ (f x) b) : Pays o Φ (p >>= f) b := (pays_bind hp hf).mono (by omega)
theorem Pays.calls {Φ : α → ℕ} {p : Prog Q R α} {f : α → Prog Q R β} {b m : ℕ} (hp : Pays o Φ p b)
    (hf : ∀ x, (f x).Calls o (Φ x + m)) : (p >>= f).Calls o (b + m) := by
  induction p generalizing b with
  | ret x => exact (hf x).mono (Nat.add_le_add_right hp _)
  | draw q k ih => exact fun x => ih x (hp x)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => (ih r (hp.2 r)).mono ?_⟩
    have := hp.1
    omega
theorem serve_pays {o₁ o₂ : Q → Bool} {o' : Q' → Bool} {Φ : σ → ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {k : ℕ}
    (hh : ∀ x s, Pays o' (fun r => Φ r.2) (h x s) (Φ s + k * (o₁ x).toNat + (o₂ x).toNat)) {p : Prog Q R α} {m₁ m₂ : ℕ}
    (h1 : p.Calls o₁ m₁) (h2 : p.Calls o₂ m₂) (s : σ) : (p.serve h s).Calls o' (Φ s + k * m₁ + m₂) := by
  induction p generalizing m₁ m₂ s with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (h1 b) (h2 b) s
  | ask x f ih =>
    have := (hh x s).calls (m := k * (m₁ - (o₁ x).toNat) + (m₂ - (o₂ x).toNat))
      (f := fun r => (f r.1).serve h r.2) fun r => by
        rw [← Nat.add_assoc]; exact ih r.1 (h1.2 r.1) (h2.2 r.1) r.2
    refine this.mono (le_of_eq ?_)
    have e1 : k * m₁ = k * (o₁ x).toNat + k * (m₁ - (o₁ x).toNat) := by rw [← Nat.mul_add, Nat.add_sub_cancel' h1.1]
    have e2 := h2.1
    omega
end

variable {W : World} {M : Mac}
/-- One if signer `i` is pending. -/
def one (t : AttemptRec M) (i : Signer) : ℕ := if t.message i ≠ none ∧ t.seen i = none then 1 else 0
/-- The pending signers of an attempt. -/
def pend (t : AttemptRec M) : ℕ := one t 0 + one t 1
/-- Four times the pending signers of all attempts. -/
def weight (z : SimState M) : ℕ := 4 * (z.st.attempts.map pend).sum

theorem sum_set {l : List (AttemptRec M)} {j : ℕ} {t : AttemptRec M} (h : l[j]? = some t) (t' : AttemptRec M) :
    ((l.set j t').map pend).sum + pend t = (l.map pend).sum + pend t' := by
  induction l generalizing j with
  | nil => simp at h
  | cons a l ih =>
    cases j with
    | zero =>
      obtain rfl : a = t := by simpa using h
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; omega
    | succ j =>
      have := ih (by simpa using h)
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; omega
theorem pend_congr {t t' : AttemptRec M} (h1 : t'.message = t.message) (h2 : t'.seen = t.seen) : pend t' = pend t := by
  simp only [pend, one, h1, h2]
theorem pend_take {t t' : AttemptRec M} {i : Signer} {m : Bytes} (h1 : t'.message = update t.message i (some m))
    (h2 : t'.seen = t.seen) : pend t' ≤ pend t + 1 := by
  simp only [pend, one, h1, h2]
  fin_cases i <;> simp <;> split_ifs <;> omega
theorem pend_see {t t' : AttemptRec M} {i : Signer} {m : Bytes} {v} (hm : t.message i = some m) (hs : t.seen i = none)
    (h1 : t'.message = t.message) (h2 : t'.seen = update t.seen i (some v)) : pend t' + 1 ≤ pend t := by
  simp only [pend, one, h1, h2]
  fin_cases i <;> simp_all <;> omega
theorem weight_same {z z' : SimState M} {j : ℕ} {t t' : AttemptRec M} (h : z.st.attempts[j]? = some t)
    (e : z'.st.attempts = z.st.attempts.set j t') (h1 : t'.message = t.message) (h2 : t'.seen = t.seen) :
    weight z' ≤ weight z := by
  have := sum_set h t'
  rw [pend_congr h1 h2] at this
  unfold weight
  rw [e]
  omega
theorem calls_lookup (T : Table) (x : Point) : (lookup T x : Online W (Offsets × Table)).Calls (!·.isRight) 0 := by
  unfold lookup
  split
  · exact Prog.Calls.pure _ _
  · exact Prog.Calls.map (Prog.Calls.sample _ _)
theorem calls_lift {α : Type} {p : W.Prog α} {m : ℕ} (hp : p.Calls (fun _ => true) m) :
    (lift W p).Calls (!·.isRight) m := by
  have h := Prog.Calls.via (o := fun _ : W.Q => true) (o' := fun x : W.Q ⊕ Band.Ask => !x.isRight) (k := 1)
    (g := fun y => call (R := Two W.R fun _ => Shown) (Sum.inl y)) (fun _ => Prog.Calls.call_one _) hp
  rwa [one_mul] at h

set_option maxRecDepth 8000 in
theorem step_pays (hh : ∀ x, (W.hash x).Calls (fun _ => true) 1) (c : Corruption) (a : Rho × Mat) (tv : Vec 6 Fq)
    (named : Party → ModPair) (x : W.Q ⊕ Ask M) (z : SimState M) :
    Pays (!·.isRight) (fun r => weight r.2) (simulator W c a tv named x z)
      (weight z + 4 * (Sum.elim (fun _ => false) Ask.isRequest x || Sum.elim (fun _ => false) Ask.isQuery x).toNat +
        (!x.isRight).toNat) := by
  rcases x with y | x
  · refine ⟨?_, fun _ => ?_⟩
    · show 1 ≤ weight z + 4 * 0 + 1
      omega
    · show weight z ≤ weight z + 4 * 0 + 1 - 1
      omega
  cases x with
  | offsets x => exact pays_bind0 (calls_lookup _ _) fun _ => pays_pure (by simp [weight])
  | prepare roles X u own keys tags =>
    refine fun _ _ _ _ => pays_pure ?_
    simp [weight, pend, one, newAttempt]
  | step1 j i msg =>
    simp only [simulator, Sum.elim_inr, Ask.isRequest, Ask.isQuery, Bool.or_false, Bool.toNat_true, Sum.isRight_inr, Bool.not_true, Bool.toNat_false]
    split
    · exact pays_pure (Nat.le_add_right (weight z) (4 * 1))
    · rename_i t ht
      have up : ∀ (z' : SimState M) (t' : AttemptRec M), z'.st.attempts = z.st.attempts.set j t' →
          t'.message = update t.message i (some msg) → t'.seen = t.seen → weight z' ≤ weight z + 4 * 1 + 0 := by
        intro z' t' e h1 h2
        have := sum_set ht t'
        have := pend_take h1 h2
        unfold weight
        rw [e]
        omega
      split
      · split
        · split
          · exact pays_bind0 (calls_lookup _ _) fun _ =>
              pays_bind0 (Prog.Calls.call_zero rfl _) fun _ => pays_pure (up _ _ rfl rfl rfl)
          · exact pays_bind0 (Prog.Calls.pure _ _) fun _ =>
              pays_bind0 (Prog.Calls.call_zero rfl _) fun _ => pays_pure (up _ _ rfl rfl rfl)
        · exact pays_pure (up _ _ rfl rfl rfl)
      · exact pays_pure (Nat.le_add_right (weight z) (4 * 1))
  | step2 j i m =>
    simp only [simulator, Sum.elim_inr, Ask.isRequest, Ask.isQuery, Bool.or_false, Sum.isRight_inr, Bool.not_true, Bool.toNat_false, mul_zero, add_zero]
    split
    · exact pays_pure le_rfl
    · rename_i t ht
      split
      · rename_i msg x hm hx
        split
        · rename_i hc
          have go : ∀ (b : Prop) [Decidable b] (f : Bytes × (Fin 256 → ℤ) → Option Top × Option Bytes),
              Pays (!·.isRight) (fun r : Option (Option Top × Option Bytes) × SimState M => weight r.2)
                (if b then do
                  let ch ← lift W (do challengeOf W.hash (← digest W.hash (.of a tv) msg) x.1.w1)
                  pure (some (f ch), z.put j { t with seen := update t.seen i (some ((x.1.w1, ch), x.1.offsets)) })
                else pure (none, z.put j (t.stop i))) (weight z) := by
            intro b _ f
            split
            · have c4 : (do challengeOf W.hash (← digest W.hash (.of a tv) msg) x.1.w1 : W.Prog _).Calls (fun _ => true) 4 :=
                Prog.Calls.bind_le (Prog.Calls.digest (k := 1) hh _ _) (fun _ => Prog.Calls.challengeOf (k := 1) hh _ _) le_rfl
              have ge : 4 ≤ weight z := by
                have := sum_set ht { t with seen := update t.seen i (some ((x.1.w1, ([], 0)), x.1.offsets)) }
                have := pend_see (t' := { t with seen := update t.seen i (some ((x.1.w1, ([], 0)), x.1.offsets)) })
                  hm hc.2.1 rfl rfl
                have hle : pend t ≤ (z.st.attempts.map pend).sum :=
                  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.mem_of_getElem? ht))
                unfold weight
                omega
              refine (pays_bind (b := weight z - 4) (calls_lift c4) fun ch => pays_pure ?_).mono (by omega)
              have := sum_set ht { t with seen := update t.seen i (some ((x.1.w1, ch), x.1.offsets)) }
              have := pend_see (t' := { t with seen := update t.seen i (some ((x.1.w1, ch), x.1.offsets)) })
                hm hc.2.1 rfl rfl
              simp only [weight, SimState.put, State.put] at *
              omega
            · exact pays_pure (weight_same ht rfl rfl rfl)
          exact go _ _
        · exact pays_pure le_rfl
      · exact pays_pure le_rfl
  | step3 j i m =>
    simp only [simulator, Sum.elim_inr, Ask.isRequest, Ask.isQuery, Bool.or_false, Sum.isRight_inr, Bool.not_true, Bool.toNat_false, mul_zero, add_zero]
    split
    · exact pays_pure le_rfl
    · rename_i t ht
      repeat' (first | exact pays_pure le_rfl | exact pays_pure (weight_same ht rfl rfl rfl) | split)
  | step4 j i m =>
    simp only [simulator, Sum.elim_inr, Ask.isRequest, Ask.isQuery, Bool.or_false, Sum.isRight_inr, Bool.not_true, Bool.toNat_false, mul_zero, add_zero]
    split
    · exact pays_pure le_rfl
    · rename_i t ht
      repeat' (first | exact pays_pure le_rfl | exact pays_pure (weight_same ht rfl rfl rfl) | split)
  | step5 j m =>
    simp only [simulator, Sum.elim_inr, Ask.isRequest, Ask.isQuery, Bool.or_false, Sum.isRight_inr, Bool.not_true, Bool.toNat_false, mul_zero, add_zero]
    split
    · exact pays_pure le_rfl
    · rename_i t ht
      repeat' (first | exact pays_pure le_rfl | exact pays_pure (weight_same ht rfl rfl rfl) | split)
  | request r =>
    simp only [simulator, Sum.elim_inr, Ask.isRequest, Ask.isQuery, Bool.or_true, Bool.toNat_true, Sum.isRight_inr,
      Bool.not_true, Bool.toNat_false]
    split
    · exact pays_pure (Nat.le_add_right (weight z) (4 * 1))
    split
    · rename_i msg x _ _
      split
      · have c4 : (do challengeOf W.hash (← digest W.hash (.of a tv) msg) x.1.w1 : W.Prog _).Calls (fun _ => true) 4 :=
          Prog.Calls.bind_le (Prog.Calls.digest (k := 1) hh _ _) (fun _ => Prog.Calls.challengeOf (k := 1) hh _ _) le_rfl
        refine Pays.mono (pays_bind (a := 4) (b := weight z) (calls_lift c4) fun _ => ?_) (by omega)
        exact pays_pure le_rfl
      · exact pays_pure (Nat.le_add_right (weight z) (4 * 1))
    · exact pays_pure (Nat.le_add_right (weight z) (4 * 1))
end Pend

theorem hashes : Hashes := by
  intro W M c N n k k' B hh hB h1 h2 pk
  refine Prog.Calls.bind_le (b := 4 * (N + n) + k') (Pend.calls_lift (h1 pk)) (fun r => ?_) (by omega)
  obtain ⟨named, x⟩ := r
  refine Prog.Calls.map ?_
  have h := Pend.serve_pays (Φ := Pend.weight) (k := 4) (fun x z => Pend.step_pays hh c pk.1 pk.2 named x z)
    (answered_calls (Prog.Calls.or (hB x).1 (hB x).2)) (answered_calls (h2 x))
    (⟨⟨fun _ => none, [], []⟩, fun _ => none⟩ : SimState M)
  simpa [Pend.weight] using h
end Nunatak.Band.Protocol
