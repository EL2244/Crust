import Nunatak.Proof.Near.Base
import Nunatak.Proof.Runs
/-! # Drawing the masks of one attempt at the start of the run

In the detached game, attempt `τ` draws its hidden attempt piece when its message comes. No other step reads the masks of
that piece, so they may be drawn at the start of the run: the run with uniform masks `β` fixed in advance
(`fixedAnswer`) and the detached run have one law. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

section Mix
variable {γ δ ε : Type}
/-- A draw of the masks commutes with a first program that does not read them. -/
theorem bind_masks_law (D : Prog Empty (fun _ => Unit) γ) (F : Masks → γ → Prog Empty (fun _ => Unit) δ)
    (G : γ → Prog Empty (fun _ => Unit) δ) (k : δ → Prog Empty (fun _ => Unit) ε)
    (h : ∀ c, (unif Masks).bind (fun β => law (F β c)) = law (G c)) :
    (unif Masks).bind (fun β => law (D >>= fun c => F β c >>= k)) = law (D >>= fun c => G c >>= k) := by
  simp only [Gyre.Online.law_bind]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun c => ?_)
  rw [← h c, PMF.bind_bind]

/-- Uniform masks, drawn first, in place of the masks of a uniform attempt piece drawn later. -/
theorem bind_masks_sample (D : Prog Empty (fun _ => Unit) γ) (T : γ → AttemptPiece → Prog Empty (fun _ => Unit) δ) :
    (unif Masks).bind (fun β => law (D >>= fun c => sample (unif AttemptPiece) >>= fun p => T c (withMasks β p))) =
      law (D >>= fun c => sample (unif AttemptPiece) >>= fun p => T c p) := by
  simp only [Gyre.Online.law_bind, Gyre.Online.law_sample]
  rw [PMF.bind_comm]
  exact congrArg _ (funext fun c => bind_withMasks fun p => law (T c p))

/-- At attempt `τ`, the answer with masks drawn ahead, mixed over the masks, is the detached answer. -/
theorem fixedAnswer_mix (H : Bytes → Out) (expandA : Rho → Mat) (N τ : ℕ) (A : Mat) (s : Pair) (J : Piece)
    (X : Piece → NoncePiece) (prev : Option ℕ) (P : Piece → AttemptPiece) (msg mu : Bytes) :
    (unif Masks).bind (fun β => law (fixedAnswer H N τ A s β τ J X prev P msg mu)) =
      law (detachedAnswer (.plain H expandA) N A s τ J X prev P msg mu) := by
  simp only [fixedAnswer, detachedAnswer, if_true]
  exact bind_masks_sample (refresh N J X prev)
    (fun X p => settle (fixedHash H) A s J X (update P J p) mu >>= fun d => pure (X, update P J p, d, false))

/-- Away from attempt `τ`, the answer with masks drawn ahead is the detached answer. -/
theorem fixedAnswer_off (H : Bytes → Out) (expandA : Rho → Mat) (N τ : ℕ) (A : Mat) (s : Pair) (β : Masks) (j : ℕ)
    (hj : j ≠ τ) : fixedAnswer H N τ A s β j = detachedAnswer (.plain H expandA) N A s j := by
  funext J X prev P msg mu
  simp only [fixedAnswer, detachedAnswer, if_neg hj]
  rfl

/-- At an attempt on an unspent nonce with index `τ`, the step with masks drawn ahead, mixed over the masks, is the
detached step. -/
theorem host_attempt_mix (H : Bytes → Out) (expandA : Rho → Mat) (N τ : ℕ) (pk : PK) (A : Mat) (s : Pair) (n : ℕ)
    (P : Piece → AttemptPiece) (msg : Bytes) (st : State) (r : NonceRec) (hn : st.nonces[n]? = some r)
    (hs : r.spent = false) (hl : st.attempts.length = τ) :
    (unif Masks).bind (fun β => host H pk (fixedAnswer H N τ A s β) (.inr (.attempt n P msg)) st) =
      host H pk (detachedAnswer (.plain H expandA) N A s) (.inr (.attempt n P msg)) st := by
  unfold host
  simp only [parties, hn, hs, hl, Bool.false_eq_true, ↓reduceIte]
  exact bind_masks_law _ (fun β mu => fixedAnswer H N τ A s β τ r.J r.X r.last P msg mu)
    (fun mu => detachedAnswer (.plain H expandA) N A s τ r.J r.X r.last P msg mu) _
    fun mu => fixedAnswer_mix H expandA N τ A s r.J r.X r.last P msg mu

/-- An attempt on an unspent nonce adds one attempt. -/
theorem parties_attempt_length (H : Bytes → Out) (pk : PK) (ans : Ans) (n : ℕ) (P : Piece → AttemptPiece) (msg : Bytes)
    (st : State) (r : NonceRec) (hn : st.nonces[n]? = some r) (hs : r.spent = false) :
    Leaves (fun r' => r'.2.attempts.length = st.attempts.length + 1)
      (parties (fun y => call y) (fixedHash H) pk ans (.inr (.attempt n P msg)) st) := by
  simp only [parties, hn, hs, Bool.false_eq_true, ↓reduceIte]
  refine leaves_bind_all_near fun mu => leaves_bind_all_near fun x => ?_
  show (st.attempts ++ _).length = st.attempts.length + 1
  simp

/-- **Masks drawn ahead.** The detached run is the run with the masks of attempt `τ`'s hidden piece drawn at the start. -/
theorem detached_mix (H : Bytes → Out) (expandA : Rho → Mat) (N τ : ℕ) (pk : PK) (A : Mat) (s : Pair) (p : Run)
    (st : State) : (unif Masks).bind (fun β => lawWith (host H pk (fixedAnswer H N τ A s β)) p st) =
      lawWith (host H pk (detachedAnswer (.plain H expandA) N A s)) p st := by
  refine lawWith_mix (unif Masks) (Used := fun st => τ < st.attempts.length) ?_ ?_ ?_ p st
  · intro x st β hu
    exact host_congr_near H pk x st (fixedAnswer_off H expandA N τ A s β _ (by omega))
  · intro x st hu r hr
    exact lt_of_lt_of_le hu (host_grows H pk _ x st r hr).grow.length_le
  · intro x st hu
    by_cases hl : st.attempts.length = τ
    · rcases x with y | x
      · exact y.elim
      cases x with
      | nonce J X => left; intro β; unfold host; simp only [parties]
      | reveal a => left; intro β; unfold host; simp only [parties]
      | attempt n P msg =>
        rcases hn : st.nonces[n]? with _ | r
        · left; intro β; unfold host; simp only [parties, hn]
        · cases hs : r.spent
          · right
            refine ⟨host_attempt_mix H expandA N τ pk A s n P msg st r hn hs hl, fun β r' hr' => ?_⟩
            have := law_support_leaves (parties_attempt_length H pk (fixedAnswer H N τ A s β) n P msg st r hn hs) r' hr'
            show τ < r'.2.attempts.length
            omega
          · left; intro β; unfold host; simp only [parties, hn, hs, ↓reduceIte]
    · left; intro β
      exact host_congr_near H pk x st (fixedAnswer_off H expandA N τ A s β _ hl)

/-- The mean form of `detached_mix`. -/
theorem mean_detached_mix (H : Bytes → Out) (expandA : Rho → Mat) (N τ : ℕ) (pk : PK) (A : Mat) (s : Pair) (p : Run)
    (st : State) (F : (Bytes × Sig) × State → ℝ≥0∞) :
    mean (lawWith (host H pk (detachedAnswer (.plain H expandA) N A s)) p st) F =
      mean (unif Masks) fun β => mean (lawWith (host H pk (fixedAnswer H N τ A s β)) p st) F := by
  rw [← detached_mix H expandA N τ pk A s p st, mean_bind]
end Mix
end Nunatak
