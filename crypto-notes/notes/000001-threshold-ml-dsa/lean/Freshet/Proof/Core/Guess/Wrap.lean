import Freshet.Proof.Core.Final
/-! # The guessed slot: an adversary that keeps slot `n` to itself

For a win that reuses slot `n`'s binding while slot `n` is unanswered, the proof runs the adversary inside another one,
which simulates slot `n` itself: it draws slot `n`'s point from a law `D`, draws its salt, and reads `H` at the key and at
the digest input as the signer would; it forwards every other slot to the game under the numbering that the reduction
with a guess uses; and if slot `n` is asked to answer once it could, it gives up. The game's win that reuses slot `n` is
then a win of this adversary that reuses no binding, and the reduction without a guess run on it, with a uniform point,
makes the same calls as the reduction that guesses `n`. -/
noncomputable section
namespace Freshet.Core.Guess
open Common ShortLived Classical Finset Function

/-- The numbering of the other slots: those above `n` move down by one. -/
def idx (n k : ℕ) : ℕ := if k < n then k else k - 1
/-- The slot that a number in the game stands for. -/
def unidx (n j : ℕ) : ℕ := if j < n then j else j + 1

theorem idx_unidx (n j : ℕ) : idx n (unidx n j) = j := by
  unfold idx unidx; split_ifs <;> omega
theorem unidx_ne (n j : ℕ) : unidx n j ≠ n := by unfold unidx; split_ifs <;> omega
theorem unidx_idx {n k : ℕ} (h : k ≠ n) : unidx n (idx n k) = k := by
  unfold idx unidx; split_ifs <;> omega

/-- What the simulating adversary keeps: the key once fixed, which other slots were shown, slot `n`'s rotation once shown,
its binding once made, and whether it gave up. -/
structure WS where
  (key : Option (Vec 6 Fq)) (shown : ℕ → Bool) (nG : Option (ZMod 512)) (nB : Option (Bytes × Salt)) (stop : Bool)

/-- The start. -/
def WS.start : WS := ⟨none, fun _ => false, none, none, false⟩

variable (S : Signer)
/-- **The simulating adversary's steps.** -/
def wrap (n : ℕ) (a : Rho × Mat) (D : ZMod 512 → PMF S.X) :
    (x : Move S.X S.Off) → WS → Prog (Move S.X S.Off) Move.Reply (x.Reply × WS)
  | .hash y, w => (·, w) <$> call (Move.hash (X := S.X) (Off := S.Off) y)
  | .key r o, w => do
    let rep ← call (Move.key (X := S.X) (Off := S.Off) r o)
    pure (rep, match rep with | some t => { w with key := some t } | none => w)
  | .show k g, w => if k = n then
      (match w.key, w.nG with
        | some _, none => do
          let x ← sample (D g)
          pure (some x, { w with nG := some g })
        | _, _ => pure (none, w))
    else if S.cap ≤ k then pure (none, w)
    else do
      let rep ← call (Move.show (X := S.X) (Off := S.Off) (idx n k) g)
      pure (rep, if rep.isSome then { w with shown := update w.shown k true } else w)
  | .bind k msg w1, w => if k = n then
      (match w.key, w.nG, w.nB with
        | some t, some _, none => do
          let salt ← sample (unif Salt)
          let h0 ← call (Move.hash (X := S.X) (Off := S.Off) (PK.of a t).encode)
          let _ ← call (Move.hash (X := S.X) (Off := S.Off) (take 64 h0 ++ formatted salt msg))
          pure (some salt, { w with nB := some (msg, salt) })
        | _, _, _ => pure (none, w))
    else do
      let rep ← call (Move.bind (X := S.X) (Off := S.Off) (idx n k) msg w1)
      pure (rep, w)
  | .answer k, w => if k = n then
      (if w.nB.isSome ∧ w.nG.isSome ∧ ∀ i < n, w.shown i = true then pure (none, { w with stop := true })
        else pure (none, w))
    else if n < k ∧ w.nG.isNone then pure (none, w)
    else do
      let rep ← call (Move.answer (X := S.X) (Off := S.Off) (idx n k))
      pure (rep, w)

/-- An output that the stock verifier never takes: its commitment hash is empty. -/
def junk : Bytes × Salt × Sig := ([], fun _ => 0, ⟨[], 0, fun _ => false⟩)

/-- **The simulating adversary**, with slot `n`'s point drawn from `D`. -/
def advN (n : ℕ) (𝒜 : Adversary S) (D : Rho × Mat → ZMod 512 → PMF S.X) : Adversary S := fun a => do
  let r ← (𝒜 a).serve (wrap S n a (D a)) WS.start
  pure (if r.2.stop then junk else r.1)

/-- Slot `n`'s point as the signer draws it. -/
def realD (a : Rho × Mat) (g : ZMod 512) : PMF S.X := S.nonce.map fun y => S.form (image a.2 (rotP g y))
/-- A uniform point. -/
def unifD (_ : Rho × Mat) (_ : ZMod 512) : PMF S.X := (unif (Vec 6 Fq)).map S.form
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived Classical Finset Function Counts
variable {S : Signer}

/-- What the simulating adversary may still add: two calls of `H` until slot `n` is bound. -/
def potN (w : WS) : ℕ := if w.nB.isNone then 2 else 0

theorem wrap_within (n : ℕ) (a : Rho × Mat) (D : ZMod 512 → PMF S.X) (x : Move S.X S.Off) (w : WS) :
    Within Move.isHash (fun r m => potN r.2 ≤ m ∧ True) (wrap S n a D x w) ((Move.isHash x).toNat + potN w) := by
  cases x with
  | hash y =>
    show Within _ _ ((·, w) <$> call (Move.hash (X := S.X) (Off := S.Off) y)) (1 + potN w)
    rw [Nat.add_comm, ← bind_pure_comp]
    exact within_call_seq_one rfl fun r => within_pure ⟨le_rfl, trivial⟩
  | key r o =>
    show Within _ _ (call (Move.key (X := S.X) (Off := S.Off) r o) >>= _) (0 + potN w)
    refine within_call_seq_free rfl fun rep => within_pure ⟨?_, trivial⟩
    cases rep <;> simp [potN]
  | «show» k g =>
    show Within _ _ (wrap S n a D (.show k g) w) (0 + potN w)
    simp only [wrap, Nat.zero_add]
    split_ifs with hk hc
    · split
      · exact within_sample_seq fun x => within_pure ⟨by simp [potN], trivial⟩
      · exact within_pure ⟨le_rfl, trivial⟩
    · exact within_pure ⟨le_rfl, trivial⟩
    · refine within_call_seq_free rfl fun rep => within_pure ⟨?_, trivial⟩
      split <;> simp [potN]
  | bind k msg w1 =>
    show Within _ _ (wrap S n a D (.bind k msg w1) w) (0 + potN w)
    simp only [wrap, Nat.zero_add]
    split_ifs with hk
    · split
      · rename_i t g hnb
        have : potN w = 0 + 1 + 1 := by simp [potN, hnb]
        rw [this]
        exact within_sample_seq fun salt => within_call_seq_one rfl fun h0 => within_call_seq_one rfl fun _ =>
          within_pure ⟨by simp [potN], trivial⟩
      · exact within_pure ⟨le_rfl, trivial⟩
    · exact within_call_seq_free rfl fun rep => within_pure ⟨le_rfl, trivial⟩
  | answer k =>
    show Within _ _ (wrap S n a D (.answer k) w) (0 + potN w)
    simp only [wrap, Nat.zero_add]
    split_ifs
    · exact within_pure ⟨by simp [potN], trivial⟩
    · exact within_pure ⟨le_rfl, trivial⟩
    · exact within_pure ⟨le_rfl, trivial⟩
    · exact within_call_seq_free rfl fun rep => within_pure ⟨le_rfl, trivial⟩

/-- **The simulating adversary makes at most two calls of `H` beyond the adversary's.** -/
theorem advN_calls (n : ℕ) (𝒜 : Adversary S) (D : Rho × Mat → ZMod 512 → PMF S.X) {q : ℕ}
    (hq : ∀ a, (𝒜 a).Calls Move.isHash q) (a : Rho × Mat) : (advN S n 𝒜 D a).Calls Move.isHash (q + 2) := by
  have h := serve_calls potN (fun _ => True) (fun x w _ => wrap_within n a (D a) x w) (𝒜 a) (hq a) (s := WS.start) trivial
  have e : potN WS.start = 2 := rfl
  rw [e] at h
  have := Prog.Calls.bind h (f := fun r => (pure (if r.2.stop then junk else r.1) :
    Prog (Move S.X S.Off) Move.Reply (Bytes × Salt × Sig))) (b := 0) fun _ => Prog.Calls.pure _ _
  simpa [advN] using this
end Freshet.Core.Guess
