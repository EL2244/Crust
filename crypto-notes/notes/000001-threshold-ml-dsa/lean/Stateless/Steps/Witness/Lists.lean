import Stateless.Proof.Completes
import Stateless.Proof.CanComplete
import Stateless.Steps.Proof.Tables
/-! # `Sessions.Completes` holds of lists that the specified parties take

A session lists the nonces up to `n ≤ 3`, each with 16 attempts. It and its session for nonces follow the rules on lists. Under every
matrix some pieces sign on nonce 0. Under the zero matrix the low part does not read the nonce, so zero pieces pass (T1) and (T2) and
fail (T3), and a later nonce signs. -/
noncomputable section
namespace Stateless.Steps.Witness
open Classical Finset Function Common
open Stateless.Sessions Stateless.Sessions.Honest
open Nunatak (NoncePiece cOf)

/-- The session on `msg` that lists 16 attempts on each nonce up to `n`, with the parties 0, 1 and 2. -/
def upTo (msg : Bytes) (n : Index) : Session := ⟨msg, 0, 1, 2, fun ν => if ν ≤ n then some (0, 16) else none⟩

theorem upTo_valid (msg : Bytes) {n : Index} (hn : (n : ℕ) ≤ 3) (plan plan' : Bool) :
    Sess.Valid ⟨.nonces, plan, (upTo msg n).nonces⟩ ∧ Sess.Valid ⟨.attempts, plan', upTo msg n⟩ := by
  have d : (upTo msg n).Distinct := by unfold Session.Distinct upTo; dsimp only; decide
  have items (ν : Index) : (upTo msg n).nonces.items ν = if ν ≤ n then some (0, 1) else none := by
    simp only [Session.nonces, upTo]; split_ifs <;> rfl
  have l₀ := lists_iff (S := (upTo msg n).nonces) (i := (n, 0)) (hi := fun _ => 1) items
  have l₁ := lists_iff (S := upTo msg n) (i := (n, 0)) (hi := fun _ => 16) fun _ => rfl
  refine ⟨⟨d, List.ne_nil_of_mem (Sess.mem_list.2 ((l₀ (0, 0)).2 ⟨Fin.zero_le _, Nat.one_pos⟩)), fun ν r hr => ?_, ?_⟩,
    d, List.ne_nil_of_mem (Sess.mem_list.2 ((l₁ (0, 0)).2 ⟨Fin.zero_le _, by norm_num⟩)), fun ν r hr => ?_, fun ν ν' h _ => ?_⟩
  · rw [items] at hr
    split_ifs at hr
    · exact (Option.some.inj hr).symm
    · cases hr
  · refine (List.Subperm.length_le (l₂ := [(0, 0), (1, 0), (2, 0), (3, 0)]) (List.subperm_of_subset Sess.nodup_list fun i hi => ?_)).trans
      (by norm_num)
    obtain ⟨h1, h2⟩ := (l₀ i).1 (Sess.mem_list.1 hi)
    have h1 : (i.1 : ℕ) ≤ n := h1
    have v : ((0 : Index) : ℕ) = 0 ∧ ((1 : Index) : ℕ) = 1 ∧ ((2 : Index) : ℕ) = 2 ∧ ((3 : Index) : ℕ) = 3 := ⟨rfl, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff, Fin.ext_iff]
    omega
  · simp only [upTo] at hr
    split_ifs at hr
    · obtain rfl := Option.some.inj hr; exact ⟨by norm_num, by norm_num, by norm_num⟩
    · cases hr
  · simp only [upTo] at h
    split_ifs at h with e
    · have e : (ν : ℕ) ≤ n := e
      omega
    · cases h

/-- Under the zero matrix, `w₁` and `ψ'` do not read the nonce. -/
theorem low_zero (X : Party → NoncePiece) (P : Party → AttemptPiece) (c : Fin 256 → ℤ) (s : Pair) :
    w1At 0 X P = w1At 0 nonceZ P ∧ psi'At 0 X P c s = psi'At 0 nonceZ P c s := by
  have z (v : Vec 5 Fq) : Mat.app 0 v = 0 := funext fun _ => by simp [Mat.app, ringMul]
  constructor <;> funext k <;> simp only [w1At, psi'At, shiftOf, commitOf, x'Of, z]

/-- Zero pieces of the nonce fail (T3) under a short key. -/
theorem resp_zero {s : Pair} (hs : Gyre.Online.Short s) (H : Bytes → Out) (mu : Bytes) (w : Vec 6 (ZMod 16)) :
    ¬ ∀ i, InResponseWindow (psiAt 0 (cOf H mu w) s i) := fun h => by
  have hb : Gyre.Online.Bounds (cOf H mu w) s 0 := Gyre.Online.bounds _ hs _
  have e : psiAt 0 (cOf H mu w) s 0 = ((8 * scale (cOf H mu w) s.1 0 : ℤ) : Fq) := by
    simp [psiAt, Gyre.Online.scale_modq_apply]
  have b := abs_le.1 (hb.one 0)
  have v := ZMod.val_intCast (n := q) (8 * scale (cOf H mu w) s.1 0)
  have := h 0
  rw [e] at this
  unfold InResponseWindow at this
  simp only [q] at *
  rcases (by omega : 8 * scale (cOf H mu w) s.1 0 / 8380417 = 0 ∨ 8 * scale (cOf H mu w) s.1 0 / 8380417 = -1) with d | d <;> omega

/-- For every hash, short key, message and tag keys, a session with 16 attempts a nonce and its session for nonces follow the rules
on lists, and with some pieces they meet the premises of `Completes` and output the signature: on nonce 0 under every matrix, and on
each nonce up to 3, after the lower ones pass (T1) and (T2) and fail (T3), under the zero matrix. The corrupt party is outside the session. -/
theorem completes_valid (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (key : Party → KeyPiece) (κ : Party → Party → TagKey)
    (held : Bytes → Party → Item → Poly → Tag) (msg : Bytes) (n : Index) (plan plan' : Bool)
    (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hn : (n : ℕ) ≤ 3) (ha : n = 0 ∨ a.2 = 0) :
    Sess.Valid ⟨.nonces, plan, (upTo msg n).nonces⟩ ∧ Sess.Valid ⟨.attempts, plan', upTo msg n⟩ ∧
      ∃ F : Pieces, let mu := muOf H (PK.of a (image a.2 s)) msg
        Signs H a.2 s F mu (n, 0) ∧ (∀ ν < n, ∀ x, let v := trueView H a.2 s F mu (ν, x)
          PassesLow (image a.2 s) (cOf H mu v.1) v.1 v.2.1 ∧ ¬ ∀ i, InResponseWindow (v.2.2 i)) ∧
        Outputs H a s 3 key F κ held (upTo msg n) (n, 0) := by
  have v := upTo_valid msg hn plan plan'
  let mu := muOf H (PK.of a (image a.2 s)) msg
  let F : Pieces := fun _ ν => (if ν = n then nonceZ else 0, fun _ _ => pieceZ)
  have pass := passes_Z a.2 H mu s ⟨h1, h2⟩
  have view (ν : Index) (x : Index) : trueView H a.2 s F mu (ν, x) = _ :=
    viewOf_eq H a.2 s (if ν = n then nonceZ else 0) (fun _ => pieceZ) mu
  have zero {ν : Index} (h : ν < n) : a.2 = 0 := ha.resolve_left fun e => by simp [e] at h
  have signs : Signs H a.2 s F mu (n, 0) := ⟨fun x hx => absurd hx (by simp), by rw [view, if_pos rfl]; exact pass⟩
  have lower (ν : Index) (h : ν < n) (x : Index) : let v := trueView H a.2 s F mu (ν, x)
      PassesLow (image a.2 s) (cOf H mu v.1) v.1 v.2.1 ∧ ¬ ∀ i, InResponseWindow (v.2.2 i) := by
    rw [view, if_neg h.ne]
    refine ⟨?_, resp_zero ⟨h1, h2⟩ H mu _⟩
    have p := pass.1
    rw [zero h] at p ⊢
    dsimp only at p ⊢
    rwa [(low_zero _ _ 0 s).1, (low_zero _ _ _ s).2]
  exact ⟨v.1, v.2, F, signs, lower, completes H a s 3 key F κ held _ (n, 0) (fun _ => 16) h1 h2 v.2.1 (show (1 : Party) ≠ 3 by decide)
    (show (2 : Party) ≠ 3 by decide) (fun _ => rfl) (by norm_num) signs (fun ν h x hs => (lower ν h x).2 hs.2.2)
    fun ν h => .inr ⟨0, by norm_num, (lower ν h 0).1⟩⟩
end Stateless.Steps.Witness
