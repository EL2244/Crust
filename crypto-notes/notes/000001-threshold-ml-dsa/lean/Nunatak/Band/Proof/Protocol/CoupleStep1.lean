import Nunatak.Band.Proof.Protocol.CoupleStep2
/-! # Step 1 is coupled

An honest signer takes a message. Where this does not settle the attempt, both sides only store the message. Where it does,
the lazy parties draw the hidden nonce piece and dither and the offsets, and the online game draws the same three; the
attempt then shows the same outcome on both sides, and the lazy parties' hidden opening is the one that the simulator fits to
the online `w₁`. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete lacking)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

section Step1
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)

/-- Taking a message that does not settle an open attempt keeps the relation. -/
theorem arel_msg {t t' : AttemptRec M} {o : Option Shown} (h : ARel H E c a s (piecesOf s c named) t t' o)
    (hu : ¬ Settled c t) (i : Signer) (msg : Bytes)
    (hu1 : ¬ Settled c { t with message := update t.message i (some msg) }) :
    ARel H E c a s (piecesOf s c named) { t with message := update t.message i (some msg) }
      { t' with message := update t'.message i (some msg) } o := by
  obtain ⟨ho, hop, hmw, hh⟩ := h.unsettled hu
  exact ⟨h.roles, h.g, h.key, congrArg (fun f => update f i (some msg)) h.message, h.seen, h.band, h.verdict,
    h.stopped, h.offJ, h.omega, h.ownOff, h.heardBad, h.heardNone, fun hs => absurd hs hu1,
    fun _ => ⟨ho, ⟨hu1, hop.2⟩, hmw, hh⟩⟩

theorem not_settles_other {st : State M} {j : ℕ} {i : Signer} {msg : Bytes}
    (hS : ¬ Settles c (.step1 j i msg) st j) : ∀ j', ¬ Settles c (.step1 j i msg) st j' := by
  rintro j' ⟨i', msg', t, e, h⟩
  injection e with e1 e2 e3
  subst e1 e2 e3
  exact hS ⟨_, _, t, rfl, h⟩

/-- **Step 1, where it settles no attempt, is coupled.** -/
theorem couple_step1_plain (j : ℕ) (i : Signer) (msg : Bytes) (u : State M × Extra M) (v : SimState M × Log)
    (hi : CInv H E c a s (piecesOf s c named) u v) (hS : ¬ Settles c (.step1 j i msg) u.1 j) :
    Coupled (fun r r' => r.1 = r'.1 ∧ CInv H E c a s (piecesOf s c named) r.2 r'.2) 1 0
      (lazyHost H E c a s (piecesOf s c named) (aKernel a.2 c) (.inr (.step1 j i msg)) u)
      (hostO H E c a s named (.inr (.step1 j i msg)) v) := by
  rw [lazyHost_of H E c a s _ _ _ u (not_settles_other c hS)]
  rcases ht : u.1.attempts[j]? with _ | t
  · have ht' := sim_none H E c a s named hi ht
    rw [hostIX_of H E c a s _ _ u (pure (none, u.1)) (by simp only [partiesI, ht]),
      hostO_of H E c a s named _ v (pure ((none, v.1), v.2)) (by simp only [simulator, ht']; rfl)]
    exact coupled_pure_pure _ _ _ _ ⟨rfl, cinv_book H E c a s named _ hi⟩
  obtain ⟨t', ht', hr⟩ := sim_some H E c a s named hi ht
  by_cases h1 : ¬ c.At t.roles (roleOf i) ∧ t.message i = none
  swap
  · have h1' : ¬ (¬ c.At t'.roles (roleOf i) ∧ t'.message i = none) := by rw [hr.roles, hr.message]; exact h1
    rw [hostIX_of H E c a s _ _ u (pure (none, u.1)) (by simp only [partiesI, ht]; rw [if_neg h1]),
      hostO_of H E c a s named _ v (pure ((none, v.1), v.2)) (by simp only [simulator, ht']; rw [if_neg h1']; rfl)]
    exact coupled_pure_pure _ _ _ _ ⟨rfl, cinv_book H E c a s named _ hi⟩
  have h2 : ¬ (c.At t.roles (roleOf i.rev) ∨ t.message i.rev = some msg) := fun h => hS ⟨i, msg, t, rfl, ht, h1.1, h1.2, h⟩
  have h2u : ¬ (c.At t.roles (roleOf i.rev) ∨ update t.message i (some msg) i.rev = some msg) := by
    rwa [update_of_ne (rev_ne i)]
  have h1' : ¬ c.At t'.roles (roleOf i) ∧ t'.message i = none := by rw [hr.roles, hr.message]; exact h1
  have h2' : ¬ (c.At t'.roles (roleOf i.rev) ∨ update t'.message i (some msg) i.rev = some msg) := by
    rw [hr.roles, hr.message]; exact h2u
  have hbad : ¬ c.At t.roles (roleOf i.rev) := fun h => h2 (Or.inl h)
  have hbad' : ¬ c.At t'.roles (roleOf i.rev) := by rw [hr.roles]; exact hbad
  have hu : ¬ Settled c t := fun hs => by have := (hs i h1.1).1; exact this h1.2
  have hu1 : ¬ Settled c { t with message := update t.message i (some msg) } := fun hs => by
    have := (hs i h1.1).2 hbad
    simp only [update_self, update_of_ne (rev_ne i)] at this
    exact h2 (Or.inr this)
  rw [hostIX_of H E c a s _ _ u (pure (some none, u.1.put j { t with message := update t.message i (some msg) })) (by
      simp only [partiesI, ht]; rw [if_pos h1, if_neg h2u, if_neg hbad]),
    hostO_of H E c a s named _ v (pure ((some none, v.1.put j { t' with message := update t'.message i (some msg) }), v.2))
      (by simp only [simulator, ht']; rw [if_pos h1', if_neg h2']; rfl)]
  exact coupled_pure_pure _ _ _ _ ⟨rfl, cinv_put H E c a s named hi ht _ _ _ (arel_msg H E c a s named hr hu i msg hu1)⟩
end Step1
end Nunatak.Band.Protocol
