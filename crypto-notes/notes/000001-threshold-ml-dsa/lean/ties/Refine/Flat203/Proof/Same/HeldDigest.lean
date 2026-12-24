-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat203.Proof.Same.Digest
import Refine.Flat203.Proof.Same.Primes
import Refine.Flat203.Proof.Same.HeldAbs
/-! # The same for the classes on held keys, which have one ciphertext -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_203
open Aggregate.Flat (eqR Digested)
variable {pin : pins.Pin} {dig : Bool} {S : Digested}

theorem PinIs.small (h : PinIs pin dig S) : S.n ≤ 10 := by
  have := h.sizes
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  omega
theorem PinIs.digested (h : PinIs pin dig S) : pin.digested = ok dig := digested_spec h.digest
theorem PinIs.slots_spec (h : PinIs pin dig S) (s : Usize) (hs : s.val = S.s) : pin.slots s ⦃ r => r.val = S.slots ⦄ := by
  have h1 : 2 ^ S.n ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) h.small
  have h2 := h.slots.2
  have h3 := h.plain
  rw [Digested.slots] at h2 ⊢
  refine WP.spec_mono (Code.slots_spec h.digest s (by omega)) fun r hr => ?_
  rw [hr, hs, h.n, (cut_small h.small).2]
  cases dig <;> simp_all
theorem PinIs.ct_bytes (h : PinIs pin dig S) :
    primes.ct_bytes pin ⦃ r => r.val = if dig then 8 * Aggregate.Flat.digestWords S.rounded else 0 ⦄ := by
  refine WP.spec_mono (ct_bytes_spec h.digest) fun r hr => ?_
  rwa [h.n, digestWords_small h.small] at hr

variable {r : primes.Rounds} {x : Points Fq Fp}
theorem side_value_held {len : ℕ} {a : fp.Fp} {v : Fp} (h : PinIs pin true S) (hr : RoundsIs r S.n 4 true (shownAt B S) x)
    (ha : IsG a v) (slots : Slice fp.Fp) (hw : Pt IsG slots.val len fun j => eqR S.n x.ys (S.s + j)) (hl : S.slots ≤ S.s + len) :
    primes.side_value pin r a slots ⦃ o => IsG o (v + ∑ j ∈ range (2 ^ S.n - S.s), ∑ u ∈ range 256, ∑ g ∈ range 16,
      eqR S.n x.ys (S.s + j) * eqR 8 x.yu u * eqR 4 x.yg g * S.factor B x.rho' (S.s + j) u g) ⦄ := by
  have hn := h.n ▸ h.small
  refine WP.spec_mono (side_value_spec h.digest (by rwa [(cut_small hn).1]) ha slots hw fun c => ?_) fun o ho => ?_
  · rw [Digested.slots, if_pos c] at hl
    rw [(cut_small hn).2]; omega
  · rwa [cipherSum_one B hn, one_mul, h.n, sub_eq_add_neg, ← errorSum_one B h.small h.slots.2] at ho
theorem digest_claim_held {st : statement.held.Statement} (h : StIs st true S) (hr : RoundsIs r S.n 4 true (shownAt B S) x) :
    primes.digest_claim st.pin r st.ct ⦃ o => IsG o x.claim' ⦄ := digest_claim_spec h.pin.digest hr st.ct (by rw [h.pin.n, shownSum_one B h.pin.small (h.ct rfl).2])
theorem rounds_held [X : Ext] {c : Ctx} {a k g₂ : ℕ} {tr : Reader} {s : St c} {m : Prop} (h : Rep c a k tr s m) (hp : PinIs pin dig S)
    (hg : pin.grind_first.val = g₂) (ok₁ : GrindOk g₂) (ok₂ : SubOk g₂) (h1 : dq * S.n ≤ afterGrind g₂ k)
    (h2 : dq * 8 + dp ≤ afterSub (afterGrind g₂ k - dq * S.n)) :
    primes.rounds tr pin ⦃ r tr' => Agrees (Rep c a 0) m (fun r x => RoundsIs r S.n 4 dig (shownAt B S) x) r tr'
      ((tape c).primes A B dig S.n 4 g₂ gR (shownAt B S) s) ⦄ := by
  have := primes_rounds_spec (shownAt B S) h hp.n hp.digest hg ok₁ ok₂ h1 h2
  rwa [(cut_small hp.small).1] at this

end Refine.Flat203.Code
