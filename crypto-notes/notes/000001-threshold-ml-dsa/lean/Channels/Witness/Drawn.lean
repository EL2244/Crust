import Channels.Witness.Toy
import Channels.Main
import Fips204.Witness.Main
import Fips204.Proof.Claims
/-! # The premises of the claims with expanded draws are met by one setting, whose game is played to a fresh test -/
noncomputable section
namespace Channels.Witness
open Common Consensus Classical Channels

/-- Any suite and KEM, with whole keys as names and a constant derivation. -/
def join (S : Suite) (M : Kem) : Setting := { S, M with digests := false, kdf := fun _ _ => (zero, zero, zero) }
/-- A suite whose signatures are empty and always pass. -/
def lax : Suite := { toy.toSuite with sign := fun _ _ => .pure (some []), verify := fun _ _ _ => true }
/-- An honest relay of n bytes of ciphertext for a party that dials itself, and then a test of the listener's key. -/
def relay (n : ℕ) : Timed := do
  let _ ← call (Call.draw, [])
  let ek ← call (Call.dial 0 [] [7], [1])
  let r ← call (Call.listen 0 [] [7] (ek.getD []), [2])
  let _ ← call (Call.synAck 0 ((r.getD []).take n) [] zero.1, [])
  let _ ← call (Call.ack 1 [] zero.1, [])
  let k ← call (Call.test 1, [])
  pure (k = some zero.1)
/-- **Both premises hold beside each suite**, the standards' among them, for the composite over the toy parts: draws are uniform
blocks, no key or ciphertext has a chance above 2^-784, and decapsulation never fails. **The game with expanded draws is
played**: under each expansion the relay reaches a fresh test, and with constant keys it wins. -/
def DrawnMet : Prop := (∀ S, let G := join S (composite parts); G.Uniform ∧ G.Spread (1 / Fintype.card Scalar) ∧ G.failure ≤ 0) ∧
  ∀ F, winsDrawn (join lax (composite parts)) F 2 0 1 2 true (relay 133) = 1 ∧
    winsDrawn (join lax (composite parts)) F 2 0 1 2 false (relay 133) = 1 / Fintype.card Key
/-- **The test on points refuses.** Over the toy parts, under an identity whose signatures always pass and with constant
keys, both sides refuse 133 zeros in the place of a point, and the dialer accepts once the first byte is 4. -/
def PointsTested : Prop := ∀ seed coins,
  let I : Identity := ⟨[], 0, fun _ _ => [], fun _ _ _ _ => True⟩
  let kdf (_ : Key) (_ : Bytes) : Keys := (zero, zero, zero)
  listenStart (composite parts) kdf I [] [] (.replicate 133 0) coins = .error .key ∧
  dialEnd (composite parts) kdf I [] [] seed (.replicate 165 0) = .error .ciphertext ∧
  dialEnd (composite parts) kdf I [] [] seed (4 :: .replicate 164 0) = .ok (zero.1, zero)
open Fips204 in
/-- **The premises on the standards are met** under the test that passes every key, which leaves the suite unchanged: at
the least bounds a key is made, and it signs a framed message. -/
def StandardsMet : Prop := ∀ M, let G := join (standard .least deterministic) M
  G.toSuite = (standard .least deterministic).afterTest (fun _ => true) ∧ ∃ k ∈ G.keygen.support, k.1 ≠ [] ∧ ∃ ns msg sig, some sig ∈ (G.sign k.2 (frame ns msg)).support

theorem ended (M : Kem) (ek seed ct coins : Bytes) (x : Prop) :
    let u := Unsafe (join lax M) ⟨[[7]], [], [], [], none, False⟩ [7]
    let st : State := ⟨[[7]], [], [], [⟨0, true, [], [7], [7], ek, seed, some ct, some (zero, zero, zero), some 2, True, u, False⟩,
      ⟨0, false, [], [7], [7], ek, coins, some ct, some (zero, zero, zero), some 2, True, u, False⟩], some 1, False⟩
    Wins 2 (x, st) ↔ x := by
  intro u st
  have safe : ¬ u := by
    simp only [u, Unsafe, not_or, not_not]
    exact ⟨⟨0, [7], rfl, rfl⟩, by simp⟩
  refine and_iff_left ⟨?_, 1, _, rfl, ⟨_, rfl, trivial, safe⟩, rfl, id, ?_⟩
  · rintro a b ⟨s, t, e, -, ht, -⟩ -
    exact ((Finset.card_filter_le _ _).trans (Finset.card_range _).le).trans_lt (lt_of_get ht)
  · intro t ht _
    simp only [st, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact id
theorem ex_relay (M : Kem) (ok : ∀ s, M.valid (M.pub s)) (opens : ∀ e c, M.opens (M.enc e c).1) (F) (fake : Option Key) :
    ex (close (join lax M) 1 (runDrawn (join lax M) F 2 0 fake (relay M.ctLen))) (fun x => Consensus.ind (Wins 2 x)) =
      Consensus.ind ((fake.getD zero).1 = zero.1) := by
  have w := ended M
  simp [join, lax, toy, Unsafe, Named, name] at w
  simp [close, runDrawn, relay, answer, store, start, join, lax, toy, boxOf, expanded, State.add, State.put, name, Verifies, keyOf,
    bare, wrap, Session.signed, Session.body, PMF.pure_apply, tsum_ite_eq, Unsafe, Named, Partner, M.pub_len, M.enc_len, ok, opens, w]
  rw [ENNReal.mul_inv_cancel_left (by simp) (by simp), ENNReal.mul_inv_cancel_left (by simp) (by simp)]
theorem drawnMet : DrawnMet := by
  refine ⟨fun S => ?_, fun F => ?_⟩
  · obtain ⟨u, s, f, -⟩ := overComposite (join S (composite parts)) parts _ rfl spread.1 spread.2.1
    refine ⟨u, s, f.trans (le_of_eq ?_)⟩
    simp only [Kem.failure, chance_eq, Consensus.bind_eq, sample_eq, draw_bind, ret_bind, ex_draw, pure_eq, ex_ret]
    simp only [show ∀ s c, parts.inner.dec s (parts.inner.enc (parts.inner.pub s) c).1 = (parts.inner.enc (parts.inner.pub s) c).2
      from fun _ _ => rfl, ne_eq, not_true, Consensus.ind_false not_false, mul_zero, tsum_zero, ENNReal.toReal_zero]
  have e : ∀ b : Bool, winsDrawn (join lax (composite parts)) F 2 0 1 2 b (relay 133) =
      (∑' r, unif Key r * Consensus.ind (((if b then none else some r).getD zero).1 = zero.1)).toReal := fun b => by
    simp only [winsDrawn, chance_eq, Consensus.bind_eq, map_eq, sample_eq, draw_bind, ret_bind, ex_draw, Consensus.ex_bind, ex_ret]
    exact congrArg ENNReal.toReal (tsum_congr fun r => congrArg _ (ex_relay (composite parts)
      (fun _ => ⟨rfl, trivial⟩) (compositePasses parts spread.2.2).1 F _))
  refine ⟨by simp [e, Consensus.ind], ?_⟩
  have one : ∑' r : Key, unif Key r * Consensus.ind (r.1 = zero.1) = unif Key zero := by
    rw [tsum_eq_single zero fun r ne => mul_eq_zero_of_right _ (Consensus.ind_false fun x => ne (Subtype.ext x)),
      Consensus.ind_true rfl, mul_one]
  refine (e false).trans ((congrArg ENNReal.toReal one).trans ?_)
  rw [unif_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
theorem pointsTested : PointsTested := fun seed coins => by
  have ek : (composite parts).ekLen = 133 := rfl
  have ct : (composite parts).ctLen = 133 := rfl
  have key : ∀ x, (composite parts).valid x ↔ x.head? = some 4 := fun _ => and_iff_left trivial
  have opens : ∀ x, (composite parts).opens x ↔ x.head? = some 4 := fun _ => .rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [listenStart, ek, key]
    rw [if_neg (by decide +kernel), if_pos (by decide +kernel)]
  · simp only [dialEnd, ct, opens]
    rw [if_neg (by decide +kernel), if_neg (not_not.2 trivial), if_pos (by decide +kernel)]
  · simp only [dialEnd, ct, opens]
    rw [if_neg (by decide +kernel), if_neg (not_not.2 trivial), if_neg (by decide +kernel), if_neg (by decide +kernel)]
    rfl
open Fips204 in
theorem standardsMet : StandardsMet := fun M => by
  obtain ⟨pk, sk, s, k, sg, -⟩ := Witness.signs_published.2.1
  have len := ((Fips204.correct ml65 (.inr (.inl rfl)) Fips204.real .least pk sk).1 _ k).1
  have seed : Witness.sign65.seed = List.ofFn fun _ : Fin 32 => (42 : Fin 256) := by decide +kernel
  have msg : frame (.replicate 15 0) (.replicate 16 0) = 0 :: 0 :: Witness.sign65.msg := by
    rw [frame, varint]; decide +kernel
  refine ⟨rfl, (pk, sk), (PMF.mem_support_map_iff ..).2 ⟨fun _ => 42, PMF.mem_support_uniformOfFintype _, ?_⟩, fun e => ?_,
    .replicate 15 0, .replicate 16 0, s, (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, ?_⟩⟩
  · rw [← seed, k]; rfl
  · rw [show pk = [] from e] at len; exact absurd len (by decide)
  · rw [msg]; simp only [unformat]; simpa using congrArg Option.join sg
end Channels.Witness
