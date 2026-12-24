import Sylvanite.Spec.Lemmas.Math.Protocol.Bytes.FactsCorrectMore
import Sylvanite.Proof.Math.Protocol.Bytes.FactsVal
import Sylvanite.Spec.Concrete
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Protocol.Correct
import Sylvanite.Proof.Math.Oracle.Loops
/-! Correctness of the seeded protocol, for every fixed choice of the hash functions. -/
namespace Sylvanite
open Params _root_.Sylvanite.Comp Suite

namespace Seeding
variable {S : Suite} (Z : Seeding S)

variable {Z} (hZ : Z.Supported) {H : ∀ q, Z.R q}
include hZ

/-- A client accepts every key that KeyGen returns. -/
theorem checkKey_keyGen (hpk : S.pk.Complete S.HonPk) (hdet : ∀ st A π, (S.pk.verify st A π).Det)
    {seed a sk} (h : (Z.keyGen seed).val H = some (some (a, sk))) :
    (Z.lift (S.checkKey sk.pk sk.π)).val H = some (some ⟨sk.kid, sk.full⟩) := by
  obtain ⟨hA, hc, -, hm, ⟨mask, hπ⟩, hk⟩ := keyFacts hZ h
  have := (hdet _ _ _).val_of_eval (hpk _ _ _ _ _ _ ⟨hm ▸ encrypts_pub _ _, hc⟩ hπ)
  simp [checkKey, checkKeyWith, hA, this, hk, ServerKey.full]

theorem blindFacts {ck : S.ClientKey} {tag inputs rnd} {req : S.Request} {st : S.ClientState}
    (hb : (Z.blind ck tag inputs rnd).val H = some (some (req, st))) :
    ∃ h x sel c, S.H.toH (induced H (.inl (.ht ck.kid tag))) = some h ∧
      (∀ i, x i = S.H.toX (induced H (.inl (.h1 ck.kid tag (inputs i)))) ∧ x i ≠ 0) ∧
      some c ∈ (S.encCoins h (S.slotX x sel)).support ∧ req.ct = c.ct ck.K ∧
      c.wit.Short ck.K h req.ct ∧
      some req.π ∈ ((S.cl.prove ⟨ck.kid, tag, h, req.ct⟩ ck.K c.wit c.mask).eval
        fun q => induced H (.inr (.inl q))).support ∧
      st = ⟨ck.kid, tag, inputs, req.ct, sel, S.blindOf (S.slotX x sel) (S.P.slots c.w)⟩ := by
  rw [blind, val_map, val_blindN] at hb
  generalize List.ofFn _ = ts at hb
  simp only [blindOn, val_bind, val_hash, Option.bind_some] at hb
  split at hb
  · rename_i h hh
    have hx : (forFin fun i => S.H.toX <$> hash (.h1 ck.kid tag (inputs i))).val (induced H)
        = some fun i => S.H.toX (induced H (.inl (.h1 ck.kid tag (inputs i)))) :=
      val_forFin fun i => by simp
    simp only [val_bind, hx, Option.bind_some] at hb
    split_ifs at hb with h0
    · simp at hb
    rw [val_liftCl, val_firstSomeN_snd] at hb
    obtain ⟨t, -, hb⟩ := mem_of_val_firstSome hb
    simp only [blindAttempt] at hb
    split at hb
    · rename_i c hc
      split at hb
      · simp only [val_bind, Option.bind_eq_some_iff] at hb
        obtain ⟨_ | π, hπ, hb⟩ := hb
        · simp at hb
        split_ifs at hb with hs
        · simp at hb
          obtain ⟨rfl, rfl⟩ := hb
          exact ⟨h, _, _, c, hh, fun i => ⟨rfl, not_exists.1 h0 i⟩, hZ.enc _ _ _ _ hc, rfl, hs,
            hZ.cl _ _ _ _ _ _ _ hπ, rfl⟩
        · simp at hb
      · simp at hb
    · simp at hb
  · simp at hb

omit hZ in
theorem det_respond (kid tag ct z) : (S.respond kid tag ct z).Det := by
  unfold respond; dsimp only; split_ifs
  · exact .pure _
  · exact .query _ _ fun _ => .pure _

omit hZ in
theorem det_finalize (st resp) : (S.finalize st resp).Det := by
  refine Det.bind ?_ fun b => ?_
  · unfold accept; split_ifs
    · exact .pure _
    · exact .pure _
    · exact .query _ _ fun _ => .pure _
  · split_ifs
    · exact (det_forFin fun _ => .query _ _ fun _ => .pure _).map _
    · exact .pure _

/-- **Correctness.** Fix any hash functions. If KeyGen and Blind return and direct evaluation is
defined at every input, then the server answers, the client accepts, and its outputs are those of
direct evaluation. -/
theorem correct (hN : S.P.NoWrap) {wMax βMax : ℕ} (hB : S.Bounded wMax βMax)
    (hcl : S.cl.Complete fun _ _ _ => True) (hdet : ∀ st K π, (S.cl.verify st K π).Det)
    {seed a sk} (hk : (Z.keyGen seed).val H = some (some (a, sk)))
    {tag inputs rnd} {req : S.Request} {st : S.ClientState}
    (hb : (Z.blind ⟨sk.kid, sk.full⟩ tag inputs rnd).val H = some (some (req, st)))
    (hd : ∀ i, (Z.lift (S.direct sk tag (inputs i))).val H ≠ some none) :
    ∃ resp out, (Z.lift (S.evaluate sk tag req)).val H = some (some resp) ∧
      (Z.lift (S.finalize st resp)).val H = some (some out) ∧
      ∀ i, (Z.lift (S.direct sk tag (inputs i))).val H = some (some (out i)) := by
  obtain ⟨-, -, hK, hm, -, -⟩ := keyFacts hZ hk
  obtain ⟨h, x, sel, c, hh, hx, hc, hct, hs, hπ, rfl⟩ := blindFacts hZ hb
  simp only [val_lift] at hd ⊢
  generalize induced H = H' at *
  dsimp only at hh hx hct hs hπ ⊢
  have hdir : ∀ i, (S.direct sk tag (inputs i)).val H' =
      if S.P.tagKey sk.coins.k h + x i = 0 then some none else some (some (H' (.inl
        (.h2 sk.kid tag (inputs i) (S.P.chi (S.P.tagKey sk.coins.k h + x i)))))) := fun i => by
    simp only [direct, prf, val_bind, val_hash, Option.bind_some, hh, ← (hx i).1, (hx i).2, false_or]
    split_ifs
    · rfl
    · rw [val_map, val_hash, Option.map_some, (hx i).1]
  have hz : ∀ i, S.P.tagKey sk.coins.k h + x i ≠ 0 := fun i e => hd i (by rw [hdir, if_pos e])
  obtain ⟨resp, h1, h2⟩ := finalize_respond H' sk.kid tag inputs req.ct sel
    (fun i => ⟨(hx i).2, hz i⟩) (mem_encCoins hc).2.1
  refine ⟨resp, _, ?_, (det_finalize _ _).val_of_eval h2, fun i => by rw [hdir, if_neg (hz i)]⟩
  have hf : sk.full = ⟨sk.coins.pub sk.A, sk.A⟩ := by rw [ServerKey.full, hm]
  have hdec : decrypt sk.coins.S req.ct = fun j => S.muOf (S.slotX x sel) (S.P.slots c.w) j
      * S.P.tagKey sk.coins.k h + S.P.slots c.w j := funext fun j => by
    rw [hct, hf]
    exact decrypt_honest hB hc hN hK (S.H.toH_short _ _ hh) (by rw [← hf, ← hct]; exact hs) j
  have hv := (hdet _ _ _).val_of_eval (hcl _ _ _ _ _ _ trivial hπ)
  simp [evaluate, hh, hv, hdec, (det_respond _ _ _ _).val_of_eval h1]

end Seeding

end Sylvanite
