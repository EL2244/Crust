import Sylvanite.Proof.Impl.BridgeEnds
/-! The schemes return on the values that they make. -/
open Aeneas Aeneas.Std sylvanite_core Result
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Scheme
open Api Bridge

theorem arr {n : Usize} (l : List U8) (h : l.length = n.val) : ∃ a : Array U8 n, a.val = l :=
  ⟨.from l h, by simp⟩

theorem plainEnds (T : ∀ id : U8, 2 ≤ id.val → id.val ≤ 5 → Total id) : SchemeEnds plain := by
  have P := plain_ok
  have U := api_common.unknown
  have known {c : U8} : (c.val < 2 ∨ 5 < c.val) ∨ Total c := by
    by_cases h : c.val < 2 ∨ 5 < c.val
    exacts [.inl h, .inr (T c (by omega) (by omega))]
  have ref (c a) (b : Slice U8) : plain.validate c a b = bad .InvalidKey ∨
      ∃ r, plain.validate c a b = api.PublicKey.validate c a r := by
    by_cases h : b.length = num(digestBytes + 1)
    · obtain ⟨r, e⟩ := arr (n := num(digestBytes + 1)#usize) b.val h
      exact .inr ⟨r, P.validate c a b r e⟩
    · exact .inl (P.badRef c a b h).1
  have gen (c) (b : Slice U8) : plain.generate c b = bad .Rng ∨ ∃ s, plain.generate c b = api.Server.generate c s := by
    by_cases h : b.length = num(digestBytes)
    · obtain ⟨r, e⟩ := arr (n := num(digestBytes)#usize) b.val h
      exact .inr ⟨r, P.generate c b r e⟩
    · exact .inl (by simp only [plain,
        scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.generate, seed_coins_bad h, bind_tc_ok, bad])
  have bl (k xs info) (b : Slice U8) : plain.blind k xs info b = bad .Rng ∨
      ∃ s, plain.blind k xs info b = api.PublicKey.blind k xs info s := by
    by_cases h : b.length = num(digestBytes)
    · obtain ⟨r, e⟩ := arr (n := num(digestBytes)#usize) b.val h
      exact .inr ⟨r, P.blind k xs info b r e⟩
    · exact .inl (P.badCoins k xs info 0#u8 b h).1
  have no {α} {e} {a : α} (h : bad e = ok (.Ok a)) : False := by cases Result.ok_injective h
  refine ⟨fun c a b => ?_, fun c pk r k h => ?_, fun c coins k pk h => ?_, fun c sk k h => ?_,
    fun c ek k x info h => ?_⟩
  · refine ⟨?_, ?_, ?_, ⟨_, rfl, by decide +kernel⟩, ?_⟩
    · rcases ref c a b with e | ⟨r, e⟩ <;> rw [e]
      · exact ⟨_, rfl⟩
      · exact known.elim (fun u => ⟨_, (U c u).2.1 a r⟩) fun t => t.validate a r
    · exact known.elim (fun u => ⟨_, (U c u).2.2.2.2.2.2.1 a⟩) fun t => t.load a
    · exact known.elim (fun u => ⟨_, (U c u).2.2.2.2.2.2.2 a⟩) fun t => (t.evaluator a).1
    · rcases gen c a with e | ⟨r, e⟩ <;> rw [e]
      · exact ⟨_, rfl⟩
      · exact known.elim (fun u => ⟨_, (U c u).2.2.2.2.1 r⟩) fun t => (t.generate r).1
  · rcases ref c pk r with e | ⟨r', e⟩ <;> rw [e] at h
    · exact (no h).elim
    rcases known (c := c) with u | t
    · exact (no ((U c u).2.1 pk r' ▸ h)).elim
    have ik : IsKey c k := .inr (.inl ⟨_, _, h⟩)
    refine ⟨⟨_, rfl, by decide +kernel⟩, fun xs info coins => ?_⟩
    rcases bl k xs info coins with e | ⟨s, e⟩ <;> rw [e]
    · exact ⟨⟨_, rfl⟩, fun _ _ _ h => (no h).elim⟩
    · exact ⟨(t.key k ik).2.2.1 _ _ _, fun req st resp h => ((t.key k ik).2.2.2 _ _ _ _ _ k resp h ik).1⟩
  · rcases gen c coins with e | ⟨s, e⟩ <;> rw [e] at h
    · exact (no h).elim
    rcases known (c := c) with u | t
    · exact (no ((U c u).2.2.2.2.1 s ▸ h)).elim
    exact (t.server k ⟨k, .inr ⟨pk, s, .inl h⟩, .inl rfl⟩).2.2.1
  · rcases known (c := c) with u | t
    · exact (no (((U c u).2.2.2.2.2.2.1 sk).symm.trans h)).elim
    obtain ⟨⟨r, e⟩, -, -, b, -, d⟩ := t.server k ⟨k, .inl ⟨sk, h⟩, .inl rfl⟩
    exact ⟨ends (P.secretRef k r e), b, fun req info => (d req info).1⟩
  · rcases known (c := c) with u | t
    · exact (no (((U c u).2.2.2.2.2.2.2 ek).symm.trans h)).elim
    exact (((t.evaluator ek).2 k h).2 x info).1

end Sylvanite.Impl.Scheme
