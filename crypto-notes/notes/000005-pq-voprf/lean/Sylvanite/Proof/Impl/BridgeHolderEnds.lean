import Sylvanite.Spec.Suite
import Sylvanite.Proof.Impl.BridgeHolder
/-! The schemes meet what code/bridge/src/holder.rs needs. -/
open Aeneas Aeneas.Std sylvanite_core Result
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Hold
open Api Bridge Scheme

set_option maxRecDepth 4000 in
theorem total (id : U8) (a : 2 ≤ id.val) (b : id.val ≤ 5) : Total id := by
  have i {s : params.Suite} (t : Api.Total s.id) (e : s.id.val = id.val) : Api.Total id :=
    (show s.id = id from UScalar.eq_of_val_eq e) ▸ t
  obtain h | h | h | h : id.val = 2 ∨ id.val = 3 ∨ id.val = 4 ∨ id.val = 5 := by omega
  · exact i SuiteId.P192T.api_noPanic (by rw [h]; decide +kernel)
  · exact i SuiteId.V192.api_noPanic (by rw [h]; decide +kernel)
  · exact i SuiteId.V192T.api_noPanic (by rw [h]; decide +kernel)
  · exact i SuiteId.B192.api_noPanic (by rw [h]; decide +kernel)

theorem plain_short : ShortEnds plain := by
  have P := plain_ok
  have U := api_common.unknown
  have known {c : U8} : (c.val < 2 ∨ 5 < c.val) ∨ Total c := by
    by_cases h : c.val < 2 ∨ 5 < c.val
    exacts [.inl h, .inr (total c (by omega) (by omega))]
  have ref (c a) (b : Slice U8) : plain.from_short c a b = bad .InvalidKey ∨
      ∃ r, plain.from_short c a b = api.PublicKey.from_short c a r := by
    by_cases h : b.length = num(digestBytes + 1)
    · obtain ⟨r, e⟩ := arr (n := num(digestBytes + 1)#usize) b.val h
      exact .inr ⟨r, P.fromShort c a b r e⟩
    · exact .inl (P.badRef c a b h).2
  have no {α} {e} {a : α} (h : bad e = ok (.Ok a)) : False := by cases Result.ok_injective h
  refine ⟨fun c a b => ⟨known.elim (fun u => ⟨_, (U c u).2.2.1 a⟩) fun t => t.shorten a, ?_⟩, fun c sh r k h => ?_⟩
  · rcases ref c a b with e | ⟨r, e⟩ <;> rw [e]
    · exact ⟨_, rfl⟩
    · exact known.elim (fun u => ⟨_, (U c u).2.2.2.1 a r⟩) fun t => t.fromShort a r
  rcases ref c sh r with e | ⟨r', e⟩ <;> rw [e] at h
  · exact (no h).elim
  rcases known (c := c) with u | t
  · exact (no ((U c u).2.2.2.1 sh r' ▸ h)).elim
  have ik : IsKey c k := .inr (.inr ⟨_, _, h⟩)
  refine ⟨⟨_, rfl, by decide +kernel⟩, fun xs info coins => ?_⟩
  by_cases l : coins.length = num(digestBytes)
  · obtain ⟨s, e⟩ := arr (n := num(digestBytes)#usize) coins.val l
    rw [P.blind k xs info coins s e]
    exact ⟨(t.key k ik).2.2.1 _ _ _, fun req st resp h => ((t.key k ik).2.2.2 _ _ _ _ _ k resp h ik).1⟩
  · rw [(P.badCoins k xs info 0#u8 coins l).1]
    exact ⟨⟨_, rfl⟩, fun _ _ _ h => (no h).elim⟩

theorem holder_builds {R : Type} (J : error.Rand R) : Rules plain J ∧ HolderEnds plain J :=
  (holder_verified plain J).2 plain_ends plain_short

end Sylvanite.Impl.Hold
