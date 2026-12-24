import Aggregate.Flat.Main
import Aggregate.Flat.Statement.Pure

/-! # The bound on the standard's outer interface -/

noncomputable section
namespace Aggregate.Flat
open Classical Common Finset Aggregate.Form
open Fips204 (real Bound ml65 verifyInternal integerToBytes)

theorem request_eq {r : Bytes} (h : Request r) : (context r).length ≤ 255 ∧
    integerToBytes 0 1 ++ integerToBytes (context r).length 1 ++ context r ++ text r = 0 :: r := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h.1
  have l : (context (a :: t)).length = a.val := List.length_take_of_le h.2
  refine ⟨by have := a.isLt; omega, ?_⟩
  have e : integerToBytes a.val 1 = [a] := (by decide +kernel : ∀ a : Fin 256, integerToBytes a.val 1 = [a]) a
  rw [l, e, List.append_assoc, context, text, List.take_append_drop]
  rfl

theorem pure_faithful (ν b) : (pureForm ν b).Faithful := by
  intro T s lists (x : Claim) sig e ha (hr : x.Holds sig) he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  have := Nat.sInf_mem (s := {j | j ∈ x.signers ∧ (x.key j, (x.message j).tail) = (x.key i, (x.message i).tail)})
    ⟨i, (mem_sort _).1 hi, rfl⟩
  refine ⟨mem_singleton_self _, le_rfl, fun _ => _, rfl, ?_⟩
  obtain ⟨b', h⟩ := hr _ this.1
  obtain ⟨r, h1, h2⟩ := ha _ this.1
  have e := (Prod.mk.inj this.2).2
  rw [h2, List.tail_cons] at e
  rw [(Prod.mk.inj this.2).1, h2] at h
  refine ⟨e ▸ h1, b', ?_⟩
  have key (s : Bytes) (h : verifyInternal ml65 real b' (x.key i) (0 :: r) s = some true) :
      Fips204.verify ml65 real b' (x.key i) (text r) s (context r) = some (some true) := by
    rw [Fips204.verify, if_neg (not_lt.2 (request_eq h1).1), (request_eq h1).2, h]
    rfl
  have := key _ h
  rw [e] at this
  exact this

theorem pureBound : PureBound := by
  refine ⟨fun ctx m h => ?_, fun ν b U A n hA => (flat _ U _ A.machine (pure_faithful ν b)).trans
    (add_le_add_left (extraction _ _ _ _ U A n error extracts.1 hA) _)⟩
  have e : (Fin.ofNat 256 ctx.length).val = ctx.length := Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨List.cons_ne_nil _ _, ?_⟩, ?_, ?_⟩ <;> simp only [context, text, List.headD_cons, List.tail_cons, e]
  · simp
  · exact List.take_left
  · exact List.drop_left

end Aggregate.Flat
