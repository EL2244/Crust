import Rust.Witness.Keys

/-! # The short definitions under the claims, at values -/

open Aeneas Aeneas.Std fastfrodo

namespace FrodoAsm.Verus.Kem.Witness

theorem views : by8 [1#u8, 255#u8] = [1, 255] ∧ by64 [2#u64, 18446744073709551615#u64] = [2, -1] ∧
    usz 4294967295#usize = 4294967295 ∧ vParamSet ⟨.N976, .Shake, true⟩ = ⟨.N976, .Shake, true⟩ ∧
    [.N640, .N976, .N1344].map vLevel = [.N640, .N976, .N1344] ∧ [.Aes, .Shake].map vPrg = [.Aes, .Shake] ∧
    [.Vnni, .Wino, .VnniYmm, .Vaes, .Aesni].map vAesForm = [.Vnni, .Wino, .VnniYmm, .Vaes, .Aesni] ∧
    [.Vnni, .VnniYmm, .Avx2].map vRowsForm = [.Vnni, .VnniYmm, .Avx2] ∧ [.Zmm, .Vl, .Avx2].map vShakeRows = [.Zmm, .Vl, .Avx2] ∧
    [.Mla, .Dot].map vLayout = [.Mla, .Dot] ∧ [.Two, .Three, .Four].map vSqueeze = [.Two, .Three, .Four] := by
  decide +kernel

/-- A buffer holds what lies between 32 bytes and 8 bytes. -/
theorem held_is (h : frodo.buf.Heap) (a b c : List U8) (e : h.v.val = a ++ b ++ c) (ha : a.length = 32) (hc : c.length = 8) :
    held h = b := by
  simp [held, e, ha, hc, show 32 + (b.length + 8) - 40 = b.length by omega]

theorem sets : Standard.paramSet ⟨.N976, .Shake, toStr ""⟩ = ⟨.N976, .Shake, false⟩ ∧
    Ephemeral.paramSet ⟨.N1344, .Aes, toStr ""⟩ = ⟨.N1344, .Aes, true⟩ := by
  decide +kernel

theorem ok_iff {c : Prop} {p : Nat → Prop} : (OkIff c p (.Ok 1 : core.result.Result Nat Unit) ↔ c ∧ p 1) ∧
    (OkIff c p (.Err () : core.result.Result Nat Unit) ↔ ¬c) := ⟨.rfl, .rfl⟩

theorem draw_is [o : Outside] (n) : (draw n).read = o.read n ∧ (draw n).bytes.length = 112 ∧
    ∀ i < 112, (draw n).bytes[i]? = some (o.drawn n i).bv :=
  ⟨rfl, by simp [draw, by8], fun i h => by simp [draw, by8, h]⟩

/-- A read gives the result of its number and is counted. -/
theorem fill_is [o : Outside] (s n) : ∃ r t, (rng.fill s).run n = Result.ok ((r, t), n + 1) ∧
    (r = .Ok () ↔ o.read n = true) ∧ t.val.length = s.val.length ∧
    ∀ i < s.val.length, t.val[i]? = some (o.drawn n i) :=
  ⟨_, _, rfl, by cases o.read n <;> simp, by simp, fun i h => by simp [h]⟩

/-- A variant is chosen exactly if the form names it. -/
theorem chosen [o : Outside] :
    (∀ a r s p b, o.form = .X86 a r s p b → (∀ v, Chosen.aes v ↔ v = a) ∧ (∀ v, Chosen.rows v ↔ v = r) ∧
      (∀ v, Chosen.shake v ↔ v = s) ∧ (Chosen.sponge2 ↔ p = some ()) ∧ (∀ v, ¬Chosen.layout v) ∧ ∀ v, ¬Chosen.squeeze v) ∧
    (∀ l s, o.form = .Arm l s → (∀ v, Chosen.layout v ↔ v = l) ∧ (∀ v, Chosen.squeeze v ↔ v = s) ∧
      (∀ v, ¬Chosen.aes v) ∧ (∀ v, ¬Chosen.rows v) ∧ (∀ v, ¬Chosen.shake v) ∧ ¬Chosen.sponge2) ∧
    ∀ v, Chosen.keccak v ↔ v = o.permutation := by
  refine ⟨fun a r s p b h => ?_, fun l s h => ?_, fun _ => .rfl⟩ <;>
    simp [Chosen.aes, Chosen.rows, Chosen.shake, Chosen.sponge2, Chosen.layout, Chosen.squeeze, h, eq_comm]

end FrodoAsm.Verus.Kem.Witness
