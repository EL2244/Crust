import Refine.Mqom.Proof.Signer
import Refine.Mqom.Proof.Reads
import Refine.Mqom.Proof.VerifyLoop
/-! Records, and the allotted quorum -/
namespace Refine.Mqom
open Faest hiding Params PK byte
open Selection.Protocol hiding K Rule
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom TfCore mqom_threshold
variable {P : Params}

attribute [local irreducible] tagged keyLabel

theorem checksum_spec (sources id) (body : Slice U8) : record.Record.checksum sources id body ⦃ c =>
    bits c.val = tagged "tmqom record" (sources.val.map (bits ·.val) ++ [bits id.val, bits body.val]) 128 ⦄ := by
  obtain ⟨u, v, huv⟩ := List.length_eq_two.1 sources.property
  unfold record.Record.checksum
  simp only [Std.lift, bind_tc_ok]
  step; step
  step with tagged_hash_spec as ⟨x, hx⟩
  · decide +kernel
  step with first_bytes_spec hx as ⟨a, y, ha⟩
  simpa [*, Array.make] using ha

theorem body_spec : record.BODY ⦃ b => b.val = 437 ⦄ := by
  unfold record.BODY mqom_threshold.mqom.hash.Prefix.BYTES
  step*

def ruleByte : rule.Rule → U8 | .Overlap => 0#u8 | .Allot => 1#u8 | .External => 2#u8

theorem from_byte_spec (u : U8) : rule.Rule.from_byte u ⦃ o => ∀ ρ, o = .Ok ρ ↔ u = ruleByte ρ ⦄ := by
  unfold rule.Rule.from_byte
  split <;> simp only [spec_ok] <;> intro ρ <;> cases ρ <;> simp_all [ruleByte, UScalar.eq_equiv_bv_eq]

theorem record_bytes_spec (r : record.Record) (sources id) {b} (hb : r.prefix.to_bytes = ok b) (hl : b.val.length = 400) :
    r.to_bytes sources id ⦃ o => ∃ h c : List U8, bits h = toBits r.sharing.holders.bv ∧ h.length = 4 ∧
      let body := h ++ [ruleByte r.rule] ++ r.seed.val ++ b.val
      o.val = body ++ c ∧ bits c = tagged "tmqom record" (sources.val.map (bits ·.val) ++ [bits id.val, bits body]) 128 ⦄ := by
  have := usize_big
  unfold record.Record.to_bytes
  simp only [Std.lift, bind_tc_ok, hb, tf_threshold.codec.SecretBytes.Insts.CoreConvertFromVecU8.from]
  step with body_spec; step; step as ⟨h, hh⟩
  step with extend_spec as ⟨v1, h1⟩
  · simp [alloc.vec.Vec.with_capacity]; omega
  have l1 : v1.val.length = 4 := by simp [h1, alloc.vec.Vec.with_capacity]
  step as ⟨v2, h2⟩
  step with extend_spec as ⟨v3, h3⟩
  · simp [h2, l1]; omega
  step with extend_spec as ⟨v4, h4⟩
  · simp [h3, h2, l1, hl]; omega
  step with checksum_spec as ⟨c, hc⟩
  have : IScalar.hcast .U8 (read_discriminant r.rule) = ruleByte r.rule := by
    cases r.rule <;> simp [read_discriminant, rule.Rule.read_discriminant, ruleByte, UScalar.eq_equiv]
  have e : v4.val = h.val ++ [ruleByte r.rule] ++ r.seed.val ++ b.val := by
    simp [h4, h3, h2, h1, this, alloc.vec.Vec.with_capacity]
  step with extend_spec as ⟨o, ho⟩
  · simp [e, hl]; omega
  exact ⟨h.val, c.val, hh, by simp, by simpa [e] using ho, by simpa [e] using hc⟩

theorem holds_spec (k : key.KeyShare) (hk : k.parties.val ≤ 32) (x : U32) :
    k.holds x ⦃ b => b = decide (x.val < 2 ^ k.parties.val) ⦄ := by
  unfold key.KeyShare.holds
  simp only [Std.lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨y, hy⟩
  have : (core.num.U32.from_le_bytes a).val = x.val := by
    show (core.num.U32.from_le_bytes a).bv.toNat = x.bv.toNat
    rw [u32_from_le, ha, ← List.append_nil (toBits _), TfCore.ofBits_toBits]
  simp [UScalar.eq_equiv, hy, this, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]

theorem ones_count (x : U32) : (ones x).length = (List.range 32).countP x.val.testBit := by
  rw [List.countP_eq_length_filter]; rfl

/-- The bytes pass all tests. -/
def Passes (k : key.KeyShare) (sources : Std.Array (Slice U8) 2#usize) (id : Digest) (b : List U8) : Prop :=
  b.length = 453 ∧ bits (b.drop 437) =
    tagged "tmqom record" (sources.val.map (bits ·.val) ++ [bits id.val, bits (b.take 437)]) 128 ∧
  (∃ ρ, b[4]! = ruleByte ρ) ∧ ∀ x : U32, toBits x.bv = bits (b.take 4) →
    x.val < 2 ^ k.parties.val ∧ k.threshold.val ≤ (ones x).length

theorem record_read_spec {k : key.KeyShare} (hk : k.parties.val ≤ 32) (sources id) (b : Slice U8) (post)
    (bad : ¬ Passes k sources id b.val → ∀ e, post (.Err e)) (total : ∀ a, ∃ s, mqom.hash.Prefix.from_bytes k.public_key.params a = ok s)
    (good : b.val.length = 453 → bits (b.val.drop 437) =
      tagged "tmqom record" (sources.val.map (bits ·.val) ++ [bits id.val, bits (b.val.take 437)]) 128 →
      ∀ r a, Fits k r → toBits r.sharing.holders.bv = bits (b.val.take 4) → b.val[4]! = ruleByte r.rule →
        r.seed.val = (b.val.drop 5).take 32 → a.val = (b.val.drop 37).take 400 →
        mqom.hash.Prefix.from_bytes k.public_key.params a = ok r.prefix → post (.Ok r)) :
    record.Record.from_bytes k sources id b ⦃ post ⦄ := by
  unfold record.Record.from_bytes
  simp only [Std.lift, bind_tc_ok, tf_core.ct.eq, key.KeyShare.impl.threshold, key.KeyShare.impl.public_key,
    mqom.keys.PublicKey.set]
  split
  · exact (spec_ok _).2 (bad (fun h => by have := h.1; scalar_tac) _)
  step as ⟨m, hm⟩
  step as ⟨body, sum, l1, l2, h1, h2⟩
  step with checksum_spec as ⟨c, hc⟩
  split
  swap; · exact (spec_ok _).2 (bad (fun h => ‹¬ _› (by
      rw [show m.val = 437 by have := h.1; scalar_tac] at h1 h2
      have e := h.2.1
      rw [← h2, ← h1, ← hc] at e
      simp [bits_injective e])) _)
  step with body_spec as ⟨n, hn⟩
  split
  · exact (spec_ok _).2 (bad (fun h => by have := h.1; scalar_tac) _)
  have hl : b.val.length = 453 := by scalar_tac
  have hm : m.val = 437 := by scalar_tac
  rw [hm] at h1 h2
  have lb : body.val.length = 437 := by scalar_tac
  step with take_array_spec as ⟨a, ha⟩
  step as ⟨x, hx⟩
  have hx' : toBits x.bv = bits (b.val.take 4) := by simp [hx, ha, h1, List.take_take]
  step with holds_spec k hk as ⟨f, hf⟩
  split
  swap; · exact (spec_ok _).2 (bad (fun h => ‹¬ _› (by simp [hf, (h.2.2.2 x hx').1])) _)
  step as ⟨l, hl'⟩
  split
  · exact (spec_ok _).2 (bad (fun h => by have := (h.2.2.2 x hx').2; scalar_tac) _)
  step as ⟨u, hu⟩
  have hu' : b.val[4]! = u := by simp [hu, h1, hl]
  step with from_byte_spec as ⟨o, ho⟩
  cases o with
  | Err e =>
    have := bad (fun ⟨_, _, ⟨r, h⟩, _⟩ => by simpa using (ho r).2 (hu' ▸ h)) e
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok ρ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with take_array_spec as ⟨seed, hseed⟩
    step with take_array_spec as ⟨y, hy⟩
    obtain ⟨z, e⟩ := total y
    simp only [e, bind_tc_ok, spec_ok]
    exact good hl (by rw [← h2, ← h1, ← hc]; simp_all) ⟨⟨x, k.threshold⟩, ρ, seed, z⟩ y
      ⟨by simp_all, rfl, by rw [← ones_count]; scalar_tac⟩ hx' (hu'.trans ((ho ρ).1 rfl))
      (by simp [hseed, h1, List.drop_take, List.take_take]) (by simp [hy, h1, List.drop_take, List.take_take]) e

theorem prefix_back (p) (a : Std.Array U8 400#usize) {s} (e : mqom.hash.Prefix.from_bytes p a = ok s) (h : Set P p) :
    s.to_bytes ⦃ b => b.val = a.val ⦄ := by
  have := h.sizes
  have := h.tau
  have := usize_big
  have : mqom.hash.Prefix.from_bytes p a ⦃ s => Sponge.Holds s.answers.state ((bits (a.val.take 200)).getD · false) ∧
      Sponge.Holds s.identifier.state ((bits (a.val.drop 200)).getD · false) ⦄ := by
    unfold mqom.hash.Prefix.from_bytes
    rw [hidden_eq, show mqom.keys.PublicKey.BYTES = 64#usize by simp [mqom.keys.PublicKey.BYTES]]
    step as ⟨x, hx, _⟩; step; step; step
    step with Sponge.from_bytes_spec as ⟨s1, _, a2⟩
    step as ⟨y, hy, _⟩; step; step; step
    step with Sponge.from_bytes_spec as ⟨s2, _, b2⟩
    exact ⟨by simpa [hx, List.slice] using a2, by simpa [hy] using b2⟩
  rw [e, spec_ok] at this
  have same {x : Sponge.State} {u v : List U8} (hu : u.length = 200) (hv : v.length = 200) (h1 : Sponge.Holds x ((bits u).getD · false))
      (h2 : Sponge.Holds x ((bits v).getD · false)) : u = v :=
    bits_injective (List.ext_getElem (by simp [hu, hv]) fun i hi hi' => by
      have l : i < 1600 := by simpa [hu] using hi
      have := (h1 (i / 64) (by omega) (i % 64) (by omega)).symm.trans (h2 (i / 64) (by omega) (i % 64) (by omega))
      simpa only [Nat.div_add_mod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
        Option.getD_some] using this)
  unfold mqom.hash.Prefix.to_bytes
  step with Sponge.to_bytes_spec as ⟨u, u1, u2⟩
  step with Sponge.to_bytes_spec as ⟨v, v1, v2⟩
  refine spec_mono (extend_spec _ _ _ (fun _ _ => rfl) (by rw [deref_val]; omega)) fun b hb => ?_
  rw [hb, deref_val, same u1 (by simp) u2 this.1, same v1 (by simp) v2 this.2, List.take_append_drop]

theorem readsRecord' : ReadsRecord := by
  intro P k sources id b h hk
  refine spec_imp_exists (record_read_spec hk sources id b _ (by simp) (fun a => ?_) ?_)
  · exact (spec_imp_exists (prefix_from_bytes_ok h a)).imp fun _ h => h.1
  rintro hl hc r a hf h1 h2 h3 h4 e _ ⟨⟩
  obtain ⟨v, e', hv⟩ := spec_imp_exists (prefix_back _ a e h)
  obtain ⟨o, eo, x, c, hx, lx, ho, hc'⟩ := spec_imp_exists (record_bytes_spec r sources id e' (by simp [hv]))
  have body : x ++ [ruleByte r.rule] ++ r.seed.val ++ v.val = b.val.take 437 := by
    rw [bits_injective (hx.trans h1), ← h2, h3, hv, h4]
    refine List.ext_getElem! (by simp; omega) fun j => ?_
    rcases (by omega : j < 4 ∨ j = 4 ∨ (5 ≤ j ∧ j < 37) ∨ (37 ≤ j ∧ j < 437) ∨ 437 ≤ j) with h | h | h | h | h <;>
      simp_lists <;> (try congr 1) <;> scalar_tac
  rw [body] at ho hc'
  exact ⟨hf, ⟨o, eo, by rw [ho, bits_injective (hc'.trans hc.symm), List.take_append_drop]⟩, hc⟩

theorem storesRecord' : StoresRecord := by
  intro P k sources id r pub h hk hf hp
  obtain ⟨v, e, lv, hv⟩ := spec_imp_exists (prefix_bytes_spec h hp)
  obtain ⟨o, eo, x, c, hx, lx, ho, hc⟩ := spec_imp_exists (record_bytes_spec r sources id e lv)
  have ls := r.seed.property
  have h4 : bits (o.val.take 4) = toBits r.sharing.holders.bv := by simp [ho, lx, hx]
  have hρ : o.val[4]! = ruleByte r.rule := by simp [ho, lx]
  have body : o.val.take 437 = x ++ [ruleByte r.rule] ++ r.seed.val ++ v.val := ho ▸ List.take_left' (by simp [lx, lv])
  have lc : c.length = 16 := by have := congrArg List.length hc; simp [length_tagged] at this; omega
  suffices record.Record.from_bytes k sources id o.deref ⦃ y => y = .Ok r ⦄ by
    obtain ⟨_, e, rfl⟩ := spec_imp_exists this
    exact ⟨o, eo, e⟩
  refine record_read_spec hk sources id _ _ (fun bad => (bad ?_).elim)
    (fun a => (spec_imp_exists (prefix_from_bytes_ok h a)).imp fun _ h => h.1) ?_ <;> rw [deref_val]
  · refine ⟨by simp [ho, lx, lv, lc], by rw [body, ← hc, ho, List.drop_left' (by simp [lx, lv])], ⟨_, hρ⟩, fun y hy => ?_⟩
    obtain rfl : y = r.sharing.holders := (UScalar.eq_equiv_bv_eq ..).2 (toBits_injective (hy.trans h4))
    exact ⟨hf.1, ones_count _ ▸ hf.2.2⟩
  · rintro - - ⟨⟨y, t⟩, ρ, seed, z⟩ a hf' h1 h2 h3 h5 e'
    obtain ⟨⟨y', t'⟩, ρ', seed', z'⟩ := r
    obtain rfl : y = y' := (UScalar.eq_equiv_bv_eq ..).2 (toBits_injective (h1.trans h4))
    obtain rfl : t = t' := hf'.2.1.trans hf.2.1.symm
    obtain rfl : ρ = ρ' := by have := h2.symm.trans hρ; cases ρ <;> cases ρ' <;> simp_all [ruleByte]
    obtain rfl : seed = seed' := Std.Array.ext _ _ (by simp [show seed.val = _ from h3, ho, lx, List.drop_append])
    obtain rfl : z = z' := ok_injective (e'.symm.trans (hv a (by simp [h5, ho, lx, lv, List.drop_append])))
    rfl

theorem bind_inv {α β : Type} {m : Result α} {f : α → Result β} {y} (h : m >>= f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m <;> simp_all

theorem fingerprint_spec {k : key.KeyShare} (h : Set P k.public_key.params) : k.fingerprint ⦃ f =>
    bits f.val = tagged "tmqom share" [tagged "tmqom group" [keyLabel (pkOf P k.public_key), bits k.group.val,
      byte k.parties.val ++ byte k.threshold.val] 256, byte k.me.val] 256 ⦄ := by
  have cast (x : Usize) : toBits (BitVec.setWidth 8 x.bv) = byte x.val := congrArg toBits (BitVec.ofNat_toNat ..).symm
  have : k.group_digest ⦃ a => bits a.val = tagged "tmqom group" [keyLabel (pkOf P k.public_key), bits k.group.val,
      byte k.parties.val ++ byte k.threshold.val] 256 ⦄ := by
    simp only [key.KeyShare.group_digest, Std.lift, bind_tc_ok]
    step with label_spec h as ⟨l, hl⟩
    step with tagged_hash_spec as ⟨x, hx⟩
    · decide +kernel
    step with first_bytes_spec hx as ⟨a, y, ha⟩
    simpa [Array.make, hl, bits_cons, cast] using ha
  simp only [key.KeyShare.fingerprint, Std.lift, bind_tc_ok]
  step with this as ⟨a, ha⟩
  step with tagged_hash_spec as ⟨x, hx⟩
  · decide +kernel
  step with first_bytes_spec hx as ⟨a', y, ha'⟩
  simpa [Array.make, ha, bits_byte] using ha'

theorem needsRecord' : NeedsRecord := by
  intro S inst k store sources id q msg ticket
  refine ⟨fun x h => ?_, fun x h => ?_⟩
  · unfold sign.consent at h
    obtain ⟨o, e1, h⟩ := bind_inv h
    cases o
    swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
    refine ⟨⟨_, e1⟩, ?_⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
    obtain ⟨_, -, h⟩ := bind_inv h
    obtain ⟨d, -, h⟩ := bind_inv h
    obtain ⟨o, -, h⟩ := bind_inv h
    cases o
    swap; · simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
    simp only [bind_tc_ok] at h
    obtain ⟨_, -, h⟩ := bind_inv h
    obtain ⟨b, -, h⟩ := bind_inv h
    cases b
    · simp at h
    simp only [ite_true] at h
    obtain ⟨o, e, h⟩ := bind_inv h
    cases o
    · exact ⟨_, _, e⟩
    · simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
  · unfold sign.release at h
    obtain ⟨o, e1, h⟩ := bind_inv h
    cases o
    · exact ⟨_, e1⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h

theorem loadsRecord' : LoadsRecord := by
  intro P S inst k store sources id hk
  obtain ⟨f, ef, hf⟩ := spec_imp_exists (fingerprint_spec hk)
  have ne (x) : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 x f = ok (x != f) := by
    obtain ⟨_, e, rfl⟩ := spec_imp_exists (digest_eq_spec x f)
    have : dig x = dig f ↔ x = f := ⟨dig_injective, congrArg _⟩
    simp [core.array.equality.PartialEqArray.ne, e, this, bne, Bool.beq_eq_decide_eq]
  refine ⟨f, hf, fun r => ⟨fun h => ?_, fun ⟨b, e1, e2, e3⟩ => ?_⟩, fun e h q msg ticket => ?_⟩
  · simp only [record.Record.load, record.check_store, bind_assoc] at h
    obtain ⟨o, e1, h⟩ := bind_inv h
    rcases o with owner | _ <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_assoc, ef, ne,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
    swap; · simp at h
    by_cases hf : owner = f
    swap; · simp [hf] at h
    simp only [hf, bne_self_eq_false, Bool.false_eq_true, ite_false, bind_tc_ok] at h
    obtain ⟨o, e3, h⟩ := bind_inv h
    cases o
    · exact ⟨_, hf ▸ e1, e3, by simpa [tf_threshold.codec.SecretBytes.Insts.CoreOpsDerefDerefSliceU8.deref] using h⟩
    · simp at h
  · simp [record.Record.load, record.check_store, e1, e2, e3, ef, ne, core.result.Result.Insts.CoreOpsTry.branch,
      tf_threshold.codec.SecretBytes.Insts.CoreOpsDerefDerefSliceU8.deref]
  · simp [sign.consent, sign.release, h, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Refine.Mqom
