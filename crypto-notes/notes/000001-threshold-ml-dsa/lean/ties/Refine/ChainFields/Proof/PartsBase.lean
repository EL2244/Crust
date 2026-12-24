import Refine.ChainFields.Statement
import Refine.Chain.Proof.List
import Refine.Seed.Proof.Tree
import Refine.Maps.All
/-! # The small calls of the module parts -/
noncomputable section
namespace Refine.ChainFields
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_fields Spec Classical
open Common (Bytes)

theorem signature_val : chain_fields.chain_core.SIGNATURE.val = 3309 := by simp [chain_fields.chain_core.SIGNATURE]
theorem key32 : varve.wire.KEY.val = 32 := by simp [varve.wire.KEY]
theorem set16 : votes.SET.val = 16 := by simp [votes.SET]

/-- The copy of signers is the call of chain-core. -/
theorem same_signers : @chain_fields.chain_core.list.signers = @_root_.chain_core.list.signers := by
  have a : chain_fields.chain_core.SIGNATURE = _root_.chain_core.SIGNATURE := by
    unfold chain_fields.chain_core.SIGNATURE _root_.chain_core.SIGNATURE; rfl
  have b : chain_fields.chain_core.committee.MAX_MEMBERS = _root_.chain_core.committee.MAX_MEMBERS := by
    unfold chain_fields.chain_core.committee.MAX_MEMBERS _root_.chain_core.committee.MAX_MEMBERS; rfl
  have c : @chain_fields.chain_core.list.shaped = @_root_.chain_core.list.shaped := by
    funext n count l
    unfold chain_fields.chain_core.list.shaped _root_.chain_core.list.shaped chain_fields.chain_core.list.size
      _root_.chain_core.list.size
    rw [a, b]; rfl
  funext n count l
  have d : @chain_fields.chain_core.list.signers_loop = @_root_.chain_core.list.signers_loop := rfl
  have e : @chain_fields.chain_core.list.head = @_root_.chain_core.list.head := rfl
  unfold chain_fields.chain_core.list.signers _root_.chain_core.list.signers
  rw [c, d, e]
  refine bind_congr fun s => ?_
  split
  · refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr ?_
    rintro ⟨out, padded⟩
    simp only [uncurry_apply_pair]
    split
    · simp
    · split <;> simp
  · rfl

theorem signers_call (n count : Usize) (l : Slice U8) : chain_fields.chain_core.list.signers n count l ⦃ r =>
    r.map (fun v => Rust.nats v.val) = signers n.val count.val (Rust.bytes l.val) ∧
      ∀ v ∈ r, v.val.length = count.val ∧ count.val ≤ n.val ∧ l.val.length = head n.val + 3309 * count.val ∧
        ∀ i ∈ v.val, i.val < n.val ⦄ := by
  rw [same_signers]
  refine spec_mono (Refine.Chain.signers_spec n count l) ?_
  rintro r ⟨h1, h2⟩
  unfold signers
  cases r with
  | none => simp [dif_neg (fun h => by simpa using h1.2 h)]
  | some v =>
    have h := h1.1 rfl
    have e := h2 v rfl _ h.choose_spec
    rw [dif_pos h]
    generalize h.choose_spec = hc at *
    generalize h.choose = c at *
    obtain ⟨-, c1, c2, c3, c4⟩ := hc
    refine ⟨congrArg some e, ?_⟩
    rintro _ ⟨⟩
    have lv : v.val.length = count.val := by rw [← c1]; simpa using congrArg List.length e
    have lt : ∀ i ∈ v.val, i.val < n.val := fun i hi => by
      have : i.val ∈ c.map (·.1) := e ▸ List.mem_map_of_mem hi
      obtain ⟨x, hx, ex⟩ := List.mem_map.1 this
      exact ex ▸ (c3 x hx).1
    refine ⟨lv, ?_, ?_, lt⟩
    · have nd : (c.map (·.1)).Nodup := (List.pairwise_map.2 c2).imp ne_of_lt
      have sub : (c.map (·.1)) ⊆ List.range n.val := fun i hi => by
        obtain ⟨x, hx, ex⟩ := List.mem_map.1 hi
        exact List.mem_range.2 (ex ▸ (c3 x hx).1)
      simpa [c1] using (List.subperm_of_subset nd sub).length_le
    · have := congrArg List.length c4
      have sum : (c.flatMap (·.2)).length = 3309 * c.length := by
        clear this c4 e c1 c2
        induction c with
        | nil => rfl
        | cons x c ih =>
          rw [List.flatMap_cons, List.length_append, ih fun y hy => c3 y (by simp [hy]), (c3 x (by simp)).2, List.length_cons]
          omega
      rw [Rust.bytes_length, Refine.Chain.encodeList, List.length_append, List.length_append, sum, c1] at this
      rw [this]
      simp [head, Refine.Chain.bitmap, _root_.Consensus.be]

@[step] theorem head_call (n : Usize) (h : n.val ≤ 1024) : chain_fields.chain_core.list.head n ⦃ r => r.val = head n.val ⦄ :=
  Refine.Chain.head_spec n h

@[step] theorem faults_call (n : Usize) (h : 1 ≤ n.val) : chain_fields.chain_core.committee.faults n ⦃ r => r.val = faults n.val ⦄ := by
  unfold chain_fields.chain_core.committee.faults faults
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [hj, hi]

@[step] theorem long_call (n : Usize) (h : 1 ≤ n.val) (h' : n.val ≤ 1024) : parts.long n ⦃ r => r.val = long (faults n.val) ⦄ := by
  have := Rust.usize_big
  have := key32
  have := set16
  have : faults n.val ≤ 341 := by unfold faults; omega
  unfold parts.long long
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step as ⟨m, hm⟩
  simp_all

theorem parties_bytes (l : List U8) : parties (Rust.bytes l) = Refine.Seed.setOf l 0 := by simp [parties]

theorem set_call (b : Slice U8) (n : Usize) (h : 16 ≤ b.val.length) : varve.setup.set_of b 0#usize n ⦃ r =>
    r.map (fun v => Rust.nats v.val) =
      if ∀ j ∈ parties (Rust.bytes b.val), j ≤ n.val then some (parties (Rust.bytes b.val)) else none ⦄ := by
  rw [parties_bytes]
  exact Refine.Seed.Proof.Trees.set_of_spec b 0#usize n (by simpa using h)

@[step] theorem ones_call (b : Slice U8) (h : b.val.length < 2 ^ 28) :
    parts.ones b ⦃ r => r.val = ones (Rust.bytes b.val) ∧ r.val ≤ 8 * b.val.length ⦄ := by
  have := Rust.usize_big
  unfold parts.ones parts.ones_loop
  refine Rust.index_loop _ (fun i x => x.val = ones (Rust.bytes (b.val.take i)) ∧ x.val ≤ 8 * i) _ _ _ _ (by simp)
    (by simp [ones]) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < b.val.length := by simpa using hi
    simp only [parts.ones_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, core.num.U8.count_ones]
    step as ⟨y, hy⟩
    have le : ((List.range 8).filter y.val.testBit).length ≤ 8 := by simpa using List.length_filter_le y.val.testBit (List.range 8)
    have v : (UScalar.cast .Usize (⟨BitVec.ofNat 32 ((List.range 8).filter y.val.testBit).length⟩ : U32)).val =
        ((List.range 8).filter y.val.testBit).length := by
      have : (⟨BitVec.ofNat 32 ((List.range 8).filter y.val.testBit).length⟩ : U32).val =
          ((List.range 8).filter y.val.testBit).length := by
        show (BitVec.ofNat 32 _).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      scalar_tac
    step as ⟨z, hz⟩
    rw [v] at hz
    refine ⟨_, rfl, ?_, by omega⟩
    rw [List.take_add_one, Rust.bytes_append, hz, h1, hy]
    simp [ones, hi]
  · rintro it it' x e ⟨h1, h2⟩
    simp only [parts.ones_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using h1, by simpa using h2⟩

theorem same_call (voters : Slice U16) (who : Slice Usize) (h : ∀ i ∈ who.val, i.val < 1024) :
    parts.same voters who ⦃ r => r = true ↔ Rust.nats voters.val = (Rust.nats who.val).map (· + 1) ⦄ := by
  have := Rust.usize_big
  unfold parts.same parts.same_loop
  refine spec_mono (P₀ := fun r => r = true ↔ voters.val.length = who.val.length ∧
    ∀ j < voters.val.length, voters.val[j]!.val = who.val[j]!.val + 1) ?_ ?_
  · refine Rust.index_loop _ (fun k x => x = true ↔ voters.val.length = who.val.length ∧
      ∀ j < k, voters.val[j]!.val = who.val[j]!.val + 1) _ _ _ _ (by simp) (by simp [UScalar.eq_equiv]) ?_ ?_
    · intro i it it' x hi e hx
      have hi : i.val < voters.val.length := by simpa using hi
      simp only [parts.same_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      cases x
      · refine (spec_ok _).2 ⟨_, rfl, fun z => by simp at z, fun z => hx.2 ⟨z.1, fun j hj => z.2 j (by omega)⟩⟩
      · obtain ⟨len, all⟩ := hx.1 rfl
        simp only [if_true]
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        have := h b (hb ▸ List.getElem_mem _)
        step as ⟨c, hc⟩
        have now : decide (core.convert.num.FromUsizeU16.from a = c) = true ↔ voters.val[i.val]!.val = who.val[i.val]!.val + 1 := by
          rw [getElem!_pos voters.val _ hi, getElem!_pos who.val _ (by omega), ← ha, ← hb, ← hc]
          simp [UScalar.eq_equiv]
        refine ⟨_, rfl, now.trans ⟨fun z => ⟨len, fun j hj => ?_⟩, fun z => z.2 _ (by omega)⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with q | rfl
        exacts [all j q, z]
    · intro it it' x e hx
      simp only [parts.same_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa using hx⟩
  · intro r hr
    rw [hr]
    constructor
    · rintro ⟨l, a⟩
      refine List.ext_getElem (by simp [l]) fun j h1 h2 => ?_
      have hj : j < voters.val.length := by simpa using h1
      have := a j hj
      rw [getElem!_pos voters.val _ hj, getElem!_pos who.val _ (by omega)] at this
      simpa [Rust.nats] using this
    · intro e
      have l : voters.val.length = who.val.length := by simpa using congrArg List.length e
      refine ⟨l, fun j hj => ?_⟩
      have := congrArg (·[j]?) e
      rw [getElem!_pos voters.val _ hj, getElem!_pos who.val _ (by omega)]
      simpa [Rust.nats, hj, show j < who.val.length by omega] using this

theorem min_call (x y : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize x y ⦃ r => r.val = min x.val y.val ⦄ := by
  refine spec_mono (core.cmp.Ord.min.trait_default_Usize.spec x y) ?_
  rintro _ rfl; simp

theorem next_call (n : Usize) (h : 1 ≤ n.val) (h' : n.val ≤ 1024) (b : Slice U8) :
    parts.next n b ⦃ r => r.val = next n.val (Rust.bytes b.val) ⦄ := by
  have := Rust.usize_big
  have : faults n.val ≤ 341 := by unfold faults; omega
  have short : ¬ Helped n.val (Rust.bytes b.val) → core.cmp.Ord.min.trait_default core.cmp.OrdUsize b.len varve.wire.KEY ⦃ r =>
      r.val = next n.val (Rust.bytes b.val) ⦄ := fun c =>
    spec_mono (min_call _ _) fun r hr => by rw [next, if_neg c, hr, key32]; simp
  unfold parts.next
  step as ⟨i, hi⟩
  split
  · rename_i c
    have c : long (faults n.val) ≤ b.val.length := by rw [← hi]; simpa using c
    refine spec_bind (set_call b n (by unfold long at c; omega)) fun o ho => ?_
    cases o with
    | none => exact short fun z => by simp [if_pos z.2.1] at ho
    | some v =>
      have all : ∀ j ∈ parties (Rust.bytes b.val), j ≤ n.val := by
        by_contra z; simp [if_neg z] at ho
      rw [if_pos all] at ho
      have len : v.val.length = (parties (Rust.bytes b.val)).length := by
        simpa using congrArg List.length (Option.some.inj ho)
      dsimp only
      step as ⟨f, hf⟩
      step as ⟨g, hg⟩
      split
      · rename_i d
        have d : v.val.length = faults n.val + 1 := by rw [← hf, ← hg, ← d]; simp
        exact spec_mono (long_call n h h') fun r hr => by rw [next, if_pos ⟨by simpa using c, all, len ▸ d⟩, hr]
      · rename_i d
        exact short fun z => d (UScalar.eq_of_val_eq (by rw [hg, hf, ← z.2.2, ← len]; simp))
  · rename_i c
    exact short fun z => c (by have := z.1; rw [← hi] at this; simpa using this)

theorem next_le (n : ℕ) (b : Bytes) : next n b ≤ b.length := by
  unfold next; split
  · rename_i h; exact h.1
  · omega

theorem kept_call (n : Usize) (h : 1 ≤ n.val) (h' : n.val ≤ 1024) (b : Slice U8) :
    parts.kept n b ⦃ r => r.val ≤ b.val.length ∧ (Rust.bytes b.val).take r.val = kept n.val (Rust.bytes b.val) ⦄ := by
  unfold parts.kept kept
  refine spec_bind (Pₘ := fun r => r.val = if ∃ x ∈ (Rust.bytes b.val).drop 32, x ≠ 0 then long (faults n.val) else 32) ?_ ?_
  · unfold parts.kept_loop
    by_cases c : 32 ≤ b.val.length
    · refine Rust.index_loop _ (fun i x => 32 ≤ i ∧
        x.val = if ∃ y ∈ ((Rust.bytes b.val).take i).drop 32, y ≠ 0 then long (faults n.val) else 32) _ _ _ _
        (by simpa [key32] using c) (by simp [key32]) ?_ ?_
      · rintro i it it' x hi e ⟨h1, h2⟩
        have hi : i.val < b.val.length := by simpa using hi
        simp only [parts.kept_loop.body, e, bind_tc_ok, uncurry_apply_pair]
        step as ⟨y, hy⟩
        have t : ((Rust.bytes b.val).take (i.val + 1)).drop 32 = ((Rust.bytes b.val).take i.val).drop 32 ++ [Rust.byte y] := by
          rw [List.take_add_one, List.drop_append_of_le_length (by simp; omega)]
          simp [hi, hy, Rust.bytes]
        split
        · rename_i z
          have z : Rust.byte y ≠ 0 := fun q => by
            have : y = 0#u8 := Rust.byte_injective q
            simp [this] at z
          step as ⟨m, hm⟩
          exact ⟨_, rfl, by omega, by rw [t, if_pos ⟨_, by simp, z⟩, hm]⟩
        · rename_i z
          have z : Rust.byte y = 0 := by
            have : y = 0#u8 := UScalar.eq_of_val_eq (by simpa using z)
            rw [this]; rfl
          refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
          rw [t, h2, z]; simp
      · rintro it it' x e ⟨-, h2⟩
        simp only [parts.kept_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
        refine ⟨_, rfl, ?_⟩
        rwa [List.take_of_length_le (by simp)] at h2
    · refine loop.spec_decr_nat (fun _ => 0) (fun z => z = (⟨varve.wire.KEY, b.len⟩, varve.wire.KEY)) _ _ _ ?_ rfl
      rintro _ rfl
      obtain ⟨⟨o, it⟩, e, rfl, -⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_none_spec ⟨varve.wire.KEY, b.len⟩ (by simp [key32]; omega))
      simp only [parts.kept_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, key32]
      rw [List.drop_of_length_le (by simp; omega)]; simp
  intro len hl
  rw [← hl]
  dsimp only
  split
  · rename_i c
    have c : len.val ≤ b.val.length := by simpa using c
    simp [c]
  · rename_i c
    have c : ¬ len.val ≤ b.val.length := by simpa using c
    simp [c]

theorem first_fits {n : ℕ} {b : Bytes} {c : Cert} (h : first n b = some c) : c.Fits n ∧ c.bytes <+: b := by
  unfold first at h
  split at h
  · rename_i e; exact Option.some.inj h ▸ e.choose_spec
  · cases h

theorem varint_le (n : ℕ) : (varint n).length ≤ n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [varint]; split
    · simp
    · have := ih (n / 128) (by omega); simp; omega

theorem bytes_le (c : Cert) (hs : ∀ s ∈ c.seed, s.length = 32) :
    c.bytes.length ≤ 35 + 2 * c.tail.length + c.voters.length + 2 * c.fields.length := by
  have := varint_le c.tail.length
  have := varint_le c.fields.length
  unfold Cert.bytes
  cases e : c.seed with
  | none => simp; omega
  | some s => have := hs s e; simp; omega

/-- What cut gives: the certificate, and the places of the head of the list. -/
def CutIs (n : ℕ) (b : Bytes) (r : Option (votes.Certificate × Usize × Usize × Usize)) : Prop :=
  match r with
  | none => cut n b = none
  | some (c, a, z, k) => cut n b = some (toCert c, (b.drop a.val).take (head n), b.drop z.val) ∧ (toCert c).Fits n ∧
      a.val = (toCert c).bytes.length ∧ z.val = a.val + head n ∧ z.val ≤ b.length ∧
      k.val = ones (((b.drop a.val).take (head n)).drop 2) ∧ k.val ≤ 1024

theorem members_val : chain_fields.chain_core.committee.MAX_MEMBERS.val = 1024 := by
  simp [chain_fields.chain_core.committee.MAX_MEMBERS]

theorem fields_small {n : ℕ} (h : n ≤ 1024) {c : Cert} (fits : c.Fits n) : c.fields.length < 2 ^ 23 := by
  have := fits.2.2.2
  have f341 : faults n ≤ 341 := by unfold faults; omega
  have : faults n * (16 + 32 * faults n) ≤ 341 * (16 + 32 * 341) := Nat.mul_le_mul f341 (by omega)
  simp only [maxFields] at *; omega

theorem kept_le {n : ℕ} (h : n ≤ 1024) (b : Bytes) : (kept n b).length ≤ 10960 := by
  have : faults n ≤ 341 := by unfold faults; omega
  unfold kept long
  dsimp only
  split <;> split <;> simp <;> omega

theorem cut_out [Ext] (n : Usize) (h : ¬(1 ≤ n.val ∧ n.val ≤ 1024)) (b : Slice U8) : parts.cut n b = ok none := by
  have m := members_val
  unfold parts.cut
  split
  · rfl
  · rename_i c
    have c : n.val ≠ 0 := fun z => c (UScalar.eq_of_val_eq (by simpa using z))
    rw [if_pos (show chain_fields.chain_core.committee.MAX_MEMBERS < n by scalar_tac)]

theorem cut_call [Ext] (w : Words64) (hc : Codec) (n : Usize) (h : 1 ≤ n.val) (h' : n.val ≤ 1024) (b : Slice U8) :
    parts.cut n b ⦃ r => CutIs n.val (Rust.bytes b.val) r ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have hh : 2 ≤ head n.val ∧ head n.val ≤ 130 := by unfold head; omega
  have m := members_val
  unfold parts.cut
  rw [if_neg (by scalar_tac), if_neg (show ¬chain_fields.chain_core.committee.MAX_MEMBERS < n by scalar_tac)]
  refine spec_bind (hc.2 n b h') fun o ho => ?_
  cases o with
  | none =>
    have : first n.val (Rust.bytes b.val) = none := by simpa using ho.symm
    exact Rust.try_none rfl (by simp [CutIs, cut, this])
  | some x =>
    obtain ⟨c, a⟩ := x
    obtain ⟨c', e, e'⟩ := Option.map_eq_some_iff.1 ho.symm
    obtain ⟨rfl, ha⟩ := Prod.mk.inj e'
    dsimp only at ha e
    obtain ⟨fits, pre⟩ := first_fits e
    have le := pre.length_le
    rw [Rust.bytes_length] at le
    have small : a.val < 2 ^ 25 := by
      have := bytes_le _ fits.1
      have := fields_small h' fits
      have := fits.2.1
      have := fits.2.2.1
      omega
    refine Rust.try_some ?_
    simp only [uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨z, hz⟩
    split
    · rename_i d
      have d : b.val.length < z.val := by simpa using d
      simp only [spec_ok, CutIs, cut, e, Option.bind_some]
      rw [if_neg (by simp; omega)]
    · rename_i d
      have d : z.val ≤ b.val.length := by simpa using d
      step as ⟨j, hj⟩
      step as ⟨s, hs, hl⟩
      have hl : s.val.length = z.val - j.val := hl
      refine spec_bind (ones_call s (by omega)) fun k ⟨hk, hk'⟩ => (spec_ok _).2 ?_
      show cut _ _ = _ ∧ _
      simp only [cut, e, Option.bind_some]
      rw [if_pos (by simp; omega), ha]
      refine ⟨by rw [List.drop_drop, hz, hi], fits, rfl, by omega, by simpa using d, ?_, by omega⟩
      rw [hk, hs, List.slice, Rust.bytes_take, Rust.bytes_drop, List.drop_take, List.drop_drop, hz, hj, hi]
      congr 2; omega

end Refine.ChainFields
