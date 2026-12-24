import Refine.Yedoma.Proof.Party.Admit
namespace Refine.Yedoma.PartyProof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine (keys.Keys name.Salt name.Request Abort)
open Refine.SeedEngine (Matches Words64 Either orElse orOrder)
variable [X : Engine]
open Refine.SeedEngine (xorBytes)

omit X in
theorem add_mac_spec (out : Slice U8) (a : Usize) (mac : Array U8 32#usize) (h : a.val + 32 ≤ out.val.length) :
    party.add_mac out a mac ⦃ r => bytes r.val =
      (bytes out.val).take a.val ++ xorBytes (((bytes out.val).drop a.val).take 32) (bytes mac.val) ++ (bytes out.val).drop (a.val + 32) ⦄ := by
  have hm : mac.val.length = 32 := mac.property
  have ho := out.property
  unfold party.add_mac party.add_mac_loop
  refine index_loop _ (fun k (v : Slice U8) => v.val.length = out.val.length ∧ ∀ j < out.val.length,
    (v.val[j]!).val = if a.val ≤ j ∧ j < a.val + k then (out.val[j]!).val ^^^ (mac.val[j - a.val]!).val else (out.val[j]!).val)
    _ _ _ _ (by simp) ⟨rfl, fun j _ => by rw [if_neg (by simp)]⟩ ?_ ?_
  · rintro i it it' v hi e ⟨I0, I1⟩
    have hi : i.val < 32 := hi
    simp only [party.add_mac_loop.body, e, bind_tc_ok]
    step as ⟨m, hm'⟩
    step as ⟨p, hp⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by simp [hs, I0], fun j hj => ?_⟩
    have h1 := I1 j hj
    by_cases d : j = p.val
    · have h2 := I1 p.val (by omega)
      rw [if_neg (by omega)] at h2
      rw [if_pos (by omega), d, hs, show p.val - a.val = i.val by omega, ← h2]
      simp_all
    · simp only [show (a.val ≤ j ∧ j < a.val + (i.val + 1)) ↔ (a.val ≤ j ∧ j < a.val + i.val) by omega]
      rw [← h1, hs]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm d)]
  · rintro it it' v e ⟨I0, I1⟩
    simp only [party.add_mac_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [xorBytes, I0, hm]; omega) fun j h1 h2 => ?_⟩
    have hj : j < out.val.length := by simpa [I0] using h1
    have e1 := I1 j hj
    rw [getElem!_pos v.val j (by omega), getElem!_pos out.val j hj] at e1
    apply Fin.ext
    by_cases c1 : j < a.val
    · rw [if_neg (by omega)] at e1
      rw [List.getElem_append_left (by simp [xorBytes, hm]; omega), List.getElem_append_left (by simp; omega)]
      simpa [bytes] using e1
    by_cases c2 : j < a.val + 32
    · rw [if_pos (by simp; omega), getElem!_pos mac.val _ (by omega)] at e1
      have lt : (out.val[j]).val ^^^ (mac.val[j - a.val]'(by omega)).val < 256 :=
        Nat.xor_lt_two_pow (n := 8) (out.val[j]).bv.isLt (mac.val[j - a.val]'(by omega)).bv.isLt
      rw [List.getElem_append_left (by simp [xorBytes, hm]; omega), List.getElem_append_right (by simp; omega)]
      have m1 : min a.val out.val.length = a.val := by omega
      simp [bytes, xorBytes, e1, m1, show a.val + (j - a.val) = j by omega, Nat.mod_eq_of_lt lt]
    · rw [if_neg (by simp; omega)] at e1
      rw [List.getElem_append_right (by simp [xorBytes, hm]; omega)]
      have m1 : min a.val out.val.length = a.val := by omega
      have m2 : min 32 (out.val.length - a.val) = 32 := by omega
      simp [bytes, xorBytes, e1, m1, m2, hm, show a.val + 32 + (j - (a.val + 32)) = j by omega]

omit X in
theorem xor_zero (m : Common.Bytes) : xorBytes (.replicate m.length 0) m = m := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    rw [xorBytes] at ih
    rw [xorBytes, List.length_cons, List.replicate_succ, List.zipWith_cons_cons, ih]
    congr 1
    exact Fin.ext (by simp)
omit X in
theorem mac_length (k g l a b) : (approvalMac k g l a b).length = 32 := by simp [approvalMac, Mldsa.read]
omit X in
theorem byte_cast (a : Usize) : [byte (UScalar.cast .U8 a)] = le 1 a.val := by
  rw [← le_one, UScalar.cast_val_eq]; exact SeedEngine.Proof.Naming.le_mod_pow 1 _
omit X in
theorem mac_spec (k : keys.Keys) (F : Either k) (v : Usize) (hv : v.val < k.terms.n.val) (ne : v ≠ k.me) (g : Tag) (p out : Slice U8)
    (a b : Usize) (hp : p.val = [UScalar.cast .U8 a, UScalar.cast .U8 b]) (ho : out.val.length = 32) :
    seed_engine.keys.Keys.pair k v (Rust.toStr "yedoma/approve") (Array.make 2#usize [g.to_slice, p]).to_slice out
      ⦃ s => bytes s.val = approvalMac k g v.val a.val b.val ⦄ := by
  have : k.terms.n.val ≤ 31 := F.fit.valid.2.2.1
  have : k.me.val < k.terms.n.val := F.fit.me
  step with SeedEngine.Proof.pair_spec k v "yedoma/approve" _ out (by unfold SeedEngine.Label; decide +kernel) (by decide +kernel) (by omega) (by omega)
    (F.fit.pairs ▸ hv) ne F.marks.1 as ⟨s, hs⟩
  rw [hs, ho, approvalMac, ← byte_cast, ← byte_cast]
  simp [SeedEngine.joined, parts, hp]

omit X in
theorem listed_others (U one : U32) (me : ℕ) (h : one.val = 2 ^ me) : listed (U &&& ~~~one) = others U me := by
  rw [others, listed, listed, List.filter_filter]
  refine List.filter_congr fun j hj => ?_
  have hj := List.mem_range.1 hj
  have e : (~~~one).val.testBit j = !(one.val.testBit j) := by
    show (~~~one.bv).toNat.testBit j = !(one.bv.toNat.testBit j)
    rw [← BitVec.getLsbD, ← BitVec.getLsbD, BitVec.getLsbD_not]
    simp [hj]
  rw [UScalar.val_and, Nat.testBit_and, e, h, Nat.testBit_two_pow, Bool.and_comm]
  simp [eq_comm]

theorem macs_loop_spec (x : party.Party) (g : Tag) (send : Bool) (fit : Either x.keys) (me : x.keys.me = x.share.me)
    (T : alloc.vec.Vec Usize) (hT : ∀ v ∈ T.val, v.val < x.keys.terms.n.val ∧ v ≠ x.keys.me) (len : T.val.length ≤ 32)
    (mac : Array U8 32#usize) (out : alloc.vec.Vec U8)
    (ho : bytes out.val = .replicate (if send then 32 * T.val.length else 32) 0) :
    party.Party.macs_loop x ⟨0#usize, T.len⟩ x.keys g send mac T out ⦃ _ r => bytes r.val =
      if send then (nats T.val).flatMap fun v => approvalMac x.keys g v x.keys.me.val v
      else (nats T.val).foldl (fun sum v => xorBytes sum (approvalMac x.keys g v v x.keys.me.val)) (.replicate 32 0) ⦄ := by
  have um := usize_big
  unfold party.Party.macs_loop
  refine index_loop _ (fun i (y : Array U8 32#usize × alloc.vec.Vec U8) => i ≤ T.val.length ∧ bytes y.2.val =
      if send then (((nats T.val).take i).flatMap fun v => approvalMac x.keys g v x.keys.me.val v) ++ .replicate (32 * (T.val.length - i)) 0
      else ((nats T.val).take i).foldl (fun sum v => xorBytes sum (approvalMac x.keys g v v x.keys.me.val)) (.replicate 32 0))
    _ _ _ _ (by simp) ⟨by simp, by cases send <;> simpa using ho⟩ ?_ ?_
  · rintro i it it' ⟨m, o⟩ hi e ⟨-, I⟩
    have hi : i.val < T.val.length := by simpa using hi
    have tk : (nats T.val).take (i.val + 1) = (nats T.val).take i.val ++ [(T.val[i.val]).val] := by
      rw [List.take_add_one]; simp [nats, hi]
    obtain ⟨lt, ne⟩ := hT _ (List.getElem_mem hi)
    have hm : m.val.length = 32 := m.property
    dsimp only at I
    simp only [party.Party.macs_loop.body, e, bind_tc_ok]
    have c0 : (UScalar.cast_fromBool .Usize false).val = 0 := by simp
    have c1 : (UScalar.cast_fromBool .Usize true).val = 1 := by simp
    have back : ∀ s : Slice U8, s.val.length = 32 → (m.from_slice s).val = s.val := fun s h => by simp [Array.from_slice, h]
    cases send <;> simp only [Bool.false_eq_true, if_false, if_true, lift, bind_tc_ok, Array.to_slice_mut, alloc.vec.Vec.deref_mut] at I ⊢
    · step as ⟨v0, hv0⟩
      step as ⟨v, hv⟩
      subst hv0 hv
      step with mac_spec x.keys fit _ lt ne g (Array.make 2#usize [UScalar.cast .U8 T.val[i.val], UScalar.cast .U8 x.share.me]).to_slice
        m.to_slice T.val[i.val] x.share.me rfl (by simp) as ⟨s, hs⟩
      step as ⟨a, ha⟩
      step with Usize.mul_spec (x := a) (by rw [c0]; omega) as ⟨c, hc⟩
      have ls : s.val.length = 32 := by simpa [mac_length] using congrArg List.length hs
      have lo : (bytes o.val).length = 32 := by
        have : ∀ (l : List ℕ) (z : Common.Bytes), z.length = 32 →
            (l.foldl (fun sum v => xorBytes sum (approvalMac x.keys g v v x.keys.me.val)) z).length = 32 := fun l => by
          induction l with
          | nil => exact fun _ h => h
          | cons a l ih => exact fun z h => ih _ (by simp [xorBytes, h, mac_length])
        rw [I, this _ _ (by simp)]
      rw [c0, Nat.mul_zero] at hc
      step with add_mac_spec o.slice c (m.from_slice s) (by rw [hc]; exact (bytes_length _ ▸ lo).ge) as ⟨r, hr⟩
      refine ⟨_, rfl, by omega, ?_⟩
      rw [show o.slice.val = o.val from rfl, back s ls, hs, hc, List.drop_zero, List.take_of_length_le lo.le,
        List.drop_of_length_le (by omega)] at hr
      rw [vec_mk_val, hr, tk, List.foldl_append, ← I, me]
      simp
    · step as ⟨v0, hv0⟩
      step as ⟨v, hv⟩
      subst hv0 hv
      step with mac_spec x.keys fit _ lt ne g (Array.make 2#usize [UScalar.cast .U8 x.share.me, UScalar.cast .U8 T.val[i.val]]).to_slice
        m.to_slice x.share.me T.val[i.val] rfl (by simp) as ⟨s, hs⟩
      step as ⟨a, ha⟩
      step with Usize.mul_spec (x := a) (by rw [c1]; omega) as ⟨c, hc⟩
      have ls : s.val.length = 32 := by simpa [mac_length] using congrArg List.length hs
      generalize hd : (((nats T.val).take i.val).flatMap fun v => approvalMac x.keys g v x.keys.me.val v) = d at I
      have ld : d.length = 32 * i.val := by
        rw [← hd, List.length_flatMap]; simp [mac_length, hi.le, Nat.mul_comm]
      rw [c1, Nat.mul_one, ha] at hc
      have lo : o.val.length = 32 * T.val.length := by
        have := congrArg List.length I
        rw [bytes_length, List.length_append, ld, List.length_replicate] at this; omega
      step with add_mac_spec o.slice c (m.from_slice s) (by rw [hc]; show _ ≤ o.val.length; omega) as ⟨r, hr⟩
      refine ⟨_, rfl, by omega, ?_⟩
      have z := xor_zero (approvalMac x.keys g T.val[i.val].val x.share.me.val T.val[i.val].val)
      rw [mac_length] at z
      rw [show o.slice.val = o.val from rfl, back s ls, hs, hc, I, ← ld, List.take_left, List.drop_left, ← List.drop_drop, List.drop_left,
        List.take_replicate, List.drop_replicate, min_eq_left (by omega), z] at hr
      rw [vec_mk_val, hr, tk, List.flatMap_append, hd, me, show 32 * (T.val.length - i.val) - 32 = 32 * (T.val.length - (i.val + 1)) by omega]
      simp
  · rintro it it' ⟨m, o⟩ e ⟨-, I⟩
    simp only [party.Party.macs_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simpa [List.take_of_length_le] using I

omit X in
theorem wipe_each {Z : Type} (f : Z → Result Z) (h : ∀ x, f x ⦃ _ => True ⦄) (l : List Z) : zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons x l ih => unfold zeroize.each; exact spec_bind (h x) fun _ _ => spec_bind ih fun _ _ => (spec_ok _).2 trivial
omit X in
theorem wipe_bytes {N : Usize} (a : Array U8 N) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ := by
  unfold Array.Insts.ZeroizeZeroize.zeroize
  exact spec_bind (wipe_each _ (fun _ => (spec_ok _).2 trivial) _) fun _ _ => (spec_ok _).2 trivial

theorem macs_spec (B : Below) (x : party.Party) (f : party.Flight) (send : Bool) (fit : Either x.keys) (me : x.keys.me = x.share.me)
    (sets : (if send then f.request.online else f.request.approvers).val < 2 ^ x.keys.terms.n.val) :
    party.Party.macs x f send ⦃ r => bytes r.val =
      if send then macsFrom x.keys f.name f.request.online else macsTo x.keys f.name f.request.approvers ⦄ := by
  have um := usize_big
  have hn : x.keys.terms.n.val ≤ 31 := fit.fit.valid.2.2.1
  have hm : x.keys.me.val < x.keys.terms.n.val := fit.fit.me
  unfold party.Party.macs
  simp only [show (if send = true then ok f.request.online else ok f.request.approvers : Result U32) =
    ok (if send then f.request.online else f.request.approvers) by cases send <;> rfl, bind_tc_ok]
  generalize hU : (if send = true then f.request.online else f.request.approvers) = U at sets
  rw [me] at hm
  step as ⟨one, h1⟩
  have h1 : one.val = 2 ^ x.share.me.val := by
    rw [h1, Nat.shiftLeft_eq, U32.size_def]
    simp only [U32.numBits, UScalarTy.numBits, one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  simp only [lift, bind_tc_ok]
  step with ((B.sets B.words).2.2 (U &&& ~~~one)).1 as ⟨T, hT⟩
  rw [listed_others U one _ h1] at hT
  have len : T.val.length ≤ 32 := by
    rw [← nats_length, hT]
    exact (List.length_filter_le _ _).trans ((List.length_filter_le _ _).trans (by simp))
  have mem : ∀ v ∈ T.val, v.val < x.keys.terms.n.val ∧ v ≠ x.keys.me := fun v hv => by
    have : v.val ∈ others U x.share.me.val := hT ▸ List.mem_map_of_mem (f := fun (a : Usize) => a.val) hv
    simp only [others, listed, List.mem_filter, decide_eq_true_eq] at this
    refine ⟨?_, fun h => this.2 (by rw [h, me])⟩
    by_contra c
    have := this.1.2
    rw [Nat.testBit_lt_two_pow (sets.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))] at this
    cases this
  have size : (if send = true then 32#usize * T.len else ok 32#usize : Result Usize) ⦃ n =>
      n.val = if send then 32 * T.val.length else 32 ⦄ := by
    cases send
    · simp
    · simp only [if_true]; step as ⟨n, hn⟩; simpa using hn
  step with size as ⟨n, hn⟩
  step as ⟨out, ho⟩
  step with macs_loop_spec x f.name send fit me T mem len _ out (by rw [ho, hn]; simp [bytes, byte]) as ⟨mac, r, hr⟩
  step with wipe_bytes mac
  rw [hr, hT, ← me]
  cases send <;> simp only [Bool.false_eq_true, if_false, if_true] at hU ⊢ <;> subst hU <;> rfl

theorem summed_spec (B : Below) (x : party.Party) (f : party.Flight) (m : Slice U8) (fit : Either x.keys) (me : x.keys.me = x.share.me)
    (sets : f.request.approvers.val < 2 ^ x.keys.terms.n.val) :
    party.Party.summed x f m ⦃ o => Matches (fun _ _ => True) o (do
      unless' ((bytes m.val).length = 33) .Malformed
      unless' ((bytes m.val).tail = macsTo x.keys f.name f.request.approvers) .Test) ⦄ := by
  unfold party.Party.summed
  dsimp only
  split <;> rename_i c
  · have c : ¬ m.val.length = 33 := by simpa [nums] using c
    simp [unless', c, error_bind, Matches]
  have c : m.val.length = 33 := by simpa [nums] using c
  step with macs_spec B x f false fit me sets as ⟨v, hv⟩
  step as ⟨z, hz⟩
  step as ⟨s, hs⟩
  step as ⟨w, hw⟩
  step with SeedEngine.Proof.same_spec as ⟨b, hb⟩
  have key : b = true ↔ (bytes m.val).tail = macsTo x.keys f.name f.request.approvers := by
    simp only [Bool.false_eq_true, if_false] at hv
    rw [hb, deref_val, hw, hz, ← hv, hs, ← List.drop_one, ← bytes_drop]
    exact ⟨fun h => by rw [← h], fun h => bytes_injective h⟩
  split <;> rename_i d
  · simp [unless', c, ok_bind, key.1 d, Matches]
  step with macsRule_spec as ⟨r⟩
  step with (B.sets B.words).1 as ⟨b', hb'⟩
  simp [hb', unless', c, ok_bind, mt key.2 d, Matches]

end Refine.Yedoma.PartyProof
