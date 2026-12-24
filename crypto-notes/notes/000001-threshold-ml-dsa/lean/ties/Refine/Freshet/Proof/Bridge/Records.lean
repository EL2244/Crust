import Refine.Freshet.Statement.Prepare.Bridge
import Refine.Freshet.Proof.Round
/-! # A holding gives back its records -/
noncomputable section
namespace Refine.Freshet.Prepare.Laying
open Common Rust Classical Spec
open Refine.Nilas (field byteList)
open Refine.RangeKeys.Spec (Vals cut pack packedLen numbers)
open Refine.RangeKeys (range_map_get list_ext! cut_get cut_length pack_length unpack_pack field_of_take)
variable {O : Oracles} {g : Group} {sh : Shape}

theorem bind_ok {ε α β : Type} {a : Except ε α} {f : α → Except ε β} {b : β} (h : a >>= f = .ok b) : ∃ y, a = .ok y ∧ f y = .ok b := by
  cases a with
  | error e => cases h
  | ok y => exact ⟨y, rfl, h⟩
theorem blocks_length {α β : Type} {S : List α} {f : α → List β} {m : ℕ} (h : ∀ i ∈ S, (f i).length = m) :
    (S.flatMap f).length = m * S.length := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self, ih fun i hi => h i (List.mem_cons_of_mem _ hi),
      List.length_cons, Nat.mul_succ, Nat.add_comm]
theorem range_split {k n m : ℕ} (h : k + n ≤ m) : List.range m = List.range k ++ (List.range' k n ++ List.range' (k + n) (m - (k + n))) := by
  rw [List.range'_append_1, List.range_eq_range' (n := k)]
  have := List.range'_append_1 (s := 0) (m := k) (n := n + (m - (k + n)))
  rw [Nat.zero_add] at this
  rw [this, List.range_eq_range']
  congr 1; omega
theorem bytesG_length (lab : String) (x : Bytes) (n : ℕ) : (bytesG O lab x n).length = n := List.length_ofFn

/-! ## Packed values -/

theorem field_pack (v : Vals) (r : Bytes) {k : ℕ} (h : k < v.length) : (field 23 (pack v ++ r) k : Fq) = v[k]! := by
  have e := unpack_pack v
  unfold RangeKeys.Spec.unpack at e
  split_ifs at e
  rw [← field_of_take _ (packedLen v.length) k (8 * packedLen v.length - 23 * k) (by unfold packedLen; omega)
    (by unfold packedLen; omega) (by simp), List.take_left' (pack_length v)]
  conv_rhs => rw [← Except.ok.inj e, range_map_get _ h]
  rfl
theorem field_drop (x : Bytes) (c i : ℕ) (h : 736 * c ≤ x.length) : field 23 (x.drop (736 * c)) i = field 23 x (256 * c + i) := by
  have e := Refine.QuorumLock.number_append (x.take (736 * c)) (x.drop (736 * c))
  have lt := number_lt (x.take (736 * c))
  rw [List.take_append_drop] at e
  rw [List.length_take, min_eq_left h] at e lt
  rw [field, field, show 2 ^ (23 * (256 * c + i)) = 256 ^ (736 * c) * 2 ^ (23 * i) by
    rw [show 256 = 2 ^ 8 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega, ← Nat.div_div_eq_div_mul, e,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lt, Nat.zero_add]
theorem share_pack [Lock] (p r : Bytes) (v : Vals) {a c n : ℕ} (ha : a = p.length + 736 * c) (hv : 256 * c + 256 * n ≤ v.length) :
    List.ofFn (shareAt (p ++ (pack v ++ r)) a n) = cut v (256 * c) (256 * n) := by
  refine list_ext! (by simp; omega) fun i hi => ?_
  have hi : i < n * 256 := by simpa using hi
  rw [cut_get _ _ _ _ (by omega), getElem!_pos _ i (by simpa using hi), List.getElem_ofFn, shareAt, ha, ← List.drop_drop,
    List.drop_left, field_drop _ _ _ (by simp [packedLen]; omega), field_pack _ _ (by simp; omega)]

/-! ## Elements -/

theorem read_part [Lock] (p r : Bytes) (φ : ℕ → List F) {m a k n : ℕ} (hφ : ∀ k, (φ k).length = m) (h : k + n ≤ 4)
    (ha : a = p.length + 26 * (m * k)) :
    readElems (p ++ (encs ((List.range 4).flatMap φ) ++ r)) a (m * n) = .ok ((List.range' k n).flatMap φ) := by
  have len : ∀ S : List ℕ, (S.flatMap φ).length = m * S.length := fun S => blocks_length fun i _ => hφ i
  refine readElems_ok.2 ⟨by simp [len], ?_⟩
  rw [range_split h]
  simp only [encs, List.flatMap_append, List.append_assoc]
  rw [← List.append_assoc]
  refine (cut_at _ _ _ ?_ ?_).symm
  · rw [List.length_append, ha, ← encs, encs_length, len, List.length_range]
  · rw [← encs, encs_length, len, List.length_range']

/-! ## The table -/

theorem table_read (hs : g.s.Ok) (hf : sh.Fits g) {plan keys entries : Bytes} {base : List ℕ} {T : Table} (hp : plan.length = 64)
    (hk : keys.length = 1952 * sh.keys) (hb : base.length = g.s.t) (hr : ∀ b ∈ base, b < 256)
    (h : tableFrom O g sh plan keys base entries = .ok T) :
    T.s = g.s ∧ T.terms = sh.terms keys ∧ T.base = base ∧ T.tab.length = 64 ∧ T.terms.count = sh.keys ∧ T.terms.Ok g.s := by
  obtain ⟨⟨k, kc⟩, n1, n2, -⟩ := hf
  have count : (sh.terms keys).count = sh.keys := by simp [Terms.count, Shape.terms, hk]
  have good : (sh.terms keys).Ok g.s := ⟨List.length_pos_iff.2 n1, n2, by
    rw [count]; exact kc.trans (congrArg _ (keyCount_ok kc).2.2.2.2.1), by rw [count]; exact hk⟩
  have rd := readTerms_bytes good hs plan (byteList base ++ entries)
  have eb : numbers (cut (plan ++ (sh.terms keys).bytes ++ (byteList base ++ entries)) (64 + (sh.terms keys).bytes.length) g.s.t) = base := by
    rw [cut_at _ _ _ (by simp [hp]) (by simp [byteList, hb]), numbers, byteList, List.map_map]
    exact (List.map_congr_left fun b hb => Nat.mod_eq_of_lt (hr b hb)).trans (List.map_id _)
  rw [tableFrom, readTable, List.append_assoc _ (byteList base)] at h
  rw [hp] at rd
  obtain ⟨y, e, h⟩ := bind_ok h
  cases rd.symm.trans e
  dsimp only at h
  split_ifs at h
  cases h
  exact ⟨rfl, rfl, eb, bytesG_length _ _ _, count, good⟩
theorem keys_length {π : Plan} {sid ops keys : Bytes} {sorted digests} (h : π.keys O g sid sorted digests ops = .ok keys) :
    keys.length = 1952 * π.sums.length := by
  unfold Plan.keys at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    rw [blocks_length (m := 1952) fun i _ => by rw [PK.encode_form, List.length_append, List.length_ofFn, bitPack_length], List.length_range]

/-! ## The holding -/

theorem vouch_ok [Lock] {x : Opened} {req seed lasting : Bytes} {columns : List Bytes} {z : Finished}
    (h : x.vouch O g req columns seed lasting = .ok z) : ∃ keys rows own, let sh := x.session.shape
      x.plan.keys O g x.session.sid x.sorted x.digests req = .ok keys ∧
      tableFrom O g sh x.digest keys x.base (req.drop (51 * sh.keys * x.plan.makers.length)) = .ok z.table ∧
      (∀ v < sh.views, (z.table.entry v).nonce ≠ noNonce → (z.table.entry v).nonce < x.nonces.length) ∧ own.length = 32 ∧
      (if x.columns[x.session.me - 1]! = [] then x.decodeRows O g columns own else pure x.rows) = .ok rows ∧
      z.holding = holdingHead x.session.me z.table.tab own x.keys ++
        (List.range sh.views).flatMap fun v => x.record g rows v (z.table.entry v).nonce := by
  unfold Opened.vouch at h
  obtain ⟨_, -, h⟩ := bind_ok h
  split at h
  · cases h
  obtain ⟨keys, k, h⟩ := bind_ok h
  obtain ⟨T, t, h⟩ := bind_ok h
  split at h
  · cases h
  rename_i c
  have k' : x.plan.keys O g x.session.sid x.sorted x.digests req = .ok keys := by
    revert k; cases x.plan.keys O g x.session.sid x.sorted x.digests req <;> intro k <;> cases k; rfl
  have c' : ∀ v < x.session.shape.views, (T.entry v).nonce ≠ noNonce → (T.entry v).nonce < x.nonces.length :=
    fun v hv ne => not_le.1 fun l => c ⟨v, hv, ne, l⟩
  split at h <;> rename_i d <;> obtain ⟨rows, r, h⟩ := bind_ok h <;> cases h
  · exact ⟨keys, rows, _, k', t, c', bytesG_length _ _ _, (if_pos d).trans r, rfl⟩
  · exact ⟨keys, rows, _, k', t, c', bytesG_length _ _ _, (if_neg d).trans r, rfl⟩

theorem records [Lock] (O : Oracles) : Records O := by
  intro g x req columns seed lasting z rows ok me fits h hrows lr ld ls lb small lk ln
  obtain ⟨keys, rows', own, k, t, few, lo, r, e⟩ := vouch_ok h
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := table_read ok fits ld (ls ▸ keys_length k) lb small t
  obtain ⟨m1, m2⟩ := mem_parties.1 me
  have sz := ok.sizes.2.2.2.2.1
  have n128 := ok.2
  clear h k t
  generalize z.table = T at *
  generalize z.holding = H at *
  generalize x.session.shape = sh at *
  generalize x.session.me = i at *
  have views : T.terms.views = sh.views := by rw [t2]; rfl
  have span : T.terms.span = sh.span := by rw [t2]; rfl
  have eo : cut H 65 32 = own := by
    rw [e, holdingHead, List.append_assoc, List.append_assoc]; exact cut_at _ _ _ (by simp [t4]) lo
  rw [eo, r] at hrows
  cases hrows
  have wide : g.s.width = 256 * g.s.groups := rfl
  have share : g.s.shareLen = 736 * g.s.groups := rfl
  have lh : (holdingHead i T.tab own x.keys).length = 97 + g.s.shareLen * sh.keys := by
    simp only [holdingHead, List.length_append, le_length, t4, lo, pack_length, lk, packedLen, wide, share, Nat.mul_assoc]; omega
  let N (v : ℕ) : Vals := if (T.entry v).nonce = noNonce then .replicate g.s.width 0 else x.nonces[(T.entry v).nonce]!
  have lN : ∀ v < sh.views, (N v).length = g.s.width := fun v hv => by
    simp only [N]
    split_ifs with c
    · simp
    · rw [getElem!_pos x.nonces _ (few v hv c)]; exact ln _ (List.getElem_mem _)
  have l1 : ∀ p, (encs ((List.range 4).flatMap fun k => rows.map (ofVals · (36 * p + 9 * k)))).length = 104 * (g.s.f + 1) := fun p => by
    rw [encs_length, blocks_length (m := g.s.f + 1) fun _ _ => by simp [lr], List.length_range]; omega
  have l2 : ∀ p, (encs ((List.range 4).flatMap fun k => (rowsAt x.columns x.base).map (ofVals · (36 * p + 9 * k)))).length =
      104 * g.s.t := fun p => by
    rw [encs_length, blocks_length (m := g.s.t) fun _ _ => by simp [rowsAt, lb], List.length_range]; omega
  have lrec : ∀ S : List ℕ, (∀ v ∈ S, v < sh.views) →
      (S.flatMap fun v => x.record g rows v (T.entry v).nonce).length = g.s.recordLen * S.length := fun S hS =>
    blocks_length fun v hv => by
      rw [Opened.record, List.length_append, List.length_append, l1, l2, pack_length, lN v (hS v hv), packedLen, Setting.recordLen]
      omega
  have at_ : ∀ p, T.recordAt p = 97 + g.s.shareLen * sh.keys + g.s.recordLen * p := fun p => by rw [Table.recordAt, t1, t5]
  have h0 : H[0]! = Fin.ofNat 256 i := by rw [e, holdingHead]; simp [le]
  have v0 : H[0]!.val = i := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
  have ne : H[0]! ≠ 0 := fun c => by rw [c] at v0; exact absurd (show i = 0 from v0.symm) (by omega)
  have lH : H.length = T.recordAt T.terms.views := by
    rw [e, List.length_append, lh, lrec _ fun v hv => List.mem_range.1 hv, at_, views, List.length_range]
  have et : cut H 1 64 = T.tab := by
    rw [e, holdingHead, List.append_assoc, List.append_assoc, List.append_assoc]; exact cut_at _ _ _ (by simp) t4
  refine ⟨t1, t3, _, by rw [load, if_neg (by rw [t1]; omega), if_neg (not_not.2 et)], v0, fun p hp => ?_⟩
  obtain ⟨pre, rest, eH, lp⟩ : ∃ pre rest, H = pre ++ (x.record g rows p (T.entry p).nonce ++ rest) ∧ pre.length = T.recordAt p := by
    refine ⟨holdingHead i T.tab own x.keys ++ (List.range p).flatMap fun v => x.record g rows v (T.entry v).nonce,
      (List.range' (p + 1) (sh.views - (p + 1))).flatMap fun v => x.record g rows v (T.entry v).nonce, ?_, ?_⟩
    · rw [e, range_split (k := p) (n := 1) hp, List.flatMap_append, List.flatMap_append, List.append_assoc, List.range'_one,
        List.flatMap_singleton]
    · rw [List.length_append, lh, lrec _ fun v hv => (List.mem_range.1 hv).trans hp, at_, List.length_range]
  rw [Opened.record, List.append_assoc, List.append_assoc] at eH
  refine ⟨fun k n hk => ?_, ?_, fun c => ?_⟩
  · simp only [Holding.parts, t1]
    rw [eH, read_part _ _ _ (fun _ => by simp [lr]) hk (by rw [lp, Setting.rowLen, Nat.mul_assoc]), ← List.append_assoc,
      read_part _ _ _ (fun _ => by simp [rowsAt, lb]) hk (by rw [List.length_append, lp, l1, Setting.rowLen, Nat.mul_assoc 26 g.s.t]; omega)]
    rfl
  · have lt := (t6.sizes ok).2.2.2.2.2.2 p (views ▸ hp)
    rw [t5, span] at lt
    have := Nat.mul_le_mul_left g.s.groups (Nat.succ_le_of_lt lt)
    rw [Holding.keyShare]
    dsimp only
    rw [e, holdingHead, List.append_assoc, share_pack _ _ _ (c := g.s.groups * (p / sh.span))
      (by simp only [List.length_append, le_length, t4, lo, t1, span, share, Nat.mul_assoc])
      (by rw [lk, t1, wide, Nat.mul_assoc]; rw [Nat.mul_succ] at this; omega), t1, wide, Nat.mul_assoc]
  · rw [Holding.nonceShare]
    dsimp only
    have := lN p hp
    simp only [N, if_neg c] at this
    rw [eH, if_neg c, ← List.append_assoc, ← List.append_assoc, share_pack _ _ _ (c := 0)
      (by rw [List.length_append, List.length_append, lp, l1, l2, at_, at_, t1, Nat.mul_succ, Setting.recordLen]; omega)
      (by rw [this, t1, wide]; omega), t1, cut, List.drop_zero, List.take_of_length_le (by omega)]

end Refine.Freshet.Prepare.Laying
