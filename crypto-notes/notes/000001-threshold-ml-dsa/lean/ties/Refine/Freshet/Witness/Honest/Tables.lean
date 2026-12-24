import Refine.Freshet.Witness.Honest.Run
import Refine.Freshet.Witness.Honest.Plans
import Refine.RangeKeys.Proof.Honest.Answers
import Refine.Freshet.Proof.Progress.Lists
import Common.Tools.Encoding
/-! # The entries, the table and the card -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical Polynomial
open Refine.RangeKeys.Spec (Vals cut zeros pack seedBytes shuffled bodyOf blend lagrange points)
open Refine.RangeKeys.Honest (Curve Low)
open Refine.Nilas (label byteList bodyBytes)
open Refine.RangeKeys.Spec (numbers Expands padFrom)
open Refine.RangeKeys.Honest (cut_flatMap length_flatMap numbers_list field_left padFrom_pad sum_range_list)
open Refine.RangeKeys (range_map_get cut_length)
open Refine.Nilas (field padBytes)
variable {R : Run}

/-! ## Entries -/

theorem least_lt {l : List (ℕ × ℕ)} {m : ℕ} (h0 : 0 < m) (h : ∀ c ∈ l, c.2 < m) : (least l).2 < m :=
  List.foldlRecOn (motive := fun b : ℕ × ℕ => b.2 < m) l _ h0 fun b hb c hc => by
    split
    exacts [h c hc, hb]
theorem steer_fits (O : Oracles) (A : Mat) (v : ℕ) (w : Vec 6 Fq) {count : ℕ} (hc : count ≤ 16) :
    (steer O A v w count).nonce = v ∧ (steer O A v w count).shift < 8192 := by
  rw [steer]
  refine ⟨rfl, least_lt (by norm_num) fun c hc => ?_⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
  have := List.mem_range.1 hb
  have : (best O A (w + rot b (column A 1))).2 < 512 :=
    least_lt (by norm_num) fun c hc => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc; exact List.mem_range.1 ha
  dsimp only
  omega
theorem entry_length (e : Entry) : e.bytes.length = 774 := by
  rw [Entry.bytes, List.length_append, List.length_append, be_length, be_length, length_w1Encode]
theorem nonce_read {x y : Bytes} {a p k : ℕ} (h : x.drop (a + 774 * p) = be 4 k ++ y) (hk : k < 256 ^ 4) : (entryAt x a p).nonce = k := by
  have := numberAt_be [] y (a := 0) rfl hk
  rw [List.nil_append, ← h, numberAt, cut, List.drop_zero] at this
  exact this
theorem entry_read {x y : Bytes} {a p : ℕ} {e : Entry} (h : x.drop (a + 774 * p) = e.bytes ++ y) (h1 : e.nonce < 256 ^ 4)
    (h2 : e.shift < 256 ^ 2) : entryAt x a p = e := by
  rw [Entry.bytes, List.append_assoc, List.append_assoc] at h
  have a1 := nonce_read h h1
  have a2 := numberAt_be (be 4 e.nonce) (w1Encode e.w1 ++ y) (be_length ..) h2
  rw [← h, numberAt, cut, List.drop_drop, ← cut, ← numberAt] at a2
  have a3 : x.drop (a + 774 * p + 6) = w1Encode e.w1 ++ y := by
    rw [← List.drop_drop, h, ← List.append_assoc, List.drop_left' (by rw [List.length_append, be_length, be_length])]
  have a4 : ∀ i : Fin (6 * 256), (field 4 (w1Encode e.w1 ++ y) i : ZMod 16) = e.w1 i := fun i => by
    have := i.isLt
    rw [field_left _ _ (by rw [length_w1Encode]; omega), w1Encode_form,
      Refine.RangeKeys.Code.field_bitPack (b := 4) _ (fun j => ZMod.val_lt _) (by decide), ZMod.natCast_zmod_val]
  rw [entryAt] at a1 ⊢
  dsimp only at a1
  rw [a1, a2, a3, funext a4]
/-- In a block, the entries that are not empty are those below the supply. -/
theorem block_pick {B : ℕ → Bytes} (hB : ∀ j, B j ≠ []) (z : Bytes) (supply : ℕ) {span : ℕ} (hs : 0 < span) (v : ℕ) :
    ((((List.range' (v / span * span) span).map (((List.range supply).map B)[·]!)).filter (· ≠ []))[v % span]?).getD z =
      if v < supply then B v else z := by
  have e := Nat.div_add_mod' v span
  have lt := Nat.mod_lt v hs
  generalize v / span * span = m at e
  generalize v % span = r at e lt
  obtain ⟨k, d, rfl, k1, k2⟩ : ∃ k d, span = k + d ∧ (k = 0 ∨ m + k ≤ supply) ∧ (d = 0 ∨ supply ≤ m + k) :=
    ⟨min span (supply - m), span - min span (supply - m), by omega, by omega, by omega⟩
  have f1 : ((List.range' m k).map (((List.range supply).map B)[·]!)).filter (· ≠ []) = (List.range' m k).map B := by
    rw [List.map_congr_left (g := B) fun j hj => range_map_get _ (by have := List.mem_range'_1.1 hj; omega)]
    exact List.filter_eq_self.2 fun y hy => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; simpa using hB j
  have f2 : ((List.range' (m + k) d).map (((List.range supply).map B)[·]!)).filter (· ≠ []) = [] :=
    List.filter_eq_nil_iff.2 fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      have := List.mem_range'_1.1 hj
      rw [getElem!_neg _ j (by rw [List.length_map, List.length_range]; omega)]
      exact fun c => of_decide_eq_true c rfl
  rw [← List.range'_append_1, List.map_append, List.filter_append, f1, f2, List.append_nil, List.getElem?_map]
  split
  · rw [List.getElem?_range' (by omega), Nat.one_mul, e]; rfl
  · rw [List.getElem?_eq_none (by rw [List.length_range']; omega)]; rfl

theorem nonce_lot (i : ℕ) {a : ℕ} (ha : R.sh.keyLots ≤ a) : padFrom R.g.s.bits (R.lot i a).body -
    cover R.O R.sid i a (R.lot i a).op R.g.s.bits = ShortLived.enc R.g.s.bits (image R.g.a.2 (R.lot i a).x) := by
  unfold Run.lot form
  rw [if_neg (not_lt.2 ha)]
  dsimp only
  rw [padFrom_pad, add_sub_cancel_left]
theorem entry_made (h : R.Fair) (V : R.Values) (L : R.Lays) (C : R.Checks) {v : ℕ} (hv : v < R.supply) :
    R.tabling.entry R.O R.g v R.shifts = (R.entry v).bytes := by
  have ms : ∀ j ≤ R.g.s.f, (R.all R.master)[(R.spot v j).1 - 1]! = R.master (R.spot v j).1 := fun j hj =>
    on_mem h.rising _ _ (L.spot v hv j hj).1
  have pl : R.tabling.planned.counted = R.counted ∧ R.tabling.planned.digest = R.planDigest ∧ R.tabling.masters = R.all R.master ∧
      R.counted.dealt.sid = R.sid ∧ ∀ j, place R.g R.counted.sorted R.tabling.planned.plan.passing v j = R.spot v j :=
    ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  simp only [Tabling.entry, pl]
  rw [if_pos fun j hj => by rw [ms j hj]; exact List.ne_nil_of_length_pos (by rw [(V.master _).2]; norm_num), Run.entry, Run.nonce,
    List.map_map, ← sum_range_list, Finset.sum_congr rfl fun j hj => ?_]
  have hj := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  obtain ⟨a, b, c⟩ := L.spot v hv j hj
  obtain ⟨d, e⟩ := (C.parts _ a).2.1 _ c
  rw [ms j hj, d, e b, nonce_lot _ b]
  rfl

/-! ## The table -/

theorem terms_ok (h : R.Fair) (L : R.Lays) : R.terms.count = R.sh.keys ∧ R.terms.Ok R.g.s ∧ R.terms.Expand := by
  have one : ∀ κ ∈ List.range R.sh.keys, (PK.of R.g.a (image R.g.a.2 (R.key κ))).encode.length = 1952 := fun _ _ => PK.length_encode _
  have len : R.pks.length = 1952 * R.sh.keys := by rw [Run.pks, length_flatMap one, List.length_range]
  have count : R.terms.count = R.sh.keys := by rw [Terms.count, show R.terms.keys = R.pks from rfl, len]; omega
  obtain ⟨⟨k, kc⟩, n1, n2, -⟩ := h.fits
  refine ⟨count, ⟨List.length_pos_iff.2 n1, n2, by rw [count]; exact kc.trans (congrArg _ (keyCount_ok kc).2.2.2.2.1),
    by rw [count]; exact len⟩, fun κ hκ => ?_⟩
  rw [count] at hκ
  rw [keyAt, show R.terms.keys = R.pks from rfl, Run.pks, cut_flatMap one (by rwa [List.length_range]), Expands,
    show (Fips204.pkDecode Fips204.ml65 (PK.of R.g.a _).encode).1 = List.ofFn R.g.a.1 by
      rw [Fips204.pkDecode, PK.encode_form, Fips204.part, List.drop_zero]
      exact List.take_left' List.length_ofFn]
  exact h.std.seed

theorem tables (h : R.Deals) (V : R.Values) (L : R.Lays) (C : R.Checks) : R.Tables := by
  have hf := h.toFair
  obtain ⟨count, ok, ex⟩ := terms_ok hf L
  obtain ⟨b1, b2, b3⟩ := L.base
  obtain ⟨z1, z2, -⟩ := L.sizes
  have one : ∀ v ∈ List.range R.sh.views, (if v < R.supply then (R.entry v).bytes else be 4 noNonce ++ zeros 770).length = 774 :=
    fun v _ => by
      split
      · exact entry_length _
      · rw [List.length_append, be_length, zeros, List.length_replicate]
  have el : R.entries.length = 774 * R.sh.views := by rw [Run.entries, length_flatMap one, List.length_range]
  have pd : R.planDigest.length = 64 := Sharing.bytesG_length ..
  have bl : (byteList R.base).length = R.g.s.t := by rw [byteList, List.length_map, b2]
  have front : (R.planDigest ++ R.terms.bytes ++ byteList R.base).length = R.table.entries := by
    rw [List.length_append, List.length_append, pd, bl]; rfl
  have no : noNonce < 256 ^ 4 ∧ 16 * 1024 < noNonce := by decide
  have reads : ∀ v < R.sh.views, if v < R.supply then R.table.entry v = R.entry v ∧ (R.entry v).nonce = v ∧ v ≠ noNonce
      else (R.table.entry v).nonce = noNonce := fun v hv => by
    obtain ⟨z, e⟩ := drop_flatMap one (by rwa [List.length_range]) []
    rw [List.append_nil, show (List.range R.sh.views)[v]! = v by simp [hv]] at e
    rw [← List.drop_left' (l₂ := (List.range R.sh.views).flatMap _) front, List.drop_drop] at e
    obtain ⟨s1, s2⟩ : (R.entry v).nonce = v ∧ (R.entry v).shift < 8192 := steer_fits _ _ _ _ hf.shifts
    split_ifs at e ⊢
    · exact ⟨entry_read e (by omega) (by omega), s1, by omega⟩
    · exact nonce_read (e.trans (List.append_assoc ..)) no.1
  have fit : EntriesFit R.terms R.tableBytes R.table.entries := by
    have each : ∀ p < R.sh.views, (R.table.entry p).nonce ≠ noNonce → (R.table.entry p).nonce = p ∧ (R.table.entry p).shift < 8192 :=
      fun p hp ne => by
        have := reads p hp
        split_ifs at this
        · rw [this.1]; exact steer_fits _ _ _ _ hf.shifts
        · exact (ne this).elim
    refine fun p hp ne => ?_
    obtain ⟨a, b⟩ := each p hp ne
    refine ⟨congrArg (· / _) a, b, fun u hu ne' => ?_⟩
    exact ((each u (hu.trans hp) ne').1.trans_lt hu).trans_eq a.symm
  have tl : R.tableBytes.length = R.table.entries + 774 * R.sh.views := by rw [Run.tableBytes, List.length_append, front, el]
  have made : tableFrom R.O R.g R.sh R.planDigest R.pks R.base R.entries = .ok R.table := by
    have rd := readTerms_bytes ok hf.ok R.planDigest (byteList R.base ++ R.entries)
    rw [pd, ← List.append_assoc] at rd
    have eb : numbers (cut R.tableBytes (64 + R.terms.bytes.length) R.g.s.t) = R.base := by
      rw [Run.tableBytes, Refine.RangeKeys.Bridge.cut_append _ _ _ (by rw [List.length_append, pd]) bl]
      exact numbers_list fun j hj => (b1.2 j hj).2.trans hf.ok.2
    show readTable R.O R.g.s R.tableBytes = _
    rw [readTable, show readTerms R.g.s R.tableBytes 64 = _ from rd]
    simp only [bind, Except.bind, eb]
    exact (if_neg (not_or.2 ⟨not_not.2 tl, not_not.2 b1⟩)).trans ((if_neg (not_not.2 fit)).trans (if_neg (not_not.2 ex)))
  refine ⟨congrArg (R.sh.nonces R.g) L.order.length_eq, fun v hv => ⟨entry_made hf V L C hv, entry_length _⟩,
    ⟨made, ⟨ok, b1, b2, tl, fit⟩, el, count⟩, ?_, reads⟩
  have pl : R.tabling.planned.counted.dealt.shape = R.sh ∧ R.tabling.planned.digest = R.planDigest ∧ R.tabling.keys = R.pks ∧
      R.tabling.planned.counted.dealers.take R.g.s.t = R.base ∧ R.tabling.opened = R.ops := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have pick := block_pick (B := fun v => (R.entry v).bytes) (fun j => List.ne_nil_of_length_pos (by rw [entry_length]; norm_num))
    (be 4 noNonce ++ zeros 770) R.supply (span := R.sh.span) (ok.sizes hf.ok).2.1
  simp only [Tabling.close, pl, pick]
  rw [show ((List.range R.sh.views).flatMap fun v => if v < R.supply then (R.entry v).bytes else be 4 noNonce ++ zeros 770) = R.entries
    from rfl, made]
  rfl

/-! ## The card -/

theorem cards (h : R.Vouches) (T : R.Tables) : R.Cards := by
  have hf := h.toFair
  obtain ⟨s1, s2, s3, s4, s5⟩ := hf.sizes
  obtain ⟨c1, c2⟩ := hf.count
  obtain ⟨made, ⟨ok, -⟩, -⟩ := T.table
  have ex : R.terms.Expand := by
    rw [tableFrom, readTable] at made
    obtain ⟨y, e, made⟩ := Laying.bind_ok made
    dsimp only at made
    split_ifs at made with _ _ c
    have : y.1 = R.terms := congrArg Table.terms (Except.ok.inj made)
    exact this ▸ c
  have at' : ∀ l ∈ R.S, (R.all (R.sign · R.body))[l - 1]! = R.sign l R.body := fun l hl => on_mem hf.rising _ _ hl
  have who : (R.g.s.parties.filter fun l => l ≤ (R.all (R.sign · R.body)).length ∧
      R.g.m.Signed R.O l R.body (R.all (R.sign · R.body))[l - 1]!) = R.S := filter_eq hf.rising fun l hl => by
    rw [decide_eq_true_iff]
    refine ⟨fun c => by_contra fun n => ?_, fun c => ⟨by rw [Run.all, on_length]; exact (mem_parties.1 hl).2, at' l c ▸ (h.vouch l c).2⟩⟩
    have := c.2.2.2
    rw [Run.all, on_at _ _ hl, if_neg n, hf.std.empty] at this
    cases this
  have len : (R.S.take R.count).length = R.count := List.length_take_of_le c2
  have rise : R.g.s.Rising (R.S.take R.count) :=
    ⟨hf.rising.1.sublist (List.take_sublist ..), fun i hi => hf.rising.2 i (List.mem_of_mem_take hi)⟩
  have long : ∀ i ∈ R.S.take R.count, (R.sign i R.body).length = 3309 := fun i hi => (h.vouch i (List.mem_of_mem_take hi)).1
  have tab : R.table.tab.length = 64 := Sharing.bytesG_length ..
  have sl := length_flatMap long
  refine ⟨?_, ?_, ?_⟩
  · simp only [Prepare.card, show vouchBody R.g.m R.table.tab R.table.terms = R.body from rfl, who]
    rw [if_neg (by omega), List.flatMap_congr fun l hl => at' l (List.mem_of_mem_take hl)]
    rfl
  · have rd := readTerms_bytes (s := R.g.s) (τ := R.terms) ok hf.ok R.table.tab
      (listHead R.g.s (R.S.take R.count) ++ (R.S.take R.count).flatMap (R.sign · R.body))
    have named := Progress.signers_head hf.ok rise len (by omega) (len ▸ sl)
    rw [tab] at rd
    rw [Run.card, List.append_assoc, checkCard, readCard, rd]
    simp only [bind, Except.bind, pure, Except.pure, if_pos ex]
    rw [List.drop_left' (by rw [List.length_append, tab]), List.append_assoc, List.take_left' tab]
    exact if_pos ⟨_, named, c1, fun j hj => by
      rw [Progress.signature_head long (len.symm ▸ hj)]
      exact (h.vouch _ (List.mem_of_mem_take (Laying.pick_mem (len.symm ▸ hj)))).2⟩
  · obtain ⟨-, -, -, -, -, k, -⟩ := ok.sizes hf.ok
    obtain ⟨-, n, -, kl⟩ := ok
    have n : R.terms.note.length ≤ 255 := n
    have kl : R.terms.keys.length = 1952 * R.terms.count := kl
    have k : R.terms.count ≤ 16 := k
    rw [Run.card, List.length_append, List.length_append, List.length_append, tab, terms_length, Progress.listHead_length, sl, len,
      Setting.listLen]
    omega

end Refine.Freshet.Prepare.Honest
