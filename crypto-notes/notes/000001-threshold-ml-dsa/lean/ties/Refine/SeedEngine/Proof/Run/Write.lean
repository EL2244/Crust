import Refine.SeedEngine.Proof.Run.Mine
/-! # A run: the bytes of padded parts, and the own lists -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof
namespace Write
variable {P : Plan} {s : Step} {part : terms.Part} {v : Vec}

theorem has_of_part {ring c} (h : IsPart ring c part v) : v.Has ring c := by
  cases ring <;> cases part <;> first | exact h.elim | skip
  · rw [h.2]; simp [Vec.Has, bitsOf, Vec.ks]
  · rw [h.2.2]; simp [Vec.Has, residuesOf, Vec.qs, h.1]
  · rw [h.2]; simp [Vec.Has, wholeK, Vec.ks]
  · rw [h.2.2]; simp [Vec.Has, wholeF, Vec.fs]
  · rw [h.2.2, Codes.numbersOf_eq]; exact two_has _ (by simp [h.1])
  · rw [h.2.2]; exact two_has _ (by simp [wholeL])
  · rw [h.2.2]; exact ⟨rfl, (List.length_map _).trans h.1⟩
  · rw [h.2.2]; exact ⟨rfl, by simp [wholeSix, Vec.sixes]⟩
  · rw [h.2.2]; exact ⟨rfl, (List.length_map _).trans h.1⟩
  · rw [h.2.2]; exact ⟨rfl, by simp [pList, Vec.ts]⟩
  · rw [h.2.2]; exact ⟨rfl, (List.length_map _).trans h.1⟩
  · rw [h.2.2]; exact ⟨rfl, by simp [wholeLarge, Vec.large6s]⟩

/-- A cut place holds residues in whole groups. -/
def Cuttable (s : Step) : Prop := ∀ c, s.kind = .Cut c → s.ring = .Residue ∧ c.group.val ∣ s.count.val

theorem voids_length {c : Cut} (hv : v.Has .Residue s.count.val) : (pack 1 (voids c (v.qs.map ZMod.val))).length = listBytes s c := by
  simp [voids, listBytes, hv.2]

theorem written_length (z : Sized s) (hc : Cuttable s) (hv : v.Has s.ring s.count.val) : (Party.written P s v).length = size s := by
  unfold Party.written size
  split
  · rename_i c e
    rw [(hc c e).1] at hv
    simp [e, voids_length hv, cells, listBytes, hv.2]
  · rename_i e
    rw [hv.encode_length z.ring]
    split
    · exact absurd ‹_› (e _)
    · rfl

theorem tail_spec (out o : alloc.vec.Vec U8) {b : Bytes} (e : bytes o.val = bytes out.val ++ b) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) o ⟨out.len⟩ ⦃ t => bytes t.val = b ⦄ := by
  have l : o.val.length = out.val.length + b.length := by simpa using congrArg List.length e
  step as ⟨t, ht⟩
  rw [ht, bytes_drop, e]; simp

theorem values_nats {l : List U32} (r : Red l) : (residuesOf (nats l)).qs.map ZMod.val = nats l := by
  simp only [residuesOf_cast, Vec.qs, List.map_map, nats]
  exact List.map_congr_left fun a ha => ZMod.val_natCast_of_lt (r a ha)

theorem cut_spec (W : Words64) (z : Sized s) (hc : Cuttable s) {c : Cut} (e : s.kind = .Cut c) (h : IsPart s.ring s.count.val part v)
    (out lists : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 58) (hl : lists.val.length < 2 ^ 58) :
    run.write_cut s c part out lists ⦃ o l => bytes o.val = bytes out.val ++ Party.written P s v ∧
      bytes l.val = bytes lists.val ++ (Party.written P s v).take (listBytes s c) ⦄ := by
  obtain ⟨ring, dvd⟩ := hc c e
  obtain ⟨g0, -, b13⟩ := z.cut c e
  have hv := has_of_part h
  have cnt := z.count
  have um := umax W
  rw [cap_eq] at cnt
  rw [ring] at h hv
  cases part <;> simp only [IsPart] at h
  rename_i d
  obtain ⟨len, red, rfl⟩ := h
  have lv := voids_length (c := c) hv
  simp only [Party.written, e, values_nats red] at lv ⊢
  have q1 : s.count.val / c.group.val ≤ s.count.val := Nat.div_le_self _ _
  unfold run.write_cut
  dsimp only
  step with cuts_holds W d.deref c (by rwa [deref_val]) g0 (by rw [deref_val, len]; exact dvd) b13 as ⟨a, b, h0, h3, h4⟩
  obtain ⟨h1, h2⟩ := h0
  simp only [deref_val, len] at h1 h2 h3
  step as ⟨i, hi⟩
  step with put_bits_spec W out a.deref i (by omega) (by rw [deref_val, h1, hi]; omega) (by omega) as ⟨o, e1⟩
  have e2 : bytes o.val = bytes out.val ++ pack 1 (voids c (nats d.val)) := by
    rw [e1, deref_val, h2, hi]; simp [pack, voids, len]
  have lo : o.val.length = out.val.length + listBytes s c := by simpa [lv] using congrArg List.length e2
  have lb : listBytes s c ≤ 2 ^ 32 := by unfold listBytes; omega
  step with tail_spec out o e2 as ⟨t, ht⟩
  have lt : t.val.length = listBytes s c := by rw [← lv, ← ht, bytes_length]
  step as ⟨l, e3⟩
  have lc : b.val.length = s.count.val := by simpa [cells, len] using congrArg List.length h3
  step with put_values_spec W o b.deref c.bits (by omega) (by rw [deref_val]; omega) (by omega) (by rwa [deref_val]) as ⟨o', e4⟩
  simp only [zeroize.Zeroizing.new, core.mem.drop, bind_tc_ok, spec_ok, uncurry']
  rw [e4, e3, e2, deref_val, h3, bytes_append, ht, List.append_assoc, List.take_left' lv]
  exact ⟨rfl, rfl⟩

theorem write_spec (W : Words64) (hm : Degree (deg P)) (z : Sized s) (hc : Cuttable s) {me : ℕ} (hs : Sends s me)
    (h : IsPart s.ring s.count.val part v) (out lists : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 58) (hl : lists.val.length < 2 ^ 58) :
    run.write s part out lists ⦃ o l => bytes o.val = bytes out.val ++ Party.written P s v ∧
      bytes l.val = bytes lists.val ++ (Party.written P s v).take (ownBytes s me) ⦄ := by
  have put := (putsParts_holds W s.ring s.count part v z.count h).2 (deg P) out hm z.pos (by omega)
  have len := written_length (P := P) z hc (has_of_part h)
  have le := z.size_le
  have cnt := z.count
  have um := umax W
  rw [cap_eq] at cnt
  have listed (e : Party.written P s v = encode (deg P) s.ring v) (e' : ownBytes s me = size s) : (do
      let o ← run.put out part s.ring s.count
      let u ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) o ⟨out.len⟩
      let l ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 lists u
      ok (o, l)) ⦃ o l => bytes o.val = bytes out.val ++ Party.written P s v ∧
        bytes l.val = bytes lists.val ++ (Party.written P s v).take (ownBytes s me) ⦄ := by
    step with put as ⟨o, e1⟩
    step with tail_spec out o e1 as ⟨t', ht'⟩
    have : t'.val.length = size s := by rw [← len, e, ← ht', bytes_length]
    step as ⟨l, e2⟩
    rw [e', ← len, List.take_length, e, e2, bytes_append, ht']
    exact ⟨e1, rfl⟩
  have plain (e : Party.written P s v = encode (deg P) s.ring v) (e' : ownBytes s me = 0) : (do
      let o ← run.put out part s.ring s.count
      ok (o, lists)) ⦃ o l => bytes o.val = bytes out.val ++ Party.written P s v ∧
        bytes l.val = bytes lists.val ++ (Party.written P s v).take (ownBytes s me) ⦄ := by
    step with put as ⟨o, e1⟩
    rw [e', e]; simpa using e1
  unfold run.write
  split <;> rename_i e
  · exact listed (by simp [Party.written, e]) (by simp [ownBytes, hs, e])
  · exact listed (by simp [Party.written, e]) (by simp [ownBytes, hs, e])
  · exact plain (by simp [Party.written, e]) (by simp [ownBytes, e])
  · exact plain (by simp [Party.written, e]) (by simp [ownBytes, e])
  · exact plain (by simp [Party.written, e]) (by simp [ownBytes, e])
  · exact plain (by simp [Party.written, e]) (by simp [ownBytes, e])
  · have := cut_spec (P := P) W z hc e h out lists ho hl
    simpa only [ownBytes, hs, e, if_true] using this

theorem piece_nil (b : Bytes) (a : ℕ) : piece b a 0 = [] := by simp [piece]
/-- The first own p bytes of each part, read from the whole message. Places outside keep have no part. -/
theorem heads (keep : ℕ → Bool) (len own : ℕ → ℕ) (l : List ℕ) (h : ∀ p ∈ l, own p ≤ len p ∧ (keep p = false → len p = 0))
    (pre : Bytes) (bs : List Bytes) (hb : bs.map List.length = (l.filter keep).map len) :
    let os := (List.zipWith (fun b p => b.take (own p)) bs (l.filter keep)).flatten
    ((List.range l.length).flatMap fun i => piece (pre ++ bs.flatten) (pre.length + ((l.take i).map len).sum) (own l[i]!)) = os ∧
      os.length = (l.map own).sum ∧ bs.flatten.length = (l.map len).sum := by
  induction l generalizing pre bs with
  | nil => cases bs <;> simp_all
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := h p List.mem_cons_self
    have h' := fun a ha => h a (List.mem_cons_of_mem p ha)
    simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.take_zero, List.map_nil,
      List.sum_nil, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.succ_eq_add_one, List.getElem!_cons_succ,
      List.getElem!_cons_zero]
    cases k : keep p
    · have z := h2 k
      rw [List.filter_cons_of_neg (by simp [k])] at hb ⊢
      obtain ⟨a, b, c⟩ := ih h' pre bs hb
      rw [show own p = 0 by omega, z]
      simp only [piece_nil, List.nil_append, Nat.zero_add]
      exact ⟨a, b, c⟩
    · rw [List.filter_cons_of_pos k] at hb ⊢
      obtain _ | ⟨b, bs⟩ := bs
      · simp at hb
      obtain ⟨e, hb⟩ := List.cons.inj hb
      obtain ⟨a, b', c⟩ := ih h' (pre ++ b) bs hb
      simp only [List.append_assoc, List.length_append, e, Nat.add_assoc] at a
      simp only [List.zipWith_cons_cons, List.flatten_cons, List.length_append, a, b', c, e, List.length_take]
      refine ⟨?_, by omega, trivial⟩
      congr 1
      simp only [piece, Nat.add_zero, List.drop_left]
      exact List.take_append_of_le_length (by omega)

end Write
end Refine.SeedEngine.Batch.Proof
