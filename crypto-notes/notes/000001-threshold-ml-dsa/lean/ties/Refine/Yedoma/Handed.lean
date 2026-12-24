import Refine.Yedoma.Statement.Handed
import Refine.Yedoma.Proof.Import
/-! # The claim on the digest beside a report -/
namespace Refine.Yedoma.Handed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Refine.SeedEngine Refine.SeedEngine.Proof
open Common (Bytes)

theorem of_spec (kid : Slice U8) (j : U8) (v : Slice U8) : yedoma.import.handed.of kid j v ⦃ r =>
    bytes r.val.val = digest "yedoma/handed" (bytes kid.val ++ le 1 j.val ++ bytes v.val) ⦄ := by
  unfold yedoma.import.handed.of
  step as ⟨s, hs⟩
  step as ⟨l, hl⟩
  step with digest_spec "yedoma/handed" l (by constructor <;> decide) as ⟨a, ha⟩
  step as ⟨r, hr⟩
  rw [hr, ha, hl, le_one, hs]
  simp [SeedEngine.joined, parts, bytes]

theorem handed_spec (W : Words64) {x s} (h : IsShare x s) : yedoma.import.handed.handed x ⦃ r => bytes r.val.val = of s ⦄ := by
  have eg : s.group = Group.of x.group := by rw [← h.2.1]; rfl
  have em : s.me = x.me.val := by rw [← h.2.1]; rfl
  have valid : (Profile.of x.group.profile).Valid := by have := h.2.2.1.1; rwa [eg] at this
  have lt : x.me.val < 256 := by
    have a := h.2.2.2.1
    have b := h.2.2.1.1.sizes.2.2.2.2.2
    omega
  unfold yedoma.import.handed.handed
  step with vector_bytes_spec _ valid as ⟨i, _⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    bind_tc_ok, uncurry_apply_pair, lift]
  step with put_vectors_spec W h (alloc.vec.Vec.with_capacity _ i) (by simp) as ⟨v, hv⟩
  refine spec_mono (of_spec _ _ _) fun r hr => ?_
  rw [hr, deref_val, hv, UScalar.cast_val_eq, Nat.mod_eq_of_lt (show x.me.val < 2 ^ UScalarTy.U8.numBits from lt), of, eg, em]
  simp [Group.of]

theorem parts_of {b : Bytes} {n : ℕ} (e : b = ended "yedoma/string" (b.take n)) (hn : n + 64 = b.length) (hl : 4649 ≤ n) (j : ℕ) (d : Bytes) :
    Matched b j d ↔ b[4584]!.val = j ∧ digest "yedoma/handed" ((b.drop 72).take 64 ++ le 1 b[4584]!.val ++ (b.take n).drop 4649) = d := by
  have one (x : Fin 256) : le 1 x.val = [x] := by simp [le, Fin.ofNat, Nat.mod_eq_of_lt x.isLt]
  constructor
  · rintro ⟨g, y, v, lg, ly, lj, eb, rfl⟩
    have en : n = (g ++ le 1 j ++ y ++ v).length := by have := congrArg List.length eb; rw [ended_length] at this; omega
    have l2 : (g ++ le 1 j ++ y).length = 4649 := by simp [lg, ly]
    have ej : b[4584]!.val = j := by
      rw [eb, ended, List.append_assoc, List.append_assoc, List.append_assoc, List.getElem!_append_right _ _ _ lg.le, lg, Nat.sub_self]
      simp [le_succ, Fin.ofNat]; omega
    have e1 : (b.drop 72).take 64 = (g.drop 72).take 64 := by
      rw [eb, ended, List.append_assoc, List.append_assoc, List.append_assoc, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp; omega)]
    have e2 : (b.take n).drop 4649 = v := by rw [en, eb, ended_take, List.drop_left' l2]
    exact ⟨ej, by rw [ej, e1, e2]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨b.take 4584, (b.drop 4585).take 64, (b.take n).drop 4649, by simp; omega, by simp; omega, b[4584]!.isLt, ?_, ?_⟩
    · refine e.trans (congrArg _ ?_)
      rw [one, getElem!_pos b 4584 (by omega), List.take_append_getElem, show (b.drop 4585).take 64 = (b.take 4649).drop 4585 by rw [List.drop_take],
        show b.take 4585 = (b.take 4649).take 4585 by rw [List.take_take]; rfl, List.take_append_drop,
        show b.take 4649 = (b.take n).take 4649 by rw [List.take_take, min_eq_left hl], List.take_append_drop]
    · rw [show ((b.take 4584).drop 72).take 64 = (b.drop 72).take 64 by rw [List.drop_take, List.take_take]; rfl]

theorem matched_spec (b : Slice U8) (j : Usize) (d : Slice U8) :
    yedoma.import.handed.matched b j d ⦃ r => (r = true ↔ Matched (bytes b.val) j.val (bytes d.val)) ⦄ := by
  obtain ⟨n, en, hn⟩ := spec_imp_exists group_bytes_spec
  unfold yedoma.import.handed.matched
  step with whole_spec "yedoma/string" (by constructor <;> decide) b as ⟨o, ho⟩
  rcases o with _ | len
  · exact (spec_ok _).2 ⟨nofun, fun ⟨_, _, _, _, _, _, e, _⟩ => absurd ⟨_, e⟩ ho⟩
  obtain ⟨hlen, e⟩ := ho
  simp only [en, bind_tc_ok, ct.open]
  step as ⟨i1, e1⟩
  split
  · have short : len.val < i1.val := ‹len < i1›
    refine (spec_ok _).2 ⟨nofun, fun ⟨g, y, v, lg, ly, _, c, _⟩ => False.elim ?_⟩
    have := congrArg List.length c
    simp only [ended_length, List.length_append, lg, ly, le_length, bytes_length] at this
    omega
  have hl : 4649 ≤ len.val := by have : ¬ len.val < i1.val := ‹¬ len < i1›; omega
  rw [parts_of e (by rw [bytes_length]; exact hlen) hl]
  step as ⟨y, hy⟩
  have hy : ((bytes b.val)[4584]!).val = y.val := by
    rw [getElem!_pos _ _ (by simp; omega), hy]; simp [hn, bytes]
  step as ⟨s, hs, _⟩
  step as ⟨i5, e5⟩
  step as ⟨s1, hs1, _⟩
  step with of_spec s y s1 as ⟨own, ho⟩
  have es : bytes s.val = ((bytes b.val).drop 72).take 64 := by rw [hs, List.slice, bytes_take, bytes_drop]
  have e1 : bytes s1.val = ((bytes b.val).take len.val).drop 4649 := by
    rw [hs1, List.slice, bytes_take, bytes_drop, show i5.val = 4649 by omega, List.drop_take]
  rw [es, e1] at ho
  rw [hy, ← ho]
  step as ⟨i6, e6⟩
  have e6 : i6.val = y.val := by rw [e6, U8.cast_Usize_val_eq]
  split
  swap
  · exact (spec_ok _).2 ⟨nofun, fun a => absurd (UScalar.eq_of_val_eq (e6.trans a.1)) ‹_›⟩
  step as ⟨a, ha⟩
  step with full_index a as ⟨s2, hs2⟩
  step as ⟨r, hr⟩
  rw [hr, hs2, ha, bytes_inj, and_iff_right (by rw [← e6, ‹i6 = j›])]

open Import in
theorem tests : Claim := fun W => by
  refine ⟨fun x s h => handed_spec W h, matched_spec, ?_⟩
  intro p terms kems owner setup sk fresh l G e hG k dealer k1 k2 k3 hj plain kind
  obtain ⟨G', all, hc, e1, -, -, -, -, -, h⟩ := completes p terms kems owner setup sk fresh l e
  obtain rfl : G' = G := Except.ok.inj (hc.symm.trans hG)
  obtain ⟨f, -, -, taken⟩ := h k dealer [] k1 k2 k3 hj plain kind
  refine ⟨_, taken.trans (if_neg List.not_mem_nil), ?_⟩
  unfold Import.split at e
  split at e
  · cases e
  split at e
  · cases e
  split at e
  · cases e
  simp only [hc, e1, Option.map_some] at e
  obtain rfl := Except.ok.inj (Option.some.inj e)
  rw [getElem!_pos _ _ (by rwa [List.length_map, List.length_range]), List.getElem_map, List.getElem_range]
  generalize hH : ({ G' with kid := kid owner setup (Mldsa.read (stream owner setup G' sk fresh) 0 64) G' } : Group) = H at f ⊢
  have fH : H.Formed := f.1
  have lt : k.me.val < 256 := by have a : k.me.val < H.profile.n := f.2.1; have b := fH.1.sizes.2.2.2.2.2; omega
  refine ⟨H.bytes, _, _, Group.bytes_length fH, by simp [Mldsa.read], lt, rfl, ?_⟩
  have ek : (H.bytes.drop 72).take 64 = bytes H.kid.val := by
    rw [Group.bytes, List.append_assoc _ H.rho, List.append_assoc _ (bytes H.kid.val), List.drop_left' (by simp [Profile.bytes_length]),
      List.take_left' (by simp)]
  rw [ek]
  have same (s : Share) : of (admit owner k s) = of s := rfl
  have rest (j) : (share H all j).group = H ∧ (share H all j).me = j := ⟨rfl, rfl⟩
  rw [same, of, (rest _).1, (rest _).2]

end Refine.Yedoma.Handed
