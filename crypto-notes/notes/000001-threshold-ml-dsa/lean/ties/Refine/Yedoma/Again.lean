import Refine.Yedoma.Statement.Again
import Refine.Yedoma.Proof.Import
/-! # The claim on a holder's test of a string that comes again -/
namespace Refine.Yedoma.Again
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Refine.SeedEngine Refine.SeedEngine.Proof
open Common (Bytes)

theorem form {l : String} {A V b : Bytes} {n : ℕ} (e : b = ended l (b.take n)) (hn : n + 64 = b.length) (hl : A.length + 64 ≤ n) :
    A ++ (b.drop A.length).take 64 ++ V = b.take n ↔ ∃ x : Bytes, x.length = 64 ∧ b = ended l (A ++ x ++ V) := by
  refine ⟨fun h => ⟨(b.drop A.length).take 64, by rw [List.length_take, List.length_drop]; omega, by rw [h]; exact e⟩, ?_⟩
  rintro ⟨x, lx, h⟩
  have en : n = (A ++ x ++ V).length := by have := congrArg List.length h; rw [ended_length] at this; omega
  have ex : (b.drop A.length).take 64 = x := by
    rw [h, ended, List.append_assoc, List.append_assoc, List.drop_left' rfl, List.take_left' lx]
  rw [ex, en]
  conv_rhs => rw [h, ended_take]

theorem holds_spec (W : Words64) {x s} (h : IsShare x s) (k : seed_engine.keys.Keys) (b : Slice U8) (P : Prop)
    (fits : key.Share.fits x k ⦃ r => (r = true ↔ P) ⦄) : yedoma.import.holds.holds x k b ⦃ r => (r = true ↔
      P ∧ ∃ y : Bytes, y.length = 64 ∧ bytes b.val = ended "yedoma/string" (s.group.bytes ++ le 1 s.me ++ y ++ s.vectors)) ⦄ := by
  have um := Take.usize_max W
  have lg : (Group.of x.group).bytes.length = 4584 := Import.sound_len h.1
  have eg : s.group = Group.of x.group := by rw [← h.2.1]; rfl
  have em : s.me = x.me.val := by rw [← h.2.1]; rfl
  have valid : (Profile.of x.group.profile).Valid := by have := h.2.2.1.1; rwa [eg] at this
  have sl : x.group.profile.slots.val ≤ 11 := valid.slots.2.2
  have lA : (s.group.bytes ++ le 1 s.me).length = 4585 := by simp [eg, lg]
  obtain ⟨n, en, hn⟩ := spec_imp_exists group_bytes_spec
  unfold yedoma.import.holds.holds
  step with whole_spec "yedoma/string" (by constructor <;> decide) b as ⟨o, ho⟩
  rcases o with _ | len
  · exact (spec_ok _).2 ⟨nofun, fun ⟨_, _, _, e⟩ => absurd ⟨_, e⟩ ho⟩
  obtain ⟨hlen, e⟩ := ho
  simp only [en, bind_tc_ok]
  step as ⟨i1, e1⟩
  split
  · have short : len.val < i1.val := ‹len < i1›
    refine (spec_ok _).2 ⟨nofun, fun ⟨_, y, ly, c⟩ => False.elim ?_⟩
    have := congrArg List.length c
    rw [ended_length, List.length_append, List.length_append, lA, ly, bytes_length] at this
    omega
  have hl : 4649 ≤ len.val := by have : ¬ len.val < i1.val := ‹¬ len < i1›; omega
  step as ⟨i3, e3⟩
  step with vector_bytes_spec _ valid as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    bind_tc_ok, uncurry_apply_pair, lift]
  step with group_encode_spec W _ h.1 as ⟨v2, h2⟩
  have l2 : v2.val.length = 4584 := by rw [← bytes_length, h2, lg]
  step with extend_spec (alloc.vec.Vec.with_capacity _ i5) v2.deref (by simp [l2]; omega) as ⟨v3, h3⟩
  have l3 : v3.val.length = 4584 := by simp [h3, l2]
  step as ⟨v5, h5⟩
  have l5 : v5.val.length = 4585 := by simp [h5, l3]
  step as ⟨i8, e8⟩
  step as ⟨i10, e10⟩
  step as ⟨s1, hs1, l1⟩
  have l1 : s1.val.length = 64 := by rw [hs1, List.slice, List.length_take, List.length_drop]; omega
  step with extend_spec v5 s1 (by rw [l5, l1]; omega) as ⟨v7, h7⟩
  have e7 : bytes v7.val = s.group.bytes ++ le 1 s.me ++ ((bytes b.val).drop 4585).take 64 := by
    rw [h7, h5, h3, eg, em, ← h2, hs1, show i8.val = 4585 by omega, show i10.val = 4649 by omega, List.slice]
    simp only [bytes_append, with_capacity_val, deref_val, List.nil_append, bytes_cons, bytes_nil, byte_cast, bytes_take, bytes_drop,
      show le 1 x.me.val = [Fin.ofNat 256 x.me.val] from (le_succ 0 _).trans rfl]
  have l7 : v7.val.length = 4649 := by simp [h7, l5, l1]
  step with put_vectors_spec W h v7 (by omega) as ⟨v9, h9⟩
  step with fits as ⟨f, hf⟩
  split
  swap
  · exact (spec_ok _).2 ⟨nofun, fun a => absurd (hf.2 a.1) ‹_›⟩
  step as ⟨s3, hs3, _⟩
  have e3 : bytes s3.val = (bytes b.val).take len.val := by rw [hs3, ← bytes_take]; simp [List.slice]
  step as ⟨r, hr⟩
  rw [hr, ← bytes_inj, deref_val, h9, e7, e3, and_iff_right (hf.1 ‹_›), ← lA]
  exact form e (by rw [bytes_length]; exact hlen) (by omega)

open Import in
theorem tests : Claim := fun W => by
  refine ⟨fun x s h k b => ⟨fun hk => holds_spec W h k b _ (share_fits_spec W h k hk), fun hk => ?_⟩, ?_⟩
  · refine spec_mono (holds_spec W h k b False ?_) fun r hr => Bool.eq_false_iff.2 fun c => (hr.1 c).1
    rw [(off_family W x k hk).1]
    exact (spec_ok _).2 (by simp)
  intro p terms kems owner setup sk fresh l G e hG k dealer k1 k2 k3 hj plain kind
  obtain ⟨G', all, hc, e1, -, -, -, -, -, h⟩ := completes p terms kems owner setup sk fresh l e
  obtain rfl : G' = G := Except.ok.inj (hc.symm.trans hG)
  obtain ⟨-, fits, -, taken⟩ := h k dealer [] k1 k2 k3 hj plain kind
  refine ⟨_, taken.trans (if_neg List.not_mem_nil), fits, Mldsa.read (stream owner setup G' sk fresh) 0 64, by simp [Mldsa.read], ?_⟩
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
  have same (s : Share) : (admit owner k s).group = s.group ∧ (admit owner k s).me = s.me ∧ (admit owner k s).vectors = s.vectors := ⟨rfl, rfl, rfl⟩
  have parts (H all j) : (share H all j).group = H ∧ (share H all j).me = j := ⟨rfl, rfl⟩
  rw [(same _).1, (same _).2.1, (same _).2.2, (parts ..).1, (parts ..).2]

end Refine.Yedoma.Again
