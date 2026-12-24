import Refine.NunatakCores.Statement.Handed
import Refine.NunatakCores.Proof.Import.Take
/-! # The claim on the digest beside a report -/
namespace Refine.NunatakCores.Handed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Proof Keys
open Common (Bytes)

theorem of_spec (kid : Slice U8) (j : U8) (v : Slice U8) : nunatak_cores.import.handed.of kid j v ⦃ r =>
    bytes r.val.val = digest "nunatak-cores/handed" (bytes kid.val ++ le 1 j.val ++ bytes v.val) ⦄ := by
  unfold nunatak_cores.import.handed.of
  step as ⟨s, hs⟩
  step as ⟨l, hl⟩
  step with digest_spec "nunatak-cores/handed" l (by constructor <;> decide) as ⟨a, ha⟩
  step as ⟨r, hr⟩
  rw [hr, ha, hl, le_one, hs]
  simp [SeedEngine.joined, parts, bytes]

theorem handed_spec (W : Words64) {sh} (h : FitShare sh) : nunatak_cores.import.handed.handed sh ⦃ r => bytes r.val.val = of sh ⦄ := by
  have um := umax W
  have := vectorBytes_le h.group.row
  have lt : sh.me.val < 256 := by have := (sizes h.group.row).2.1; have := h.me; omega
  unfold nunatak_cores.import.handed.handed
  step with vector_bytes_spec W _ h.group.row as ⟨i, _⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    bind_tc_ok, uncurry_apply_pair, lift]
  step with put_vectors_spec W sh (alloc.vec.Vec.with_capacity _ i) h (by simp) as ⟨v, hv⟩
  refine spec_mono (of_spec _ _ _) fun r hr => ?_
  rw [hr, deref_val, hv, UScalar.cast_val_eq, Nat.mod_eq_of_lt (show sh.me.val < 2 ^ UScalarTy.U8.numBits from lt), of]
  simp

theorem parts_of {b : Bytes} {n : ℕ} (e : b = ended "nunatak-cores/string" (b.take n)) (hn : n + 64 = b.length) (hl : 4645 ≤ n) (j : ℕ) (d : Bytes) :
    Matched b j d ↔ b[4580]!.val = j ∧ digest "nunatak-cores/handed" ((b.drop 68).take 64 ++ le 1 b[4580]!.val ++ (b.take n).drop 4645) = d := by
  have one (x : Fin 256) : le 1 x.val = [x] := by simp [le, Fin.ofNat, Nat.mod_eq_of_lt x.isLt]
  constructor
  · rintro ⟨g, y, v, lg, ly, lj, eb, rfl⟩
    have en : n = (g ++ le 1 j ++ y ++ v).length := by have := congrArg List.length eb; rw [ended_length] at this; omega
    have l2 : (g ++ le 1 j ++ y).length = 4645 := by simp [lg, ly]
    have ej : b[4580]!.val = j := by
      rw [eb, ended, List.append_assoc, List.append_assoc, List.append_assoc, List.getElem!_append_right _ _ _ lg.le, lg, Nat.sub_self]
      simp [le_succ, Fin.ofNat]; omega
    have e1 : (b.drop 68).take 64 = (g.drop 68).take 64 := by
      rw [eb, ended, List.append_assoc, List.append_assoc, List.append_assoc, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp; omega)]
    have e2 : (b.take n).drop 4645 = v := by rw [en, eb, ended_take, List.drop_left' l2]
    exact ⟨ej, by rw [ej, e1, e2]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨b.take 4580, (b.drop 4581).take 64, (b.take n).drop 4645, by simp; omega, by simp; omega, b[4580]!.isLt, ?_, ?_⟩
    · refine e.trans (congrArg _ ?_)
      rw [one, getElem!_pos b 4580 (by omega), List.take_append_getElem, show (b.drop 4581).take 64 = (b.take 4645).drop 4581 by rw [List.drop_take],
        show b.take 4581 = (b.take 4645).take 4581 by rw [List.take_take]; rfl, List.take_append_drop,
        show b.take 4645 = (b.take n).take 4645 by rw [List.take_take, min_eq_left hl], List.take_append_drop]
    · rw [show ((b.take 4580).drop 68).take 64 = (b.drop 68).take 64 by rw [List.drop_take, List.take_take]; rfl]

theorem matched_spec (b : Slice U8) (j : Usize) (d : Slice U8) :
    nunatak_cores.import.handed.matched b j d ⦃ r => (r = true ↔ Matched (bytes b.val) j.val (bytes d.val)) ⦄ := by
  obtain ⟨n, en, hn⟩ := spec_imp_exists group_bytes_spec
  unfold nunatak_cores.import.handed.matched
  step with whole_spec "nunatak-cores/string" (by constructor <;> decide) b as ⟨o, ho⟩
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
  have hl : 4645 ≤ len.val := by have : ¬ len.val < i1.val := ‹¬ len < i1›; omega
  rw [parts_of e (by rw [bytes_length]; exact hlen) hl]
  step as ⟨y, hy⟩
  have hy : ((bytes b.val)[4580]!).val = y.val := by
    rw [getElem!_pos _ _ (by simp; omega), hy]; simp [hn, bytes]
  step as ⟨s, hs, _⟩
  step as ⟨i5, e5⟩
  step as ⟨s1, hs1, _⟩
  step with of_spec s y s1 as ⟨own, ho⟩
  have es : bytes s.val = ((bytes b.val).drop 68).take 64 := by rw [hs, List.slice, bytes_take, bytes_drop]
  have e1 : bytes s1.val = ((bytes b.val).take len.val).drop 4645 := by
    rw [hs1, List.slice, bytes_take, bytes_drop, show i5.val = 4645 by omega, List.drop_take]
  rw [es, e1] at ho
  rw [hy, ← ho]
  step as ⟨i6, e6⟩
  have e6 : i6.val = y.val := by rw [e6, U8.cast_Usize_val_eq]
  split
  swap
  · exact (spec_ok _).2 ⟨nofun, fun a => absurd (UScalar.eq_of_val_eq (e6.trans a.1)) ‹_›⟩
  step as ⟨a, ha⟩
  simp only [full_slice, bind_tc_ok]
  step as ⟨r, hr⟩
  rw [hr, to_slice_val, ha, bytes_inj, and_iff_right (by rw [← e6, ‹i6 = j›])]

theorem tests : Claim := fun W => by
  refine ⟨fun _ h => handed_spec W h, matched_spec, fun sh id h l => ?_⟩
  have lt : sh.me.val < 256 := by have := (sizes h.group.row).2.1; have := h.me; omega
  refine ⟨groupBytes sh.group, id, vectors sh, groupBytes_length h.group, l, lt, rfl, ?_⟩
  have ek : ((groupBytes sh.group).drop 68).take 64 = bytes sh.group.kid.val := by
    rw [groupBytes, groupWith, List.append_assoc _ (rho _), List.append_assoc _ (bytes sh.group.kid.val),
      List.drop_left' (by simp [profileBytes_length]), List.take_left' (by simp)]
  rw [ek, of]

end Refine.NunatakCores.Handed
