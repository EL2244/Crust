import Refine.NunatakCores.Statement.Again
import Refine.NunatakCores.Proof.Import.Take
/-! # The claim on a holder's test of a string that comes again -/
namespace Refine.NunatakCores.Again
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Proof Keys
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

theorem holds_spec (W : Words64) {sh : key.Share} (h : FitShare sh) (k : seed_engine.keys.Keys) (b : Slice U8) (P : Prop)
    (fits : key.Share.fits sh k ⦃ r => (r = true ↔ P) ⦄) : nunatak_cores.import.holds.holds sh k b ⦃ r => (r = true ↔
      P ∧ ∃ id : Bytes, id.length = 64 ∧ bytes b.val = sentString sh id) ⦄ := by
  have um := umax W
  have := vectorBytes_le h.group.row
  have := (sizes h.group.row).2.1
  have := h.me
  have lg := groupBytes_length h.group
  have lA : (groupBytes sh.group ++ le 1 sh.me.val).length = 4581 := by simp [lg]
  obtain ⟨n, en, hn⟩ := spec_imp_exists group_bytes_spec
  unfold nunatak_cores.import.holds.holds
  step with whole_spec "nunatak-cores/string" (by constructor <;> decide) b as ⟨o, ho⟩
  rcases o with _ | len
  · exact (spec_ok _).2 ⟨nofun, fun ⟨_, _, _, e⟩ => absurd ⟨_, e⟩ ho⟩
  obtain ⟨hlen, e⟩ := ho
  simp only [en, bind_tc_ok]
  obtain ⟨i1, ei, e1⟩ := spec_imp_exists (show n + 65#usize ⦃ r => r.val = 4645 ⦄ by step as ⟨r, hr⟩; omega)
  simp only [ei, bind_tc_ok]
  split
  · refine (spec_ok _).2 ⟨nofun, fun ⟨_, y, ly, c⟩ => ?_⟩
    have := congrArg List.length c
    rw [sentString, dealtString, ended_length, List.length_append, List.length_append, lA, ly, bytes_length] at this
    have : len.val < i1.val := ‹len < i1›
    omega
  have hl : 4645 ≤ len.val := by have : ¬ len.val < i1.val := ‹¬ len < i1›; omega
  step with vector_bytes_spec W _ h.group.row as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    bind_tc_ok, uncurry_apply_pair, lift]
  step with group_encode_spec W _ h.group as ⟨v2, h2⟩
  have l2 : v2.val.length = 4580 := by rw [← bytes_length, h2, lg]
  step with extend_spec (alloc.vec.Vec.with_capacity _ i5) v2.deref (by simp [l2]; omega) as ⟨v3, h3⟩
  have l3 : v3.val.length = 4580 := by simp [h3, l2]
  step with alloc.vec.Vec.push_spec v3 _ (by omega) as ⟨v5, h5⟩
  have l5 : v5.val.length = 4581 := by simp [h5, l3]
  step as ⟨i8, e8⟩
  step as ⟨s1, hs1, l1⟩
  have l1 : s1.val.length = 64 := by rw [hs1, List.slice, List.length_take, List.length_drop]; omega
  step with extend_spec v5 s1 (by rw [l5, l1]; omega) as ⟨v7, h7⟩
  have e7 : bytes v7.val = groupBytes sh.group ++ le 1 sh.me.val ++ ((bytes b.val).drop 4581).take 64 := by
    rw [h7, h5, h3, ← h2, hs1, show i8.val = 4581 by omega, show i1.val = 4645 by omega, List.slice, push_byte _ (by omega)]
    simp only [bytes_append, with_capacity_val, deref_val, List.nil_append, bytes_cons, bytes_nil, bytes_take, bytes_drop]
  have l7 : v7.val.length = 4645 := by simp [h7, l5, l1]
  step with put_vectors_spec W sh v7 h (by omega) as ⟨v9, h9⟩
  step with fits as ⟨f, hf⟩
  split
  swap
  · exact (spec_ok _).2 ⟨nofun, fun a => absurd (hf.2 a.1) ‹_›⟩
  step as ⟨s3, hs3, _⟩
  have e3 : bytes s3.val = (bytes b.val).take len.val := by rw [hs3, ← bytes_take]; simp [List.slice]
  step as ⟨r, hr⟩
  rw [hr, ← bytes_inj, deref_val, h9, e7, e3, and_iff_right (hf.1 ‹_›), ← lA]
  exact form e (by rw [bytes_length]; exact hlen) (by omega)

theorem tests : Claim := fun W => by
  have main {sh} (h : FitShare sh) k b (hk : Either k) := holds_spec W h k b _ (share_fits_spec W sh k h hk)
  refine ⟨fun sh h k b => ⟨main h k b, fun hk => ?_⟩, fun p owner held k o h pk b fresh sh hk few e => ?_⟩
  · obtain ⟨r, er, hr⟩ := spec_imp_exists (holds_spec W h k b False (by rw [(off_family sh k hk).1]; exact (spec_ok _).2 (by simp)))
    rw [er, Bool.eq_false_iff.2 fun c => (hr.1 c).1]
  have t := takesString_holds W p owner held k o h pk b fresh (.inl hk) few
  dsimp only at t
  rw [e, spec_ok] at t
  split at t
  · cases t
  rename_i whole
  obtain ⟨⟨fit, -, -, long, body⟩, -, -, -, -, admitted, -⟩ := t
  obtain ⟨r, er, hr⟩ := spec_imp_exists (main fit k b hk)
  rw [er, hr.2 ⟨admitted, ((bodyOf (bytes b.val)).drop 4581).take 64, by rw [List.length_take, List.length_drop]; omega, by rw [sentString, ← body]; exact not_not.1 whole⟩]

end Refine.NunatakCores.Again
