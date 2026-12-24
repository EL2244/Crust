import Refine.MoulinHelpedSealed.Proof.Plan
import Refine.MoulinHelped.Proof.Task.Share
/-! # A stored share reads as the share -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Refine.Moulin Refine.Helped Aeneas Aeneas.Std.WP moulin_core
open Moulin.Engine (nth)

theorem bytes_slice' {y : Bytes} (h : y.length ≤ Usize.max) : bytes (slice y).val = y := by
  rw [Refine.Helped.slice, Slice.from_val, List.take_of_length_le (by rwa [unbytes_length]), bytes_unbytes]
/-- Words of a width that hold the numbers f 0, …, f (n - 1). -/
def wordsOf (ty : UScalarTy) (n : ℕ) (f : ℕ → ℕ) : List (UScalar ty) := (List.range n).map fun i => ⟨BitVec.ofNat _ (f i)⟩
theorem nats_wordsOf {ty : UScalarTy} {n : ℕ} {f : ℕ → ℕ} (h : ∀ i, f i < 2 ^ ty.numBits) : nats (wordsOf ty n f) = (List.range n).map f := by
  rw [wordsOf, nats, List.map_map]
  exact List.map_congr_left fun i _ => Nat.mod_eq_of_lt (h i)
theorem nats_from {ty : UScalarTy} {n : ℕ} {f : ℕ → ℕ} (h : ∀ i, f i < 2 ^ ty.numBits) (u) :
    nats (alloc.vec.Vec.from (wordsOf ty n f) u).val = (List.range n).map f := by rw [alloc.vec.Vec.from_val]; exact nats_wordsOf h
theorem holdsP_from (n : ℕ) (v : Vals) (u) : HoldsP (alloc.vec.Vec.from (wordsOf .U64 n fun i => (v i).1.val) u).val n v :=
  nats_from (fun _ => (ZMod.val_lt _).trans (by norm_num [Moulin.P, UScalarTy.numBits])) u
theorem holdsQ_from (n : ℕ) (v : Vals) (u) : HoldsQ (alloc.vec.Vec.from (wordsOf .U32 n fun i => (v i).2.val) u).val n v :=
  nats_from (fun _ => (ZMod.val_lt _).trans (by norm_num [q, UScalarTy.numBits])) u
theorem ofFn_getD {y : Bytes} {n : ℕ} (h : y.length = n) : List.ofFn (fun k : Fin n => y.getD k 0) = y :=
  List.ext_getElem (by rw [List.length_ofFn, h]) fun k a b => by rw [List.getElem_ofFn, List.getD_eq_getElem _ _ b]
theorem wordsOf_length {ty : UScalarTy} {n : ℕ} {f : ℕ → ℕ} : (wordsOf ty n f).length = n := by simp [wordsOf]
theorem Suits.sizes {N : Setting G V} (h : Suits N) {i} (hi : i ∈ G.members N.home) :
    (1 ≤ G.f N.home ∧ G.f N.home < G.threshold N.home) ∧ (G.threshold N.home ≤ #(G.members N.home) ∧ 2 * G.f N.home + 1 ≤ #(G.members N.home)) ∧
      #(G.members N.home) ≤ 128 ∧ G.params N.home = .c32 := by
  obtain ⟨a, b, c⟩ := (h.laid.ok.2 N.home).2.2.resolve_left (ne_empty_of_mem hi)
  replace b := max_le_iff.1 b
  refine ⟨a, b, ?_, c⟩
  have m : #(G.members N.home) ∈ (G.members N.home).image G.point := by rw [h.laid.dense]; exact mem_Icc.2 ⟨by omega, le_rfl⟩
  obtain ⟨j, -, e⟩ := mem_image.1 m
  exact e ▸ (h.laid.ok.1 j).2
theorem record_sized (N : Setting G V) (i store key v p) : ((record N i store key v).keys p).length = 64 := by
  simp only [record]
  split
  · simp
  · cases ((G.members N.home).filter (G.point · = p)).min <;> simp [Option.elim]
theorem share_exists (F : Fixed G V) (h : F.Good) {key v} (m : (F.i, key, v) ∈ F.store.1) :
    ∃ s, ShareIs F.X s F.i key F.N.committee (record F.N F.i F.store key v) := by
  have := usize_big
  obtain ⟨cv, hi⟩ := h.own _ m rfl
  have hk : key.committee = F.N.home := h.home _ m
  obtain ⟨s1, s2, s3, s4⟩ := h.suits.sizes hi
  have f := h.suits.formed
  obtain ⟨r, -, hr⟩ := spec_imp_exists (committee_read (Slice.from (unbytes F.N.committee) (by rw [unbytes_length, f.2.1]; omega)))
  obtain ⟨a, c, -, d⟩ := f.head (by omega) (by omega) (by omega)
  simp only [Slice.from_val, bytes_unbytes, a, c, d] at hr
  rw [if_pos ⟨s1.1, s1.2, s2.1, s2.2, s3, f⟩] at hr
  obtain ⟨c, -, h1, h2⟩ := hr
  have hc : CommitteeIs (G := G) c key.committee F.N.committee := by rw [hk]; exact ⟨h1, f, ⟨_, hi⟩, h2, s4⟩
  obtain ⟨mx, -, hm⟩ := spec_imp_exists (Fips.expand_spec (X := F.X.core) (arr 32#usize key.rho) (A := F.X.ora (.a key.rho))
    (by rw [show Rust.fixed 32 (arr 32#usize key.rho).val = key.rho from fixed_arr 32#usize _]; exact F.X.expands _))
  rw [show Rust.fixed 32 (arr 32#usize key.rho).val = key.rho from fixed_arr 32#usize _] at hm
  obtain ⟨k, -, hk'⟩ := spec_imp_exists (Fips.new_spec (T := key.t) hm
    (t := .from (wordsOf .U32 1536 fun i => (ofQ (nth key.t) i).2.val) (by rw [wordsOf_length]; omega))
    (below_holdsQ.2 (holdsQ_from _ _ _)))
  have pt := h.suits.laid.ok.1 F.i
  let keys : Bytes := (List.range #(G.members key.committee)).flatMap fun p => (record F.N F.i F.store key v).keys (p + 1)
  have kl : keys.length = 64 * #(G.members key.committee) := by
    simp only [keys, List.length_flatMap, record_sized, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]; omega
  refine ⟨⟨⟨arr 64#usize fun n => (F.N.name key).getD n 0, c, k⟩, ⟨BitVec.ofNat _ (G.point F.i)⟩,
    alloc.vec.Vec.from (wordsOf .U64 5912 fun i => (v i).1.val) (by rw [wordsOf_length]; omega),
    alloc.vec.Vec.from (wordsOf .U32 2608 fun i => (v i).2.val) (by rw [wordsOf_length]; omega),
    alloc.vec.Vec.from (unbytes keys) (by rw [unbytes_length, kl, hk]; omega)⟩,
    ⟨(bytes_arr64 _).trans ?_, hc, hk'⟩, ⟨rfl, rfl⟩, hk ▸ (mem_filter.1 hi).2, ?_, ?_, ?_, cv, ?_, record_sized _ _ _ _ _⟩
  · exact ofFn_getD (h.suits.named key)
  · exact Nat.mod_eq_of_lt (show G.point F.i < 2 ^ 8 by omega)
  · exact holdsP_from _ _ _
  · exact holdsQ_from _ _ _
  · show bytes (alloc.vec.Vec.from _ _).val = keys
    rw [alloc.vec.Vec.from_val, bytes_unbytes]
theorem loads : Loads := fun G V F h key v m => by
  obtain ⟨s, hs⟩ := share_exists F h m
  obtain ⟨w, -, ew⟩ := spec_imp_exists ((storage F.X h.suits.laid).write s F.i key _ _ hs)
  have l : (storedBytes F.X F.N.committee F.i (record F.N F.i F.store key v)).length ≤ Usize.max := by
    rw [← ew, bytes_length]; exact w.property
  obtain ⟨r, er, -, -, hr⟩ := spec_imp_exists ((storage F.X h.suits.laid).read (slice (storedBytes F.X F.N.committee F.i (record F.N F.i F.store key v))))
  obtain ⟨s', rfl, h'⟩ := hr s F.i key _ _ hs (bytes_slice' l)
  exact ⟨s', er, h'⟩
end Refine.MoulinHelpedSealed
