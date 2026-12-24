import Refine.Digest.Main
import Refine.Registry.Proof.RowsKey
import Refine.Registry.Proof.RowsMatrix

/-! # The rows of one index, from its key's address, stream and matrix -/

noncomputable section
namespace Refine.Registry
open Aeneas Aeneas.Std Aeneas.Std.WP Result aggregate_registry ControlFlow Rust
open Fips204 (real)
open Aggregate.Iop.KeyLists (Addr addr)

theorem number_six (l : List U8) (h : 6 ≤ l.length) :
    Refine.Digest.number (l.take 6) = ∑ b ∈ Finset.range 6, (l[b]!).val * 256 ^ b := by
  match l, h with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest, _ =>
    simp [Refine.Digest.number, Finset.sum_range_succ]
    ring

/-- The stream of the address of a key is the table's. -/
theorem draws_eq (h : Common.Bytes → Fin 64 → Fin 256) (pk : Common.Bytes) (a : Array U8 8#usize)
    (ha : bytes a.val = (real.h pk 64).take 8) (x : Array U8 57936#usize)
    (hx : ∀ i < 57936, byte x.val[i]! = h (Refine.Digest.frame (bytes a.val) (i / 64)) (.ofNat _ i)) :
    Refine.Digest.draws x = table h (addr pk) := by
  have hA : List.ofFn (addr pk) = bytes a.val := by
    rw [ha]
    refine List.ext_getElem (by simp [Fips204.h_length]) fun i h1 h2 => ?_
    have hi : i < 8 := by simpa using h1
    simp only [List.getElem_ofFn, List.getElem_take, addr, Aggregate.Iop.KeyLists.tr, _root_.Aggregate.Built.Hash.shake_eq]
    rw [List.getD_eq_getElem _ _ (by rw [Fips204.h_length]; omega)]
  funext i
  rw [Refine.Digest.draws, table, hA, number_six _ (by simp; omega)]
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb6 : b < 6 := Finset.mem_range.1 hb
  have hi := i.isLt
  rw [← hx (6 * i.val + b) (by omega), List.getElem!_drop]
  rfl

/-- The 37 rows of a key in half 0, with its last row. -/
def KeyRows (pk : Common.Bytes) (last : Row32) (K : List Row32) : Prop :=
  K.length = 37 ∧ K[36]! = last ∧ (∀ c < 36, ∀ u < 256, (K[c]!).val[u]!.val < q0) ∧
    ∀ c < 36, ∀ u < 256, ((K[c]!).val[u]!.val : ZMod q0) = (keyRow pk c u : ZMod q0)
/-- The last row of a key: half a byte of its tr at each of the first 128 places. -/
def TrRow (pk : Common.Bytes) (last : Row32) : Prop :=
  ∀ u < 256, last.val[u]!.val = if u < 128 then ((real.h pk 64)[u / 2]!).val >>> (4 * (u % 2)) % 16 else 0

theorem push_index_spec (h : Common.Bytes → Fin 64 → Fin 256) [X : _root_.aggregate_registry.Ext]
    (hX : ∀ s, X.ext_sha512 s = .ok (arr 64#usize (h (bytes s.val)))) (r : rows.Rows) (key : Array U8 1952#usize)
    (h0 : r.keys.val.length + 37 ≤ Usize.max) (h1 : r.first.val.length + 36 ≤ Usize.max)
    (h2 : r.second.val.length + 36 ≤ Usize.max) :
    rows.push_index r key ⦃ o => (o.1 = true ↔ Whole (table h) (bytes key.val)) ∧ (o.1 = true → ∃ G m last K F S,
      Digest.matrixOf (table h (addr (bytes key.val))) = some G ∧ Refine.Digest.HoldsMatrix m G ∧
      o.2.keys.val = r.keys.val ++ K ∧ o.2.first.val = r.first.val ++ F ∧ o.2.second.val = r.second.val ++ S ∧
      KeyRows (bytes key.val) last K ∧ TrRow (bytes key.val) last ∧ Residues m q0 F ∧ Residues m q1 S) ⦄ := by
  unfold rows.push_index
  have hk : (key.to_slice).val.length = 1952 := by simp
  step as ⟨s, hs⟩
  step with Refine.Digest.address_spec s as ⟨a, ha⟩
  step with Refine.Digest.streams h hX a as ⟨x, hx⟩
  have hsb : bytes s.val = bytes key.val := by rw [hs]; simp
  rw [hsb] at ha
  have hd := draws_eq h (bytes key.val) a ha x hx
  step with Refine.Digest.matrix_of_spec x as ⟨o, ho⟩
  rcases ho with ⟨rfl, hn⟩ | ⟨m, G, rfl, hG, hm⟩
  · refine (WP.spec_ok _).2 ⟨?_, fun c => absurd c (by simp)⟩
    simp only [Bool.false_eq_true, false_iff, Whole, not_and]
    intro c; rw [← hd, hn] at c; simp at c
  · simp only
    step with push_matrix_spec r m h1 h2 as ⟨r2, k2, F, S, e1, e2, p1, p2⟩
    step as ⟨s1, hs1⟩
    step as ⟨s2, hs2⟩
    step as ⟨t, ht⟩
    step with half_bytes_spec t as ⟨last, hlast⟩
    step with push_key_spec r2.keys s1 (by rw [hs1]; simp) last (by rw [k2]; exact h0) as ⟨b, v, hb, K, e3, l3, p3, q3, w3⟩
    have hs1b : bytes s1.val = bytes key.val := by rw [hs1]; simp
    have hs2b : bytes s2.val = bytes key.val := by rw [hs2]; simp
    rw [hs1b] at hb w3
    refine ⟨?_, fun hb' => ⟨G, m, last, K, F, S, by rw [← hd]; exact hG, hm, by rw [e3, k2], e1, e2,
      ⟨l3, p3, q3, w3 hb'⟩, fun u hu => ?_, p1, p2⟩⟩
    · show b = true ↔ _
      rw [hb, Whole, ← hd, hG]; simp
    · rw [hlast u hu]
      split_ifs with c
      · have hl : t.val.length = 64 := by simp
        have e : (real.h (bytes key.val) 64)[u / 2]! = byte (t.val[u / 2]!) := by
          rw [← hs2b, ← ht, getElem!_pos (bytes t.val) (u / 2) (by simp [hl]; omega)]
          simp only [Rust.bytes, List.getElem_map]
          rw [getElem!_pos t.val (u / 2) (by omega)]
        rw [e]
        rfl
      · rfl

/-- The last row of an index with no key. -/
def AbsentRow (last : Row32) : Prop := ∀ u < 256, last.val[u]!.val = if u < 128 then 16 else 0

theorem absent_spec : rows.absent ⦃ o => (o.2 = true ↔ Expands absent) ∧
    (o.2 = true → ∃ last, KeyRows absent last o.1.val ∧ AbsentRow last) ⦄ := by
  unfold rows.absent
  have hlabel : bytes rows.ABSENT.val = "aggregate/absent-key".toList.map fun c => .ofNat _ c.toNat := by
    unfold rows.ABSENT; decide
  step*
  have hkey : bytes (to_slice_mut_back s3).val = absent := by
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by rw [__post, s2_post, Array.repeat_val, List.length_replicate]),
      __post1, Refine.Mldsa.read_h, s2_post, s_post, Array.repeat_val, List.length_replicate, Array.val_to_slice, hlabel,
      List.nil_append]
    rfl
  step with absent_loop_spec as ⟨last, hlast⟩
  step as ⟨s4, hs4⟩
  step with push_key_spec (alloc.vec.Vec.new _) s4 (by rw [hs4]; simp) last (by simp; scalar_tac) as
    ⟨whole, out, hw, K, e, l, p, q, w⟩
  have hb : bytes s4.val = absent := by rw [hs4, ← hkey]; simp
  rw [hb] at hw w
  have he : out.val = K := by rw [e]; simp
  refine ⟨hw, fun hw' => ⟨last, ?_, hlast⟩⟩
  unfold KeyRows
  rw [he]
  exact ⟨l, p, q, w hw'⟩

end Refine.Registry
