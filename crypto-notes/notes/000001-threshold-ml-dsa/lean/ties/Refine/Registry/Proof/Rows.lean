import Refine.Registry.Proof.CodePowers
import Refine.Registry.Proof.RowsIndex
open Aggregate.Iop.Mod Aggregate.Iop.RingPair Rust

/-! # The rows -/

noncomputable section
namespace Refine.Registry
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset aggregate_registry Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Mod Aggregate.Iop.Mod.Fidelity.End Rust
open Aggregate.Iop.Inner (prime gen regPoint powExp np)
open Aggregate Aggregate.Built

/-- The three lists hold the rows R of all indices below size. -/
structure HoldsRows (size : ℕ) (r : rows.Rows) (R : ℕ → ℕ → ℕ → ℕ → ℤ) : Prop where
  lengths : r.keys.val.length = size * 37 ∧ r.first.val.length = size * 36 ∧ r.second.val.length = size * 36
  keys : ∀ i < size, ∀ c < 37, ∀ u < 256, (r.keys.val[i * 37 + c]!.val[u]!.val : ZMod (prime 0)) = R 0 i c u
  first : ∀ i < size, ∀ c < 36, ∀ u < 256, (r.first.val[i * 36 + c]!.val[u]!.val : ZMod (prime 0)) = R 0 i (37 + c) u
  second : ∀ i < size, ∀ c < 36, ∀ u < 256, (r.second.val[i * 36 + c]!.val[u]!.val : ZMod (prime 1)) = R 1 i (37 + c) u

/-! ## The model's rows of one index -/

section Model
variable {h : Common.Bytes → Fin 64 → Fin 256} {l : List Common.Bytes} {S : Shard}

/-- The key at an index, or the absent key past the list. -/
def keyAt (l : List Common.Bytes) (i : ℕ) : Common.Bytes := if i < l.length then l.getD i [] else absent

theorem rows_key (hS : Holds (table h) l S) (i c u : ℕ) (hc : c < 36) :
    rowsOf _root_.Aggregate.Built.expand S 0 i c u = keyRow (keyAt l i) c u := by
  have hpk : (if i < S.nKeys then S.pk i else S.absent) = keyAt l i := by
    rw [keyAt, hS.count, hS.absent]
    split_ifs with a
    · exact hS.key i a
    · rfl
  simp only [rowsOf, if_neg (show ¬ 37 ≤ c by omega), keyRow, Built.rowsOf]
  rw [hpk]
  simp [if_neg (show ¬ 53 ≤ c by omega), if_neg (show c ≠ 36 by omega)]

theorem rows_tr (hS : Holds (table h) l S) (i u : ℕ) :
    rowsOf _root_.Aggregate.Built.expand S 0 i 36 u = if u < 128 then
      if i < l.length then ((((Fips204.real.h (l.getD i []) 64)[u / 2]!).val >>> (4 * (u % 2)) % 16 : ℕ) : ℤ) else 16 else 0 := by
  simp only [rowsOf, if_neg (show ¬ 37 ≤ 36 by omega), Built.rowsOf]
  simp only [show ¬ 53 ≤ 36 by omega, if_false, ne_eq, not_true_eq_false, if_true,
    Decode.rowTR, hS.count]
  split_ifs with a b
  · rw [hS.key i b, _root_.Aggregate.Built.Hash.shake_eq, List.getD_eq_getElem?_getD,
      getElem!_def]
    rfl
  · rfl
  · rfl

theorem entry_residues {m : aggregate_digest.matrix.KeyMatrix} {G : Digest.KeyMatrix} (hm : Refine.Digest.HoldsMatrix m G)
    (j u : ℕ) (hj : j < 36) (hu : u < 256) :
    entry Mod.pinned (residues G) (j / 2) (j % 2) u = (((m.entries.val[j]!).val[u]!).val : ℤ) := by
  have one : ∀ (t : Digest.Row) (c : Fin 2), 2 * t.number + c.val = j →
      (Fin.ofNat P (G t c ⟨u, hu⟩).val).val = ((m.entries.val[j]!).val[u]!).val := by
    intro t c e
    obtain ⟨r, p⟩ := hm t c
    rw [e] at r p
    have lt : ((m.entries.val[j]!).val[u]!).val < Digest.P := by
      have hl : u < (m.entries.val[j]!).val.length := by
        rw [(m.entries.val[j]!).property]; exact hu
      rw [getElem!_pos (m.entries.val[j]!).val u hl]
      exact r _ (List.getElem_mem _)
    have hP : P = Digest.P := rfl
    rw [← p, Refine.Digest.poly, Digest.Poly.of_apply, ZMod.val_natCast, Nat.mod_eq_of_lt lt, Fin.val_ofNat,
      Nat.mod_eq_of_lt (hP ▸ lt)]
  have c2 : j % 2 < 2 := Nat.mod_lt _ (by norm_num)
  unfold Mod.entry
  split_ifs with a
  · have a' : j / 2 < 16 := a
    rw [grid, dif_pos ⟨a, c2⟩, int, dif_pos hu]
    exact congrArg Nat.cast (one (.inl ⟨j / 2, a'⟩) ⟨j % 2, c2⟩ (by simp [Digest.Row.number]; omega))
  · have a' : ¬ j / 2 < 16 := a
    have b : j / 2 - 16 < 2 := by omega
    rw [grid, dif_pos ⟨b, c2⟩, int, dif_pos hu]
    exact congrArg Nat.cast (one (.inr ⟨j / 2 - 16, b⟩) ⟨j % 2, c2⟩ (by simp [Digest.Row.number]; omega))

theorem entry_zero (t c u : ℕ) : entry Mod.pinned (residues 0) t c u = 0 := by
  have z (a : Elt) (h : ∀ x, (a x).val = 0) : int a u = 0 := by
    unfold int
    split_ifs
    · rw [h]; rfl
    · rfl
  unfold Mod.entry
  split_ifs <;> rw [grid] <;> split_ifs <;> first | exact z _ fun _ => rfl | rfl

theorem key_rows (hS : Holds (table h) l S) (i : ℕ) {last : Row32} {K : List Row32} (hK : KeyRows (keyAt l i) last K)
    (hl : ∀ u < 256, (last.val[u]!.val : ℤ) = rowsOf expand S 0 i 36 u) :
    ∀ c < 37, ∀ u < 256, ((K[c]!).val[u]!.val : ZMod (prime 0)) = rowsOf expand S 0 i c u := by
  intro c hc u hu
  by_cases e : c = 36
  · subst e
    rw [hK.2.1, ← hl u hu, Int.cast_natCast]
  · rw [rows_key hS i c u (by omega)]
    exact hK.2.2.2 c (by omega) u hu

theorem matrix_rows (π : Fin 2) (i : ℕ) {m : aggregate_digest.matrix.KeyMatrix} {G : Digest.KeyMatrix}
    (hm : Refine.Digest.HoldsMatrix m G) (hG : S.M i = entry Mod.pinned (residues G)) {L : List Row32}
    (hL : Residues m (prime π) L) :
    ∀ c < 36, ∀ u < 256, ((L[c]!).val[u]!.val : ZMod (prime π)) = rowsOf expand S π i (37 + c) u := by
  intro c hc u hu
  have hq : Decode.qHalf π = ((prime π : ℕ) : ℤ) := by fin_cases π <;> rfl
  simp only [rowsOf, if_pos (show 37 ≤ 37 + c by omega), Nat.add_sub_cancel_left]
  rw [hG, entry_residues hm c u hc hu, hq, ZMod.intCast_mod, Int.cast_natCast, hL.2 c hc u hu, ZMod.natCast_mod]

end Model

theorem get_push {α : Type} [Inhabited α] {a b : List α} {k n i c : ℕ} (ha : a.length = k * n) (hc : c < n)
    (hb : b.length = n) (hi : i < k + 1) : (a ++ b)[i * n + c]! = if i < k then a[i * n + c]! else b[c]! := by
  split_ifs with h
  · have : i * n + c < k * n := by nlinarith
    rw [getElem!_pos _ _ (by rw [List.length_append]; omega), List.getElem_append_left (by omega),
      getElem!_pos a _ (by omega)]
  · obtain rfl : i = k := by omega
    rw [getElem!_pos _ _ (by rw [List.length_append]; omega), List.getElem_append_right (by omega),
      getElem!_pos b c (by omega)]
    simp only [ha, Nat.add_sub_cancel_left]

theorem HoldsRows.push {k : ℕ} {r r' : rows.Rows} {R : ℕ → ℕ → ℕ → ℕ → ℤ} {K F S : List Row32} (h : HoldsRows k r R)
    (e1 : r'.keys.val = r.keys.val ++ K) (e2 : r'.first.val = r.first.val ++ F) (e3 : r'.second.val = r.second.val ++ S)
    (lK : K.length = 37) (lF : F.length = 36) (lS : S.length = 36)
    (pK : ∀ c < 37, ∀ u < 256, ((K[c]!).val[u]!.val : ZMod (prime 0)) = R 0 k c u)
    (pF : ∀ c < 36, ∀ u < 256, ((F[c]!).val[u]!.val : ZMod (prime 0)) = R 0 k (37 + c) u)
    (pS : ∀ c < 36, ∀ u < 256, ((S[c]!).val[u]!.val : ZMod (prime 1)) = R 1 k (37 + c) u) : HoldsRows (k + 1) r' R := by
  obtain ⟨⟨l1, l2, l3⟩, p1, p2, p3⟩ := h
  refine ⟨⟨by rw [e1, List.length_append, l1, lK]; ring, by rw [e2, List.length_append, l2, lF]; ring,
    by rw [e3, List.length_append, l3, lS]; ring⟩, fun i hi c hc u hu => ?_, fun i hi c hc u hu => ?_,
    fun i hi c hc u hu => ?_⟩
  · rw [e1, get_push l1 hc lK hi]
    split_ifs with a
    · exact p1 i a c hc u hu
    · obtain rfl : i = k := by omega
      exact pK c hc u hu
  · rw [e2, get_push l2 hc lF hi]
    split_ifs with a
    · exact p2 i a c hc u hu
    · obtain rfl : i = k := by omega
      exact pF c hc u hu
  · rw [e3, get_push l3 hc lS hi]
    split_ifs with a
    · exact p3 i a c hc u hu
    · obtain rfl : i = k := by omega
      exact pS c hc u hu

/-- The indices past the list take the absent key and the zero matrix. -/
theorem fill_spec {h : Common.Bytes → Fin 64 → Fin 256} {l : List Common.Bytes} {S : Shard} (hS : Holds (table h) l S)
    (a size : Usize) (ha : a.val = l.length) (hle : a.val ≤ size.val) (hs : size.val ≤ 2 ^ 12) (r : rows.Rows)
    (hr : HoldsRows a.val r (rowsOf expand S)) (empty : alloc.vec.Vec Row32) {last : Row32}
    (he : KeyRows absent last empty.val) (hl : AbsentRow last) (zero : aggregate_digest.matrix.KeyMatrix)
    (hz : Refine.Digest.HoldsMatrix zero 0) :
    rows.rows_loop0_loop0 ⟨a, size⟩ r empty zero ⦃ v => HoldsRows size.val v (rowsOf expand S) ⦄ := by
  unfold rows.rows_loop0_loop0
  refine Base.range_loop _ size (fun k (v : rows.Rows) => l.length ≤ k ∧ HoldsRows k v (rowsOf expand S)) _ ?_ ?_ a _
    hle ⟨ha.ge, hr⟩
  · intro k it it' s hk ⟨hk', hI⟩ hx
    simp only [rows.rows_loop0_loop0.body, hx, bind_tc_ok]
    obtain ⟨l1, l2, l3⟩ := hI.lengths
    have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    step with push_matrix_spec s zero (by omega) (by omega) as ⟨r2, k2, F, T, e1, e2, p1, p2⟩
    have l37 : empty.val.length = 37 := he.1
    have hc : ∀ x ∈ (alloc.vec.Vec.deref empty).val,
        (core.clone.CloneArray 256#usize core.clone.CloneU32).clone x = ok x := fun x _ => by
      obtain ⟨y, e, hy⟩ := WP.spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 x (fun _ _ => rfl))
      rw [← hy] at e
      exact e
    step with Base.extend_spec _ r2.keys (alloc.vec.Vec.deref empty) hc (by
      simp only [alloc.vec.Vec.length, Slice.length, Base.deref_val, k2]; omega) as ⟨v, hv⟩
    rw [Base.deref_val, k2] at hv
    have key : keyAt l k.val = absent := if_neg (by omega)
    have zm : S.M k.val = entry Mod.pinned (residues 0) := by
      rw [hS.matrix, if_neg (by omega)]
      funext t c u
      exact (entry_zero t c u).symm
    refine ⟨_, rfl, by omega, hI.push (K := empty.val) hv e1 e2 l37 p1.1 p2.1
      (key_rows hS _ (key ▸ he) fun u hu => ?_) (matrix_rows 0 _ hz zm p1) (matrix_rows 1 _ hz zm p2)⟩
    rw [rows_tr hS, hl u hu, if_neg (show ¬ k.val < l.length by omega)]
    split_ifs <;> rfl
  · intro it it' s hI hx
    simp only [rows.rows_loop0_loop0.body, hx, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hI.2⟩

theorem rows_spec (h : Common.Bytes → Fin 64 → Fin 256) [X : _root_.aggregate_registry.Ext]
    (hX : ∀ s, X.ext_sha512 s = .ok (arr 64#usize (h (_root_.Rust.bytes s.val)))) (keys : Slice (Array U8 1952#usize)) (size : Usize)
    (hk : keys.length ≤ size.val) (hs : size.val ≤ 2 ^ 12) (S : Shard) (hS : Holds (table h) (keys.val.map (_root_.Rust.bytes ·.val)) S) :
    let l := keys.val.map (_root_.Rust.bytes ·.val)
    rows.rows keys size ⦃ r => match r with
      | .Ok v => (∀ pk ∈ l, Whole (table h) pk) ∧ Expands absent ∧ HoldsRows size.val v (rowsOf expand S)
      | .Err i => (∀ j < i.val, Whole (table h) (l.getD j [])) ∧
          if i.val < l.length then ¬ Whole (table h) (l.getD i.val []) else i.val = l.length ∧ ¬ Expands absent ⦄ := by
  intro l
  have ll : l.length = keys.val.length := List.length_map _
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hk' : keys.val.length ≤ size.val := hk
  have hlen : (Slice.len keys).val = l.length := ll.symm
  unfold rows.rows rows.rows_loop0
  refine span_loop stepsSize _ (fun k (v : rows.Rows) => (∀ j < k, Whole (table h) (l.getD j [])) ∧
    HoldsRows k v (rowsOf expand S)) _ 0#usize (Slice.len keys) _
    ⟨fun j c => absurd c (Nat.not_lt_zero j), ⟨rfl, rfl, rfl⟩, fun i c => absurd c (Nat.not_lt_zero i),
      fun i c => absurd c (Nat.not_lt_zero i), fun i c => absurd c (Nat.not_lt_zero i)⟩ ?_ ?_
  · intro i it it' s _ hi hx ⟨hw, hI⟩
    simp only [rows.rows_loop0.body, hx, bind_tc_ok]
    obtain ⟨l1, l2, l3⟩ := hI.lengths
    rw [hlen] at hi
    step as ⟨a, ha⟩
    have key : l.getD i.val [] = _root_.Rust.bytes a.val := by
      rw [List.getD_eq_getElem _ _ hi, List.getElem_map, ha]
    have at_i : keyAt l i.val = _root_.Rust.bytes a.val := (if_pos hi).trans key
    refine spec_bind (push_index_spec h hX s a (by omega) (by omega) (by omega)) ?_
    rintro ⟨b, r2⟩ ⟨hb, hp⟩
    dsimp only at hb hp
    cases b with
    | false =>
      refine (spec_ok _).2 (.inr ⟨_, rfl, hw, ?_⟩)
      rw [if_pos hi, key, ← hb]
      simp
    | true =>
      obtain ⟨G, m, last, K, F, T, hG, hm, e0, e1, e2, pK, pT, pF, pS⟩ := hp rfl
      have zm : S.M i.val = entry Mod.pinned (residues G) := by
        rw [hS.matrix, if_pos hi, key, matrices, hG]
        rfl
      refine (spec_ok _).2 (.inl ⟨_, rfl, fun j hj => ?_, hI.push e0 e1 e2 pK.1 pF.1 pS.1
        (key_rows hS _ (at_i ▸ pK) fun u hu => ?_) (matrix_rows 0 _ hm zm pF) (matrix_rows 1 _ hm zm pS)⟩)
      · by_cases e : j = i.val
        · rw [e, key]; exact hb.1 rfl
        · exact hw j (by omega)
      · rw [rows_tr hS, pT u hu, if_pos hi, key]
        split_ifs <;> rfl
  · intro it it' s hx ⟨hw, hI⟩
    rw [show max (0#usize).val (Slice.len keys).val = (Slice.len keys).val from max_eq_right (Nat.zero_le _)] at hw hI
    simp only [rows.rows_loop0.body, hx, bind_tc_ok]
    refine spec_bind absent_spec ?_
    rintro ⟨empty, whole⟩ ⟨hb, hp⟩
    dsimp only at hb hp
    cases whole with
    | false =>
      refine (spec_ok _).2 ⟨_, rfl, hw, ?_⟩
      rw [if_neg (by omega), ← hb]
      exact ⟨hlen, by simp⟩
    | true =>
      obtain ⟨last, he, hl⟩ := hp rfl
      refine spec_bind Refine.Digest.matrix_zero_spec fun zero hz => ?_
      refine spec_bind (fill_spec hS (Slice.len keys) size hlen (by omega) hs s hI empty he hl zero hz) fun v hv => ?_
      refine (spec_ok _).2 ⟨_, rfl, fun pk hpk => ?_, hb.1 rfl, hv⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpk
      rw [← List.getD_eq_getElem _ [] hj]
      exact hw j (by omega)

end Refine.Registry
