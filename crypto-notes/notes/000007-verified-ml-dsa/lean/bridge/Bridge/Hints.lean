import Bridge.Pack
/-! The encodings of hints and signatures. -/
namespace Bridge
open MlDsa PQ.Spec Sig

def row (h : Nat → Bool) : Dsa.Poly := Dsa.poly fun j => if h j then 1 else 0

theorem count_row (h : Nat → Bool) : (row h).toList.count 1 = (Encode.ones h).length := by
  rw [toList_eq, List.count_eq_countP, List.countP_map, Encode.ones, ← List.countP_eq_length_filter]
  refine List.countP_congr fun j hj => ?_
  simp only [Function.comp, row, at_poly _ (List.mem_range.1 hj)]
  cases h j <;> simp

theorem weight_eq (h : Nat → Nat → Bool) : Encode.weight h = Dsa.ones (hints h) := by
  have : ∀ n, Encode.weightTo h n = Dsa.ones ((List.range n).map fun i => row (h i)) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [Encode.weightTo, ih, Dsa.ones, List.range_succ, ← count_row]
  exact (Encode.weight_to h).trans (this P.k)

theorem set_nat (y : List Byte) (i : Nat) {j : Nat} (hj : j < 256) : (nat y).set i j = nat (y.set i (.ofNat 8 j)) := by
  rw [nat, nat, List.map_set, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]

theorem packRow_eq (h : Nat → Bool) (s : List Byte × Nat) : Encode.packRow h (s.map nat id) =
    ((List.range 256).foldl (init := s) fun (y, index) j =>
      if (row h).at j ≠ 0 then (y.set index (.ofNat 8 j), index + 1) else (y, index)).map nat id := by
  unfold Encode.packRow
  have : ∀ j ∈ List.range 256, j < 256 := fun j => List.mem_range.1
  generalize List.range 256 = l at *
  induction l generalizing s with
  | nil => rfl
  | cons j l ih =>
    have hj := this j List.mem_cons_self
    rw [List.foldl_cons, List.foldl_cons, ← ih _ fun i hi => this i (List.mem_cons_of_mem _ hi), row, at_poly _ hj]
    cases h j <;> simp [Prod.map, set_nat _ _ hj]

theorem packRows_index (h : Nat → Nat → Bool) : ∀ n, (Encode.packRows h n).2 = Encode.weightTo h n
  | 0 => rfl
  | n + 1 => by
    have := Encode.fold_eq (h n) (List.range 256) (Encode.packRows h n).1 (Encode.packRows h n).2
    exact (congrArg Prod.snd this).trans (by rw [packRows_index h n]; rfl)

theorem getD_hints (h : Nat → Nat → Bool) {i : Nat} (hi : i < P.k) : (hints h).getD i 0 = row (h i) := by simp [hints, hi, row]

theorem hintBitPack_eq {h : Nat → Nat → Bool} (hw : Encode.weight h ≤ P.ω) :
    Encode.hintBitPack h = nat (Dsa.hintBitPack P (hints h)) := by
  have : ∀ n ≤ P.k, Encode.packRows h n = ((List.range n).foldl (init := (List.replicate (P.ω + P.k) (0 : Byte), 0)) fun (y, index) i =>
      let (y, index) := (List.range 256).foldl (init := (y, index)) fun (y, index) j =>
        if ((hints h).getD i 0).at j ≠ 0 then (y.set index (.ofNat 8 j), index + 1) else (y, index)
      (y.set (P.ω + i) (.ofNat 8 index), index)).map nat id := fun n hn => by
    induction n with
    | zero => rfl
    | succ n ih =>
      have w : (Encode.packRow (h n) (Encode.packRows h n)).2 < 256 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (packRows_index h (n + 1) ▸ Encode.weightTo_mono h hn) (Encode.weight_to h ▸ hw)) (by decide)
      show ((Encode.packRow (h n) (Encode.packRows h n)).1.set (P.ω + n) (Encode.packRow (h n) (Encode.packRows h n)).2,
        (Encode.packRow (h n) (Encode.packRows h n)).2) = _
      rw [ih (by omega), packRow_eq] at w ⊢
      rw [List.range_succ (n := n), List.foldl_append, List.foldl_cons, List.foldl_nil, getD_hints h hn]
      generalize List.foldl _ _ (List.range n) = s at w ⊢
      obtain ⟨y, i⟩ := s
      dsimp only at w ⊢
      generalize List.foldl _ _ (List.range 256) = s at w ⊢
      exact Prod.ext (set_nat _ _ w) rfl
  rw [show Encode.hintBitPack h = (Encode.packRows h P.k).1 from rfl, this P.k (Nat.le_refl _), Prod.map_fst, Dsa.hintBitPack]

theorem unpackLoop_eq (y : List Byte) (first : Nat) : ∀ n idx h,
    ((List.range' idx n).foldlM (init := row h) fun hi index =>
      if index > first ∧ (y.getD (index - 1) 0).toNat ≥ (y.getD index 0).toNat then none else some (hi.put (y.getD index 0).toNat 1)) =
    (Encode.unpackLoop (nat y) first n idx h).map row
  | 0, _, _ => rfl
  | n + 1, idx, h => by
    simp only [List.range'_succ, List.foldlM_cons, Encode.unpackLoop, Encode.byte, getD_nat]
    split
    · rfl
    · rw [← unpackLoop_eq y first n]
      refine congrArg (List.foldlM _ · _) (poly_ext fun j hj => ?_)
      rw [at_put _ (y.getD idx 0).isLt, row, row, at_poly _ hj, at_poly _ hj]
      split <;> rfl

theorem row_false : row (fun _ => false) = 0 := poly_ext fun j hj => by rw [row, at_poly _ hj, at_zero]; rfl

theorem unpackRows_succ (y : Bytes) (i : Nat) : Encode.unpackRows y (i + 1) = (Encode.unpackRows y i).bind fun s =>
    if Encode.byte y (P.ω + i) < s.2 ∨ Encode.byte y (P.ω + i) > P.ω then none else
      (Encode.unpackLoop y s.2 (Encode.byte y (P.ω + i) - s.2) s.2 (s.1 i)).map fun hi =>
        (fun r => if r = i then hi else s.1 r, Encode.byte y (P.ω + i)) := by
  rw [Encode.unpackRows]
  cases Encode.unpackRows y i with
  | none => rfl
  | some s =>
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    show (match Encode.unpackLoop y s.2 (Encode.byte y (P.ω + i) - s.2) s.2 (s.1 i) with | none => _ | some hi => _) = _
    cases Encode.unpackLoop y s.2 (Encode.byte y (P.ω + i) - s.2) s.2 (s.1 i) <;> rfl

theorem unpackRows_rest (y : Bytes) : ∀ n s, Encode.unpackRows y n = some s → ∀ i ≥ n, s.1 i = fun _ => false
  | 0, _, e, _, _ => by cases e; rfl
  | n + 1, _, e, i, hi => by
    rw [unpackRows_succ] at e
    obtain ⟨t, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    split at e2
    · cases e2
    · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 e2
      exact (if_neg (by omega)).trans (unpackRows_rest y n t e1 i (by omega))

theorem hintBitUnpack_eq (y : List Byte) : Dsa.hintBitUnpack P y = (Encode.hintBitUnpack (nat y)).map hints := by
  have : ∀ n, ((List.range n).foldlM (init := (([] : List Dsa.Poly), 0)) fun (h, first) i => do
      if (y.getD (P.ω + i) 0).toNat < first ∨ (y.getD (P.ω + i) 0).toNat > P.ω then none
      let hi ← (List.range' first ((y.getD (P.ω + i) 0).toNat - first)).foldlM (init := (0 : Dsa.Poly)) fun hi index =>
        if index > first ∧ (y.getD (index - 1) 0).toNat ≥ (y.getD index 0).toNat then none else some (hi.put (y.getD index 0).toNat 1)
      pure (h ++ [hi], (y.getD (P.ω + i) 0).toNat)) =
      (Encode.unpackRows (nat y) n).map fun s => ((List.range n).map fun i => row (s.1 i), s.2) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldlM_append, ih, unpackRows_succ]
      cases e : Encode.unpackRows (nat y) n with
      | none => rfl
      | some s =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, Encode.byte, getD_nat,
          ← row_false, unpackLoop_eq, unpackRows_rest _ n s e n (Nat.le_refl _)]
        split
        · rfl
        · cases Encode.unpackLoop .. with
          | none => rfl
          | some hi =>
            simp only [Option.map_some, Option.bind_some, List.map_append, List.map_cons, List.map_nil, if_true]
            exact congrArg (fun l => some (l ++ [row hi], _))
              (List.map_congr_left fun i hi => by rw [if_neg (Nat.ne_of_lt (List.mem_range.1 hi))])
  have last (i : Nat) : ((List.range' i (P.ω - i)).any fun p => (y.getD p 0).toNat ≠ 0) =
      !(List.range P.ω).all fun p => p < i || Encode.byte (nat y) p == 0 := by
    rw [Bool.eq_iff_iff]
    simp only [List.not_all_eq_any_not, List.any_eq_true, List.mem_range'_1, List.mem_range, Encode.byte, getD_nat]
    exact exists_congr fun p => by simp; omega
  unfold Dsa.hintBitUnpack Encode.hintBitUnpack
  dsimp only
  rw [this]
  split
  · next e => rw [show Encode.unpackRows (nat y) P.k = _ from e]; rfl
  · next e =>
    rw [show Encode.unpackRows (nat y) P.k = _ from e]
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, last]
    show _ = Option.map hints (if (List.range P.ω).all _ = true then _ else _)
    cases (List.range P.ω).all _ <;> rfl

theorem sigEncode_eq {c : List Byte} (l : c.length = P.lam / 4) {f : Nat → Nat → Int} {z : Nat → Dsa.Poly} (hz : ∀ i < P.l, ∀ j < 256, f i j = (z i).at j)
    {h : Nat → Nat → Bool} (hw : Encode.weight h ≤ P.ω) :
    Encode.sigEncode (nat c) f h = nat (Dsa.sigEncode P c ((List.range P.l).map z) (hints h)) := by
  rw [Dsa.sigEncode, List.flatMap_map, List.append_assoc, nat_append, nat_append, nat_flatMap, ← hintBitPack_eq hw,
    Encode.sigEncode_rows (by rwa [length_nat]) (nat_lt _) _ hw]
  refine congrArg (fun x => nat c ++ (x ++ Encode.hintBitPack h)) ?_
  exact Encode.flatMap_congr' fun i hi => bitPack_eq (by decide) (by decide) (hz i (List.mem_range.1 hi))
theorem sigDecode_z (σ : List Byte) : (Dsa.sigDecode P σ).2.1 = (List.range P.l).map fun i => Dsa.poly (Encode.sigZ (nat σ) i) := by
  simp only [Dsa.sigDecode, pieces_eq, List.map_map]
  refine List.map_congr_left fun i hi => poly_ext fun j hj => ?_
  rw [at_poly _ hj, Encode.sigZ_row _ (List.mem_range.1 hi) hj, drop_nat, drop_nat, take_nat, Nat.mul_comm i]
  exact (bitUnpack_eq (by decide) (by decide) _ hj).symm
theorem sigDecode_h {σ : List Byte} (l : σ.length = P.lam / 4 + P.l * 32 * (1 + Dsa.bitlen (P.γ1 - 1)) + P.ω + P.k) :
    (Dsa.sigDecode P σ).2.2 = (Encode.sigH (nat σ)).map hints := by
  rw [Encode.sigH_drop (by rwa [length_nat]) (nat_lt _), drop_nat, drop_nat, ← hintBitUnpack_eq, List.drop_drop]; rfl
theorem sigDecode_eq {σ : List Byte} (l : σ.length = P.lam / 4 + P.l * 32 * (1 + Dsa.bitlen (P.γ1 - 1)) + P.ω + P.k) : Encode.sigC (nat σ) = nat (σ.take (P.lam / 4)) ∧ Dsa.sigDecode P σ =
    (σ.take (P.lam / 4), (List.range P.l).map fun i => Dsa.poly (Encode.sigZ (nat σ) i), (Encode.sigH (nat σ)).map hints) :=
  ⟨(Encode.sigC_take (by rw [length_nat, l]; decide) fun b m => nat_lt _ b (List.mem_of_mem_take m)).trans (take_nat ..),
    by rw [← sigDecode_z, ← sigDecode_h l]; rfl⟩

end Bridge
