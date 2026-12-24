import QuantumRewinding.WiderInstances
/-! A small leaf with a string in round 2 and an adaptive position: column true is opened only if column false is 0. -/
open Finset
noncomputable section
namespace QuantumRewinding.WideBottomModel.Later
open Classical

abbrev M (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (w : K × K) : Data where
  A := Unit
  Pt := Option (K × K)
  Rec := K × K
  Slot := Unit
  Cont := K
  Idx := Unit
  Body := K × K
  Msg := K × K
  Col := K
  Pos := Bool
  Vv := (K × K) × K
  Wit := K
  Dig := K × K
  K := K
  Rs := Unit
  k := 0
  r := 2
  d := 0
  rd _ := 2
  node _ := False
  io _ := 0
  pt ρ i := if i = 0 then none else some ρ
  low z j := if j = 0 then none else z
  lvl z := z.elim 0 fun _ => 1
  ok _ := univ
  pl i := if i = 1 then univ else ∅
  pos _ β i := if i = 1 then (if β.1 = 0 then univ else {false}) else ∅
  bot := False
  val i β p := if i = 1 then (β, p.elim 0 fun p => if p then β.2 else β.1) else 0
  vmsg x := x.1
  vcol x := x.2
  dflt := 0
  Dn _ _ f := if f 1 false = 0 then f 1 true ≠ 0 else True
  Check ρ β := ρ = β ∧ (β.1 = 0 → β.2 ≠ 0)
  hdg x := x
  dig z := z.getD 0
  hnm x := (x, 0)
  name _ _ := 0
  fits _ _ _ _ := True
  B _ _ _ _ _ _ := ∅
  eps _ := 0
  Rel _ _ x := x ≠ 0
  Ext _ _ _ f _ _ := if f 1 false = 0 then f 1 true else f 1 false
  sym _ _ := 0
  valid _ _ _ := ∅
  has _ _ := False
  ent _ _ := 0
  slice _ _ _ := 0
  Om _ _ _ _ _ _ _ := 0
  dep _ := 0
  rc _ _ := w
  sl _ _ := ()
  ct _ _ := 0
  ix _ _ := ()
  bd _ := w
  acc _ := True
theorem hyp {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (w : K × K) (hw : w.1 = 0 → w.2 ≠ 0) (hK : 4 ≤ Fintype.card K) : (M K w).Hyp where
  card := hK
  rd_pos _ := by simp
  rd_le _ := le_rfl
  io_lt _ h := h.elim
  low_pt ρ i j a b := by
    by_cases c : j = 0
    · simp [c]
    · simp [c, show i ≠ 0 by omega]
  lvl_pt _ i h := by simp at h; interval_cases i <;> simp
  ok_ne _ := univ_nonempty
  ok_a := by simp
  pos_sub _ _ _ := by dsimp only; split_ifs <;> simp
  fits_loc _ _ _ _ _ _ h := h
  B_loc := by simp
  Om_loc := by simp
  check_dn ρ β m f c _ e := by
    have a := e 1 (by simp) false (by dsimp only; split_ifs <;> simp_all)
    simp [Data.colm] at a
    dsimp only; split_ifs with z
    · have z' : β.1 = 0 := a.trans z
      have b := e 1 (by simp) true (by simp [z'])
      simp [Data.colm] at b
      rw [← b]; exact c.2 z'
  check_dg _ _ _ := by simp [Data.msg]
  B_dens := by simp
  L _ _ _ f _ _ _ g := by
    have := g.2.1
    dsimp only at this ⊢; split_ifs with z
    · simpa [z] using this
    · exact z
  valid_check := by simp
  N _ _ _ _ _ _ h := h.elim
  dep_le _ := le_rfl
  ALeaf _ _ := Iff.rfl
  ABot _ _ h := h.elim
  ANode := by simp
  AEnt := by simp
  AName _ _ _ _ := rfl
  AOk := by simp
  AFits _ a _ _ := a
  ACheck _ _ := ⟨rfl, hw⟩
  ADistinct _ _ j hj j' hj' _ := by simp at hj hj'; omega
def tree {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (w : K × K) : Tree (M K w) :=
  ⟨id, fun i => if i = 1 then 1 else 0, fun v l => if l = 0 then v.1 else (v.2, 0), fun _ _ => 1, fun _ p _ m => (if p then m.2 else m.1, 0)⟩
theorem tree_hyp {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (w : K × K) : (tree w).Hyp where
  len_le z p := by simp only [tree]; split_ifs <;> simp
  lk0 _ := rfl
  dg ρ β c i hi := by
    have : i < 2 := hi
    interval_cases i <;> simp [Data.msg, c.1]
  head ρ β c i _ p _ := by simp only [Data.msg]; split_ifs <;> rfl
  tr ρ β c i _ p hp l hl := by
    have : l = 0 := by simpa [tree] using hl
    subst this
    by_cases e : i = 1 <;> simp [tree, e]
  inj_msg i β β' e := by
    by_cases c : i = 1
    · simp [Data.msg, c] at e; simp [e]
    · simp [c]
  inj_col ρ β ρ' β' _ _ i _ _ p _ _ e := by
    by_cases c : i = 1
    · have := e 0 (Nat.zero_le _); simp [tree, c] at this; simp [this]
    · simp [c]

end QuantumRewinding.WideBottomModel.Later
