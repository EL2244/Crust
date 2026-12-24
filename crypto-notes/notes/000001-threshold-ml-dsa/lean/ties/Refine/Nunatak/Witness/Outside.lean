import Refine.Nunatak.Statement.Game
import Rust.Std.Spec
/-! # Outside calls exist for each choice of the values that signing expands -/
noncomputable section
namespace Refine.Nunatak.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Code

theorem vf {α} (l : List α) (h) : (alloc.vec.Vec.from l h).val = l := by simp
theorem af {α} (N : Usize) (l : List α) (h) : (Std.Array.from (n := N) l h).val = l := by simp
theorem exU (ty : UScalarTy) (l : List ℕ) (h : l.length ≤ 2 ^ 20) (hx : ∀ x ∈ l, x < 2 ^ ty.numBits) :
    ∃ v : alloc.vec.Vec (UScalar ty), nats v.val = l := by
  have : l.length ≤ Usize.max := by scalar_tac
  refine ⟨.from (l.map fun x => ⟨BitVec.ofNat _ x⟩) (by simpa using this), ?_⟩
  rw [vf, nats, List.map_map]
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun x m => ?_
  show (BitVec.ofNat ty.numBits x).toNat = x
  simp [Nat.mod_eq_of_lt (hx x m)]
theorem exI (l : List ℤ) (h : l.length ≤ 2 ^ 20) (hx : ∀ x ∈ l, -1000 ≤ x ∧ x ≤ 1000) :
    ∃ v : alloc.vec.Vec I32, ints v.val = l := by
  have : l.length ≤ Usize.max := by scalar_tac
  refine ⟨.from (l.map fun x => ⟨BitVec.ofInt _ x⟩) (by simpa using this), ?_⟩
  rw [vf, ints, List.map_map]
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun x m => ?_
  show (BitVec.ofInt 32 x).toInt = x
  have := hx x m
  rw [BitVec.toInt_ofInt]
  simp [Int.bmod]; omega
theorem exF (ty : UScalarTy) {n : ℕ} (f : Fin n → ℕ) (h : n ≤ 2 ^ 20) (hx : ∀ i, f i < 2 ^ ty.numBits) :
    ∃ v : alloc.vec.Vec (UScalar ty), nats v.val = List.ofFn f :=
  exU ty _ (by rwa [List.length_ofFn]) (fun y hy => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy; exact hx i)
theorem exG {n : ℕ} (f : Fin n → ℤ) (h : n ≤ 2 ^ 20) (hx : ∀ i, -1000 ≤ f i ∧ f i ≤ 1000) :
    ∃ v : alloc.vec.Vec I32, ints v.val = List.ofFn f :=
  exI _ (by rwa [List.length_ofFn]) (fun y hy => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy; exact hx i)
theorem ltq (y : Fq) : y.val < 2 ^ UScalarTy.U32.numBits := lt_trans (ZMod.val_lt y) (by decide)
theorem exTag (x : Tag) : ∃ t : RustTag, IsTag t x := by
  obtain ⟨v, hv⟩ := exF .U32 (fun i => (x i).val) (by norm_num) fun i => ltq _
  refine ⟨.from v.val (by have := congrArg List.length hv; simpa using this), ?_⟩
  unfold IsTag Rust.Below; rw [af]; exact hv
theorem exNonce (x : NoncePiece) : ∃ r : alloc.vec.Vec U32 × alloc.vec.Vec U8, IsNonce ⟨r.1, r.2⟩ x := by
  obtain ⟨a, ha⟩ := exF .U32 (fun i => (x i).val / 8) (by norm_num) fun i =>
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans (ZMod.val_lt (x i)) (by decide))
  obtain ⟨b, hb⟩ := exF .U8 (fun i => (dither x i).val) (by norm_num) fun i => lt_trans (ZMod.val_lt _) (by decide)
  exact ⟨(a, b), ha, hb⟩
theorem exAtt (x : AttemptPiece) : ∃ r : alloc.vec.Vec I32 × alloc.vec.Vec I32 × alloc.vec.Vec U8, IsAttempt ⟨r.1, r.2.1, r.2.2⟩ x := by
  obtain ⟨a, ha⟩ := exG (maskOf x) (by norm_num) fun i => by have := (x.1 i).isLt; unfold maskOf; omega
  obtain ⟨b, hb⟩ := exG (mask'Of x) (by norm_num) fun i => by have := (x.2.1 i).isLt; unfold mask'Of; omega
  obtain ⟨d, hd⟩ := exF .U8 (fun i => (dither'Of x i).val) (by norm_num) fun i => lt_trans (Fin.isLt _) (by decide)
  exact ⟨(a, b, d), ha, hb, hd⟩
theorem exEta (x : Eta) : ∃ r : alloc.vec.Vec U8, Rust.Below 16 r.val x :=
  exF .U8 _ (by norm_num) fun i => lt_trans (ZMod.val_lt _) (by decide)
theorem exChi (x : Chi) : ∃ r : alloc.vec.Vec U32, IsChi ⟨r⟩ x :=
  exU .U32 (chiWords x) (by
    unfold chiWords
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def, List.length_append, List.length_ofFn]
    simp) (by
    intro y hy
    unfold chiWords at hy
    obtain ⟨_, hl, hy⟩ := List.mem_flatten.1 hy
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hl
    rcases List.mem_append.1 hy with h | h <;> obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h <;> exact ltq _)
theorem exTags (U : Fin 256 → Tag) : ∃ r : alloc.vec.Vec RustTag, IsTags r.val U := by
  refine ⟨.from (List.ofFn fun k => (exTag (U k)).choose) (by rw [List.length_ofFn]; scalar_tac), ?_⟩
  rw [vf]
  refine ⟨List.length_ofFn, fun k => ?_⟩
  rw [getElem!_pos _ _ (by rw [List.length_ofFn]; exact k.isLt), List.getElem_ofFn]
  exact (exTag (U k)).choose_spec

def fieldArr (y : GF) : Std.Array U8 32#usize := arr 32#usize (fix _ (fieldBytes y))
theorem fieldAt_arr (y : GF) : fieldAt (bytes (fieldArr y).val) 0 = y := by
  have l : (fieldBytes y).length = 32 := le_length ..
  rw [show bytes (fieldArr y).val = fieldBytes y from (bytes_arr ..).trans (ofFn_fix 32 _ l), fieldAt, List.drop_zero, List.take_of_length_le l.le, fieldBytes, number_le,
    Nat.mod_eq_of_lt ((gfCode_lt y).trans_eq (by norm_num)), gfOf_gfCode]

/-- Calls that give the values of O. The calls that signing does not make fail. -/
@[reducible] def ext (O : Oracles) : nunatak.Ext where
  hash_nonce_piece k s n := ok (exNonce (O.nonce (bytes k.val) (bytes s.val) n.val)).choose
  hash_eta k s n := ok (exEta (O.eta (bytes k.val) (bytes s.val) n.val)).choose
  hash_attempt_piece k s n := ok (exAtt (O.attempt (bytes k.val) (bytes s.val) n.val)).choose
  hash_stream _ _ _ _ := fail .panic
  hash_coin_words _ := fail .panic
  hash_coin_residues _ := fail .panic
  hash_digest _ _ := fail .panic
  hash_coin_head _ _ := fail .panic
  hash_point_words _ _ := fail .panic
  hash_point_residues _ _ := fail .panic
  hash_oracle_words _ _ _ := fail .panic
  hash_oracle_residues _ _ _ := fail .panic
  hash_weight_words _ _ := fail .panic
  hash_weight_residues _ _ := fail .panic
  hash_mac k l d := ok (arr 32#usize (O.mac (bytes k.val) (bytes l.val) (bytes d.val)))
  hash_uniform _ _ := fail .panic
  hash_sid _ := fail .panic
  hash_pad_name _ _ := fail .panic
  ext_EK_LEN := fail .panic
  ext_CT_LEN := fail .panic
  ext_public_key _ := fail .panic
  ext_encapsulate _ _ := fail .panic
  ext_decapsulate _ _ := fail .panic
  hash_below_q _ := fail .panic
  hash_hedge _ _ _ := fail .panic
  hash_coins _ _ := fail .panic
  hash_tag_masks k s n := ok ((exTag (O.masks (bytes k.val) (bytes s.val) n.val).1).choose, (exTag (O.masks (bytes k.val) (bytes s.val) n.val).2).choose)
  hash_chi k s := ok (exChi (O.chi (bytes k.val) (bytes s.val))).choose
  hash_key_masks k s := ok (exTags (O.keyMasks (bytes k.val) (bytes s.val))).choose
  hash_below _ _ _ := fail .panic
  hash_eta_key k s n := ok (fieldArr (O.etaKey (bytes k.val) (bytes s.val) n.val).1,
    fieldArr (O.etaKey (bytes k.val) (bytes s.val) n.val).2)
  hash_online_mac_key k s := ok (arr 32#usize (O.link (bytes k.val) (bytes s.val)))

theorem outside : Nonempty Outside := ⟨⟨ext, fun O => by
  refine @Runs.mk (ext O) O ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k l d; exact (spec_ok _).2 (bytes_arr _ _)
  · intro k s n; exact (spec_ok _).2 (exNonce _).choose_spec
  · intro k s n; exact (spec_ok _).2 (exAtt _).choose_spec
  · intro k s n; exact (spec_ok _).2 (exEta _).choose_spec
  · intro k s n; exact (spec_ok _).2 ⟨(exTag _).choose_spec, (exTag _).choose_spec⟩
  · intro k s; exact (spec_ok _).2 (exChi _).choose_spec
  · intro k s; exact (spec_ok _).2 (exTags _).choose_spec
  · intro k s n; exact (spec_ok _).2 (Prod.ext (fieldAt_arr _) (fieldAt_arr _))
  · intro k s; exact (spec_ok _).2 (bytes_arr _ _)⟩⟩

end Refine.Nunatak.Witness
