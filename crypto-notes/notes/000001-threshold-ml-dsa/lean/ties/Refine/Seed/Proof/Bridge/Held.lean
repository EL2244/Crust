import Refine.Seed.Proof.Bridge.Games

/-! # The premises of the events can be met together -/

namespace Refine.Seed.Bridge.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Refine.Seed.Bridge Classical
open Finset Refine.Seed.Proof Refine.Seed.Session.Proof Rust
attribute [local irreducible] rising

namespace Build

theorem vec_of {α : Type} (l : List α) (h : l.length ≤ 2 ^ 31) : ∃ v : alloc.vec.Vec α, v.val = l :=
  ⟨.from l (Games.small_fits h), alloc.vec.Vec.from_val _ _⟩

theorem words_of (l : List F) (h : l.length ≤ 2 ^ 31) : ∃ v : alloc.vec.Vec U16, Session.words v = residues l := by
  obtain ⟨v, e⟩ := vec_of (l.map word) (by rwa [List.length_map])
  exact ⟨v, by rw [Session.words, e, Rust.nats, residues, List.map_map]; exact List.map_congr_left fun x _ => Games.word_val x⟩

theorem octets_of (l : List ℕ) (hb : ∀ y ∈ l, y < 256) (h : l.length ≤ 2 ^ 31) : ∃ v : alloc.vec.Vec U8, octets v = l := by
  obtain ⟨v, e⟩ := vec_of (l.map fun y => unbyte (Fin.ofNat 256 y)) (by rwa [List.length_map])
  refine ⟨v, ?_⟩
  rw [octets, e, Rust.nats, List.map_map]
  exact (List.map_congr_left fun y hy => Nat.mod_eq_of_lt (hb y hy)).trans (List.map_id' _)

variable {st : setup.Setup}

/-- Each formed table whose ciphertexts are bytes is held by a table of the code. -/
theorem table_of (H : Session.Calls) (hs : SetupOk st) {t : Bridge.Made st} (ht : Formed t)
    (hb : ∀ j h, ∀ y ∈ (t.capsule j h).getD [], y < 256) : ∃ x, TableIs H t x := by
  have n128 := hs.2.1
  have few : ∀ {M : Finset F}, M ⊆ (model st).committee () → #M ≤ 128 := fun c =>
    (card_le_card c).trans (by rw [card_committee n128]; exact n128)
  have c1 := few ht.1
  have c2 := few (M := others t) sdiff_subset
  have c3 := few ht.2.1
  have rl := rows_le hs.2.2.2.2
  obtain ⟨d, ed⟩ := words_of (rising t.dealers) (by rw [rising_length]; omega)
  obtain ⟨m, em⟩ := words_of (rising (others t)) (by rw [rising_length]; omega)
  obtain ⟨l, el⟩ := words_of (rising t.listed) (by rw [rising_length]; omega)
  obtain ⟨g, eg⟩ := words_of (List.ofFn (n := 246) t.coin) (by rw [coin_length]; omega)
  obtain ⟨c, ec⟩ := octets_of (Session.capsuleBytes t)
    (fun y hy => by
      obtain ⟨j, -, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨h, -, hy⟩ := List.mem_flatMap.1 hy
      exact hb j h y hy)
    (by
      rw [Session.capsuleBytes, Params.flat_len fun j hj => Params.flat_len (whole ht hj), rising_length, rising_length]
      exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ c3) c2).trans (by norm_num))
  let hd : table.Head := ⟨st.sid, digArr t.run.1, d, m, l, g, digArr (H.capsules (Session.capsuleBytes t))⟩
  have row : ∀ v : Session.Rows st, ∃ x : table.Row, dig x.head = H.root (Refine.Seed.headBytes hd) 0 ∧ (x.u.val, Session.words x.values) = (v.val + 1, residues (leafList t v)) :=
    fun v => by
      have lt := row_lt hs.2.2.2.2 v
      have p := pad_le st.plan (v.val + 1)
      obtain ⟨y, ey⟩ := words_of (leafList t v) (by
        rw [TableRead.leaf_length]
        have a := Nat.mul_le_mul p ((Nat.sub_le _ st.t.val).trans c1)
        have b := Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right p 21) c2) c3
        omega)
      exact ⟨⟨Usize.ofNatCore (v.val + 1) (by have := usize_big; scalar_tac), y, digArr _⟩, Games.dig_digArr _, Prod.ext (by simp) ey⟩
  choose R hR0 hR using row
  obtain ⟨rs, er⟩ := vec_of ((rows st).map R) (by rw [List.length_map, rows_length hs.2.2.2.2]; omega)
  obtain ⟨tr, et⟩ := vec_of ((nodesOf H.node (leaves H t)).map digArr) (by
    rw [List.length_map, nodesOf, List.length_map, List.length_range, leaves, List.length_map, rows_length hs.2.2.2.2]
    have := Trees.widthOf_le (n := rowsOf st.plan) (by omega)
    omega)
  refine ⟨⟨hd, c, rs, tr⟩, ?_, ⟨ec, fun x hx => ?_⟩, ?_, ?_⟩
  swap
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 (er ▸ hx)
    exact hR0 v
  · rw [Session.headOf, ed, em, el, eg, Games.dig_digArr, Games.dig_digArr]; rfl
  · rw [er, List.map_map]
    exact List.map_congr_left fun v _ => hR v
  · rw [et, List.map_map]
    exact (List.map_congr_left fun y _ => Games.dig_digArr y).trans (List.map_id' _)

/-- Some signing key. No claim here reads it. -/
def anyKey : ext.SigningKey :=
  let p : Std.Array U32 256#usize := .repeat _ 0#u32
  (⟨.MlDsa65, ⟨0#usize, 0#usize, .repeat _ (.repeat _ p)⟩, .repeat _ 0#u8, .repeat _ 0#u8, .repeat _ 0#u8, .repeat _ p, .repeat _ p,
    .repeat _ p⟩, .MlDsa65)

/-! ## Outside calls that give the values of some functions -/

theorem zeros (n : Usize) : (List.replicate n.val (0#u16)).length ≤ Usize.max := by simp; scalar_tac
def zv (n : Usize) : alloc.vec.Vec U16 := alloc.vec.Vec.from _ (zeros n)
theorem gives0 (n : Usize) : Gives (.ok (zv n)) n (List.replicate n.val 0) := by
  refine (spec_ok _).2 ⟨?_, ?_⟩
  · show (zv n).val.length = _
    simp [zv, alloc.vec.Vec.from_val]
  · simp [zv, alloc.vec.Vec.from_val, Rust.nats, residues]
def wideArr : Std.Array U8 64#usize := Rust.arr 64#usize fun _ => 0
noncomputable def X0 : varve.Ext where
  ext_decapsulate _ _ := .ok (some ⟨keyArr 0⟩)
  hash_weigh _ _ _ _ n := .ok (zv n)
  hash_stream _ _ _ _ _ n := .ok (zv n)
  hash_draw_key _ _ _ _ _ := .ok (keyArr 0)
  hash_part _ := .ok (digArr 0)
  ext_encapsulate _ _ := .ok none
  hash_counted _ _ := .ok (digArr 0)
  hash_run _ _ := .ok (digArr 0)
  ext_kem_key_valid _ := .ok false
  hash_draw_wide _ _ _ _ _ := .ok wideArr
  ext_phase_pair _ := .ok none
  hash_draw_values _ _ _ _ _ n := .ok (zv n)
  ext_kem_key _ := .ok (alloc.vec.Vec.new _)
  ext_kem_expanded _ := .ok ⟨alloc.vec.Vec.new _⟩
  ext_lasting_pair _ := .ok none
  ext_lasting_key _ := .ok none
  ext_phase_key _ := .ok none
  ext_sign _ _ _ _ := .ok none
  ext_verify _ _ _ _ := .ok false
  hash_sid _ _ := .ok (digArr 0)
  hash_kem_seed _ := .ok wideArr
  hash_own _ := .ok (keyArr 0)
  hash_process _ _ _ _ := .ok (keyArr 0)
  hash_post _ _ _ := .ok (digArr 0)
  hash_listed _ _ := .ok (digArr 0)
  hash_key _ _ _ _ _ := .ok (keyArr 0)
  hash_pad _ _ _ _ _ n := .ok (zv n)
  hash_seed _ _ _ := .ok (keyArr 0)
  hash_capsules _ := .ok (digArr 0)
  hash_leaf _ _ _ := .ok (digArr 0)
  hash_node _ _ := .ok (digArr 0)
  hash_root _ _ := .ok (digArr 0)
noncomputable def O0 : Calls where
  H := { part := fun _ => 0, post := fun _ _ _ => 0, sign := fun _ _ _ _ => none, verify := fun _ _ _ _ => false
         node := fun _ _ => 0, leaf := fun _ _ _ => 0, root := fun _ _ => 0, capsules := fun _ => 0
         run := fun _ _ => 0, counted := fun _ _ => 0, listed := fun _ _ => 0, process := fun _ _ _ _ => 0
         drawKey := fun _ _ _ _ _ => 0, drawWide := fun _ _ _ _ _ => wide wideArr
         drawValues := fun _ _ _ _ _ n => List.replicate n 0, key := fun _ _ _ _ _ => 0
         pad := fun _ _ _ _ _ n => List.replicate n 0, stream := fun _ _ _ _ _ n => List.replicate n 0
         weigh := fun _ _ _ _ n => List.replicate n 0, kemKey := fun _ => [], kemExpanded := fun _ => []
         kemValid := fun _ => false, encaps := fun _ _ => ([], 0), decaps := fun _ _ => 0
         phasePair := fun _ => none, phaseKey := fun _ => none }
  K := ⟨fun _ => nats wideArr.val, fun _ => [], fun _ _ => some 0⟩
  seed _ _ _ := 0
theorem pair : @CallsAre X0 O0 := by
  have d := Games.dig_digArr 0
  have k := Games.key_keyArr 0
  refine ⟨⟨⟨fun _ => (spec_ok _).2 d, fun _ _ _ => (spec_ok _).2 d, fun _ _ _ _ _ => (spec_ok _).2 rfl, fun _ _ _ _ _ => (spec_ok _).2 rfl⟩,
    ⟨fun _ _ => (spec_ok _).2 d, fun _ _ _ => (spec_ok _).2 d, fun _ _ => (spec_ok _).2 d, fun _ => (spec_ok _).2 d⟩,
    fun _ _ => (spec_ok _).2 d, fun _ _ => (spec_ok _).2 d, fun _ _ => (spec_ok _).2 d,
    fun _ _ _ _ => (spec_ok _).2 k, fun _ _ _ _ _ => (spec_ok _).2 k, fun _ _ _ _ _ => (spec_ok _).2 rfl,
    fun _ _ _ _ _ n _ => gives0 n, fun _ _ _ _ _ => (spec_ok _).2 k, fun _ _ _ _ _ n _ => gives0 n,
    fun _ _ _ _ _ n _ => gives0 n, fun _ _ _ _ n _ => gives0 n, fun _ => (spec_ok _).2 rfl, fun _ => (spec_ok _).2 rfl,
    fun _ => (spec_ok _).2 rfl, fun _ _ h => (by cases h), fun _ _ _ _ _ => (spec_ok _).2 (congrArg some k),
    fun _ => (spec_ok _).2 rfl, fun _ => (spec_ok _).2 rfl⟩,
    ⟨fun _ => (spec_ok _).2 rfl, fun _ => (spec_ok _).2 rfl, fun _ _ => (spec_ok _).2 (congrArg some k)⟩,
    fun _ _ _ => (spec_ok _).2 k⟩

end Build

theorem held : Held := by
  intro st hs Pr G Col A k w ct z σ t a inj hb hf ht
  obtain ⟨X₁, O₁, h1, hA, -⟩ := meets _ _ Build.pair st hs Pr G Col A k w z
  let g (b : List ℕ) : Key := if h : ∃ c, ct c = b then w.decaps (.inr a) h.choose else 0
  let O₂ : Bridge.Calls := ⟨{ O₁.H with decaps := fun _ b => g b }, { O₁.K with decaps := fun _ b => some (g b) }, O₁.seed⟩
  obtain ⟨x, hx⟩ := Build.table_of O₂.H hs ht fun j h y hy => by
    revert hy
    show y ∈ ((t.capsule j h).map ct).getD [] → _
    rcases t.capsule j h with _ | c
    · exact fun hy => absurd hy List.not_mem_nil
    · exact hb c y
  refine ⟨{ X₁ with ext_decapsulate := fun _ c => .ok (some ⟨keyArr (g (nats c.val))⟩) }, O₂, x,
    ⟨Build.anyKey, .repeat _ 0#u8, keyArr (w.lasting a)⟩, ⟨?_, hA, hf, hx, accepted hs ht hx⟩, Games.key_keyArr _, fun c _ => ?_⟩
  · obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -, a19⟩, ⟨b1, b2, -⟩, c1⟩ := h1
    exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      fun _ _ _ _ _ => (spec_ok _).2 (congrArg some (Games.key_keyArr _)), a19⟩,
      ⟨b1, b2, fun _ _ => (spec_ok _).2 (congrArg some (Games.key_keyArr _))⟩, c1⟩
  · have e : ∃ c', ct c' = ct c := ⟨c, rfl⟩
    show g (ct c) = _
    simp only [g, dif_pos e, inj e.choose_spec]

end Refine.Seed.Bridge.Proof
