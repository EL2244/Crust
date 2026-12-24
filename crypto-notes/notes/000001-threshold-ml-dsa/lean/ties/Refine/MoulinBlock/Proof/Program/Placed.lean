import Refine.MoulinUnaided.Proof.Program.Placed
import Refine.MoulinBlock.Proof.Program.Keep
import Refine.MoulinBlock.Proof.Program.Links
/-! # Rows before the final check: load::Loading -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinBlock.Prog
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout
variable [moulin_unaided.Ext] {V : View} {R : Run} {p : program.Program} {ls ms : List Lab} {h c n w m : ℕ} {ρ : ℕ → RowId}
  {S : mac.Placed} {sets : List mac.Placed} {v : program.Wires} {X : ℕ → Lin} {k : Kind}

structure LoadingIs (V : View) (p : program.Program) (L : load.Loading) : Prop where
  kind : V.k ≠ .keygen
  key : L.key.val = 0
  product : L.product.val = 715
  mt : Names V p L.mt 2946 fun i => .plain (.inl (.inr (.inr (.ofNat _ (i / 3), .ofNat _ i))))
theorem LoadingIs.mono {L p'} (a : LoadingIs V p L) (l : Later R p p') : LoadingIs V p' L := ⟨a.kind, a.key, a.product, a.mt.mono l⟩
/-- The names of (m, m', m''), outside key generation. -/
theorem base_at (hk : k ≠ .keygen) {i : ℕ} (hi : i < 5895) : k.base (.inl (spotAt (.ofNat _ i))) =
    if i < 2946 then .mask (maskAt (.key (.ofNat _ (i / 3))) (i % 3))
    else if i < 2946 + 3 then .mask (.key .tag RowId.tag.first (.ofNat _ (i - 2946)))
    else .plain (.inl (.inr (.inr (.ofNat _ ((i - 2946 - 3) / 3), .ofNat _ (i - 2946 - 3))))) := by
  have e : (Fin.ofNat 5895 i).val = i := Nat.mod_eq_of_lt hi
  unfold spotAt
  simp only [e]
  rcases k with _ | _ | _
  · exact absurd rfl hk
  all_goals
    split_ifs
    · simp only [Kind.base, maskAt]
      rw [Ord.ofNat_eq (n := 982) (a := i / 3) ⟨i / 3, by omega⟩ (by dsimp only; omega)]
      exact congrArg _ (congrArg _ (Fin.ext (by show i % 3 = i % 3 % 9; omega)))
    · exact congrArg _ (congrArg _ (Fin.ext (by simp only [Fin.val_ofNat]; omega)))
    · simp only [Kind.base]
      rw [Ord.ofNat_eq (n := 982) (a := (i - 2946 - 3) / 3) ⟨(i - 2949) / 3, by omega⟩ (by dsimp only; omega),
        Ord.ofNat_eq (a := i - 2946 - 3) (Fin.ofNat 3 i) (by simp only [Fin.val_ofNat]; omega)]
section
variable (hk : V.k = .block) (g : Good R p) (one : oneAt p = oneOf V.k) {L : load.Loading} (hL : LoadingIs V p L)
  {ss : Slice mac.Placed} (a : AllCarried V ss.val ls)
include hL a in
theorem LoadingIs.keys : L.key.val < ss.val.length ∧ Carried V ss.val[L.key.val]! 982 9 (fun r => .key (.ofNat _ r)) ls :=
  a.get (hL.key ▸ sets_key)
include hL a in
theorem LoadingIs.tag : L.product.val < ss.val.length ∧ Carried V ss.val[L.product.val]! 1 2946 (fun _ => .tag) ls :=
  a.get (hL.product ▸ sets_tag)
include hk hL a in
/-- The slot of value i of m. -/
theorem key_mask {i : Usize} (hi : i.val < 2946) {β : Type} {f : U32 → Result β} {Q : β → Prop}
    (hf : ∀ x : U32, x.val = V.k.address (.mask (maskAt (.key (.ofNat _ (i.val / 3))) (i.val % 3))) → f x ⦃ y => Q y ⦄) :
    (do let S ← Slice.index_usize ss L.key; let r ← i / mac.KEYS; let j ← i % mac.KEYS; let x ← mac.Placed.mask S r j; f x) ⦃ y => Q y ⦄ := by
  have keys := keys_val
  rw [slice_at ss (hL.keys a).1, bind_tc_ok]
  step as ⟨r, hr⟩
  step as ⟨j, hj⟩
  rw [keys] at hr hj
  exact spec_bind (mask_spec hk (hL.keys a).2.toSited (by omega) (by omega)) fun x hx => hf x (by rw [hx, hr, hj])
include hk g one hL a
theorem loading_m (room : Room p 2947) : L.m p ss ⦃ y => Listed R p y.2 2947 ∧
    Names V y.2 y.1 2946 fun i => .mask (maskAt (.key (.ofNat _ (i / 3))) (i % 3)) ⦄ := by
  unfold load.Loading.m load.Loading.m_loop
  refine spec_bind (index_loop _ (fun t (l : alloc.vec.Vec U32) =>
      nats l.val = (List.range t).map fun i => V.k.address (.mask (maskAt (.key (.ofNat _ (i / 3))) (i % 3))))
    (fun l => nats l.val = (List.range 2946).map fun i => V.k.address (.mask (maskAt (.key (.ofNat _ (i / 3))) (i % 3)))) _ _ _
    (by simp) rfl ?_ ?_) fun l hl => list_names hk g one hl (fun _ _ => hL.kind) room
  · intro t it it' l ht e b
    rw [key_vector_val] at ht
    have := nats_len b
    simp only [load.Loading.m_loop.body, e, bind_tc_ok]
    exact key_mask hk hL a ht fun x hx =>
      spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun l' h' => spec.ret ⟨l', rfl, nats_snoc b h' hx⟩
  · intro it it' l e b
    simp only [load.Loading.m_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, key_vector_val ▸ b⟩
end

variable (T : Told V R) (s : St V R p ls h c)
include T s
variable {L : load.Loading} (hL : LoadingIs V p L) {ss : Slice mac.Placed} (a : AllCarried V ss.val ls)
omit T s in
theorem key_owned {first : ℕ} : ∀ l ∈ keyTies first, ∃ r < 982, ∃ i, l = .tie (maskAt (.key (.ofNat _ r)) i) := fun _ hl =>
  let ⟨i, hi, e⟩ := Ord.mem_ties.1 hl; ⟨i / 3, by omega, _, e⟩
include hL a
theorem loading_first (hp : ls ++ (keyTies 3 ++ tagTies) <+: plan V) (hc : c + 2 ^ 16 < 2 ^ 31) :
    L.first p ss ⦃ y => Go V R p y.1 ls (keyTies 3 ++ tagTies) h c (2 ^ 16) ∧
      AllCarried V y.2.val (ls ++ (keyTies 3 ++ tagTies)) ⦄ := by
  have keys := keys_val
  have hk := T.valid
  rw [← List.append_assoc] at hp
  unfold load.Loading.first load.Loading.first_loop
  let I (t : ℕ) (u : alloc.vec.Vec program.Wires) := u.val.length = t ∧
    ∀ l < t, Means V R p u.val[l]! 982 (fun _ => alpha .tag (.ofNat _ l)) ∧ Rdys p u.val[l]!
  refine spec_bind (index_loop _ I (fun z => z.1 = L ∧ I 3 z.2) _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_) ?_
  · intro l it it' u hl e b
    rw [keys] at hl
    have := b.1
    have ku : (Name.mask (.key .tag RowId.tag.first ⟨l, hl⟩)).Uses V.k := ⟨trivial, by show V.k.c * 0 < 2946; omega⟩
    simp only [load.Loading.first_loop.body, e, bind_tc_ok, slice_at ss (hL.tag a).1]
    refine spec_bind (key_spec hk (hL.tag a).2.toSited (r := 0#usize) Nat.one_pos hl) fun x hx => ?_
    have xb := s.good.toFormed.den_base (w := x.val) (by have := address_below hk ku; rw [s.oneAt, oneOf, hx]; omega)
    refine spec_bind key_rows_val fun i hi => spec_bind (repeat_spec s.good.toFormed xb.2.2 (by omega)) fun y hy => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun u' hu => spec.ret ⟨u', rfl, by simp [hu, b.1], fun j hj => ?_⟩
    by_cases z : j = l.val
    · rw [hu, z, ← b.1, show u.val.length = u.val.length + 0 from rfl, append_at _ _ (by simp), b.1]
      exact ⟨(hi ▸ hy).has fun _ _ => by
        rw [xb.1, hx, Nat.add_zero, Ord.ofNat_eq ⟨l, hl⟩ (Nat.mod_eq_of_lt hl)]; exact (ev_cell ku).symm,
        show Rdys p y from fun r hr => by rw [hy.wire r (hy.len ▸ hr)]; exact xb.2.1⟩
    · rw [hu, prefix_get (List.prefix_append _ _) (by rw [b.1]; omega)]; exact b.2 j (by omega)
  · intro it it' u e b
    simp only [load.Loading.first_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, rfl, keys ▸ b⟩
  rintro ⟨L', u⟩ ⟨eL, b⟩
  obtain rfl : L = L' := eL.symm
  simp only [Std.uncurry_apply_pair]
  refine set_at (hL.keys a).1 fun back hb => ?_
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (carry_in_rows_spec T s (hL.keys a).2 (first := 3#usize) (m := 3) (by decide) (by omega) (vs := u.deref)
    (by rw [deref_val]; exact b.1) (Y := fun l _ => alpha .tag (.ofNat _ l)) (fun j hj => ?_)
    ((List.prefix_append _ _).trans hp) (by omega)) ?_
  · rw [deref_val]
    refine ⟨(b.2 j hj).1, (b.2 j hj).2, fun r _ => ?_⟩
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals rfl
  rintro ⟨S1, p1⟩ ⟨g1, c1⟩
  have g1 : Go V R p p1 ls (keyTies 3) h c _ := g1
  have a1 : AllCarried V (back S1).val (ls ++ keyTies 3) := hb S1 ▸ a.set (hL.key ▸ sets_key) c1 key_owned
  have L1 := hL.mono g1.later
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (loading_m hk g1.st.good g1.st.oneAt L1 a1 (g1.st.room (by omega))) ?_
  rintro ⟨x, p2⟩ ⟨l2, n2⟩
  have g2 := g1.st.quiet l2.quiet
  have m2 := n2.means T g2.st0
  simp only [Std.uncurry_apply_pair]
  refine set_at (L1.tag a1).1 fun back1 hb1 => ?_
  have e0 : (0#usize).val = 0 := rfl
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (carry_in_row_spec T g2.st0 (L1.tag a1).2 Nat.one_pos (first := 0#usize) (by decide) m2.1 m2.2 (fun i hi => ?_)
    (by simpa only [e0, Nat.zero_add, tagTies] using hp) (by omega)) ?_
  · rw [e0, Nat.zero_add, View.masked, View.v, if_neg hL.kind, MoulinUnaided.Box.KeyVec.at, MoulinUnaided.Box.nth, dif_pos (by omega),
      Ord.ofNat_eq (n := 982) (a := i / 3) ⟨i / 3, by omega⟩ (by dsimp only; omega)]
    exact congrArg (fun z => Block.Joined.Layout.cell (.mask (.key _) z)) (Fin.ext (by show i % 3 = i % 3 % 9; omega))
  rintro ⟨S2, p3⟩ ⟨g3, c3⟩
  simp only [e0, Nat.zero_add] at g3 c3
  refine spec.ret ⟨(g1.trans (g2.first0 g3)).weaken (by omega), ?_⟩
  rw [← List.append_assoc]
  exact hb1 S2 ▸ a1.set (hL.product ▸ sets_tag) c3 fun _ hl => let ⟨i, _, e⟩ := Ord.mem_ties.1 hl; ⟨0, Nat.one_pos, i, e⟩
theorem loading_second (hp : ls ++ keyTies 6 <+: plan V) (done : Settled V 1 (fun _ => .tag) (ls.take h))
    (hc : c + 2 ^ 17 < 2 ^ 31) :
    L.second p ss ⦃ y => Go V R p y.1 ls (keyTies 6) h c (2 ^ 17) ∧ AllCarried V y.2.val (ls ++ keyTies 6) ⦄ := by
  have keys := keys_val
  unfold load.Loading.second load.Loading.second_loop
  rw [slice_at ss (hL.tag a).1, bind_tc_ok]
  refine spec_bind (key_macs_spec T s (hL.tag a).2 ((List.prefix_append _ _).trans hp) done (by omega)) ?_
  rintro ⟨macs, p1⟩ ⟨g1, m1⟩
  let Y (j b : ℕ) : Lin := V.tags (.ofNat _ b) (.ofNat _ j) - plain (.inl (.inr (.inr (.ofNat _ b, .ofNat _ j))))
  let I (t : ℕ) (z : program.Program × alloc.vec.Vec program.Wires) := Later R p1 z.1 ∧
    Go V R p z.1 ls [] h c (2 ^ 16 + 1968 * t) ∧ z.2.val.length = t ∧ ∀ j < t, Means V R z.1 z.2.val[j]! 982 (Y j) ∧ Rdys z.1 z.2.val[j]!
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (index_loop _ I (I 3) _ _ _ (by simp) ⟨.refl _ _, g1, rfl, nofun⟩ ?_ ?_) ?_
  · rintro j it it' ⟨q, u⟩ hj e ⟨l1, gq, len, held⟩
    rw [keys] at hj
    dsimp only at l1 gq len held
    obtain ⟨mt, rt⟩ := (hL.mt.mono gq.later).means T gq.st0
    simp only [load.Loading.second_loop.body, e, bind_tc_ok]
    refine spec_bind key_rows_val fun i hi => ?_
    refine spec_bind (m_stride T gq.st0 mt rt hi (fun b hb => by rw [keys]; omega) (by omega)) ?_
    rintro ⟨y, q1⟩ ⟨g2, y1, y2⟩
    simp only [Std.uncurry_apply_pair]
    step as ⟨x, hx⟩
    rw [← getElem!_pos macs.val _ (by simpa using hj)] at hx
    obtain ⟨k1, k2⟩ := m1 ⟨j, hj⟩
    have l2 := l1.trans g2.later
    refine spec_bind (fp_neg fp_one) fun f hf => ?_
    refine spec_bind (m_combine g2.st0 (hx ▸ k1.mono l2) y1 fp_one hf (by omega)) ?_
    rintro ⟨z, q2⟩ ⟨g3, z1, z2⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun u' hu => spec.ret ⟨(q2, u'), rfl, l2.trans g3.later,
      (gq.first0 (g2.first0 g3)).weaken (by omega), by simp [hu, len], fun l hl => ?_⟩
    dsimp only
    by_cases o : l = j.val
    · rw [hu, o, ← len, show u.val.length = u.val.length + 0 from rfl, append_at _ _ (by simp), len]
      refine ⟨z1.ext fun b hb => ?_, z2 (hx ▸ k2.mono k1.valid l2) y2⟩
      rw [one_smul, neg_one_smul, ← sub_eq_add_neg, keys, show (j.val + 3 * b) / 3 = b by omega,
        Ord.ofNat_eq (a := j.val + 3 * b) ⟨j, hj⟩ (by dsimp only; omega)]
      simp only [Y, Nat.add_zero, Ord.ofNat_eq (a := j.val) ⟨j, hj⟩ (Nat.mod_eq_of_lt hj)]; rfl
    · rw [hu, prefix_get (List.prefix_append _ _) (by omega)]
      obtain ⟨o1, o2⟩ := held l (by omega)
      have l3 := g2.later.trans g3.later
      exact ⟨o1.mono l3, o2.mono o1.valid l3⟩
  · rintro it it' ⟨q, u⟩ e b
    simp only [load.Loading.second_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, keys ▸ b⟩
  rintro ⟨q, u⟩ ⟨-, gq, len, held⟩
  simp only [Std.uncurry_apply_pair]
  refine set_at (hL.keys a).1 fun back hb => ?_
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (carry_in_rows_spec T gq.st0 (hL.keys a).2 (first := 6#usize) (m := 3) (by decide) (by omega) (vs := u.deref)
    (by rw [deref_val]; exact len) (Y := Y) (fun j hj => ?_) hp (by omega)) ?_
  · rw [deref_val]
    refine ⟨(held j hj).1, (held j hj).2, fun r _ => ?_⟩
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals rfl
  rintro ⟨S1, p2⟩ ⟨g2, c2⟩
  exact spec.ret ⟨(gq.first0 g2).weaken (by omega), hb S1 ▸ a.set (hL.key ▸ sets_key) c2 key_owned⟩
omit T s hL a in
/-- The key rows, and the shares of (m, m', m''). -/
def LoadedAt (V : View) (R : Run) (least : Bool) (y : load.Kept) : Prop :=
  Stores y.rows least (rowsAt V R 982 9 fun r => .key (.ofNat _ r)) ∧
    Fps y.shares.val 5895 fun i => ev V.k (V.base (.inl (spotAt (.ofNat _ i)))) R.σ
omit T s hL a in
/-- The number and the rows of attempt a. -/
def AttemptAt (V : View) (R : Run) (least : Bool) (x : Usize × online.AttemptRows) (a : ℕ) : Prop := x.1.val = a ∧
  Stores x.2.digits least (rowsAt V R 256 3 fun r => .digit (tn a) (.ofNat _ r)) ∧
  Stores x.2.test least (rowsAt V R 1 3201 fun _ => .gate (tn a)) ∧ Stores x.2.cells least (rowsAt V R 1 120 fun _ => .cell (tn a)) ∧
  Stores x.2.cover least (rowsAt V R 429 1 fun r => .cover (tn a) (.ofNat _ r))
theorem loading_keep (hp : ls <+: plan V) (done : Settled V 982 (fun r => .key (.ofNat _ r)) (ls.take h)) {least : Bool}
    (hl : R.σ (oneOf V.k) = least.toNat) : L.keep p ss ⦃ y => LoadedAt V R least y ⦄ := by
  have keys := keys_val
  let x (i : ℕ) : Fp := ev V.k (V.base (.inl (spotAt (.ofNat _ i)))) R.σ
  unfold load.Loading.keep load.Loading.keep_loop0 load.Loading.keep_loop1
  refine spec_bind with_macs_val fun _ _ => ?_
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (index_loop _ (fun t (u : alloc.vec.Vec U64) => Fps u.val t x) (fun z => z.1 = L ∧ Fps z.2.val 2946 x) _ _ _
    (by simp) ⟨rfl, nofun⟩ ?_ ?_) ?_
  · intro i it it' u hi e b
    rw [key_vector_val] at hi
    have := b.1
    simp only [load.Loading.keep_loop0.body, e, bind_tc_ok]
    refine key_mask T.valid hL a hi fun y hy => spec_bind (share_name T s (x := .mask (maskAt (.key _) _)) hL.kind hy) fun f hf => ?_
    refine spec_bind (secret_push _ _ _ (by scalar_tac)) fun u' hu => spec.ret ⟨u', rfl, fps_snoc T s b hu ?_⟩
    simp only [x, View.base, base_at hL.kind (show i.val < 5895 by omega), if_pos hi]; exact hf
  · intro it it' u e b
    simp only [load.Loading.keep_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, rfl, key_vector_val ▸ b⟩
  rintro ⟨L', u0⟩ ⟨eL, b0⟩
  obtain rfl : L = L' := eL.symm
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (index_loop _ (fun t (u : alloc.vec.Vec U64) => Fps u.val (2946 + t) x) (fun z => z.1 = L ∧ Fps z.2.val 2949 x)
    _ _ _ (by simp) b0 ?_ ?_) ?_
  · intro l it it' u hl e b
    rw [keys] at hl
    have := b.1
    simp only [load.Loading.keep_loop1.body, e, bind_tc_ok, slice_at ss (hL.tag a).1]
    refine spec_bind (key_spec T.valid (hL.tag a).2.toSited (r := 0#usize) Nat.one_pos hl) fun y hy => ?_
    refine spec_bind (share_name T s (x := .mask (.key .tag RowId.tag.first ⟨l, hl⟩)) ⟨trivial, by show V.k.c * 0 < 2946; omega⟩ hy)
      fun f hf => ?_
    refine spec_bind (secret_push _ _ _ (by scalar_tac)) fun u' hu => spec.ret ⟨u', rfl, fps_snoc T s (t := 2946 + l.val) b hu ?_⟩
    simp only [x, View.base, base_at hL.kind (show 2946 + l.val < 5895 by omega), if_neg (show ¬ 2946 + l.val < 2946 by omega),
      if_pos (show 2946 + l.val < 2946 + 3 by omega), Nat.add_sub_cancel_left, Ord.ofNat_eq (a := l.val) ⟨l, hl⟩ (Nat.mod_eq_of_lt hl)]
    exact hf
  · intro it it' u e b
    simp only [load.Loading.keep_loop1.body, e, bind_tc_ok]
    rw [keys] at b
    exact spec.ret ⟨_, rfl, rfl, b⟩
  rintro ⟨L', u1⟩ ⟨eL, b1⟩
  obtain rfl : L = L' := eL.symm
  obtain ⟨mt, rt⟩ := hL.mt.means T s
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (shares_of_spec s.good mt rt) fun y hy => ?_
  have l1 : u1.val.length = 2949 := b1.1
  have l2 := hy.1
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (secret_extend _ (fun _ => rfl) _ _ (by rw [deref_val]; scalar_tac)) fun u2 h2 => ?_
  rw [deref_val] at h2
  rw [slice_at ss (hL.keys a).1, bind_tc_ok]
  refine spec_bind (placed_keep T s (hL.keys a).2 hp done hl) fun r hr => spec.ret ⟨hr, by simp [h2, l1, l2], fun i hi => ?_⟩
  dsimp only
  by_cases z : i < 2949
  · rw [h2, prefix_get (List.prefix_append _ _) (by omega)]; exact b1.2 i z
  · rw [h2, show i = u1.val.length + (i - 2946 - 3) by omega, append_at _ _ (by omega), l1,
      show 2949 + (i - 2946 - 3) = i by omega, View.base, base_at hL.kind hi, if_neg (by omega), if_neg (by omega)]
    exact hy.2 _ (by omega)
end Refine.MoulinBlock.Prog
