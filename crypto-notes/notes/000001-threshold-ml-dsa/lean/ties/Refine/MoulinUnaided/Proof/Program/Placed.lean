import Refine.MoulinUnaided.Proof.Program.Keep
import Refine.MoulinUnaided.Proof.Program.Links
import Refine.MoulinUnaided.Proof.Uniform
import Refine.MoulinUnaided.Proof.Append
/-! # Rows before the final check: load::Loading and the sums of a dealing -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
variable [Ext] {V : View} {R : Run} {p : program.Program} {ls ms : List Lab} {h c n w m : ℕ} {ρ : ℕ → RowId}
  {S : mac.Placed} {sets : List mac.Placed} {v : program.Wires} {X : ℕ → Lin} {k : Kind}

theorem go_on {α ε : Type} (a : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result α ε) = ok (.Continue a) := rfl
theorem break_off {α ε : Type} (e : ε) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α ε) =
    ok (.Break (.Err e)) := rfl
theorem pass_on {α ε : Type} (e : ε) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame ε) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem uniform_then {s f} {j : Usize} {o : Option (Fin n → Fp)} (hs : Yields s f) (e : Wire.draw P n f = o) (hj : j.val = n)
    (hn : n ≤ 2 ^ 30) {β : Type} {Q : β → Prop} {F : _ × moulin_core.hash.Stream → Result β}
    (h1 : ∀ x v s, o = some x → Below P v.val x → F (.Ok v, s) ⦃ y => Q y ⦄) (h0 : ∀ s, o = none → F (.Err .Draw, s) ⦃ y => Q y ⦄) :
    (hash.uniform moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s j >>= F) ⦃ y => Q y ⦄ := by
  refine spec_bind (Wire.uniform_p s f j n hs hj hn) ?_
  rintro ⟨r, s'⟩ ⟨-, hr⟩
  rw [e] at hr
  rcases o with _ | x
  · obtain rfl : r = _ := hr; exact h0 _ rfl
  · obtain ⟨v, rfl, hv⟩ : ∃ v, r = _ ∧ _ := hr; exact h1 _ _ _ rfl hv
theorem dealingWeights : DealingWeights := fun toss => by
  have each {o} (hs : Streams toss o) (l : Fin 6) (i : Usize) (hi : i.val = l + 1) {β : Type} {Q : β → Prop}
      {f : _ × moulin_core.hash.Stream → Result β}
      (h1 : ∀ x v s, o l = some x → Below P v.val x → f (.Ok v, s) ⦃ y => Q y ⦄) (h0 : ∀ s, o l = none → f (.Err .Draw, s) ⦃ y => Q y ⦄) :
      (do let s ← toss.stream i 0#usize; let j ← placement.KEY_WITH_MACS
          hash.uniform moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s j >>= f) ⦃ y => Q y ⦄ :=
    spec_bind (hs l i hi) fun s a => a.elim fun _ a => spec_bind with_macs_val fun j hj =>
      uniform_then a.1 a.2 hj (by norm_num) h1 h0
  have all {o} (hs : Streams toss o) : keygen.program.dealing_weights toss ⦃ r => (∃ l, o l = none) ∧ r = .Err .Draw ∨
      ∃ w g, r = .Ok w ∧ (∀ l, o l = some (g l)) ∧ List.Forall₂ (fun x y => Below P x.val y) w.val (List.ofFn g) ⦄ := by
    unfold keygen.program.dealing_weights
    refine each hs 0 _ rfl (fun x0 v0 _ e0 b0 => ?_) fun _ e => by
      simp only [Std.uncurry_apply_pair, break_off, bind_tc_ok, pass_on]; exact spec.ret (.inl ⟨⟨_, e⟩, rfl⟩)
    simp only [Std.uncurry_apply_pair, go_on, bind_tc_ok]
    refine each hs 1 _ rfl (fun x1 v1 _ e1 b1 => ?_) fun _ e => by
      simp only [Std.uncurry_apply_pair, break_off, bind_tc_ok, pass_on]; exact spec.ret (.inl ⟨⟨_, e⟩, rfl⟩)
    simp only [Std.uncurry_apply_pair, go_on, bind_tc_ok]
    refine each hs 2 _ rfl (fun x2 v2 _ e2 b2 => ?_) fun _ e => by
      simp only [Std.uncurry_apply_pair, break_off, bind_tc_ok, pass_on]; exact spec.ret (.inl ⟨⟨_, e⟩, rfl⟩)
    simp only [Std.uncurry_apply_pair, go_on, bind_tc_ok]
    refine each hs 3 _ rfl (fun x3 v3 _ e3 b3 => ?_) fun _ e => by
      simp only [Std.uncurry_apply_pair, break_off, bind_tc_ok, pass_on]; exact spec.ret (.inl ⟨⟨_, e⟩, rfl⟩)
    simp only [Std.uncurry_apply_pair, go_on, bind_tc_ok]
    refine each hs 4 _ rfl (fun x4 v4 _ e4 b4 => ?_) fun _ e => by
      simp only [Std.uncurry_apply_pair, break_off, bind_tc_ok, pass_on]; exact spec.ret (.inl ⟨⟨_, e⟩, rfl⟩)
    simp only [Std.uncurry_apply_pair, go_on, bind_tc_ok]
    refine each hs 5 _ rfl (fun x5 v5 _ e5 b5 => ?_) fun _ e => by
      simp only [Std.uncurry_apply_pair, break_off, bind_tc_ok, pass_on]; exact spec.ret (.inl ⟨⟨_, e⟩, rfl⟩)
    simp only [Std.uncurry_apply_pair, go_on, bind_tc_ok, secret_deref, Std.lift]
    refine spec_bind (Wire.to_vec_spec' _ (fun _ => rfl) _) fun u0 h0 => ?_
    refine spec_bind (Wire.to_vec_spec' _ (fun _ => rfl) _) fun u1 h1 => ?_
    refine spec_bind (Wire.to_vec_spec' _ (fun _ => rfl) _) fun u2 h2 => ?_
    refine spec_bind (Wire.to_vec_spec' _ (fun _ => rfl) _) fun u3 h3 => ?_
    refine spec_bind (Wire.to_vec_spec' _ (fun _ => rfl) _) fun u4 h4 => ?_
    refine spec_bind (Wire.to_vec_spec' _ (fun _ => rfl) _) fun u5 h5 => ?_
    refine spec.ret (.inr ⟨_, ![x0, x1, x2, x3, x4, x5], rfl, fun l => by fin_cases l <;> assumption, ?_⟩)
    rw [deref_val] at h0 h1 h2 h3 h4 h5
    exact .cons (h0 ▸ b0) (.cons (h1 ▸ b1) (.cons (h2 ▸ b2) (.cons (h3 ▸ b3) (.cons (h4 ▸ b4) (.cons (h5 ▸ b5) .nil)))))
  refine ⟨fun g hg => spec_mono (all hg) ?_, fun ⟨o, ho, l, hl⟩ => ?_⟩
  · rintro r (⟨⟨_, e⟩, -⟩ | ⟨w, g', e, e', b⟩)
    · cases e
    · obtain rfl : g = g' := funext fun l => Option.some.inj (e' l)
      exact ⟨w, e, b⟩
  · obtain ⟨r, e, ⟨-, rfl⟩ | ⟨_, _, -, e', -⟩⟩ := spec_imp_exists (all ho)
    · exact e
    · rw [e'] at hl; cases hl

structure LoadingIs (V : View) (p : program.Program) (L : load.Loading) : Prop where
  kind : V.k ≠ .keygen
  key : L.key.val = keySet V.k
  product : L.product.val = tagSet V.k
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
  rcases k with _ | nb | _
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
theorem sum_spots (f : Fin 5895 → Fp) (F : MoulinUnaided.Box.Spot → Lin) : ∑ y, f (spotNo y) • F y = ∑ i, f i • F (spotAt i) :=
  (Fintype.sum_bijective spotAt ((Fintype.bijective_iff_injective_and_card _).2
    ⟨Function.LeftInverse.injective spotNo_at, by simp⟩) _ _ fun i => by rw [spotNo_at]).symm
theorem key_vector_val : placement.KEY_VECTOR.val = 2946 := by unfold placement.KEY_VECTOR; rfl
theorem At.wiresOf {u : program.Wires} {a : ℕ → ℕ} (b : At p u n a) : wiresOf p u = (List.range n).map a := by
  rw [Prog.wiresOf, b.len]; exact List.map_congr_left fun i hi => b.wire i (List.mem_range.1 hi)
section
variable (hk : V.k.Valid) (g : Good R p) (one : oneAt p = oneOf V.k) {L : load.Loading} (hL : LoadingIs V p L)
  {ss : Slice mac.Placed} (a : AllCarried V ss.val ls)
include hL a in
theorem LoadingIs.keys : L.key.val < ss.val.length ∧ Carried V ss.val[L.key.val]! 982 9 (fun r => .key (.ofNat _ r)) ls :=
  a.get (hL.key ▸ sets_key hL.kind)
include hL a in
theorem LoadingIs.tag : L.product.val < ss.val.length ∧ Carried V ss.val[L.product.val]! 1 2946 (fun _ => .tag) ls :=
  a.get (hL.product ▸ sets_tag V.k)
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
theorem loading_masks (room : Room p 8847) : L.masks p ss ⦃ y => Listed R p y.2 8847 ∧
    Names V y.2 y.1 5895 fun i => V.k.base (.inl (spotAt (.ofNat _ i))) ⦄ := by
  unfold load.Loading.masks
  refine spec_bind (loading_m hk g one hL a (by unfold Room at room ⊢; omega)) ?_
  rintro ⟨u, p1⟩ ⟨l1, n1⟩
  simp only [Std.uncurry_apply_pair, slice_at ss (hL.tag a).1, bind_tc_ok]
  refine spec_bind (first_key_spec hk (hL.tag a).2.toSited Nat.one_pos l1.good (l1.oneAt.trans one)
    (l1.room (by unfold Room at room ⊢; omega))) ?_
  rintro ⟨u', p2⟩ ⟨l2, n2⟩
  have l12 := l1.trans l2
  have n1 := n1.mono l2.later
  have n3 := hL.mt.mono l12.later
  simp only [Std.uncurry_apply_pair, Std.lift, bind_tc_ok]
  have flat : (Array.make 3#usize [u, u', L.mt]).to_slice.val.flatMap (wiresOf p2) =
      wiresOf p2 u ++ (wiresOf p2 u' ++ (wiresOf p2 L.mt ++ [])) := rfl
  rw [show wiresOf p2 u = _ from n1.wires.wiresOf, show wiresOf p2 u' = _ from n2.wires.wiresOf,
    show wiresOf p2 L.mt = _ from n3.wires.wiresOf] at flat
  refine spec_mono (concat_listed l2.good (n := 5895) (fun ws hw => ?_) (by rw [flat]; simp) (l12.room room))
    fun y hy => ⟨l12.trans hy.1, hy.2.congr fun i hi => ?_, fun i hi => ?_⟩
  · rcases (by simpa using hw : ws = u ∨ ws = u' ∨ ws = L.mt) with rfl | rfl | rfl
    exacts [n1.wires.valid, n2.wires.valid, n3.wires.valid]
  · rw [flat, base_at hL.kind hi, List.append_nil, List.getElem!_eq_getElem?_getD]
    split_ifs with h1 h2
    · rw [List.getElem?_append_left (by simpa using h1)]; simp [h1]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem?_map, List.getElem?_range (show i - 2946 < 3 by omega)]; rfl
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem?_map, List.getElem?_range (show i - 2946 - 3 < 2946 by omega)]; rfl
  · rw [base_at hL.kind hi]
    split_ifs
    exacts [n1.uses i ‹_›, n2.uses _ (by omega), n3.uses _ (by omega)]
end

variable (T : Told V R) (s : St V R p ls h c)
include T s
theorem dealing_sums {toss g} (ht : Tossed toss g) (hg : V.g = fun l x => g l (spotNo x)) {u : program.Wires}
    (hv : Names V p v 5895 fun i => V.k.base (.inl (spotAt (.ofNat _ i)))) (hu : Names V p u 6 fun l => V.k.base (.inr (.ofNat _ l)))
    (hp : ls ++ sums <+: plan V) (hc : c + 2 ^ 16 < 2 ^ 31) :
    keygen.program.open_dealing_sums p toss v u ⦃ y => y.1 = .Ok () ∧ Go V R p y.2 ls sums h c (2 ^ 16) ⦄ := by
  have ds : placement.DEAL_SUMS.val = 6 := by unfold placement.DEAL_SUMS; rfl
  obtain ⟨mv, rv⟩ := hv.means T s
  obtain ⟨mu, ru⟩ := hu.means T s
  let Z (l : ℕ) : Lin := V.told (.Y (.ofNat _ l))
  unfold keygen.program.open_dealing_sums keygen.program.open_dealing_sums_loop0
  refine spec_bind ((dealingWeights toss).1 g ht) ?_
  rintro _ ⟨W, rfl, hW⟩
  have hW := forall₂_iff.1 hW
  simp only [go_on, bind_tc_ok]
  refine spec_bind (index_loop _ (fun t (z : program.Program × alloc.vec.Vec U32) =>
      Go V R p z.1 ls [] h c (5898 * t) ∧ Wired V R z.1 z.2.val t Z True)
    (fun z => Go V R p z.1 ls [] h c (5898 * 6) ∧ Wired V R z.1 z.2.val 6 Z True) _ _ _ (by simp) ⟨.refl s, .nil⟩ ?_ ?_) ?_
  · rintro l it it' ⟨q, z⟩ hl e ⟨gq, wz⟩
    rw [ds] at hl
    have zl := wz.1
    have len := mv.len
    dsimp only at gq wz zl
    have row := (Below.upto (hW.2 ⟨l, hl⟩ hl))
    let x (i : ℕ) : Fp := if h : i < 5895 then g ⟨l, hl⟩ ⟨i, h⟩ else 1
    let A (i : ℕ) : Lin := if i < 5895 then V.base (.inl (spotAt (.ofNat _ i))) else V.base (.inr (.ofNat _ l))
    let I (t : ℕ) (u : alloc.vec.Vec program.Term) := u.val.length = t ∧
      ∀ i < t, (Word u.val[i]!.factor (x i) ∧ IsL V R q u.val[i]!.wire (A i)) ∧ Rdy q u.val[i]!.wire.val
    have snoc {t u u' y} (b : I t u) (e : u'.val = u.val ++ [y]) (hy : (Word y.factor (x t) ∧ IsL V R q y.wire (A t)) ∧ Rdy q y.wire.val) :
        I (t + 1) u' := ⟨by simp [e, b.1], fun i hi => by
      by_cases z : i = t
      · rw [e, z, ← b.1, show u.val.length = u.val.length + 0 from rfl, append_at _ _ (by simp), b.1]; exact hy
      · rw [e, prefix_get (List.prefix_append _ _) (by rw [b.1]; omega)]; exact b.2 i (by omega)⟩
    simp only [keygen.program.open_dealing_sums_loop0.body, e, bind_tc_ok]
    refine spec_bind (len_spec _) fun i hi => ?_
    step as ⟨i1, h1⟩
    refine spec_bind (len_spec _) fun i2 h2 => ?_
    unfold keygen.program.open_dealing_sums_loop0_loop0
    refine spec_bind (index_loop _ I (I 5895) _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_) fun terms b => ?_
    · intro t jt jt' u ht e' b
      have ht : t.val < 5895 := by omega
      have := b.1
      simp only [keygen.program.open_dealing_sums_loop0_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (m_at gq.st.good.toFormed (mv.mono gq.later) ht) fun y hy => ?_
      rw [vec_at W (hW.1 ▸ hl), bind_tc_ok]
      refine spec_bind (row.vec_index ht) fun f hf => ?_
      simp only [program.Wire.times, bind_tc_ok]
      exact spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun u' h' => spec.ret ⟨u', rfl, snoc b h'
        ⟨⟨by simpa only [x, dif_pos ht] using hf, by simpa only [A, if_pos ht, View.base] using hy.1⟩, hy.2 (rv.mono mv.valid gq.later)⟩⟩
    · intro jt jt' u e' b
      simp only [keygen.program.open_dealing_sums_loop0_loop0.body, e', bind_tc_ok]
      exact spec.ret ⟨_, rfl, by rwa [h2, len] at b⟩
    have := b.1
    refine spec_bind (m_at gq.st.good.toFormed (mu.mono gq.later) hl) fun y hy => ?_
    simp only [program.Wire.times, bind_tc_ok]
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun u' h' => ?_
    have b' := snoc b h' ⟨⟨fp_one, hy.1⟩, hy.2 (ru.mono mu.valid gq.later)⟩
    refine spec_bind (m_sum gq.st0 (terms := u'.deref) (n := 5895 + 1) (x := x) (X := A) (by rw [deref_val]; exact b'.1)
      (fun i hi => by rw [deref_val]; exact (b'.2 i hi).1) (by omega)) ?_
    rintro ⟨y1, q1⟩ ⟨g1, i1, r1⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun z' hz => spec.ret ⟨(q1, z'), rfl,
      by simpa only [Nat.mul_succ] using gq.first0 g1, hz ▸ (wz.mono g1.later).push ⟨?_, fun _ => r1 fun i hi => by
        rw [deref_val]; exact (b'.2 i hi).2⟩⟩
    convert i1 using 1
    rw [sum_range_succ, Finset.sum_range, add_comm]
    simp only [Z, View.told, MoulinUnaided.Box.said, hg, x, A, Fin.is_lt, dif_pos, if_pos, lt_irrefl, dif_neg, if_neg, not_false_eq_true,
      one_smul, Ord.ofNat_val, Ord.ofNat_eq (a := l.val) ⟨l, hl⟩ (Nat.mod_eq_of_lt hl)]
    exact congrArg (HAdd.hAdd _) (sum_spots (g ⟨l, hl⟩) fun y => V.base (.inl y))
  · rintro it it' ⟨q, z⟩ e b
    simp only [keygen.program.open_dealing_sums_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, ds ▸ b⟩
  rintro ⟨q, z⟩ ⟨gq, wz⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (m_list gq.st0 (l := z.deref) (by rw [deref_val]; exact wz) (by omega)) ?_
  rintro ⟨y, q1⟩ ⟨g1, m1, r1⟩
  have g2 := gq.first0 g1
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (show_spec T g2.st0 m1 (r1 trivial) rfl hp (fun i l hi => ?_) (by omega)) ?_
  · have lt := (List.getElem?_eq_some_iff.1 hi).1
    obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp [sums] at lt; omega
    all_goals cases hi; rfl
  rintro ⟨_, q2⟩ ⟨g3, -⟩
  exact spec.ret ⟨rfl, (g2.first0 g3).weaken (by omega)⟩
variable {L : load.Loading} (hL : LoadingIs V p L) {ss : Slice mac.Placed} (a : AllCarried V ss.val ls)
omit T s in
theorem set_at {ss : Slice mac.Placed} {j : Usize} (hj : j.val < ss.val.length) {β : Type} {Q : β → Prop}
    {F : mac.Placed × (mac.Placed → Slice mac.Placed) → Result β}
    (hF : ∀ back, (∀ S, (back S).val = ss.val.set j.val S) → F (ss.val[j.val]!, back) ⦃ y => Q y ⦄) :
    (Slice.index_mut_usize ss j >>= F) ⦃ y => Q y ⦄ := by
  refine spec_bind (Slice.index_mut_usize_spec ss j hj) ?_
  rintro ⟨x, back⟩ ⟨hx, hb⟩
  rw [← getElem!_pos ss.val _ hj] at hx
  obtain rfl : x = _ := hx
  exact hF back fun S => by rw [show back = ss.set j from hb, Slice.set_val_eq]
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
  have a1 : AllCarried V (back S1).val (ls ++ keyTies 3) := hb S1 ▸ a.set hk (hL.key ▸ sets_key hL.kind) c1 key_owned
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
    exact congrArg (fun z => MoulinUnaided.Layout.cell (.mask (.key _) z)) (Fin.ext (by show i % 3 = i % 3 % 9; omega))
  rintro ⟨S2, p3⟩ ⟨g3, c3⟩
  simp only [e0, Nat.zero_add] at g3 c3
  refine spec.ret ⟨(g1.trans (g2.first0 g3)).weaken (by omega), ?_⟩
  rw [← List.append_assoc]
  exact hb1 S2 ▸ a1.set hk (hL.product ▸ sets_tag V.k) c3 fun _ hl => let ⟨i, _, e⟩ := Ord.mem_ties.1 hl; ⟨0, Nat.one_pos, i, e⟩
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
  exact spec.ret ⟨(gq.first0 g2).weaken (by omega), hb S1 ▸ a.set T.valid (hL.key ▸ sets_key hL.kind) c2 key_owned⟩
omit T s hL a in
/-- The key rows, and the shares of (m, m', m''). -/
def LoadedAt (V : View) (R : Run) (least : Bool) (y : load.Kept) : Prop :=
  Stores y.rows least (rowsAt V R 982 9 fun r => .key (.ofNat _ r)) ∧
    Fps y.shares.val 5895 fun i => ev V.k (V.base (.inl (spotAt (.ofNat _ i)))) R.σ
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
end Refine.MoulinUnaided.Prog
