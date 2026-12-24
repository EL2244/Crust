import Refine.Stateless.Proof.Total.AdderBase
import Refine.Stateless.Statement.Calls
import Refine.Nunatak.Proof.Check.All
import Refine.Nunatak.Proof.CheckGf
import Refine.Stateless.Proof.LinkRead
/-! # The calls of src/check.rs return -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless
open Refine.Nunatak (vec_read slice_read vec_write set_at zeros clone32 clone64)

open Refine.Nunatak.Check (gfReading Coins ProverAt SideAt Capped products drawn used message)
open _root_.Nunatak.Engine.Check (count offset given₁ given₂)

/-! ## The lanes -/

theorem lanes_val : nunatak.params.LANES.val = 16 := by simp [nunatak.params.LANES]
theorem levels_val : nunatak.params.LEVELS.val = 5 := by simp [nunatak.params.LEVELS]
theorem coin_val : check.COIN_BYTES.val = 32 := by simp [check.COIN_BYTES]
theorem first_coin_val : check.FIRST_COIN_BYTES.val = 64 := by simp [check.FIRST_COIN_BYTES]
theorem field_val : check.FIELD_BYTES.val = 32 := by simp [check.FIELD_BYTES]
theorem coins_len_of : check.COINS_LEN ⦃ n => n.val = 224 ⦄ := by
  have := levels_val; have := coin_val; have := first_coin_val
  unfold check.COINS_LEN check.COINS
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  step as ⟨d, ed⟩
  rw [ed, ec, eb, ea]; simp [*]
theorem bit_loop {W : ℕ} (v : alloc.vec.Vec Words) (hv : All W v.val) (lv : v.val.length ≤ 2501) (w b : Usize) (hw : w.val < W)
    (hb : b.val < 64) (o : alloc.vec.Vec U8) (lo : o.val.length < 2 ^ 30)
    (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (e : ∀ it o, body (it, o) = check.lanes_loop1_loop0_loop0.body v w b it o) :
    loop body (⟨0#usize, v.len⟩, o) ⦃ r => r.val.length ≤ o.val.length + 2501 ⦄ := by
  refine index_loop _ (fun i (r : alloc.vec.Vec U8) => r.val.length = o.val.length + i) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' r hi e' lr
    have hi : i.val < v.val.length := by simpa using hi
    simp only [e, check.lanes_loop1_loop0_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    step with vec_at v i hi as ⟨u, hu⟩
    step with vec_read u w (hv u hu ▸ hw) as ⟨_⟩
    step as ⟨_⟩
    step as ⟨_⟩
    step as ⟨y⟩
    step with push_to r y (by omega) as ⟨r', er⟩
    exact ⟨_, rfl, by simp [er, lr]; omega⟩
  · intro it it' r e' lr
    simp only [e, check.lanes_loop1_loop0_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simp at lr; omega⟩
theorem lanes_spec (r : adder.Rel) (W : Usize) (hW : W.val ≤ 1536) (h : RelOk W.val 2501 r) :
    check.lanes r W ⦃ l => Capped (products l.shape) ⦄ := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h
  have := usize_big
  have := lanes_val
  unfold check.lanes check.lanes_loop0 check.lanes_loop1
  step as ⟨i, ei⟩
  step as ⟨n, en⟩
  have en : n.val = 4 * W.val := by rw [en, ei, this]; omega
  have : n.val * r.products.val.length ≤ 6144 * 2501 := Nat.mul_le_mul (by omega) p1
  step as ⟨_⟩
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec U32) => v.val.length ≤ 2501 * k ∧ (nats v.val).sum ≤ 2501 * k)
    (fun v => Capped (nats v.val)) _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity, nats]) ?_ ?_) fun ps hp => ?_
  · rintro k it it' v hk e ⟨l1, l2⟩
    simp only [check.lanes_loop0.body, e, bind_tc_ok]
    step with extend_spec' core.clone.CloneU32 (fun _ => rfl) v r.products.deref (by simp; omega) as ⟨v', ev⟩
    refine ⟨_, rfl, by simp [ev]; omega, ?_⟩
    simp only [ev, nats, List.map_append, List.sum_append, deref_val] at l2 p4 ⊢; omega
  · rintro it it' v e ⟨l1, l2⟩
    simp only [check.lanes_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [nats]; omega⟩
  step as ⟨i3, e3⟩
  have : i3.val * r.factors.val.length ≤ 98304 * 2501 := Nat.mul_le_mul (by omega) p3
  step as ⟨_⟩
  step as ⟨i6, e6⟩
  have : i6.val * r.linear.val.length ≤ 98304 * 2501 := Nat.mul_le_mul (by omega) p2
  step as ⟨_⟩
  let I (k : ℕ) (x : alloc.vec.Vec U8 × alloc.vec.Vec U8) : Prop := x.1.val.length ≤ k ∧ x.2.val.length ≤ k
  refine spec_bind (index_loop _ (fun k x => I (15366144 * k) x) (fun _ => True) _ _ _ (by simp)
    (by simp [I, alloc.vec.Vec.with_capacity]) ?_ ?_) fun ⟨_, _⟩ _ => (spec_ok _).2 hp
  · rintro x it it' ⟨u, v⟩ hx e hI
    simp only [check.lanes_loop1.body, e, bind_tc_ok]
    unfold check.lanes_loop1_loop0
    refine spec_bind (index_loop _ (fun t y => I (15366144 * x.val + 2501 * t) y) (I (15366144 * (x.val + 1))) _ _ _ (by simp)
      hI ?_ ?_) fun ⟨_, _⟩ h => (spec_ok _).2 ⟨_, rfl, h⟩
    · rintro t jt jt' ⟨p, q⟩ ht e' ⟨lp, lq⟩
      dsimp only at lp lq
      simp only [check.lanes_loop1_loop0.body, e', bind_tc_ok]
      step as ⟨a, ea⟩
      step as ⟨c, ec⟩
      step as ⟨w, ew⟩
      step as ⟨b, eb⟩
      rw [lanes_val] at ea
      unfold check.lanes_loop1_loop0_loop0 check.lanes_loop1_loop0_loop1
      refine spec_bind (bit_loop _ p5 p3 w b (by omega) (by omega) p (by omega) _ fun _ _ => rfl) fun p' h1 => ?_
      refine spec_bind (bit_loop _ p6 p2 w b (by omega) (by omega) q (by omega) _ fun _ _ => rfl) fun q' h2 => ?_
      exact (spec_ok _).2 ⟨_, rfl, Nat.le_trans h1 (by rw [mul_add 2501, mul_one, ← add_assoc]; exact Nat.add_le_add_right lp _),
        Nat.le_trans h2 (by rw [mul_add 2501, mul_one, ← add_assoc]; exact Nat.add_le_add_right lq _)⟩
    · rintro jt jt' ⟨p, q⟩ e' ⟨lp, lq⟩
      simp only [check.lanes_loop1_loop0.body, e', bind_tc_ok]
      have : 2501 * n.val ≤ 15366144 := by omega
      exact (spec_ok _).2 ⟨_, rfl, lp.trans (by rw [mul_add, mul_one]; omega), lq.trans (by rw [mul_add, mul_one]; omega)⟩
  · rintro it it' ⟨u, v⟩ e _
    simp [check.lanes_loop1.body, e]
theorem sum_loop (v : alloc.vec.Vec U32) (h : (nats v.val).sum ≤ 2 ^ 24)
    (body : Span × Usize → Result (ControlFlow (Span × Usize) Usize))
    (e : ∀ it o, body (it, o) = check.levels_bytes_loop0.body v it o) :
    loop body (⟨0#usize, v.len⟩, 0#usize) ⦃ n => n.val = (nats v.val).sum ⦄ := by
  have := usize_big
  refine index_loop _ (fun i (n : Usize) => n.val = (nats (v.val.take i)).sum) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro i it it' n hi e' en
    have hi : i.val < v.val.length := by simpa using hi
    have s : (nats (v.val.take (i.val + 1))).sum = n.val + v.val[i.val].val := by
      rw [List.take_succ_eq_append_getElem hi, en]; simp only [nats, List.map_append, List.sum_append]; simp
    have : (nats (v.val.take (i.val + 1))).sum ≤ (nats v.val).sum :=
      List.Sublist.sum_le_sum ((List.take_sublist _ _).map _) fun _ _ => Nat.zero_le _
    simp only [e, check.levels_bytes_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    have ey : y.val = v.val[i.val].val := by rw [ey, ex]; simp
    step as ⟨z, ez⟩
    exact ⟨_, rfl, by omega⟩
  · intro it it' n e' en
    simp only [e, check.levels_bytes_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using en⟩
theorem count_le {n : ℕ} (h : n ≤ 2 ^ 24) {k : ℕ} (hk : k < 5) : count n k ≤ 128 := by
  unfold count
  split_ifs
  · omega
  · have := Nunatak.Check.width_le h (k := 4) (by omega) le_rfl; omega
  · have := Nunatak.Check.width_le h (k := k) (by omega) (by omega); omega

variable [nunatak_stateless.Ext] {T : Streams} {W : Usize}
abbrev gi := nunatak.field.Gf256.Insts.NunatakFieldFieldU8
theorem laws : Nunatak.Check.Laws gi gfReading := Nunatak.Check.gf_laws.1
theorem proves : Nunatak.Check.Proves gfReading gi := Nunatak.Check.checks _ _ laws
theorem sent_spec (n : Usize) (h : n.val ≤ 2 ^ 24) :
    nunatak.proof.sent n ⦃ l => l.val.length = 5 ∧ ∀ x ∈ l.val, x.val ≤ 128 ⦄ :=
  spec_mono (proves.sent n h) fun l e => ⟨by simpa [nats] using congrArg List.length e, fun x hx => by
    have : x.val ∈ nats l.val := List.mem_map_of_mem hx
    obtain ⟨k, hk, e'⟩ := List.mem_map.1 (e ▸ this)
    exact e' ▸ count_le h (List.mem_range.1 hk)⟩

theorem levels_bytes_total (r : adder.Rel) (hW : W.val ≤ 1536) (h : RelOk W.val 2501 r) :
    check.levels_bytes r W ⦃ n => n.val ≤ 2 ^ 20 ⦄ := by
  have := usize_big
  have := lanes_val
  have := field_val
  have p4 := h.2.2.2.1
  unfold check.levels_bytes check.levels_bytes_loop0 check.levels_bytes_loop1
  refine spec_bind (sum_loop _ (by omega) _ fun _ _ => rfl) fun s es => ?_
  step as ⟨a, ea⟩
  have : a.val * W.val ≤ 160064 * 1536 := Nat.mul_le_mul (by omega) hW
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  step with sent_spec c (by rw [ec, lanes_val]; omega) as ⟨l, ll, hl⟩
  refine index_loop _ (fun i (n : Usize) => n.val ≤ 4096 * i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' n hi e hn
    have hi : i.val < l.val.length := by simpa using hi
    simp only [check.levels_bytes_loop1.body, e, bind_tc_ok]
    step with vec_at l i hi as ⟨x, hx⟩
    have := hl x hx
    step as ⟨y, ey⟩
    rw [field_val] at ey
    step as ⟨z, ez⟩
    exact ⟨_, rfl, by omega⟩
  · intro it it' n e hn
    simp only [check.levels_bytes_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simp at hn; omega⟩

/-! ## Coins -/

/-- A first coin from the oracle, or a point. -/
def Plain (c : nunatak.proof.Coin nunatak.field.Gf256) : Prop := ∀ s, c ≠ .Weights s
theorem from_ends (x : Slice U8) : nunatak.field.Gf256.Insts.NunatakFieldFieldU8.from_bytes x ⦃ _ => True ⦄ := by
  by_cases h : x.val.length = 32
  · exact spec_mono (laws.from_bytes x h) fun _ _ => trivial
  · have : nunatak.field.Gf256.Insts.NunatakFieldFieldU8.from_bytes x = ok none := laws.from_short x h
    exact this ▸ (spec_ok _).2 trivial
theorem fixed_len_of (o : alloc.vec.Vec U8) (d : Slice U8) (h : o.val.length + d.val.length ≤ 2 ^ 30) :
    code.fixed o d ⦃ r => r.val.length = o.val.length + d.val.length ⦄ :=
  spec_mono (code_fixed_spec o d (by have := usize_big; omega)) fun r e => by simpa using congrArg List.length e
theorem chain_new (D : Draws T) (s v) : check.Chain.new s v ⦃ _ => True ⦄ := by
  have := usize_big
  have : s.val.length = 32 := s.property
  have : v.val.length = 64 := v.property
  unfold check.Chain.new
  simp only [lift, bind_tc_ok]
  refine spec_bind (fixed_len_of _ _ (by simp [*])) fun a ea => ?_
  have la : a.val.length = 32 := by simpa [*] using ea
  refine spec_bind (fixed_len_of _ _ (by simp [*])) fun b eb => ?_
  have lb : b.val.length = 96 := by simpa [*] using eb
  exact spec_bind (D.view _ _ (by simp [Brief]) (by simp [Brief, lb])) fun _ _ => (spec_ok _).2 trivial
theorem chain_coin (D : Draws T) (c : check.Chain) (k : Usize) : check.Chain.coin c k ⦃ Plain ⦄ := by
  unfold check.Chain.coin
  split
  · exact (spec_ok _).2 fun _ => nofun
  refine spec_bind (D.others.2.1 _) fun a _ => ?_
  simp only [lift, bind_tc_ok]
  exact spec_bind (from_ends _) fun _ _ => spec_bind laws.zero fun _ _ => (spec_ok _).2 fun _ => nofun
theorem chain_absorb (D : Draws T) (c : check.Chain) (m : Slice U8) (h : m.val.length ≤ 2 ^ 20) :
    check.Chain.absorb c m ⦃ _ => True ⦄ := by
  have := usize_big
  have : c.salt.val.length = 32 := c.salt.property
  have : c.state.val.length = 64 := c.state.property
  have : check.CHAIN_ROOM.val = 104 := by simp [check.CHAIN_ROOM]
  unfold check.Chain.absorb
  step as ⟨_⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (fixed_len_of _ _ (by simp [*])) fun a ea => ?_
  have la : a.val.length = 32 := by simpa [*] using ea
  refine spec_bind (fixed_len_of _ _ (by simp [*])) fun b eb => ?_
  have lb : b.val.length = 96 := by simpa [*] using eb
  step with code_string_spec b m (by omega) as ⟨d, ed⟩
  have ld : d.val.length ≤ 2 ^ 21 := by have := congrArg List.length ed; simp at this; omega
  exact spec_bind (D.view _ _ (by simp [Brief]) (by simp [Brief]; omega)) fun _ _ => (spec_ok _).2 trivial
theorem coin_bytes_spec (c) (h : Plain c) : check.coin_bytes c ⦃ r => r.val.length ≤ 64 ⦄ := by
  unfold check.coin_bytes
  step with zeros core.clone.CloneU8 (fun _ => rfl) as ⟨o, eo⟩
  cases c with
  | Weights s => exact absurd rfl (h s)
  | Oracle s f => simp only [lift, bind_tc_ok, to_vec_eq]; exact (spec_ok _).2 (by simp)
  | Point p =>
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
    refine spec_bind (laws.to_bytes p _ trivial (show o.val.length = 32 by simp [eo, coin_val])) fun s e => (spec_ok _).2 ?_
    have := congrArg List.length e
    rw [(laws.code _).1] at this
    simpa [gfReading] using this.le.trans (by simp [gfReading])
theorem coin_of_spec (x : Slice U8) (k : Usize) (v) : check.coin_of x k v ⦃ r => ∀ c, r = .Ok c → Plain c ⦄ := by
  unfold check.coin_of
  split <;> dsimp only <;> split
  · simp
  · rename_i c
    have : x.val.length = 64 := by have := first_coin_val; scalar_tac
    simp only [lift, bind_tc_ok, Array.to_slice_mut, Std.uncurry_apply_pair]
    step as ⟨s⟩
    rintro _ ⟨⟩ _; nofun
  · simp
  · refine spec_bind (from_ends x) fun o _ => ?_
    cases o <;> simp [Plain]
theorem coin_slice (x : Slice U8) (hx : x.val.length = 224) (k : Usize) (hk : k.val ≤ 5) {β : Type} (f : Slice U8 → Result β)
    {post : β → Prop} (hf : ∀ s, f s ⦃ post ⦄) : (do
      let (a, n) ← check.coin_place k
      let i ← a + n
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) x { start := a, «end» := i }
      f s) ⦃ post ⦄ := by
  have := usize_big
  have := coin_val; have := first_coin_val
  refine spec_bind (Pₘ := fun p : Usize × Usize => p.1.val + p.2.val ≤ 224) ?_ ?_
  · unfold check.coin_place
    split
    · simp [this]
    · rename_i c
      have : k.val ≠ 0 := fun e => c (UScalar.eq_of_val_eq e)
      step as ⟨a, ea⟩
      step as ⟨b, eb⟩
      rw [coin_val] at eb
      step as ⟨d, ed⟩
      omega
  rintro ⟨a, n⟩ h
  simp only [Std.uncurry_apply_pair]
  step as ⟨i, ei⟩
  step as ⟨s⟩
  exact hf s
theorem shared_spec (D : Draws T) (k) (p : Slice U8) (hp : p.val.length = 8) (v : Std.Array U8 64#usize) :
    check.shared k p v ⦃ s => ∃ f, Mldsa.Gives s f 0 ⦄ := by
  have : v.val.length = 64 := v.property
  unfold check.shared
  simp only [lift, bind_tc_ok]
  exact spec_mono (D.prf _ _ _ (by simp [Brief, hp]) (by simp [Brief, this])) fun _ h => ⟨_, h⟩
/-- The coins so far can be extended by the coin of level k. -/
theorem adapt (D : Draws T) (C : Coins gfReading) (n k : ℕ) (c) (h : Plain c) :
    ∃ C', Nunatak.Check.Early C C' k ∧
      Nunatak.Check.Agrees gfReading nunatak.field.Gf256.Insts.NunatakFieldFieldU8 C' n k c ∧ C'.u0 = C.u0 ∧ C'.v0 = C.v0 := by
  cases c with
  | Weights s => exact absurd rfl (h s)
  | Oracle s d =>
    by_cases e : k = 0
    · by_cases hn : ∃ m : Usize, m.val = n
      · obtain ⟨m, em⟩ := hn
        obtain ⟨v, ev, lv⟩ := spec_imp_exists (D.weights s d m)
        refine ⟨{ C with w := Nunatak.Check.rd gfReading v.val }, ⟨by omega, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩,
          fun _ m' em' => ?_, rfl, rfl⟩
        obtain rfl : m' = m := by scalar_tac
        have := Nunatak.Check.gf_laws.2.2.2.2 s d m' v ev
        refine (congrArg (fun x => x ⦃ u => Nunatak.Check.Held gfReading u.val n (Nunatak.Check.rd gfReading v.val) ⦄) this).mpr ?_
        exact (spec_ok _).2 ⟨by omega, fun _ _ => trivial, fun _ _ => rfl⟩
      · exact ⟨C, .refl C k, fun _ m em => absurd ⟨m, em⟩ hn, rfl, rfl⟩
    · exact ⟨C, .refl C k, fun x => absurd x e, rfl, rfl⟩
  | Point x =>
    by_cases e : 1 ≤ k ∧ k ≤ 5
    · refine ⟨{ C with pts := Function.update C.pts ⟨k - 1, by omega⟩ (gfReading.val x) }, ⟨fun _ => rfl, fun j hj => ?_,
        fun _ => ⟨rfl, rfl⟩⟩, fun _ _ => ⟨trivial, by simp⟩, rfl, rfl⟩
      exact Function.update_of_ne (fun q => by have := congrArg Fin.val q; simp at this; omega) _ _
    · exact ⟨C, .refl C k, fun a b => absurd ⟨a, b⟩ e, rfl, rfl⟩
theorem last_point (C : Coins gfReading) (ρ : nunatak.field.Gf256) :
    ∃ C', Nunatak.Check.Early C C' 5 ∧ gfReading.val ρ = C'.pts 4 ∧ C'.u0 = C.u0 :=
  ⟨{ C with pts := Function.update C.pts 4 (gfReading.val ρ) }, ⟨fun _ => rfl, fun j hj =>
    Function.update_of_ne (fun q => by subst q; simp at hj) _ _, fun _ => ⟨rfl, rfl⟩⟩, by simp, rfl⟩
theorem refuse {α : Type} (e : nunatak.Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α Abort.Insts.CoreConvertFromAbort
      (.Err e) ⦃ r => ∃ x, r = .Err x ⦄ := by
  cases e <;> simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    Abort.Insts.CoreConvertFromAbort.from]
theorem refuse' {α : Type} (e : Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame Abort)
      (.Err e) ⦃ r => ∃ x, r = .Err x ⦄ := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem extend_len (o : alloc.vec.Vec U8) (d : alloc.vec.Vec U8) (h : o.val.length + d.val.length ≤ 2 ^ 30) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o d.deref ⦃ r => r.val.length = o.val.length + d.val.length ⦄ :=
  spec_mono (extend_spec o _ (by have := usize_big; simp; omega)) fun r e => by simp [e]
theorem message_le {n : ℕ} (h : n ≤ 2 ^ 24) {k : ℕ} (hk : k < 5) (f) : (message (R := gfReading) n f k).length ≤ 4096 := by
  have := count_le h hk
  have e : (message (R := gfReading) n f k).length = count n k * 32 := by
    simp only [message, List.length_flatMap, (laws.code _).1]; simp [gfReading]
  omega
theorem shape_ne (a b : nunatak.proof.Shape) :
    core.cmp.PartialEq.ne.trait_default nunatak.proof.Shape.Insts.CoreCmpPartialEqShape a b ⦃ _ => True ⦄ := by
  have : nunatak.proof.Shape.Insts.CoreCmpPartialEqShape.eq a b ⦃ _ => True ⦄ := by
    obtain ⟨r, e, -⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 a.products.deref
      b.products.deref fun x y => by simp)
    have : nunatak.proof.Shape.Insts.CoreCmpPartialEqShape.eq a b = ok r := by
      rw [← e]
      simp [nunatak.proof.Shape.Insts.CoreCmpPartialEqShape.eq, alloc.vec.partial_eq.PartialEqVec.eq,
        core.slice.cmp.PartialEqSlice.eq, UScalar.eq_equiv]
    exact this ▸ (spec_ok _).2 trivial
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  exact spec_bind this fun _ _ => (spec_ok _).2 trivial

theorem prove_total (D : Draws T) (r r' : adder.Rel) (hW : W.val ≤ 1536) (h : RelOk W.val 2501 r) (h' : RelOk W.val 2501 r')
    (k k' s : Std.Array U8 32#usize) (v : Std.Array U8 64#usize) : check.prove r r' W k k' s v ⦃ y =>
      ∀ p, y = .Ok p → p.levels.val.length ≤ 2 ^ 20 ∧ p.coins.val.length ≤ 2 ^ 10 ⦄ := by
  have := levels_val
  unfold check.prove check.prove_loop
  refine spec_bind (lanes_spec r W hW h) fun one cap => spec_bind (lanes_spec r' W hW h') fun two _ =>
    spec_bind (shape_ne _ _) fun b _ => ?_
  split
  · simp
  obtain ⟨y, ey, -⟩ := spec_imp_exists (proves.prover_new one.shape one.factors.deref two.factors.deref ⟨0, 0, 0, 0⟩ cap
    (fun _ _ => trivial) fun _ _ => trivial)
  have new := fun C => ey ▸ proves.prover_new one.shape one.factors.deref two.factors.deref C cap
    (fun _ _ => trivial) fun _ _ => trivial
  simp only [ey, bind_tc_ok, lift, spec_ok] at new ⊢
  cases y with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    exact spec_mono (refuse e) fun _ ⟨_, e⟩ => by simp [e]
  | Ok P =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (shared_spec D k _ rfl v) fun s1 ⟨f1, g1⟩ => spec_bind (shared_spec D k' _ rfl v) fun s2 ⟨f2, g2⟩ =>
    spec_bind (chain_new D s v) fun c _ => spec_bind (levels_bytes_total r hW h) fun _ _ => spec_bind coins_len_of fun n _ => ?_
  let pr := products one.shape
  refine spec_bind (index_loop _ (fun i (x : nunatak.proof.Prover _ _ × _ × _ × check.Chain × alloc.vec.Vec U8 ×
      alloc.vec.Vec U8 × Bool × Abort) => x.2.2.2.2.1.val.length ≤ 4096 * i ∧ x.2.2.2.2.2.1.val.length ≤ 64 * i ∧
      (x.2.2.2.2.2.2.1 = true → ∃ C : Coins gfReading, ProverAt x.1 pr one.factors.deref.val two.factors.deref.val C i ∧
        Mldsa.Gives x.2.1 f1 (Nunatak.Check.place gfReading f1 0 (used pr.sum i)) ∧
        Mldsa.Gives x.2.2.1 f2 (Nunatak.Check.place gfReading f2 0 (if i = 5 then 1 else 0)) ∧
        C.u0 = drawn gfReading f1 0 (offset pr.sum 4) ∧ C.v0 = drawn gfReading f2 0 0))
    (fun x : check.Chain × alloc.vec.Vec U8 × alloc.vec.Vec U8 × Bool × Abort => x.2.1.val.length ≤ 2 ^ 20 ∧
      x.2.2.1.val.length ≤ 320) _ _ _ (by simp)
    ⟨by simp, by simp [alloc.vec.Vec.with_capacity], fun _ => ⟨⟨0, 0, _, _⟩, (new _).2.2, g1, g2, rfl, rfl⟩⟩ ?_ ?_) ?_
  · rintro i it it' ⟨Q, t1, t2, ch, lv, co, okk, why⟩ hi e ⟨l1, l2, hs⟩
    dsimp only at l1 l2 hs
    simp only [check.prove_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    swap; · exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by dsimp only; omega, nofun⟩
    obtain ⟨C, hP, h1, h2, u0, v0⟩ := hs ‹_›
    unfold check.prove_level
    simp only [LawfulMonad.bind_assoc]
    refine spec_bind (chain_coin D ch i) fun cn pl => spec_bind (coin_bytes_spec cn pl) fun cb lc =>
      spec_bind (extend_len co cb (by omega)) fun co' lco => ?_
    obtain ⟨C', ee, ag, u1, v1⟩ := adapt D C pr.length i.val cn pl
    refine spec_bind (proves.prover_level Q pr _ _ C' i.val cn t1 t2 f1 f2 0 0 (hP.congr ee) ag (fun _ => trivial)
      (fun _ => trivial) h1 h2 (u1.trans u0) (v1.trans v0)) ?_
    rintro ⟨m | x, Q', t1', t2'⟩ hr
    · obtain ⟨hk, -, q1, q2, q3, q4⟩ := hr
      have lm : m.val.length ≤ 4096 := by have := congrArg List.length q2; simp at this; exact this ▸ message_le cap.1 hk _
      simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, LawfulMonad.bind_assoc]
      refine spec_bind (chain_absorb D ch m.deref (by simp; omega)) fun ch' _ => spec_bind (extend_len lv m (by omega)) fun lv' ll => ?_
      exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by dsimp only; omega,
        fun _ => ⟨C', q1, q3, q4, u1.trans u0, v1.trans v0⟩⟩
    · simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, LawfulMonad.bind_assoc]
      refine spec_bind (refuse x) ?_
      rintro _ ⟨z, rfl⟩
      exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by dsimp only; omega, nofun⟩
  · rintro it it' ⟨Q, t1, t2, ch, lv, co, okk, why⟩ e ⟨l1, l2, -⟩
    simp only [check.prove_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by dsimp only at l1 ⊢; omega, by dsimp only at l2 ⊢; omega⟩
  rintro ⟨ch, lv, co, okk, why⟩ ⟨l1, l2⟩
  dsimp only at l1 l2
  simp only [Std.uncurry_apply_pair]
  split
  · exact spec_bind (chain_coin D ch _) fun cn pl => spec_bind (coin_bytes_spec cn pl) fun cb lc =>
      spec_bind (extend_len co cb (by omega)) fun co' lco => (spec_ok _).2 (by rintro _ ⟨⟩; exact ⟨l1, by dsimp only; omega⟩)
  · simp

theorem first_total (D : Draws T) (r : adder.Rel) (hW : W.val ≤ 1536) (h : RelOk W.val 2501 r) (k : Std.Array U8 32#usize)
    (v : Std.Array U8 64#usize) (c : Slice U8) : check.first r W k v c ⦃ _ => True ⦄ := by
  have := levels_val
  unfold check.first check.first_loop
  refine spec_bind coins_len_of fun n en => ?_
  split
  · simp
  have lc : c.val.length = 224 := by scalar_tac
  refine spec_bind (lanes_spec r W hW h) fun one cap => ?_
  obtain ⟨y, ey, -⟩ := spec_imp_exists (proves.first_new one.shape one.factors.deref one.linear.deref ⟨0, 0, 0, 0⟩ 0 cap
    (fun _ _ => trivial) fun _ _ => trivial)
  have new := fun C g => ey ▸ proves.first_new one.shape one.factors.deref one.linear.deref C g cap
    (fun _ _ => trivial) fun _ _ => trivial
  simp only [ey, bind_tc_ok, lift, spec_ok] at new ⊢
  cases y with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    exact spec_mono (refuse e) fun _ _ => trivial
  | Ok P =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (shared_spec D k _ rfl v) fun s ⟨f, g⟩ => ?_
  let pr := products one.shape
  let I (i : ℕ) (V : nunatak.proof.First nunatak.field.Gf256 U8) : Prop := ∃ C : Coins gfReading,
    SideAt V.side true pr one.factors.deref.val one.linear.deref.val C (given₁ pr.sum (drawn gfReading f 0)) i ∧
      C.u0 = drawn gfReading f 0 (offset pr.sum 4)
  refine spec_bind (index_loop _ (fun i (x : nunatak.proof.First _ _ × _ × Bool × Abort) => x.2.2.1 = true → I i x.1 ∧
      Mldsa.Gives x.2.1 f (Nunatak.Check.place gfReading f 0 (used pr.sum i))) (fun x : _ × Bool × Abort => x.2.1 = true → I 5 x.1) _ _ _
    (by simp) (fun _ => ⟨⟨⟨0, 0, _, 0⟩, (new _ _).2, rfl⟩, g⟩) ?_ ?_) ?_
  · rintro i it it' ⟨Q, t, okk, why⟩ hi e hs
    simp only [check.first_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    swap; · exact (spec_ok _).2 ⟨_, rfl, nofun⟩
    obtain ⟨⟨C, hP, u0⟩, h1⟩ := hs ‹_›
    unfold check.first_level
    refine spec_bind (Pₘ := fun x : core.result.Result Unit Abort × _ × _ => x.1 = .Ok () → I (i.val + 1) x.2.1 ∧
      Mldsa.Gives x.2.2 f (Nunatak.Check.place gfReading f 0 (used pr.sum (i.val + 1)))) ?_ ?_
    · refine coin_slice c lc i (by omega) _ fun s => spec_bind (coin_of_spec s i v) ?_
      rintro (cn | x) pl
      · obtain ⟨C', ee, ag, u1, -⟩ := adapt D C pr.length i.val cn (pl _ rfl)
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        refine spec_bind (proves.first_level Q pr _ _ C' i.val cn t f 0 (hP.congr ee fun _ _ => rfl) ag (fun _ => trivial) h1
          (u1.trans u0)) ?_
        rintro ⟨⟨⟩ | x, Q', t'⟩ hr
        · simp only [Std.uncurry_apply_pair, bind_tc_ok]
          exact (spec_ok _).2 fun _ => ⟨⟨C', hr.2.2.1, u1.trans u0⟩, hr.2.2.2⟩
        · simp only [Std.uncurry_apply_pair, bind_tc_ok]
          exact spec_bind (refuse x) fun _ ⟨_, e⟩ => (spec_ok _).2 (by simp [e])
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        exact spec_bind (refuse' x) fun _ ⟨_, e⟩ => (spec_ok _).2 (by simp [e])
    rintro ⟨⟨⟩ | x, Q', t'⟩ hr
    · exact (spec_ok _).2 ⟨_, rfl, fun _ => hr rfl⟩
    · exact (spec_ok _).2 ⟨_, rfl, nofun⟩
  · rintro it it' ⟨Q, t, okk, why⟩ e hs
    simp only [check.first_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, fun x => this ▸ (hs x).1⟩
  rintro ⟨Q, okk, why⟩ hs
  simp only [Std.uncurry_apply_pair]
  split
  swap; · simp
  obtain ⟨C, hP, u0⟩ := hs ‹_›
  refine coin_slice c lc _ (by omega) _ fun s => spec_bind (coin_of_spec s _ v) ?_
  rintro ((_ | _ | ρ) | x) -
  iterate 2 simp [core.result.Result.Insts.CoreOpsTry.branch]
  · obtain ⟨C', ee, e4, u1⟩ := last_point C ρ
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (proves.first_finish Q pr _ _ C' f 0 5 ρ (hP.congr ee fun _ _ => rfl) trivial e4 (u1.trans u0)) ?_
    rintro (p | x) -
    · simp [core.result.Result.Insts.CoreOpsTry.branch]
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      exact spec_mono (refuse x) fun _ _ => trivial
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    exact spec_mono (refuse' x) fun _ _ => trivial

theorem second_total (D : Draws T) (r : adder.Rel) (hW : W.val ≤ 1536) (h : RelOk W.val 2501 r) (k s : Std.Array U8 32#usize)
    (v : Std.Array U8 64#usize) (x : Slice U8) : check.second r W k s v x ⦃ y =>
      ∀ p, y = .Ok p → p.2.val.length ≤ 2 ^ 10 ⦄ := by
  have := levels_val
  have := field_val
  have := usize_big
  unfold check.second check.second_loop nunatak.proof.Shape.slots nunatak.proof.Shape.slots_loop
  refine spec_bind (lanes_spec r W hW h) fun one cap => spec_bind (sum_loop _ cap.1 _ fun _ _ => rfl) fun n en =>
    spec_bind (sent_spec n (en ▸ cap.1)) fun cs ⟨lcs, hcs⟩ => ?_
  obtain ⟨y, ey, -⟩ := spec_imp_exists (proves.second_new one.shape one.factors.deref one.linear.deref ⟨0, 0, 0, 0⟩ 0 cap
    (fun _ _ => trivial) fun _ _ => trivial)
  have new := fun C g => ey ▸ proves.second_new one.shape one.factors.deref one.linear.deref C g cap
    (fun _ _ => trivial) fun _ _ => trivial
  simp only [ey, bind_tc_ok, lift, spec_ok] at new ⊢
  cases y with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    exact spec_mono (refuse e) fun _ ⟨_, e⟩ => by simp [e]
  | Ok P =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (shared_spec D k _ rfl v) fun t ⟨f, g⟩ => spec_bind (chain_new D s v) fun c _ =>
    spec_bind coins_len_of fun n _ => ?_
  let pr := products one.shape
  let I (i : ℕ) (V : nunatak.proof.Second nunatak.field.Gf256 U8) : Prop := ∃ (C : Coins gfReading) (ms : Fin 5 → ℕ → _),
    SideAt V.side false pr one.factors.deref.val one.linear.deref.val C (given₂ pr.sum ms) i ∧ C.v0 = drawn gfReading f 0 0
  refine spec_bind (index_loop _ (fun i (y : nunatak.proof.Second _ _ × _ × check.Chain × alloc.vec.Vec U8 × Usize × Bool × Abort) =>
      y.2.2.2.1.val.length ≤ 64 * i ∧ (y.2.2.2.2.2.1 = true → I i y.1 ∧
        Mldsa.Gives y.2.1 f (Nunatak.Check.place gfReading f 0 (if i = 5 then 1 else 0))))
    (fun y : _ × check.Chain × alloc.vec.Vec U8 × Usize × Bool × Abort => y.2.2.1.val.length ≤ 320 ∧
      (y.2.2.2.2.1 = true → I 5 y.1)) _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], fun _ => ⟨⟨⟨0, 0, 0, _⟩, 0, (new _ _).2, rfl⟩, g⟩⟩ ?_ ?_) ?_
  · rintro i it it' ⟨Q, t, ch, co, a, okk, why⟩ hi e ⟨l1, hs⟩
    dsimp only at l1 hs
    simp only [check.second_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    swap; · exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, nofun⟩
    obtain ⟨⟨C, ms, hP, v0⟩, h1⟩ := hs ‹_›
    step with vec_at cs i (by omega) as ⟨m, hm⟩
    have := hcs m hm
    step as ⟨len, el⟩
    rw [field_val] at el
    unfold check.second_level
    refine spec_bind (Pₘ := fun y : core.result.Result (alloc.vec.Vec U8) Abort × _ × check.Chain × Usize × _ => ∀ u, y.1 = .Ok u →
      u.val.length ≤ 64 ∧ I (i.val + 1) y.2.1 ∧
      Mldsa.Gives y.2.2.2.2 f (Nunatak.Check.place gfReading f 0 (if i.val + 1 = 5 then 1 else 0))) ?_ ?_
    · refine spec_bind (read_spec x a len) ?_
      rintro ⟨y, a'⟩ hy
      by_cases q : a.val + len.val ≤ x.val.length
      · obtain ⟨z, rfl, ez, -⟩ := (if_pos q).mp hy
        simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        refine spec_bind (chain_coin D ch i) fun cn pl => spec_bind (coin_bytes_spec cn pl) fun cb lc => ?_
        obtain ⟨C', ee, ag, -, v1⟩ := adapt D C pr.length i.val cn pl
        refine spec_bind (proves.second_level Q pr _ _ C' ms i.val cn z t f 0 (hP.congr ee fun _ _ => rfl) ag (fun _ => trivial) h1
          (v1.trans v0)) ?_
        rintro ⟨⟨⟩ | w, Q', t'⟩ hr
        · obtain ⟨_, -, -, q1, q2⟩ := hr
          simp only [Std.uncurry_apply_pair, bind_tc_ok]
          exact spec_bind (chain_absorb D ch z (by simp [ez]; omega)) fun _ _ => (spec_ok _).2
            (by rintro _ ⟨⟩; exact ⟨lc, ⟨C', _, q1, v1.trans v0⟩, q2⟩)
        · simp only [Std.uncurry_apply_pair, bind_tc_ok]
          exact spec_bind (refuse w) fun _ ⟨_, e⟩ => (spec_ok _).2 (by simp [e])
      · obtain ⟨rfl, -⟩ := (if_neg q).mp hy
        simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        exact spec_bind (refuse' _) fun _ ⟨_, e⟩ => (spec_ok _).2 (by simp [e])
    rintro ⟨u | w, Q', ch', a', t'⟩ hr
    · obtain ⟨q1, q2⟩ := hr u rfl
      simp only [Std.uncurry_apply_pair]
      exact spec_bind (extend_len co u (by omega)) fun co' l => (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, fun _ => q2⟩
    · exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, nofun⟩
  · rintro it it' ⟨Q, t, ch, co, a, okk, why⟩ e ⟨l1, hs⟩
    simp only [check.second_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by dsimp only at l1 ⊢; omega, fun x => levels_val ▸ (hs x).1⟩
  rintro ⟨Q, ch, co, a, okk, why⟩ ⟨l1, hs⟩
  dsimp only at l1 hs
  simp only [Std.uncurry_apply_pair]
  split
  swap; · simp
  obtain ⟨C, ms, hP, -⟩ := hs ‹_›
  split
  · simp
  refine spec_bind (chain_coin D ch _) fun cn pl => spec_bind (coin_bytes_spec cn pl) fun cb lc =>
    spec_bind (extend_len co cb (by omega)) fun co' lco => ?_
  rcases cn with _ | _ | ρ
  iterate 2 simp
  obtain ⟨C', ee, e4, -⟩ := last_point C ρ
  refine spec_bind (proves.second_finish Q pr _ _ C' ms 5 ρ (hP.congr ee fun _ _ => rfl) trivial e4) ?_
  rintro (p | x) -
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    exact (spec_ok _).2 (by rintro _ ⟨⟩; dsimp only; omega)
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    exact spec_mono (refuse x) fun _ ⟨_, e⟩ => by simp [e]

theorem pair_bytes_total (p : nunatak.field.Gf256 × nunatak.field.Gf256) : check.pair_bytes p ⦃ _ => True ⦄ := by
  have := field_val
  have len : ∀ (g : nunatak.field.Gf256) (s : Slice U8), s.val.length = 32 →
      nunatak.field.Gf256.Insts.NunatakFieldFieldU8.to_bytes g s ⦃ t => t.val.length = 32 ⦄ := fun g s h =>
    spec_mono (laws.to_bytes g s trivial h) fun t e => by
      have := congrArg List.length e
      rw [(laws.code _).1] at this
      simpa [gfReading] using this
  obtain ⟨g, g'⟩ := p
  unfold check.pair_bytes
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut]
  rw [if_pos (by simp [this])]
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (len g _ (by simp [List.slice, this])) fun s _ => ?_
  rw [if_pos (by simp [this])]
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  exact spec_bind (len g' _ (by simp [this])) fun _ _ => (spec_ok _).2 trivial
theorem pair_from_total (x : Slice U8) : check.pair_from x ⦃ _ => True ⦄ := by
  have := field_val
  unfold check.pair_from
  step as ⟨i, ei⟩
  split
  · simp
  have : x.val.length = 64 := by scalar_tac
  step as ⟨s⟩
  refine spec_bind (from_ends s) fun o _ => ?_
  step as ⟨t⟩
  refine spec_bind (from_ends t) fun o' _ => ?_
  cases o <;> cases o' <;> simp

end Refine.Stateless.Total
