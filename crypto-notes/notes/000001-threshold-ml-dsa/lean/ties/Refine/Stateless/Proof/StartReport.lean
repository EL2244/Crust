import Refine.Stateless.Proof.StartBase
import Refine.Stateless.Proof.LinkFact
/-! # Reports, and the roundings of a session for nonces -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open _root_.Nunatak (NoncePiece)
open Refine.Nunatak (H IsMat IsNonce IsTag RustTag IsKey IsChallenge Clears vec_read slice_read vec_write set_at zeros vec_fill
  nats_iff ints_iff below_iff val_of_cast clone32 clone64 Q_val q_val)

theorem parties_val : params.PARTIES.val = 4 := by unfold params.PARTIES; rfl

/-- A list of blocks of one length, read at a block and a place. -/
theorem block_at {α : Type} {x : List U32} {L : ℕ} {ps : List α} {g : α → Fin L → ℕ}
    (h : nats x = ps.flatMap fun r => .ofFn (g r)) : x.length = L * ps.length ∧
    ∀ i (hi : i < ps.length) (k : Fin L), (x[L * i + k.val]!).val = g ps[i] k := by
  obtain ⟨l, e⟩ := blocks_at (fun r => List.ofFn (g r)) L (fun _ => List.length_ofFn) ps
  rw [← h, nats_length] at l
  refine ⟨l, fun i hi k => ?_⟩
  have := e i hi k k.2
  have lt : L * i + k.val < x.length := by
    have := k.2; have : L * (i + 1) ≤ L * ps.length := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at this; omega
  rw [← h, List.getElem?_ofFn, dif_pos k.2, nats, List.getElem?_map, List.getElem?_eq_getElem lt, bang] at this
  exact Option.some.inj this

/-- A loop that copies block i of h into bytes. -/
theorem narrow_loop (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (n i : Usize) (h : Slice U32) (o : alloc.vec.Vec U8) {m : ℕ} [NeZero m] {L : ℕ} (x : Fin L → ZMod m) (hm : m ≤ 256)
    (hn : n.val = L) (ho : o.val.length = L) (hl : L * (i.val + 1) ≤ h.val.length)
    (hx : ∀ k : Fin L, (h.val[L * i.val + k.val]!).val = (x k).val)
    (hb : ∀ it w, body (it, w) = do
      let (o, it') ← nextOf it
      match o with
      | none => ok (done w)
      | some c =>
        let i1 ← n * i
        let i2 ← i1 + c
        let i3 ← Slice.index_usize h i2
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U8) w c
        let i4 ← Std.lift (UScalar.cast .U8 i3)
        ok (cont (it', back i4))) : loop body (⟨0#usize, n⟩, o) ⦃ w => Below m w.val x ⦄ := by
  have hu : h.val.length ≤ Usize.max := h.property
  rw [Nat.mul_succ] at hl
  refine spec_mono (vec_fill _ id id (fun j (v : U8) => ∀ hj : j < L, v.val = (x ⟨j, hj⟩).val) _ _ o (by simp) (by omega) ?_ ?_) ?_
  · intro c it it' z _ hc e lz _
    simp only [id, hb, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, e1⟩
    rw [hn] at e1
    step as ⟨i2, e2⟩
    step with slice_read as ⟨i3, e3⟩
    step with vec_write z c (by omega) as ⟨u, back, _, hw⟩
    step as ⟨i4, e4⟩
    refine ⟨i4, _, fun hj => ?_, hw i4, rfl⟩
    have := hx ⟨c.val, hj⟩
    have lt := ZMod.val_lt (x ⟨c.val, hj⟩)
    rw [e4, UScalar.cast_val_eq, e3, e2, e1, this]
    exact Nat.mod_eq_of_lt (by simp; omega)
  · intro it it' z e
    simp [hb, e]
  rintro _ ⟨v, rfl, lv, hv, -⟩
  exact below_iff.2 ⟨by simp [lv, ho], fun k => hv k (by simp) (by have := k.2; omega) k.2⟩

/-- The items of a session, as the run holds them. -/
theorem items_at {s : link.Session} (hv : (listing s).Valid) : s.items.val.length = (listing s).listed.length ∧
    s.items.val.length ≤ 64 ∧ ∀ i (hi : i < s.items.val.length) (hi' : i < (listing s).listed.length),
      s.items.val[i].1.val = (listing s).listed[i].1.val ∧ s.items.val[i].2.val = (listing s).listed[i].2.val := by
  refine ⟨by simp [Listing.listed, listing], by simpa [listing] using hv.length_le, fun i hi hi' => ?_⟩
  have := congrArg (·[i]?) (hv.listed_val.trans (rfl : _ = s.items.val.map fun x => (x.1.val, x.2.val)))
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi, Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at this
  exact ⟨this.1.symm, this.2.symm⟩

theorem roundings_spec (r : party.Run) (h : Slice U32) (g : Item → Vec 5 (ZMod 8)) (hv : (listing r.session).Valid)
    (h0 : r.report.val = []) (hh : nats h.val = ((listing r.session).listed.flatMap fun i => .ofFn fun j => (g i j).val)) :
    party.Run.record_roundings r h ⦃ r' => r' = { r with report := r'.report } ∧
      List.Forall₂ IsTold r'.report.val ((listing r.session).listed.map fun i => .rounding i.1 (g i)) ⦄ := by
  obtain ⟨li, l64, hi⟩ := items_at hv
  obtain ⟨lh, hh⟩ := block_at hh
  have := usize_big
  unfold party.Run.record_roundings party.Run.record_roundings_loop0
  refine spec_bind (index_loop _ (fun j (v : alloc.vec.Vec link.Fact) => List.Forall₂ IsTold v.val
    (((listing r.session).listed.take j).map fun i => .rounding i.1 (g i)))
    (fun v => List.Forall₂ IsTold v.val ((listing r.session).listed.map fun i => .rounding i.1 (g i))) _ _ _ (by simp)
    (by simp [h0]) ?_ ?_) fun v hv => (spec_ok _).2 ⟨rfl, hv⟩
  · intro i it it' v lt en hv
    have lt : i.val < r.session.items.val.length := by simpa using lt
    have lv : v.val.length = i.val := by rw [hv.length_eq]; simp; omega
    simp only [party.Run.record_roundings_loop0.body, vec_wipe, en, bind_tc_ok]
    step with zeros core.clone.CloneU8 (fun _ => rfl) as ⟨o, eo⟩
    unfold party.Run.record_roundings_loop0_loop0
    refine spec_bind (narrow_loop _ _ i h o (g ((listing r.session).listed[i.val]'(li ▸ lt))) (by norm_num) nonce_len
      (by rw [eo, List.length_replicate, nonce_len]) (by rw [lh]; exact Nat.mul_le_mul_left _ (by omega)) (hh _ _) fun _ _ => rfl) fun w hw => ?_
    step as ⟨ν, a, e1⟩
    step as ⟨v', ev⟩
    refine ⟨_, rfl, ?_⟩
    rw [ev, List.take_add_one, List.getElem?_eq_getElem (li ▸ lt), List.map_append]
    exact List.rel_append hv (.cons ⟨by rw [← (hi _ lt (li ▸ lt)).1, ← e1], hw⟩ .nil)
  · intro it it' v en hv
    simp only [party.Run.record_roundings_loop0.body, vec_wipe, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [li])] at hv⟩

variable [nunatak_stateless.Ext] {O : Oracles} {K : Keys} {e : Party} {k : keys.Keys}

theorem directed_loop (R : Runs O) (hm : K.Z.mac = O.mac) (hk : HoldsKeys K e k) (me : Usize) (he : me.val = e)
    (mu : Std.Array U8 64#usize) (f : link.Fact) (y : Told) (hf : IsTold f y) :
    party.Run.reported_loop0_loop0 ⟨0#usize, params.PARTIES⟩ me mu k f (Array.repeat 4#usize (Array.repeat 32#usize 0#u8))
      ⦃ k' d => k' = k ∧ d.val.flatMap (bytes ·.val) = (List.range 4).flatMap fun x =>
        if x = e.val ∨ K.M.lacks e x then List.replicate 32 0 else K.Z.directed (bytes mu.val) e e x y ⦄ := by
  have hp := parties_val
  unfold party.Run.reported_loop0_loop0
  refine index_loop _ (fun j (d : Std.Array (Std.Array U8 32#usize) 4#usize) => ∀ x < 4, bytes (d.val[x]!).val =
    if j ≤ x ∨ x = e.val ∨ K.M.lacks e x then List.replicate 32 0 else K.Z.directed (bytes mu.val) e e x y)
    _ _ _ _ (by simp) ?_ ?_ ?_
  · intro x hx
    rw [if_pos (.inl (by simp)), Array.repeat_val, getElem!_pos _ _ (by simpa using hx), List.getElem_replicate,
      Array.repeat_val, bytes, List.map_replicate]
    rfl
  · intro i it it' d hi en hd
    have l4 : d.val.length = 4 := d.property
    have same (c : i.val = e.val ∨ K.M.lacks e i.val) (x : ℕ) (hx : x < 4) : bytes (d.val[x]!).val =
        if i.val + 1 ≤ x ∨ x = e.val ∨ K.M.lacks e x then List.replicate 32 0 else K.Z.directed (bytes mu.val) e e x y := by
      rw [hd x hx]
      refine if_congr ⟨fun h => ?_, fun h => h.imp_left (by omega)⟩ rfl rfl
      by_cases z : x = i.val
      · exact .inr (z ▸ c)
      · exact h.imp_left (by omega)
    simp only [party.Run.reported_loop0_loop0.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · rename_i c
      have c : i.val ≠ e.val := fun h => by simp [UScalar.eq_of_val_eq (h.trans he.symm)] at c
      step as ⟨b, eb⟩
      have eb : b = K.M.lacks e i.val := by rw [eb, bang]; exact (hk.marks ⟨i.val, by omega⟩).1
      split
      · rename_i lack
        exact (spec_ok _).2 ⟨_, rfl, same (.inr (eb ▸ lack))⟩
      rename_i held
      step as ⟨p, ep⟩
      step with directed_spec R K.Z e p k.kd mu me i f y hm hk.me.2.1 (by
        rw [if_pos he.symm, ep, ← getElem!_pos]
        exact (hk.others ⟨i.val, by omega⟩ fun h => c (congrArg Fin.val h)).2.1) hf as ⟨a, ea⟩
      step as ⟨d', ed⟩
      refine ⟨_, rfl, fun x hx => ?_⟩
      rw [ed, Array.set_val_eq, set_at _ _ _ _ (by omega)]
      split
      · rename_i x0; subst x0; rw [if_neg (by rw [← eb]; simp [c, held]), ea, he]
      · rw [hd x hx]; exact if_congr (or_congr_left (by omega)) rfl rfl
    · rename_i c
      have c : i.val = e.val := by rw [← he]; simpa using c
      exact (spec_ok _).2 ⟨_, rfl, same (.inl c)⟩
  · intro it it' d en hd
    have l4 : d.val.length = 4 := d.property
    simp only [party.Run.reported_loop0_loop0.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    have : d.val.map (bytes ·.val) = (List.range 4).map fun x =>
        if x = e.val ∨ K.M.lacks e x then List.replicate 32 0 else K.Z.directed (bytes mu.val) e e x y := by
      refine List.ext_getElem (by simp [l4]) fun x h1 h2 => ?_
      have hx : x < 4 := by simpa using h2
      rw [List.getElem_map, List.getElem_map, List.getElem_range, bang, hd x hx]
      exact if_congr (or_iff_right (by omega)) rfl rfl
    rw [List.flatMap_def, this, ← List.flatMap_def]

theorem reported_spec (R : Runs O) (hm : K.Z.mac = O.mac) (hk : HoldsKeys K e k) (r : party.Run) (told : List Told)
    (he : r.me.val = e) (ht : List.Forall₂ IsTold r.report.val told) (hl : told.length < 2 ^ 20) :
    party.Run.reported r k ⦃ l => List.Forall₂ (fun (x : link.Reported) f => IsTold x.fact f ∧
      reportBytes x f.bytes = K.report (bytes r.mu.val) e f) l.val (told.drop r.reported_until.val) ⦄ := by
  obtain ⟨ll, hg⟩ := List.forall₂_iff_get.1 ht
  have := usize_big
  unfold party.Run.reported party.Run.reported_loop0
  refine span_loop stepsSize _ (fun j (x : keys.Keys × alloc.vec.Vec link.Reported) => x.1 = k ∧ List.Forall₂
    (fun (x : link.Reported) f => IsTold x.fact f ∧ reportBytes x f.bytes = K.report (bytes r.mu.val) e f) x.2.val
    ((told.take j).drop r.reported_until.val)) _ _ _ _ ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨k', out⟩ lo hi en ⟨rfl, ho⟩
    have hi : i.val < r.report.val.length := by simpa using hi
    have lo' : out.val.length ≤ told.length := by have := ho.length_eq; simp at this; omega
    simp only [party.Run.reported_loop0.body, vec_wipe, en, bind_tc_ok]
    step as ⟨f, ef⟩
    have hf : IsTold f (told[i.val]'(ll ▸ hi)) := ef ▸ hg _ hi _
    step with directed_loop R hm hk r.me he r.mu f _ hf as ⟨k2, d, e2, ed⟩
    subst e2
    step with cookie_spec R K.Z e k2.cookie k2.kd r.mu f _ hm hk.me.2.1 hk.me.2.2.2 hf as ⟨c, ec⟩
    step as ⟨f', ef'⟩
    step as ⟨out', eo⟩
    refine .inl ⟨_, rfl, rfl, ?_⟩
    rw [eo, List.take_add_one, List.getElem?_eq_getElem (ll ▸ hi), List.drop_append_of_le_length (by simp; omega)]
    exact List.rel_append ho (.cons ⟨ef' ▸ hf, by simp only [reportBytes, Keys.report, ec, ed]⟩ .nil)
  · rintro it it' ⟨k', out⟩ en ⟨-, ho⟩
    simp only [party.Run.reported_loop0.body, vec_wipe, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [← ll])] at ho⟩

end Refine.Stateless
