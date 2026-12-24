import Refine.Gyre.Proof.Transport
import Rust.Gyre.Funs.Deal
/-! # deal.rs: dealings of degree f, their test and extraction -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre Rust
open _root_.Gyre Classical
set_option linter.unusedSectionVars false

variable [X : Ext] {O : Party.Oracles}
@[step] theorem parcel_head_spec (hA : Answers O) : deal.PARCEL_HEAD ⦃ n => n.val = 1664 ⦄ := by
  unfold deal.PARCEL_HEAD
  refine spec_bind (seal_bytes_spec hA) fun n en => ?_
  step*
theorem BatchIs.length {s : deal.Shape} {B : Party.Batch} (hs : BatchIs s B) : s.listed.val.length = B.listed.length := by
  rw [← hs.listed]; simp [nats]
theorem Sane.headerLen {B : Party.Batch} (hB : Sane B) : B.headerLen ≤ 2 ^ 14 := by
  have := hB.few; have := hB.many
  unfold Party.Batch.headerLen Party.packedLen; omega
theorem Sane.parcelLen {B : Party.Batch} (hB : Sane B) (i l : ℕ) : B.parcelLen i l ≤ 2 ^ 26 := by
  have := hB.len
  unfold Party.Batch.parcelLen Party.packedLen Party.parcelHead; split_ifs <;> omega
theorem shape_clone (s : deal.Shape) : deal.Shape.Insts.CoreCloneClone.clone s = .ok s := by
  simp [deal.Shape.Insts.CoreCloneClone.clone, array_clone, clone32, vec_clone, lift]
@[step] theorem seeded_spec (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (hB : Sane B) (dealer receiver : U32)
    (hd : dealer.val ∈ B.listed) (hr : receiver.val ∈ B.listed) :
    deal.Shape.seeded s dealer receiver ⦃ b => b = true ↔ receiver.val ∈ B.seeded dealer.val ⦄ := by
  unfold deal.Shape.seeded
  have big := @usize_big
  have few := hB.few; have many := hB.many; have ll := hs.length; have hf := hs.f
  have nd : (nats s.listed.deref.val).Nodup := by rw [deref_val, hs.listed]; exact hB.nodup
  have := List.idxOf_lt_length_of_mem hd; have := List.idxOf_lt_length_of_mem hr
  refine spec_bind (place_spec _ receiver nd) fun i ei => ?_
  rw [deref_val, hs.listed] at ei
  step as ⟨a, ea⟩
  refine spec_bind (place_spec _ dealer nd) fun j ej => ?_
  rw [deref_val, hs.listed] at ej
  step as ⟨b, eb⟩; step as ⟨g, eg⟩
  have eg : g.val = (B.listed.idxOf receiver.val + B.listed.length - B.listed.idxOf dealer.val) % B.listed.length := by
    rw [eg, eb, ea, ei, ej, vec_len_val, ll]
  simp only [Party.Batch.seeded, List.mem_filter, hr, true_and, ← eg, decide_eq_true_eq]
  split
  · step as ⟨c, ec⟩
    constructor <;> intro <;> scalar_tac
  · exact (spec_ok _).2 ⟨nofun, fun h => by scalar_tac⟩
@[step] theorem seeded_parties_spec (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (hB : Sane B) (dealer : U32)
    (hd : dealer.val ∈ B.listed) :
    deal.Shape.seeded_parties s dealer ⦃ l => nats l.val = B.seeded dealer.val ⦄ := by
  unfold deal.Shape.seeded_parties deal.Shape.seeded_parties_loop
  have big := @usize_big
  have few := hB.few; have ll := hs.length
  refine index_loop _ (fun k (x : alloc.vec.Vec U32) => x.val.length ≤ k ∧
    nats x.val = (B.listed.take k).filter (· ∈ B.seeded dealer.val)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro k it it' x hk e ⟨h1, h2⟩
    have hk : k.val < s.listed.val.length := by simpa using hk
    obtain ⟨e1, e2⟩ := listed_at hs hk
    rw [List.getD_eq_getElem _ _ (ll ▸ hk)] at e1
    simp only [deal.Shape.seeded_parties_loop.body, e, bind_tc_ok]
    rw [List.take_add_one, List.getElem?_eq_getElem (ll ▸ hk), List.filter_append, ← h2, e1]
    step as ⟨p, ep⟩
    rw [← ep] at e2 ⊢
    refine spec_bind (seeded_spec s B hs hB dealer p hd e2) fun b eb => ?_
    split <;> rename_i h
    · step as ⟨p', ep'⟩; step as ⟨y, ey⟩
      exact ⟨_, rfl, by scalar_tac, by simp [ey, nats, eb.1 h, ep', ← ep]⟩
    · exact (spec_ok _).2 ⟨_, rfl, h1.trans (Nat.le_succ _), by simp [mt eb.2 h]⟩
  · rintro it it' x e ⟨-, h⟩
    simp only [deal.Shape.seeded_parties_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h, List.take_of_length_le (by simp [ll])]
    exact List.filter_congr fun l hl => by simp [Party.Batch.seeded, hl]
theorem seeded_sub {B : Party.Batch} (i : ℕ) : (B.seeded i).Sublist B.listed := List.filter_sublist
/-- A dealer has `f + 1` seeded parties. -/
theorem seeded_length {B : Party.Batch} (hB : Sane B) {i : ℕ} (hi : i ∈ B.listed) : (B.seeded i).length = B.f + 1 := by
  have many := hB.many; have hf := hB.f
  have hd := List.idxOf_lt_length_of_mem hi
  unfold Party.Batch.seeded
  generalize B.listed.idxOf i = d at *
  have e : B.listed = (List.range B.listed.length).map (B.listed.getD · 0) :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getD_eq_getElem?_getD, h1]
  have idx : ∀ k ∈ List.range B.listed.length, B.listed.idxOf (B.listed.getD k 0) = k := fun k hk => by
    rw [List.getD_eq_getElem _ _ (List.mem_range.1 hk)]; exact hB.nodup.idxOf_getElem _ _
  conv_lhs => arg 1; arg 2; rw [e]
  rw [List.filter_map, List.length_map, List.filter_congr (q := fun k => decide (1 ≤ (k + B.listed.length - d) % B.listed.length ∧
    (k + B.listed.length - d) % B.listed.length ≤ B.f + 1)) fun k hk => by simp only [Function.comp, idx k hk]]
  generalize B.listed.length = m at *
  have md (x : ℕ) (h : x < 2 * m) : x % m = if x < m then x else x - m := by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Eq.trans ?_ (show (Finset.Icc 1 (B.f + 1)).card = B.f + 1 by simp)
  refine Finset.card_bij' (fun k _ => (k + m - d) % m) (fun g _ => (g + d) % m) (fun k hk => ?_) (fun g hg => ?_) (fun k hk => ?_)
    fun g hg => ?_
  · simpa using (List.mem_filter.1 (List.mem_toFinset.1 hk)).2
  · rw [Finset.mem_Icc] at hg
    have : ((g + d) % m + m - d) % m = g := by rw [md (g + d) (by omega)]; split <;> rw [md _ (by omega)] <;> split <;> omega
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, this, decide_eq_true_eq]
    exact ⟨Nat.mod_lt _ (by omega), hg⟩
  · have := List.mem_range.1 (List.mem_filter.1 (List.mem_toFinset.1 hk)).1
    show ((k + m - d) % m + d) % m = k
    rw [md (k + m - d) (by omega)]; split <;> rw [md _ (by omega)] <;> split <;> omega
  · rw [Finset.mem_Icc] at hg
    show ((g + d) % m + m - d) % m = g
    rw [md (g + d) (by omega)]; split <;> rw [md _ (by omega)] <;> split <;> omega
@[step] theorem header_len_spec (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (hB : Sane B) :
    deal.Shape.header_len s ⦃ n => n.val = B.headerLen ⦄ := by
  unfold deal.Shape.header_len
  have big := @usize_big
  have few := hB.few; have many := hB.many; have ll := hs.length; have hf := hs.f; have := Sane.headerLen hB
  step as ⟨a, ea⟩; step as ⟨b, eb⟩; step as ⟨c, ec⟩; step as ⟨d, ed⟩
  have : a.val + d.val = B.headerLen := by rw [ea, ed, ec, eb, vec_len_val, ll, hf]; rfl
  step*
@[step] theorem parcel_len_spec (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (hB : Sane B) (dealer receiver : U32)
    (hd : dealer.val ∈ B.listed) (hr : receiver.val ∈ B.listed) (hA : Answers O) :
    deal.Shape.parcel_len s dealer receiver ⦃ n => n.val = B.parcelLen dealer.val receiver.val ⦄ := by
  unfold deal.Shape.parcel_len Party.Batch.parcelLen
  have big := @usize_big
  have := hB.len; have hl := hs.len
  split <;> rename_i h
  · simp [h]
  rw [if_neg fun g => h (UScalar.eq_of_val_eq g)]
  refine spec_bind (seeded_spec s B hs hB dealer receiver hd hr) fun b eb => ?_
  split <;> rename_i h
  · rw [if_pos (eb.1 h)]; exact parcel_head_spec hA
  rw [if_neg (mt eb.2 h)]
  step as ⟨i, ei⟩
  refine spec_bind (parcel_head_spec hA) fun n en => ?_
  have : i.val ≤ 2 ^ 26 := by rw [ei]; unfold Party.packedLen; omega
  step as ⟨r, er⟩
  rw [er, en, ei, hl]
@[step] theorem named_spec (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (k : U8) (dealer : U32) (b : Slice U8)
    (hb : b.val.length + 65 ≤ Usize.max) (hA : Answers O) :
    deal.Shape.named s k dealer b ⦃ d => bytes d.val = B.named O k.val dealer.val (bytes b.val) ⦄ := by
  unfold deal.Shape.named
  step as ⟨a, ea⟩; step as ⟨v, ev⟩
  have l0 : v.val.length = 64 := by rw [ev, ea]; simp
  step as ⟨i, ei⟩; step as ⟨v1, e1⟩
  have l1 : v1.val.length = 65 := by rw [e1]; simp [l0]
  step as ⟨v2, e2⟩; step as ⟨d, ed⟩
  rw [ed, deref_val, e2, e1, ev, ea, ei, Party.Batch.named, ← hs.sid]
  simp [cast8]
@[step] theorem gamma_spec (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (hB : Sane B) (dealer : U32) (h : Slice U8)
    (hh : 64 * B.listed.length ≤ h.val.length) (hA : Answers O) :
    deal.Shape.gamma s dealer h ⦃ r => ExtIs r (B.gamma O dealer.val (bytes h.val)) ⦄ := by
  unfold deal.Shape.gamma
  have big := @usize_big
  have few := hB.few; have ll := hs.length
  step as ⟨a, ea⟩; step as ⟨c, ec, lc⟩
  refine spec_bind (named_spec s B hs _ dealer c (by scalar_tac) hA) fun d ed => spec_mono (hash_challenge_spec hA d) fun r er => ?_
  rwa [ed, of_dealing_val, ec, ea, vec_len_val, ll, List.slice, List.drop_zero, Nat.sub_zero, bytes_take] at er
theorem isSome_rel {α β : Type} {R : α → β → Prop} {a : Option α} {b : Option β} (h : Option.Rel R a b) :
    a.isSome = b.isSome := by cases h <;> rfl
@[step] theorem header_parses_spec (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (hB : Sane B) (h : Slice U8) :
    deal.header_parses s h ⦃ b => b = true ↔ h.val.length = B.headerLen ∧
      (Party.unpack (bytes h.val) (64 * B.listed.length) (16 * (B.f + 1))).isSome ⦄ := by
  unfold deal.header_parses
  have big := @usize_big
  have few := hB.few; have many := hB.many; have ll := hs.length; have hf := hs.f
  refine spec_bind (header_len_spec s B hs hB) fun n en => ?_
  split <;> rename_i g
  swap
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd h.1 (by scalar_tac)⟩
  step as ⟨a, ea⟩; step as ⟨b, eb⟩; step as ⟨c, ec⟩; step as ⟨o, eo⟩
  rw [isSome_rel eo, ea, ec, eb, vec_len_val, ll, hf]
  exact ⟨fun h => ⟨by scalar_tac, h⟩, fun h => h.2⟩
theorem full_index {N : Usize} (a : Array U8 N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) a () ⦃ d => d.val = a.val ⦄ := by
  simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index]
@[step] theorem parcel_fits_spec (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (hB : Sane B) (dealer receiver : U32)
    (hd : dealer.val ∈ B.listed) (hr : receiver.val ∈ B.listed) (hne : dealer ≠ receiver) (h p : Slice U8)
    (hh : h.val.length = B.headerLen) (hu : (Party.unpack (bytes h.val) (64 * B.listed.length) (16 * (B.f + 1))).isSome)
    (hA : Answers O) :
    deal.parcel_fits s dealer receiver h p ⦃ b => b = true ↔ B.Fits O dealer.val receiver.val (bytes h.val) (bytes p.val) ⦄ := by
  unfold deal.parcel_fits Party.Batch.Fits
  have big := @usize_big
  have few := hB.few; have hl := hs.len; have := hB.len
  have := List.idxOf_lt_length_of_mem hr
  have : 64 * B.listed.length ≤ B.headerLen := Nat.le_add_right _ _
  refine spec_bind (place_spec _ receiver (by rw [deref_val, hs.listed]; exact hB.nodup)) fun i ei => ?_
  rw [deref_val, hs.listed] at ei
  step as ⟨a, ea⟩
  refine spec_bind (parcel_len_spec s B hs hB dealer receiver hd hr hA) fun n en => ?_
  simp only [bytes_length, hh, hu, true_and, ← en]
  split <;> rename_i g
  swap
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd h.1 (by scalar_tac)⟩
  have g : p.val.length = n.val := by scalar_tac
  step as ⟨d, ed⟩
  refine spec_bind (full_index d) fun d1 e1 => ?_
  step as ⟨b, eb⟩; step as ⟨c, ec⟩
  rw [slice_eq, bind_tc_ok, ← of_parcel_val, ← ed, ← ei, ← ea, ← cut_slice, ← eb, ← ec, ← e1, bytes_inj]
  split <;> rename_i g1
  swap
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd (decide_eq_true h.2.1) g1⟩
  have g1 := of_decide_eq_true g1
  rw [Party.Batch.parcelLen, if_neg fun g => hne (UScalar.eq_of_val_eq g)] at en
  refine spec_bind (parcel_head_spec hA) fun m em => ?_
  split <;> rename_i g2
  · refine (spec_ok _).2 ⟨fun _ => ⟨g, g1, fun g3 => ?_⟩, fun _ => rfl⟩
    rw [if_neg g3] at en
    unfold Party.packedLen Party.parcelHead at en; scalar_tac
  refine spec_bind (parcel_head_spec hA) fun m1 em1 => ?_
  step as ⟨o, eo⟩
  rw [isSome_rel eo, em1, hl]
  refine ⟨fun h => ⟨g, g1, fun _ => h⟩, fun h => h.2.2 fun g3 => ?_⟩
  rw [if_pos g3] at en
  unfold Party.parcelHead at en; scalar_tac

theorem horner (γ : Engine.Ext Fq) (f : ℕ → Fq) {c r : ℕ} (h : c = 64 ∨ r = 0) :
    ∑ t ∈ Finset.range (c + r), f t • γ.pow (t + 1) =
      (∑ t ∈ Finset.range r, f (64 + t) • γ.pow (t + 1)).mul (γ.pow 64) + ∑ t ∈ Finset.range c, f t • γ.pow (t + 1) := by
  refine Engine.Ext.ev_injective ?_
  rcases h with rfl | rfl
  · simp only [Finset.sum_range_add, Engine.Ext.ev_add, Engine.Ext.ev_mul, Engine.Ext.ev_sum, Engine.Ext.ev_smul, Engine.Ext.ev_pow,
      Finset.sum_mul]
    rw [add_comm]
    exact congrArg (· + _) (Finset.sum_congr rfl fun t _ => by ring)
  · simp
@[step] theorem total_spec (v : Slice U32) (w : List Fq) (hv : Holds v.val w) (hw : 16 ≤ w.length) (hw' : w.length ≤ 2 ^ 24)
    (g : Array U32 16#usize) (γ : Engine.Ext Fq) (hg : ExtIs g γ) :
    deal.total v g ⦃ r => ExtIs r (Party.total γ w) ⦄ := by
  unfold deal.total deal.total_loop0 deal.total_loop1
  have big := @usize_big
  have lv := hv.length
  have p0 : ExtIs (Array.repeat 64#usize g).val[0]! (γ.pow 1) := by
    rw [Engine.Ext.pow, Engine.Ext.pow, Engine.Ext.of_one_mul]; exact hg
  refine spec_bind (fill_loop _ (fun j x => ExtIs x (γ.pow (j + 1))) _ _ _ (by simp) (by simp) ?_ ?_) fun P hP => ?_
  · intro j it it' x h1 h2 e h3 h4
    have h1 : 1 ≤ j.val := by simpa using h1
    have h2 : j.val < 64 := by simpa using h2
    simp only [deal.total_loop0.body, e, bind_tc_ok]
    step as ⟨i, ei⟩; step as ⟨a, ea⟩
    have ha : ExtIs a (γ.pow j.val) := by
      rw [ea, ← getElem!_pos x.val i.val (by scalar_tac)]
      rcases Nat.eq_or_lt_of_le h1 with c | c
      · rw [show i.val = 0 by omega, h4 0 (.inl (by simp)), ← c]; exact p0
      · have := h3 i.val (by simp; omega) (by omega)
        rwa [show i.val + 1 = j.val by omega] at this
    refine spec_bind (times_spec ha hg) fun b hb => spec_bind (Array.update_spec x j b (by scalar_tac)) fun y ey =>
      (spec_ok _).2 ⟨b, hb, by rw [ey]⟩
  · intro it it' x e
    simp [deal.total_loop0.body, e]
  have pw (j : ℕ) (hj : j < 64) : ExtIs P.val[j]! (γ.pow (j + 1)) := by
    rcases Nat.eq_zero_or_pos j with rfl | c
    · rw [hP.2 0 (.inl (by simp))]; exact p0
    · exact hP.1 j c hj
  step as ⟨rows, er⟩; step as ⟨bl, eb⟩
  have er : rows.val = w.length - 16 := by scalar_tac
  have eb : bl.val = (rows.val + 63) / 64 := by simpa using eb
  refine spec_bind (index_loop _ (fun k x => ExtIs x (∑ t ∈ Finset.range (rows.val - 64 * (bl.val - k)),
    w.getD (64 * (bl.val - k) + t) 0 • γ.pow (t + 1))) (fun x => ExtIs x (∑ t ∈ Finset.range rows.val, w.getD t 0 • γ.pow (t + 1)))
    _ _ _ (by simp) ?_ ?_ ?_) fun out ho => ?_
  · rw [show rows.val - 64 * (bl.val - (0#usize).val) = 0 by scalar_tac]; exact zero_is
  · intro k it it' x hk e hx
    simp only [deal.total_loop1.body, e, bind_tc_ok]
    step as ⟨i, ei⟩; step as ⟨i1, ei1⟩; step as ⟨a, ea⟩; step as ⟨i2, ei2⟩
    refine spec_bind (Pₘ := fun c : Usize => c.val = min 64 (rows.val - a.val)) (by split <;> step* <;> scalar_tac) fun c ec => ?_
    unfold deal.total_loop1_loop0
    refine spec_bind (index_loop _ (fun j s => ∃ n, Sums s n ∧ ∀ k, n k ≤ j * (q - 1) ^ 2 ∧
      (n k : Fq) = (∑ t ∈ Finset.range j, w.getD (a.val + t) 0 • γ.pow (t + 1)) k) (fun s => ∃ n, Sums s n ∧ ∀ k, n k < 2 ^ 52 ∧
      (n k : Fq) = (∑ t ∈ Finset.range c.val, w.getD (a.val + t) 0 • γ.pow (t + 1)) k) _ _ _ (by simp)
      ⟨fun _ => 0, fun k => by fin_cases k <;> rfl, by simp⟩ ?_ ?_) ?_
    · rintro j it it' s hj e ⟨n, h1, h2⟩
      simp only [deal.total_loop1_loop0.body, e, bind_tc_ok]
      step as ⟨b, eb'⟩
      refine spec_bind (read_slice hv.reads eb' (by omega)) fun y hy => ?_
      step as ⟨z, ez⟩
      have hz : ExtIs z (γ.pow (j.val + 1)) := by rw [ez, ← getElem!_pos P.val j.val (by scalar_tac)]; exact pw _ (by omega)
      have bound (k : Fin 16) : n k + (q - 1) ^ 2 ≤ 64 * (q - 1) ^ 2 := by
        have := (h2 k).1
        have : (j.val + 1) * (q - 1) ^ 2 ≤ 64 * (q - 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this; omega
      refine spec_bind (gather_spec h1 hy.1 hz.lt fun k => (bound k).trans_lt (by decide)) fun s' hs' =>
        (spec_ok _).2 ⟨_, rfl, _, hs', fun k => ⟨?_, ?_⟩⟩
      · rw [Nat.succ_mul]
        exact Nat.add_le_add (h2 k).1 ((Nat.mul_le_mul (Nat.le_sub_one_of_lt hy.1) (Nat.le_sub_one_of_lt (hz.at k).1)).trans_eq
          (pow_two _).symm)
      · rw [Nat.cast_add, Nat.cast_mul, (h2 k).2, hy.2, (hz.at k).2, Finset.sum_range_succ]; rfl
    · rintro it it' s e ⟨n, h1, h2⟩
      simp only [deal.total_loop1_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, n, h1, fun k => ⟨((h2 k).1.trans (Nat.mul_le_mul_right _ (show c.val ≤ 64 by omega))).trans_lt
        (by decide), (h2 k).2⟩⟩
    rintro s ⟨n, h1, h2⟩
    step as ⟨z, ez⟩
    have hz : ExtIs z (γ.pow 64) := by rw [ez, ← getElem!_pos P.val _ (by scalar_tac)]; exact pw 63 (by omega)
    refine spec_bind (times_spec hx hz) fun b hb => spec_bind (settle_spec h1 fun k => (h2 k).1) fun d hd =>
      spec_bind (plus_spec hb hd) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have e1 : 64 * (bl.val - (k.val + 1)) = a.val := by omega
    have e2 : 64 * (bl.val - k.val) = a.val + 64 := by omega
    rw [e1, show rows.val - a.val = c.val + (rows.val - (a.val + 64)) by omega, horner γ (fun t => w.getD (a.val + t) 0) (by omega)]
    rw [e2, show (fun k => (n k : Fq)) = _ from funext fun k => (h2 k).2] at hy
    simpa only [Nat.add_assoc] using hy
  · intro it it' x e hx
    simp only [deal.total_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hx⟩
  refine spec_bind (read_spec hv.reads (by omega)) fun a ha => spec_mono (plus_spec ho ha) fun r hr => ?_
  rwa [Party.total, add_comm, ← er]
/-- A write at place `i` of a vector of values. -/
theorem write_at {s : alloc.vec.Vec U32} {n : ℕ} {f : ℕ → Fq} (h : Has s.val n f) (i : Usize) (hi : i.val < n) {x : U32} {v : Fq}
    (hx : Is x v) : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) s i ⦃ _ back =>
      Has (back x).val n (Function.update f i.val v) ⦄ := by
  have := h.1
  step as ⟨w, back, _, eb⟩
  rw [eb, alloc.vec.Vec.set_val_eq]
  exact h.set hx
theorem getD_map_range (f : ℕ → Fq) {n i : ℕ} (hi : i < n) : ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, hi]
theorem holds_zipWith {l : List U32} {u v : List Fq} {n : ℕ} (op : Fq → Fq → Fq) (hu : u.length = n) (hv : v.length = n)
    (h : Has l n fun c => op (u.getD c 0) (v.getD c 0)) : Holds l (List.zipWith op u v) := by
  rw [holds_iff, List.length_zipWith, hu, hv, min_self]
  exact h.congr fun c hc => by simp [List.getD_eq_getElem?_getD, hu, hv, hc]
/-- The weights at `x` and the sum of the vectors under them give the values at `x`. -/
theorem through_spec (P : Slice U32) (V : Slice field.Shares) (x : U32) (len : Usize) (v : List (List Fq)) (hd : (nats P.val).Nodup)
    (hq : ∀ p ∈ nats P.val, p ≤ 128) (hx : x.val ≤ 128) (hn : P.val.length ≤ 128) (hl : P.val.length ≤ v.length) (hlen : len.val ≤ 2 ^ 24)
    (hv : List.Forall₂ (fun (s : field.Shares) a => Holds s.val a ∧ a.length = len.val) V.val v) {β : Type} (k : field.Shares → Result β)
    {Q : β → Prop} (hk : ∀ r : field.Shares, Holds r.val (Party.through (nats P.val) v x.val len.val) → k r ⦃ Q ⦄) :
    (do let w ← poly.weights P x
        let r ← poly.combine w.deref V len
        k r) ⦃ Q ⦄ := by
  refine spec_bind (weights_spec P x hd (fun p hp => (hq p hp).trans_lt (by decide)) (hx.trans_lt (by decide)) (by omega)) fun w hw => ?_
  have := hw.length
  simp only [List.length_map, nats] at this
  refine spec_bind (combine_spec _ V len _ v (by rw [deref_val]; exact hw) (hv.imp fun s a h => ?_) (by simpa [nats] using hl) (by omega)
    (by rw [deref_val]; omega)) fun r hr => hk r (through_eq .. ▸ hr)
  have := h.1.length
  exact ⟨by omega, by rw [List.take_of_length_le (by omega)]; exact h.1⟩
theorem through_length (P : List ℕ) (v : List (List Fq)) (x n : ℕ) : (Party.through P v x n).length = n := by simp [Party.through]
theorem item_spec (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (hB : Sane B) (P : Slice U32) (V : Slice field.Shares)
    (dealer party : U32) (key : Array U8 32#usize) (v : List (List Fq)) (hP : nats P.val = B.seeded dealer.val)
    (hp : party.val ∈ B.listed) (hl : P.val.length ≤ v.length)
    (hv : List.Forall₂ (fun (s : field.Shares) a => Holds s.val a ∧ a.length = B.len) V.val v) (hA : Answers O) :
    deal.item s P V dealer party key ⦃ r => Holds r.val (List.zipWith (· - ·) (Party.through (B.seeded dealer.val) v party.val B.len)
      (B.stream O (bytes key.val) dealer.val party.val)) ⦄ := by
  unfold deal.item deal.item_loop
  have := hB.few
  have sub := seeded_sub (B := B) dealer.val
  refine through_spec P V party s.len v (hP ▸ hB.nodup.sublist sub) (fun p hp => (hB.range p (sub.subset (hP ▸ hp))).2)
    (hB.range _ hp).2 (by have := sub.length_le; rw [← hP] at this; simp [nats] at this; omega) hl (hs.len ▸ hB.len.2) (hs.len ▸ hv) _
    fun r hr => ?_
  have cap : s.len.val ≤ 2 ^ 25 := by have := hB.len.2; rw [hs.len]; omega
  step as ⟨t, ht⟩
  rw [hP, hs.len, holds_iff, through_length] at hr
  rw [Streams, hs.len, hs.sid, holds_range] at ht
  generalize Party.through (B.seeded dealer.val) v party.val B.len = u, through_length (B.seeded dealer.val) v party.val B.len = lu at *
  refine index_loop _ (fun k (x : field.Shares × field.Shares) => x.2 = t ∧ Has x.1.val B.len fun c =>
    if c < k then u.getD c 0 - O.points (bytes key.val) B.sid dealer.val party.val c else u.getD c 0) _ _ _ _ (by simp)
    ⟨rfl, by simpa using hr⟩ ?_ ?_
  · rintro k it it' ⟨x, _⟩ hk e ⟨rfl, h⟩
    rw [hs.len] at hk
    simp only [deal.item_loop.body, e, bind_tc_ok]
    refine spec_bind (read_vec h.reads rfl hk) fun a ha => spec_bind (read_vec ht.reads rfl hk) fun b hb =>
      spec_bind (sub_is ha hb) fun c hc => spec_bind (write_at h k hk hc) ?_
    rintro ⟨_, back⟩ hy
    refine (spec_ok _).2 ⟨_, rfl, rfl, hy.congr fun j _ => ?_⟩
    by_cases g : j = k.val
    · simp [g]
    · simp [Function.update_of_ne g, show j < k.val + 1 ↔ j < k.val by omega]
  · rintro it it' ⟨x, _⟩ e ⟨-, h⟩
    simp only [deal.item_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, holds_zipWith _ lu (by simp [Party.Batch.stream]) (h.congr fun c hc => ?_)⟩
    rw [if_pos (hs.len ▸ hc), Party.Batch.stream, getD_map_range _ hc]
/-- Extraction: `len - 16` rows from each of `d` dealers give `d - f` values each. -/
@[step] theorem extract_spec (dealers : Slice U32) (D : List ℕ) (hD : nats dealers.val = D) (hDn : D.length ≤ 128)
    (hDr : ∀ i ∈ D, i < q) (dealt : Slice field.Shares) (v : List (List Fq))
    (hv : List.Forall₂ (fun a b => Holds a.val b) dealt.val v) (hvl : v.length = D.length) (f len : Usize)
    (hf : f.val < D.length)
    (hl : ∀ w ∈ v, w.length = len.val) (h16 : 16 ≤ len.val) (hlen : len.val ≤ 2 ^ 24) :
    deal.extract dealers dealt f len ⦃ out => Holds out.val
      ((List.range ((len.val - 16) * (D.length - f.val))).map (Party.tape D v f.val)) ⦄ := by
  unfold deal.extract deal.extract_loop0
  have big := @usize_big
  have ld : dealers.val.length = D.length := by rw [← hD]; simp [nats]
  step as ⟨rows, er⟩; step as ⟨wd, ew⟩
  have ew : wd.val = D.length - f.val := by scalar_tac
  have : rows.val * wd.val ≤ 2 ^ 24 * 128 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨n, en⟩; step as ⟨z, ez⟩
  rw [← ew, ← er, ← en]
  simp only [holds_range]
  have w0 : 0 < wd.val := by omega
  refine index_loop _ (fun g (x : field.Shares) => Has x.val n.val fun c => if c % wd.val < g then Party.tape D v f.val c else 0) _ _ _ _
    (by simp) ?_ ?_ ?_
  · have := holds_iff.1 (ez ▸ holds_zeros n.val)
    rw [List.length_replicate] at this
    exact this.congr fun c hc => by simp [List.getD_eq_getElem?_getD, hc]
  · intro g it it' x hg e hx
    simp only [deal.extract_loop0.body, e, bind_tc_ok]
    unfold deal.extract_loop0_loop0 deal.extract_loop0_loop1
    refine spec_bind (index_loop _ (fun k (p : alloc.vec.Vec U32) => Has p.val k fun j => (D.getD j 0 : Fq) ^ g.val)
      (fun p => Holds p.val (D.map fun (d : ℕ) => (d : Fq) ^ g.val)) _ _ _ (by simp) has_nil ?_ ?_) fun p hp => ?_
    · intro k it it' p hk e hp
      have hk : k.val < dealers.val.length := by simpa using hk
      simp only [deal.extract_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨a, ea⟩; step as ⟨b, eb⟩
      have ea' : D.getD k.val 0 = a.val := by rw [← hD]; simp [nats, List.getD_eq_getElem?_getD, hk, ea]
      have eb : b.val = g.val := by rw [eb, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
      refine spec_bind (pow_is (is_lit a _ rfl (hDr _ (hD ▸ List.mem_map.2 ⟨_, List.getElem_mem hk, by rw [ea]⟩))) b) fun c hc =>
        spec_bind (push_has hp (by rw [ea', ← eb]; exact hc) (by omega)) fun y hy => (spec_ok _).2 ⟨_, rfl, hy⟩
    · intro it it' p e hp
      simp only [deal.extract_loop0_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, holds_iff.2 ?_⟩
      rw [List.length_map, ← ld]
      exact hp.congr fun j hj => by
        have : j < D.length := by simpa [ld] using hj
        simp [List.getD_eq_getElem?_getD, this]
    have lp := hp.length
    rw [List.length_map] at lp
    refine spec_bind (combine_spec _ dealt rows _ (v.map (·.take rows.val)) (by rw [deref_val]; exact hp) ?_ (by simp [hvl]) (by omega)
      (by rw [deref_val]; omega)) fun col hc => ?_
    · rw [List.forall₂_map_right_iff]
      refine (List.forall₂_and_left ..).2 ⟨fun a ha => ?_, hv.imp fun a b h => h.take _⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
      have h1 := hv.length_eq
      have h2 := (List.forall₂_iff_get.1 hv).2 j hj (h1 ▸ hj)
      have := h2.length.trans (hl _ (List.getElem_mem _))
      simp only [List.get_eq_getElem] at this
      omega
    rw [holds_range] at hc
    have tp (t : ℕ) (ht : t < rows.val) : (((D.map fun (d : ℕ) => (d : Fq) ^ g.val).zip (v.map (·.take rows.val))).map
        fun a => a.1 * a.2.getD t 0).sum = Party.tape D v f.val (t * wd.val + g.val) := by
      rw [Party.tape, ← ew, Nat.mul_add_mod_of_lt hg, Nat.add_comm, Nat.add_mul_div_right _ _ w0, Nat.div_eq_of_lt hg, Nat.zero_add,
        List.zip_map, List.map_map]
      exact congrArg _ (List.map_congr_left fun a _ => by simp [List.getD_eq_getElem?_getD, List.getElem?_take, ht])
    refine spec_bind (index_loop _ (fun t (y : field.Shares × field.Shares) => y.2 = col ∧ Has y.1.val n.val fun c =>
      if c % wd.val < g.val ∨ c % wd.val = g.val ∧ c / wd.val < t then Party.tape D v f.val c else 0)
      (fun y => Has y.val n.val fun c => if c % wd.val < g.val + 1 then Party.tape D v f.val c else 0) _ _ _ (by simp)
      ⟨rfl, by simpa using hx⟩ ?_ ?_) fun y hy => (spec_ok _).2 ⟨_, rfl, hy⟩
    · rintro t it it' ⟨y, _⟩ ht e ⟨rfl, hy⟩
      simp only [deal.extract_loop0_loop1.body, e, bind_tc_ok]
      have : (t.val + 1) * wd.val ≤ rows.val * wd.val := Nat.mul_le_mul_right _ ht
      rw [Nat.succ_mul] at this
      refine spec_bind (read_vec hc.reads rfl ht) fun a ha => ?_
      step as ⟨b, eb⟩; step as ⟨c, ec⟩
      have ly : y.val.length = n.val := hy.1
      step as ⟨_, back, _, eb'⟩
      rw [eb']
      refine ⟨_, rfl, rfl, (alloc.vec.Vec.set_val_eq .. ▸ hy.set (i := c.val) (ha.of_eq (tp _ ht))).congr fun j _ => ?_⟩
      have m1 : c.val % wd.val = g.val := by rw [ec, eb, Nat.mul_add_mod_of_lt hg]
      have m2 : c.val / wd.val = t.val := by rw [ec, eb, Nat.add_comm, Nat.add_mul_div_right _ _ w0, Nat.div_eq_of_lt hg, Nat.zero_add]
      by_cases h : j = c.val
      · rw [h, Function.update_self, if_pos (.inr ⟨m1, by omega⟩), ec, eb]
      · rw [Function.update_of_ne h]
        refine if_congr (or_congr_right (and_congr_right fun h1 => ?_)) rfl rfl
        have : j / wd.val ≠ t.val := fun h2 => h (by rw [← Nat.div_add_mod j wd.val, ← Nat.div_add_mod c.val wd.val, h1, h2, m1, m2])
        omega
    · rintro it it' ⟨y, _⟩ e ⟨-, hy⟩
      simp only [deal.extract_loop0_loop1.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, hy.congr fun j hj => if_congr ?_ rfl rfl⟩
      have : j / wd.val < rows.val := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      omega
  · intro it it' x e hx
    simp only [deal.extract_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.congr fun j _ => if_pos (Nat.mod_lt _ w0)⟩

theorem expected_loop (body : Span × Array U32 16#usize → Result (ControlFlow (Span × Array U32 16#usize) (Array U32 16#usize)))
    (sums w : alloc.vec.Vec U32) (hb : ∀ it x, body (it, x) = deal.receive_loop1.body sums w it x) (n : Usize) (σ : List Fq) (ω : ℕ → Fq)
    (hs : Holds sums.val σ) (ls : σ.length = 16 * n.val) (hw : Has w.val n.val ω) (hn : n.val ≤ 128) :
    loop body (⟨0#usize, n⟩, extension.ZERO) ⦃ r => ExtIs r (∑ j ∈ Finset.range n.val, ω j • Engine.Ext.read (σ.getD · 0) (16 * j)) ⦄ := by
  have big := @usize_big
  refine index_loop _ (fun k x => ExtIs x (∑ j ∈ Finset.range k, ω j • Engine.Ext.read (σ.getD · 0) (16 * j))) _ _ _ _ (by simp)
    zero_is ?_ ?_
  · intro j it it' x hj e hx
    simp only [hb, deal.receive_loop1.body, e, bind_tc_ok]
    refine spec_bind (read_vec hw.reads rfl hj) fun a ha => ?_
    step as ⟨i, ei⟩
    refine spec_bind (read_spec (v := sums.deref) (by rw [deref_val]; exact hs.reads) (by omega)) fun b hb' =>
      spec_bind (scaled_spec ha hb') fun c hc => spec_bind (plus_spec hx hc) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [Finset.sum_range_succ, ← ei]
  · intro it it' x e hx
    simp only [hb, deal.receive_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
theorem gap_loop (body : Span × U32 → Result (ControlFlow (Span × U32) U32)) (a b : Array U32 16#usize)
    (hb : ∀ it x, body (it, x) = deal.receive_loop2.body a b it x) {x y : Engine.Ext Fq} (ha : ExtIs a x) (hb' : ExtIs b y) :
    loop body (⟨0#usize, 16#usize⟩, 0#u32) ⦃ g => g = 0#u32 ↔ y = x ⦄ := by
  refine index_loop _ (fun k (g : U32) => g.val = 0 ↔ ∀ j < k, b.val[j]! = a.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' g hi e hg
    have hi : i.val < 16 := by simpa using hi
    simp only [hb, deal.receive_loop2.body, e, bind_tc_ok]
    step as ⟨u, eu⟩; step as ⟨v, ev⟩; step as ⟨w, ew⟩; step as ⟨z, ez⟩
    refine ⟨_, rfl, ?_⟩
    rw [ez, UScalar.val_or, Nat.or_eq_zero_iff, hg, ew, UScalar.val_xor, Nat.xor_eq_zero_iff, Nat.forall_lt_succ_right,
      getElem!_pos b.val i.val (by scalar_tac), getElem!_pos a.val i.val (by scalar_tac), ← eu, ← ev, UScalar.eq_equiv]
  · intro it it' g e hg
    simp only [hb, deal.receive_loop2.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, (UScalar.eq_equiv ..).trans (hg.trans ⟨fun h => funext fun k => ?_, fun h j hj => ?_⟩)⟩
    · exact ((hb'.at k).eq_iff (ha.at k)).1 (h k k.2)
    · exact ((hb'.at ⟨j, hj⟩).eq_iff (ha.at ⟨j, hj⟩)).2 (congrFun h _)
theorem sum_zip_range {n : ℕ} (P : List ℕ) (hP : P.length = n) (g : ℕ → Fq) (v : ℕ → List Fq) (c : ℕ) :
    ((P.zip ((List.range n).map v)).map fun a => g a.1 * a.2.getD c 0).sum = ∑ j ∈ Finset.range n, g (P.getD j 0) * (v j).getD c 0 := by
  rw [Finset.sum_range, ← List.sum_ofFn]
  exact congrArg _ (List.ext_getElem (by simp [hP]) fun j h1 h2 => by
    have : j < P.length := by simpa [hP] using h2
    simp [List.getD_eq_getElem?_getD, this])
/-- The test of the points `v` against the dealer's sums. -/
theorem receive_tail (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (hB : Sane B) (dealer me : U32)
    (hd : dealer.val ∈ B.listed) (hm : me.val ∈ B.listed) (h : Slice U8) (hh : h.val.length = B.headerLen) (hA : Answers O)
    (sums : alloc.vec.Vec U32) (σ : List Fq) (hσ : Holds sums.val σ) (ls : σ.length = 16 * (B.f + 1)) (mine : field.Shares) (v : List Fq)
    (hv : Holds mine.val v) (lv : v.length = B.len)
    (L1 : Span → alloc.vec.Vec U32 → alloc.vec.Vec U32 → Array U32 16#usize → Result (Array U32 16#usize))
    (L2 : Span → Array U32 16#usize → Array U32 16#usize → U32 → Result U32) (e1 : L1 = deal.receive_loop1) (e2 : L2 = deal.receive_loop2) :
    (do let p ← deal.Shape.seeded_parties s dealer
        let w ← poly.weights p.deref me
        let n ← s.f + 1#usize
        let expected ← L1 ⟨0#usize, n⟩ sums w extension.ZERO
        let a ← deal.Shape.gamma s dealer h
        let found ← deal.total (alloc.vec.Vec.deref mine) a
        let gap ← L2 ⟨0#usize, 16#usize⟩ expected found 0#u32
        let b ← ct.open core.core.marker.CopyBool (gap = 0#u32)
        if b then Result.ok (some mine) else Result.ok none) ⦃ r => Option.Rel (fun v w => Holds v.val w ∧ w.length = B.len) r
      (if List.ofFn (Party.total (B.gamma O dealer.val (bytes h.val)) v) = Party.through (B.seeded dealer.val)
        ((List.range (B.f + 1)).map fun j => (σ.drop (16 * j)).take 16) me.val 16 then some v else none) ⦄ := by
  subst e1 e2
  have big := @usize_big
  have few := hB.few; have many := hB.many; have hf := hs.f; have := hB.len
  have sub := seeded_sub (B := B) dealer.val
  have ls' := seeded_length hB hd
  refine spec_bind (seeded_parties_spec s B hs hB dealer hd) fun p hp => ?_
  have lp : p.val.length = B.f + 1 := by rw [← ls', ← hp]; simp [nats]
  refine spec_bind (weights_spec p.deref me (by rw [deref_val, hp]; exact hB.nodup.sublist sub)
    (fun x hx => ((hB.range x (sub.subset (by rwa [deref_val, hp] at hx))).2).trans_lt (by decide))
    ((hB.range _ hm).2.trans_lt (by decide)) (by rw [deref_val]; omega)) fun w hw => ?_
  rw [deref_val, hp, holds_iff, List.length_map, ls'] at hw
  step as ⟨n, en⟩
  have en : n.val = B.f + 1 := by omega
  unfold deal.receive_loop1 deal.receive_loop2
  refine spec_bind (expected_loop _ sums w (fun _ _ => rfl) n σ _ hσ (en ▸ ls) (en ▸ hw) (by omega)) fun x hx =>
    spec_bind (gamma_spec s B hs hB dealer h (hh ▸ Nat.le_add_right _ _) hA) fun a ha =>
    spec_bind (total_spec _ v (by rw [deref_val]; exact hv) (by omega) (by omega) a _ ha) fun y hy =>
    spec_bind (gap_loop _ x y (fun _ _ => rfl) hx hy) fun g hg => ?_
  have : List.ofFn (∑ j ∈ Finset.range n.val, ((B.seeded dealer.val).map (Party.weight (B.seeded dealer.val) me.val)).getD j 0 •
      Engine.Ext.read (σ.getD · 0) (16 * j)) = Party.through (B.seeded dealer.val)
      ((List.range (B.f + 1)).map fun j => (σ.drop (16 * j)).take 16) me.val 16 := by
    refine List.ext_getElem (by simp [Party.through]) fun c h1 h2 => ?_
    have hc : c < 16 := by simpa using h1
    simp only [Party.through, List.getElem_map, List.getElem_range, List.getElem_ofFn, Finset.sum_apply, en]
    rw [sum_zip_range _ ls' (Party.weight (B.seeded dealer.val) me.val)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j < (B.seeded dealer.val).length := ls' ▸ Finset.mem_range.1 hj
    simp [Engine.Ext.read, List.getD_eq_getElem?_getD, this, List.getElem?_take, hc]
  rw [← this]
  simp only [ct.open, bind_tc_ok, decide_eq_true_eq, List.ofFn_inj]
  split <;> rename_i c
  · rw [if_pos (hg.1 c)]; exact (spec_ok _).2 (.some ⟨hv, lv⟩)
  · rw [if_neg (mt hg.2 c)]; exact (spec_ok _).2 .none
/-- The points from a parcel, for a key whose name the parcel holds. The caller tests the name first. -/
@[step] theorem receive_spec (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (hB : Sane B) (dealer me : U32)
    (hd : dealer.val ∈ B.listed) (hm : me.val ∈ B.listed) (hne : dealer ≠ me) (h p : Slice U8) (k : Array U8 32#usize)
    (hf : B.Fits O dealer.val me.val (bytes h.val) (bytes p.val))
    (hn : O.keyName (bytes k.val) B.sid dealer.val me.val = Party.cut (bytes p.val) 1600 64) (hA : Answers O) :
    deal.receive s dealer me h p k ⦃ r => Option.Rel (fun v w => Holds v.val w ∧ w.length = B.len) r
      (B.receive O dealer.val me.val (bytes h.val) (bytes p.val) (bytes k.val)) ⦄ := by
  unfold deal.receive Party.Batch.receive
  have big := @usize_big
  have few := hB.few; have many := hB.many; have ef := hs.f; have := hB.len; have ll := hs.length; have el := hs.len
  obtain ⟨f1, f2, f3, -, f5⟩ := hf
  rw [bytes_length] at f1 f3
  rw [Party.Batch.parcelLen, if_neg fun g => hne (UScalar.eq_of_val_eq g)] at f3
  obtain ⟨σ, eσ⟩ := Option.isSome_iff_exists.1 f2
  simp only [hn, true_and, eσ, Option.getD_some]
  have cap : s.len.val ≤ 2 ^ 25 := by have := hB.len.2; rw [hs.len]; omega
  step as ⟨t, ht⟩
  rw [Streams, hs.sid, el] at ht
  have head {β : Type} (K : alloc.vec.Vec U32 → Result β) (K' : Option core.convert.Infallible → Result β) {Q : β → Prop}
      (hK : ∀ x, Holds x.val σ → K x ⦃ Q ⦄) : (do
      let i4 ← 64#usize * s.listed.len
      let i5 ← s.f + 1#usize
      let i6 ← 16#usize * i5
      let o1 ← wire.unpack h i4 i6
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | .Continue x => K x
      | .Break r => K' r) ⦃ Q ⦄ := by
    step as ⟨a, ea⟩; step as ⟨b, eb⟩; step as ⟨c, ec⟩; step as ⟨o, eo⟩
    rw [ea, ec, eb, vec_len_val, ll, ef, eσ] at eo
    cases eo
    simp only [branch_some, bind_tc_ok]
    exact hK _ ‹_›
  refine spec_bind (parcel_head_spec hA) fun n en => ?_
  split <;> rename_i g
  · have ns : me.val ∉ B.seeded dealer.val := fun c => by rw [if_pos c] at f3; unfold Party.parcelHead at f3; scalar_tac
    obtain ⟨u, eu⟩ := Option.isSome_iff_exists.1 (f5 ns)
    refine spec_bind (parcel_head_spec hA) fun n1 en1 => ?_
    step as ⟨o, eo⟩
    rw [en1, el, eu] at eo
    cases eo
    rename_i item hi
    have lu := (Party.unpack_some eu).1
    simp only [branch_some, bind_tc_ok, if_neg ns, eu, Option.getD_some]
    refine spec_bind (Pₘ := fun x : field.Shares => Holds x.val (List.zipWith (· + ·) (B.stream O (bytes k.val) dealer.val me.val) u)) ?_
      fun x hx => head _ _ fun y hy => receive_tail s B hs hB dealer me hd hm h f1 hA y σ hy (Party.unpack_some eσ).1 x _ hx
        (by simp [Party.Batch.stream, lu]) _ _ rfl rfl
    unfold deal.receive_loop0
    rw [holds_range] at ht
    rw [holds_iff, lu] at hi
    refine index_loop _ (fun j (x : field.Shares) => Has x.val B.len fun c => if c < j then
      O.points (bytes k.val) B.sid dealer.val me.val c + u.getD c 0 else O.points (bytes k.val) B.sid dealer.val me.val c) _ _ _ _ (by simp)
      (by simpa using ht) ?_ ?_
    · intro j it it' x hj e hx
      rw [el] at hj
      simp only [deal.receive_loop0.body, e, bind_tc_ok]
      refine spec_bind (read_vec hx.reads rfl hj) fun a ha => spec_bind (read_vec hi.reads rfl hj) fun b hb =>
        spec_bind (add_is ha hb) fun c hc => spec_bind (write_at hx j hj hc) ?_
      rintro ⟨_, back⟩ hy
      refine (spec_ok _).2 ⟨_, rfl, hy.congr fun i _ => ?_⟩
      by_cases g : i = j.val
      · simp [g]
      · simp [Function.update_of_ne g, show i < j.val + 1 ↔ i < j.val by omega]
    · intro it it' x e hx
      simp only [deal.receive_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, holds_zipWith _ (by simp [Party.Batch.stream]) lu (hx.congr fun c hc => ?_)⟩
      rw [if_pos (el ▸ hc), Party.Batch.stream, getD_map_range _ hc]
  · have ys : me.val ∈ B.seeded dealer.val := by
      by_contra c; rw [if_neg c] at f3; unfold Party.parcelHead Party.packedLen at f3; scalar_tac
    simp only [if_pos ys]
    exact head _ _ fun y hy => receive_tail s B hs hB dealer me hd hm h f1 hA y σ hy (Party.unpack_some eσ).1 t _ ht
      (by simp [Party.Batch.stream]) _ _ rfl rfl

theorem take_succ_getD {α : Type} (l : List α) (d : α) {k : ℕ} (hk : k < l.length) : l.take (k + 1) = l.take k ++ [l.getD k d] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.getD_eq_getElem _ _ hk]; rfl
/-- The dealing: its header, one parcel for each listed party in a row, the dealer's own points, and the key that it drew for
each listed party. -/
@[step] theorem deal_spec (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (hB : Sane B) (dealer : U32)
    (hd : dealer.val ∈ B.listed) (seed : Array U8 32#usize) (seals : Slice U8) (sl : List Bytes)
    (hseals : bytes seals.val = sl.flatten) (hsl : sl.length = B.listed.length ∧ ∀ x ∈ sl, x.length = 1600) (h64 : Words64)
    (hA : Answers O) :
    deal.deal s dealer seed seals ⦃ d =>
      let m := B.deal O dealer.val (bytes seed.val) sl
      bytes d.header.val = m.header ∧ bytes d.parcels.val = m.parcels.flatten ∧ Holds d.own.val m.own ∧
      d.links.val.map (bytes ·.val) = B.listed.map (fun l => O.dealtKey (bytes seed.val) B.sid dealer.val l) ∧
      d.header.val.length = B.headerLen ∧ d.parcels.val.length ≤ 2 ^ 33 ∧ m.own.length = B.len ⦄ := by
  unfold deal.deal deal.deal_loop0 deal.deal_loop1 deal.deal_loop2 deal.deal_loop3
  have big : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, h64]
  have few := hB.few; have many := hB.many; have ef := hs.f; have := hB.len; have ll := hs.length; have el := hs.len
  have sub := seeded_sub (B := B) dealer.val
  have ls' := seeded_length hB hd
  have lseal : seals.val.length = B.listed.length * 1600 := by rw [← bytes_length, hseals, flatten_length hsl.2, hsl.1]
  generalize hkey : (fun l => O.dealtKey (bytes seed.val) B.sid dealer.val l) = key
  have hkey (l : ℕ) : O.dealtKey (bytes seed.val) B.sid dealer.val l = key l := congrFun hkey l
  -- the keys
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec (Array U8 32#usize)) => x.val.map (bytes ·.val) = (B.listed.take k).map key)
    (fun x => x.val.map (bytes ·.val) = B.listed.map key) _ _ _ (by simp) (by simp) ?_ ?_) fun links hl => ?_
  · intro k it it' x hk e hx
    have hk : k.val < s.listed.val.length := by simpa using hk
    have lx : x.val.length ≤ k.val := by simpa using (congrArg List.length hx).le.trans (by simp)
    simp only [deal.deal_loop0.body, e, bind_tc_ok]
    step as ⟨p, ep⟩; step as ⟨a, ea⟩; step as ⟨y, ey⟩
    exact ⟨_, rfl, by rw [ey, take_succ_getD _ 0 (ll ▸ hk), (listed_at hs hk).1, ← ep]; simp [hx, ea, hs.sid, hkey]⟩
  · intro it it' x e hx
    simp only [deal.deal_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ll])] at hx⟩
  have lk : links.val.length = B.listed.length := by simpa using congrArg List.length hl
  have hk' {k : ℕ} (hk : k < links.val.length) : bytes (links.val[k]).val = key (B.listed.getD k 0) := by
    have := congrArg (·[k]?) hl
    simpa [List.getD_eq_getElem?_getD, hk, lk ▸ hk] using this
  refine spec_bind (seeded_parties_spec s B hs hB dealer hd) fun P hP => ?_
  have lp : P.val.length = B.f + 1 := by rw [← ls', ← hP]; simp [nats]
  -- the streams
  let R (a : field.Shares) (b : List Fq) : Prop := Holds a.val b ∧ b.length = B.len
  let str (l : ℕ) := B.stream O (key l) dealer.val l
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec field.Shares) => List.Forall₂ R x.val (((B.seeded dealer.val).take k).map str))
    (fun x => List.Forall₂ R x.val ((B.seeded dealer.val).map str)) _ _ _ (by simp) (by simp) ?_ ?_) fun V hV => ?_
  · intro k it it' x hk e hx
    have hk : k.val < P.val.length := by simpa using hk
    have lx : x.val.length ≤ k.val := hx.length_eq.le.trans (by simp)
    simp only [deal.deal_loop1.body, e, bind_tc_ok]
    step as ⟨p, ep⟩
    have e1 : (B.seeded dealer.val).getD k.val 0 = p.val := by rw [← hP]; simp [nats, List.getD_eq_getElem?_getD, hk, ep]
    have e2 : p.val ∈ B.listed := sub.subset (hP ▸ List.mem_map.2 ⟨_, List.getElem_mem hk, by rw [ep]⟩)
    refine spec_bind (place_spec _ p (by rw [deref_val, hs.listed]; exact hB.nodup)) fun i ei => ?_
    rw [deref_val, hs.listed] at ei
    have hi : i.val < B.listed.length := ei ▸ List.idxOf_lt_length_of_mem e2
    have cap : s.len.val ≤ 2 ^ 25 := by have := hB.len.2; rw [hs.len]; omega
    step as ⟨a, ea⟩; step as ⟨p', ep'⟩; step as ⟨t, ht⟩; step as ⟨y, ey⟩
    have : bytes a.val = key p.val := by
      rw [ea, hk', List.getD_eq_getElem _ _ hi]; simp only [ei, List.getElem_idxOf]
    rw [Streams, this, hs.sid, el, ep', ← ep] at ht
    refine ⟨_, rfl, ?_⟩
    rw [ey, take_succ_getD _ 0 (by omega), e1, List.map_append]
    exact List.rel_append hx (.cons ⟨ht, by simp [str, Party.Batch.stream]⟩ .nil)
  · intro it it' x e hx
    simp only [deal.deal_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lp, ls'])] at hx⟩
  have lV : V.val.length = B.f + 1 := hV.length_eq.trans (by simp [ls'])
  refine spec_bind (header_len_spec s B hs hB) fun _ _ => ?_
  -- the parcels and their digests
  let par (a : ℕ × Bytes) : Bytes := if a.1 = dealer.val then [] else a.2 ++ O.keyName (key a.1) B.sid dealer.val a.1 ++
    if a.1 ∈ B.seeded dealer.val then [] else Party.pack (List.zipWith (· - ·)
      (Party.through (B.seeded dealer.val) ((B.seeded dealer.val).map str) a.1 B.len) (str a.1))
  let Z := B.listed.zip sl
  have lZ : Z.length = B.listed.length := by simp [Z, hsl.1]
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec U8 × alloc.vec.Vec U8) =>
      (bytes x.1.val = ((Z.take k).map par).flatMap (O.digest 16) ∧ bytes x.2.val = ((Z.take k).map par).flatten) ∧
      x.1.val.length = 64 * k ∧ x.2.val.length ≤ k * 2 ^ 26)
    (fun x => (bytes x.1.val = (Z.map par).flatMap (O.digest 16) ∧ bytes x.2.val = (Z.map par).flatten) ∧
      x.1.val.length = 64 * B.listed.length ∧ x.2.val.length ≤ 2 ^ 33) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro k it it' ⟨h, x⟩ hk e ⟨⟨g1, g2⟩, g3, g4⟩
    dsimp only at g1 g2 g3 g4
    have hk : k.val < s.listed.val.length := by simpa using hk
    obtain ⟨e1, e2⟩ := listed_at hs hk
    simp only [deal.deal_loop2.body, e, bind_tc_ok]
    step as ⟨p, ep⟩
    rw [← ep] at e1 e2
    have eZ : Z.getD k.val (0, []) = (p.val, sl.getD k.val []) := by
      have : k.val < sl.length := by omega
      rw [← e1]; simp [Z, List.getD_eq_getElem?_getD, List.getElem?_zip_eq_some, ll ▸ hk, this, hsl.1]
    have ne : (p != dealer) = true ↔ p.val ≠ dealer.val := by simp [UScalar.eq_equiv]
    refine spec_bind (Pₘ := fun y : alloc.vec.Vec U8 => y.val.length ≤ x.val.length + 1664 ∧ bytes y.val = bytes x.val ++
      if p.val = dealer.val then [] else sl.getD k.val [] ++ O.keyName (key p.val) B.sid dealer.val p.val) ?_ fun y ⟨ly, ey⟩ => ?_
    · split <;> rename_i c
      swap
      · exact (spec_ok _).2 ⟨by omega, by rw [if_pos (by simpa [ne] using c), List.append_nil]⟩
      refine spec_bind (seal_bytes_spec hA) fun n en => ?_
      step as ⟨a, ea⟩; step as ⟨j, ej⟩
      refine spec_bind (seal_bytes_spec hA) fun n1 en1 => ?_
      step as ⟨a1, ea1⟩
      have e3 : a1.val = a.val + 1600 := by rw [ea1, ea, ej, en, en1]; ring
      rw [en] at ea
      step as ⟨u, eu, lu⟩; step as ⟨z, ez⟩; step as ⟨l, el'⟩; step as ⟨nm, en'⟩; step as ⟨w, ew⟩; step as ⟨r, er⟩
      refine ⟨by scalar_tac, ?_⟩
      rw [if_neg (ne.1 c), er, ez, bytes_append, bytes_append, eu, e3, cut_slice, ea, hseals, flatten_cut hsl.2 (by omega), ew,
        to_slice_val, en', el', hk', e1, hs.sid, List.append_assoc]
    refine spec_bind (Pₘ := fun z : alloc.vec.Vec U8 => z.val.length ≤ x.val.length + 2 ^ 26 ∧
      bytes z.val = bytes x.val ++ par (p.val, sl.getD k.val [])) ?_ fun z ⟨lz, ez⟩ => ?_
    · split <;> rename_i c
      swap
      · have c : p.val = dealer.val := by simpa [ne] using c
        exact (spec_ok _).2 ⟨by omega, by simp only [ey, par, if_pos c]⟩
      have c := ne.1 c
      refine spec_bind (seeded_spec s B hs hB dealer p hd e2) fun b eb => ?_
      split <;> rename_i c1
      · exact (spec_ok _).2 ⟨by omega, by simp only [ey, par, if_neg c, if_pos (eb.1 c1), List.append_nil]⟩
      step as ⟨l, el'⟩
      refine spec_bind (item_spec s B hs hB _ _ dealer p l ((B.seeded dealer.val).map str) (by rw [deref_val]; exact hP) e2 (by simp [lp, ls'])
        (by rw [deref_val]; exact hV) hA) fun u hu => ?_
      rw [el', hk', e1] at hu
      have lw : (List.zipWith (· - ·) (Party.through (B.seeded dealer.val) ((B.seeded dealer.val).map str) p.val B.len)
        (B.stream O (key p.val) dealer.val p.val)).length = B.len := by simp [Party.through, Party.Batch.stream]
      have lu := hu.length.trans lw
      have : Party.packedLen B.len + 1664 ≤ 2 ^ 26 := by unfold Party.packedLen; omega
      refine spec_mono (pack_spec y _ _ _ _ (by simp) (by rw [deref_val]; omega)
        (by rw [deref_val, show (0#usize).val = 0 by simp, List.drop_zero, List.take_of_length_le (by omega)]; exact hu)
        (by rw [lw]; omega)) fun r er => ⟨?_, by simp only [er, ey, par, if_neg c, if_neg (mt eb.2 c1), List.append_assoc, str]⟩
      have := congrArg List.length er
      rw [List.length_append, bytes_length, bytes_length, Party.pack_length, lw] at this
      omega
    have := congrArg List.length ez
    rw [List.length_append, bytes_length, bytes_length] at this
    step as ⟨u, eu⟩; step as ⟨d, ed⟩; step as ⟨w, ew⟩; step as ⟨h', eh⟩
    have : bytes u.val = par (p.val, sl.getD k.val []) := by
      rw [eu, vec_len_val, bytes, List.map_drop, ← bytes, ez, List.drop_left' (bytes_length _)]
    rw [take_succ_getD _ (0, []) (by omega), eZ, List.map_append, List.flatMap_append, List.flatten_append, ← g1, ← g2]
    have lh : h'.val.length = 64 * (k.val + 1) := by rw [eh, List.length_append, ew, g3]; simp; omega
    have eh : bytes h'.val = bytes h.val ++ O.digest 16 (par (p.val, sl.getD k.val [])) := by
      rw [eh, bytes_append, ew, to_slice_val, ed, this, of_parcel_val]
    exact ⟨_, rfl, by simpa using eh, by simpa using ez, lh, by dsimp only; omega⟩
  · rintro it it' ⟨h, x⟩ e ⟨g1, g3, g4⟩
    simp only [deal.deal_loop2.body, e, bind_tc_ok]
    rw [vec_len_val, ll] at g1 g3 g4
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le lZ.le] at g1, g3, by omega⟩
  rintro ⟨h, x⟩ ⟨⟨g1, g2⟩, g3, g4⟩
  dsimp only at g1 g2 g3 g4
  refine spec_bind (gamma_spec s B hs hB dealer h.deref (by rw [deref_val]; omega) hA) fun γ hγ => ?_
  rw [deref_val, g1] at hγ
  generalize hg : B.gamma O dealer.val ((Z.map par).flatMap (O.digest 16)) = g at hγ
  -- the sums
  refine spec_bind (index_loop _ (fun k (y : alloc.vec.Vec U32) => y.val.length = 16 * k ∧ Holds y.val
      ((((B.seeded dealer.val).map str).take k).flatMap fun v => List.ofFn (Party.total g v)))
    (fun y => y.val.length = 16 * (B.f + 1) ∧ Holds y.val (((B.seeded dealer.val).map str).flatMap fun v => List.ofFn (Party.total g v)))
    _ _ _ (by simp) ⟨by simp, holds_nil⟩ ?_ ?_) fun y ⟨ly, hy⟩ => ?_
  · rintro k it it' y hk e ⟨y1, y2⟩
    have hk : k.val < V.val.length := by rw [lV, ← lp]; simpa using hk
    have hk2 : k.val < ((B.seeded dealer.val).map str).length := hV.length_eq ▸ hk
    simp only [deal.deal_loop3.body, e, bind_tc_ok]
    step as ⟨v, ev⟩
    have hv := (List.forall₂_iff_get.1 hV).2 k.val hk hk2
    simp only [List.get_eq_getElem, ← ev] at hv
    refine spec_bind (total_spec _ _ (by rw [deref_val]; exact hv.1) (hv.2 ▸ hB.len.1) (hv.2 ▸ hB.len.2) γ g hγ) fun a ha => ?_
    step as ⟨u, eu⟩
    have lu : u.val.length = 16 := by rw [eu]; simp
    refine spec_bind (extend_spec' core.clone.CloneU32 (fun _ => rfl) y u (by omega)) fun z ez => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [ez, List.length_append]; omega
    · rw [ez, List.take_add_one, List.getElem?_eq_getElem hk2, List.flatMap_append, eu, to_slice_val]
      exact y2.append (by rw [Option.toList_some, List.flatMap_singleton]; exact ha)
  · rintro it it' y e ⟨y1, y2⟩
    simp only [deal.deal_loop3.body, e, bind_tc_ok]
    rw [vec_len_val, lp] at y1 y2
    exact (spec_ok _).2 ⟨_, rfl, y1, by rwa [List.take_of_length_le (by simp [ls'])] at y2⟩
  have ly' := hy.length.symm.trans ly
  have hh := Sane.headerLen hB
  refine spec_bind (pack_spec h _ _ _ _ (by simp) (by simp)
    (by rw [deref_val, show (0#usize).val = 0 by simp, List.drop_zero, List.take_of_length_le (by simp)]; exact hy)
    (by rw [ly', g3]; exact hh.trans (by omega))) fun h2 e2 => ?_
  refine through_spec _ _ dealer s.len ((B.seeded dealer.val).map str) (by rw [deref_val, hP]; exact hB.nodup.sublist sub)
    (fun p hp => (hB.range p (sub.subset (by rwa [deref_val, hP] at hp))).2) (hB.range _ hd).2 (by rw [deref_val]; omega)
    (by simp [lp, ls']) (by omega) (by rw [deref_val, el]; exact hV) _ fun own ho => (spec_ok _).2 ?_
  rw [deref_val, hP, el] at ho
  have := congrArg List.length e2
  rw [List.length_append, bytes_length, bytes_length, Party.pack_length, ly', g3] at this
  simp only [Party.Batch.deal, hkey]
  exact ⟨by rw [e2, g1, ← hg], g2, ho, hl, this, g4, through_length ..⟩
end Refine.Gyre
