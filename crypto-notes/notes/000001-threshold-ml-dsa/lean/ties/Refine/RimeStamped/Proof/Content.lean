import Refine.RimeStamped.Proof.ContentDraws
import Refine.RimeStamped.Proof.ContentMix
import Refine.RimeStamped.Proof.ContentSteer
import Refine.RimeStamped.Proof.Model
import Refine.RimeStamped.Proof.Narrow
/-! # content.rs -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding Sess
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {y : group.Group} {g : Group (G φ κ)} {S : SignerSet (G φ κ)}
  {c : Stamped.Batch ρ} {q' : Asked ρ}

theorem IsRow.columns {row : params.Row} (hr : IsRow row ρ) : row.bases.val.length = ρ.m := by rw [← nats_length, hr.bases]
variable [rime.Ext]
theorem highs_len_spec {row : params.Row} (hr : IsRow row ρ) : content.highs_len row ⦃ r => r.val = 2560 * ρ.K ⦄ := by
  have := big; have := sizes ρ hr.mem; have := hr.level.k; have := hr.attempts
  unfold content.highs_len
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  scalar_tac
theorem total_len_spec {row : params.Row} (hr : IsRow row ρ) : content.total_len row ⦃ r => r.val = 2560 * ρ.K + 4608 * ρ.m ⦄ := by
  have := big; have := sizes ρ hr.mem; have := hr.level.k; have := hr.columns
  unfold content.total_len
  refine spec_bind (highs_len_spec hr) fun h hh => ?_
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  scalar_tac
omit [rime.Ext] in
theorem sum_listOf {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℕ) : ((listOf S).map f).sum = ∑ j ∈ S, f j := by
  rw [listOf, ← List.sum_toFinset _ ((List.nodup_finRange n).filter _)]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
theorem total_spec {row : params.Row} (hr : IsRow row ρ) (all : Slice (alloc.vec.Vec U8)) {x : Fin ρ.n → Wh ρ}
    (h : owned all.val = (listOf S.1).map fun j => totalBytes (x j)) : content.total row all ⦃ r => bytes r.val = totalBytes (totalOf S x) ⦄ := by
  have := big; have := hr.level.k; have := hr.columns; have := hr.attempts
  obtain ⟨-, tn, n5, -, -, k33, -, m48, -, -, -, -, -, nu, -⟩ := sizes ρ hr.mem
  have w18 : 23 - ρ.nu = 18 := by omega
  have la : all.val.length ≤ 8 := by
    have := congrArg List.length h
    rw [owned, List.length_map, List.length_map, listOf_length, S.2] at this
    show _ ≤ 8; change all.val.length = ρ.t at this; omega
  have lx (z) (hz : z ∈ all.val) : z.val.length = 2560 * ρ.K + 4608 * ρ.m := by
    obtain ⟨j, -, e⟩ := List.mem_map.1 (h ▸ show bytes z.val ∈ owned all.val from List.mem_map_of_mem (f := fun s : alloc.vec.Vec U8 => bytes s.val) hz)
    rw [← Rust.bytes_length, ← e, totalBytes_length hr.mem]
  unfold content.total
  refine spec_bind (total_len_spec hr) fun _ _ => ?_
  step as ⟨a, ha⟩
  replace ha : a.val = 8 * ρ.K := by scalar_tac
  refine spec_bind (put_sum_spec all _ a _ _ _ (by decide) (by decide) la (by omega) (by simp) fun z hz => by
    rw [lx z hz, ha]; show 0 + 32 * 10 * _ ≤ _; omega) fun o ho => spec_bind (highs_len_spec hr) fun hl hh => ?_
  step as ⟨b, hb⟩
  replace hb : b.val = 8 * ρ.m := by scalar_tac
  have e1 : bytes o.val = Joined.tops (totalOf S x).1 := by
    rw [ho, ← bitPack_tops (r := 13) _ (fun i => ((owned all.val).map fun x => (streamOf (x.drop 0)).field 0 10 i).sum % 1023) (n := a.val * 256)
      (fun k i => ?_) (by omega)]
    · rfl
    · rw [h, List.map_map, sum_listOf, totalOf, Fin.val_ofNat, Nat.mod_eq_of_lt ((Nat.mod_lt _ (by norm_num)).trans (by norm_num))]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have := k.isLt; have := i.isLt
      rw [← field_tops (x j).1 k i, Function.comp, List.drop_zero, ← field_take _ (n := 256 * ρ.K) (by norm_num) (by omega), totalBytes,
        List.take_left' (by rw [tops_length]; omega)]
  have lo : o.val.length = 2560 * ρ.K := by rw [of_bytes e1, tops_length]
  refine spec_mono (put_sum_spec all hl b _ _ o (by decide) (by decide) la (by omega) (by omega) fun z hz => by
    rw [lx z hz, hh, hb]; show _ + 32 * 18 * _ ≤ _; omega) fun r hr' => ?_
  rw [hr', e1, totalBytes, ← bitPack_tops (r := ρ.nu) _ (fun i => ((owned all.val).map fun x => (streamOf (x.drop hl.val)).field 0 18 i).sum % 261888)
    (n := b.val * 256) (fun k i => ?_) (by omega)]
  · rw [w18]; rfl
  · have p : 261888 < 2 ^ (23 - ρ.nu) := by rw [w18]; norm_num
    rw [h, List.map_map, sum_listOf, totalOf, Fin.val_ofNat, Nat.mod_eq_of_lt ((Nat.mod_lt _ (by norm_num)).trans p)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← field_tops (x j).2 k i, Function.comp, totalBytes, List.drop_left' (by rw [tops_length, hh]), w18]
theorem opened_spec (hX : Computes φ O) (hy : Keyed O y g) {j : Fin ρ.n} (b : U16) (hb : IsParty b j) (sd : Slice U8) {s : Seed}
    (hs' : bytes sd.val = s.bytes) : content.opened y b sd
    ⦃ r => bytes r.val = (hs O (.commit g.gid j s)).1.bytes ++ (hs O (.commit g.gid j s)).2.bytes ⦄ := by
  have := big; have hl := of_bytes hs'
  unfold content.opened
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_frame "commit" hy.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (word_frame a1 _ (by simp at l1; omega)) fun f ⟨a2, l2⟩ => ?_
  refine spec_bind (part_frame a2 _ (by simp at l1 hl; omega)) fun f ⟨a3, _⟩ => ?_
  refine spec_mono (secret_frame hX a3 _) fun r hr => ?_
  rw [hr, hs', Array.val_to_slice, ← dig_bytes, hy.gid, hb]
  exact cut_add _ 0 64 64
/-- The digest of the batch, and the number of the first signer whose seed does not open its commitment, or 0. -/
theorem opened_batch_spec (hX : Computes φ O) (hy : Keyed O y g) (s : U16) (hs' : IsSet s S.1) (listed sds : Slice U8)
    (hl : bytes listed.val = listedBytes S c) (hd : bytes sds.val = (listOf S.1).flatMap fun j => (q'.sd j).bytes) :
    content.opened_batch y s listed sds ⦃ dg failed => dig dg = digestOf O g S c q' ∧ failed.val =
      ((listOf S.1).find? fun j => decide ((hs O (.commit g.gid j (q'.sd j))).1 ≠ c.cms j)).elim 0 (·.val + 1) ⦄ := by
  have := big
  obtain ⟨-, tn, n5, -, -, k33, -, m48, -⟩ := sizes ρ hy.row.mem
  unfold content.opened_batch
  refine spec_bind (members_model (show ρ.n ≤ 16 by omega) hs') fun ms hm => ?_
  have lt : (listOf S.1).length = ρ.t := (listOf_length _).trans S.2
  have l1 := of_bytes hd; have l2 := of_bytes hl
  rw [listedBytes, members_eq] at hl
  rw [row_length] at l1
  rw [listedBytes, List.length_append, members_eq, row_length, totalBytes_length hy.row.mem] at l2
  generalize el : listOf S.1 = l at *
  have l0 : ms.val.length = l.length := by simpa using congrArg List.length hm
  let F (m : ℕ) := (l.take m).find? fun j => decide ((hs O (.commit g.gid j (q'.sd j))).1 ≠ c.cms j)
  refine spec_bind (Pₘ := fun z : alloc.vec.Vec U8 × U16 => bytes z.1.val = (l.flatMap fun j => (hs O (.commit g.gid j (q'.sd j))).2.bytes) ∧
    z.2.val = (F l.length).elim 0 (·.val + 1)) ?_ ?_
  · unfold content.opened_batch_loop
    refine index_loop _ (fun m (z : alloc.vec.Vec U8 × U16) => bytes z.1.val = ((l.take m).flatMap fun j => (hs O (.commit g.gid j (q'.sd j))).2.bytes) ∧
      z.2.val = (F m).elim 0 (·.val + 1)) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
    · rintro m it it' ⟨pads, bad⟩ hm' e ⟨i1, i2⟩
      have lt : m.val < l.length := by simpa [l0] using hm'
      dsimp only at i1 i2
      have lp := of_bytes i1
      rw [row_length, List.length_take] at lp
      have get : l[m.val]? = some l[m.val] := List.getElem?_eq_getElem lt
      have par : IsParty ms.val[m.val]! l[m.val] := by
        have := congrArg (·[m.val]?) hm
        simp only [nats, List.getElem?_map, get, List.getElem?_eq_getElem (l0 ▸ lt), Option.map_some] at this
        rw [IsParty, getElem!_pos ms.val _ (l0 ▸ lt)]; exact Option.some.inj this
      unfold content.opened_batch_loop.body
      simp only [e, bind_tc_ok]
      refine spec_bind (vec_index ms m (by omega)) fun j hj => ?_
      step as ⟨a1, e1⟩
      step as ⟨a2, e2⟩
      step as ⟨a3, e3⟩
      step as ⟨t, ht, _⟩
      refine spec_bind (opened_spec hX hy j (hj ▸ par) t (s := q'.sd l[m.val]) (by
        rw [ht, List.slice, bytes_take, bytes_drop, hd, e1, show a3.val - 48 * m.val = 48 by omega, row_slot _ _ get])) fun st est => ?_
      refine spec_bind (vec_index ms m (by omega)) fun j' hj' => ?_
      step as ⟨s1, hs1, _⟩
      step as ⟨b1, f1⟩
      step as ⟨b2, f2⟩
      step as ⟨b3, f3⟩
      step as ⟨s2, hs2, _⟩
      rw [slice_eq, bind_tc_ok]
      generalize hop : decide (s1.val = s2.val) = op
      have hop' : op = true ↔ (hs O (.commit g.gid l[m.val] (q'.sd l[m.val]))).1 = c.cms l[m.val] := by
        have x1 : bytes s1.val = (hs O (.commit g.gid l[m.val] (q'.sd l[m.val]))).1.bytes := by
          rw [hs1, List.slice, bytes_take, bytes_drop, Array.val_to_slice, est, List.drop_zero, Nat.sub_zero, List.take_left' (length_B _)]
        have x2 : bytes s2.val = (c.cms l[m.val]).bytes := by
          rw [hs2, List.slice, bytes_take, bytes_drop, hl, f1, show b3.val - 64 * m.val = 64 by omega, ← row_slot _ c.cms get,
            List.drop_append_of_le_length (by rw [row_length]; omega), List.take_append_of_le_length (by rw [List.length_drop, row_length]; omega)]
        rw [← hop, ← inj_B, ← x1, ← x2, Rust.bytes_inj, decide_eq_true_iff]
      refine spec_bind (Pₘ := fun u : U16 => u.val = (F (m.val + 1)).elim 0 (·.val + 1)) ?_ fun u hu => ?_
      · simp only [F] at i2 ⊢
        rw [List.take_add_one, get, List.find?_append]
        unfold sets.first
        generalize (l.take m.val).find? _ = w at i2 ⊢
        rw [hj', IsParty] at *
        cases w <;> by_cases o : op = true <;> simp_all [UScalar.eq_equiv]
      step as ⟨s3, hs3, _⟩
      step as ⟨pads', hp⟩
      refine ⟨_, rfl, ?_, hu⟩
      rw [hp, bytes_append, i1, List.take_add_one, get, List.flatMap_append, hs3, bytes_drop, Array.val_to_slice, est, List.drop_left' (length_B _)]
      simp
    · rintro it it' ⟨pads, bad⟩ e hI
      unfold content.opened_batch_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [l0] using hI⟩
  rintro ⟨pads, bad⟩ ⟨h1, h2⟩
  have lp := of_bytes h1
  rw [row_length] at lp
  refine spec_bind (Pₘ := fun a => dig a = digestOf O g S c q') ?_ fun a ha => (spec_ok _).2 ⟨ha, by simpa [F] using h2⟩
  unfold content.batch_digest
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_frame "batch" hy.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (word_frame a1 _ (by simp at l1; omega)) fun f ⟨a2, l2⟩ => ?_
  refine spec_bind (part_frame a2 _ (by simp at l1; omega)) fun f ⟨a3, l3⟩ => ?_
  refine spec_bind (part_frame a3 _ (by simp at l1 lp ⊢; omega)) fun f ⟨a4, _⟩ => ?_
  refine spec_mono (public_frame hX a4 _) fun r hr => dig_of ?_
  rw [hr, deref_val, h1, hl, Array.val_to_slice, ← dig_bytes, hy.gid, hs', ← el, ← members_eq, ← members_eq, totalBytes, ← List.append_assoc]
  rfl
theorem stream_spec {row : params.Row} (hr : IsRow row ρ) (dg : Array U8 64#usize) (key : Slice U8) (kind : U8) (k : Usize) {mu : Dig}
    (hm : bytes key.val = mu.bytes) (hk : k.val < 2 ^ 16) : content.stream row dg key kind k
    ⦃ f => IsFrame f "rime/stamped-87/content" [(dig dg).bytes, mu.bytes ++ byte kind :: le16 k.val] ⦄ := by
  have := big; have lk := of_bytes hm
  rw [length_B] at lk
  unfold content.stream
  simp only [lift, bind_tc_ok]
  refine spec_bind (pack_join_spec key _ (by simp [Slice.length]; omega)) fun t ht => ?_
  have lt : t.val.length = 65 := by simp [ht, lk]
  step as ⟨u, hu⟩
  refine spec_bind (h_frame "content" hr _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_mono (part_frame a1 _ (by simp [hu, lt] at l1 ⊢; omega)) fun f ⟨a2, _⟩ => ?_
  have c : (UScalar.cast .U16 k).val = k.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hk
  rw [deref_val, hu, ht, bytes_append, bytes_append, hm, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice, u16_to_le, c, ← le16_eq,
    ← dig_bytes, List.append_assoc] at a2
  exact a2
theorem digits_spec (hX : Computes φ O) {row : params.Row} (hr : IsRow row ρ) (dg : Array U8 64#usize) (key : Slice U8) {mu : Dig}
    (hm : bytes key.val = mu.bytes) : content.digits row dg key
    ⦃ r => AreDigits r.val fun k => Streamed.digitsOf (hs O (.digits (dig dg) mu k)) ⦄ := by
  have := big; have lb := hr.columns
  obtain ⟨-, -, -, -, -, k33, -, m48, -⟩ := sizes ρ hr.mem
  obtain ⟨-, bf⟩ := base_facts ρ hr.mem
  have hb : nats row.bases.deref.val = ρ.bases := by rw [deref_val, hr.bases]
  unfold content.digits content.digits_loop
  refine index_loop _ (fun j (r : alloc.vec.Vec (Array I16 256#usize)) => r.val.length = ρ.m * j ∧ ∀ (k : Fin ρ.K) (a : Fin ρ.m) (p : Fin 256), k.val < j →
    ((r.val[ρ.m * k.val + a.val]!).val[p.val]!).val = (Streamed.digitsOf (hs O (.digits (dig dg) mu k))).poly a p) _ _ _ _ (by simp)
    ⟨by simp, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi' : i.val < ρ.K := hr.attempts ▸ hi
    have mm : ρ.m * i.val ≤ 48 * 33 := Nat.mul_le_mul m48 (by omega)
    unfold content.digits_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (put_least_spec hr.mem _ hb r (by omega)) fun o ⟨z, ho, lz, hz⟩ =>
      spec_bind (stream_spec hr dg key _ i hm (by omega)) fun f hf => ?_
    step as ⟨n, hn⟩
    replace hn : n.val = 280 * ρ.m := by simpa [lb] using hn
    refine spec_bind (stream_frame hX hf n) fun w hw => ?_
    step as ⟨a, ha⟩
    replace ha : a.val = r.val.length := by simpa [lb, h1] using ha
    have lo : o.val.length = r.val.length + ρ.m := by rw [ho, List.length_append, lz]
    step as ⟨s, back, hs1, hs2, hback⟩
    have es : s.val = z := by rw [hs1, ha, ho, List.drop_left]
    have z0 (j) (hj : j < 256 * ρ.m) : (flatAt z j).val = -((ρ.bases[j / 256]'(by show _ < ρ.m; omega) / 2 : ℕ) : ℤ) :=
      hz ⟨j / 256, by omega⟩ _ (Nat.mod_lt _ (by norm_num))
    refine spec_bind (add_kept_spec hr.mem _ hb w.deref s (es ▸ lz) fun j hj => ?_) fun t ⟨lt, ht⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · have := (bf _ (List.getElem_mem (show j / 256 < ρ.m by omega))).2.1
      rw [es, z0 j hj, abs_neg, Nat.abs_cast]; omega
    have eb : (back t).val = r.val ++ t.val := by
      rw [hback, setSlice_fit _ _ _ (by omega), ha, ho, List.take_left, List.drop_of_length_le (by simp; omega), List.append_nil]
    refine ⟨by rw [eb, List.length_append, h1, lt]; ring, fun k b p hk => ?_⟩
    have := b.isLt
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c' | c'
    · have : ρ.m * (k.val + 1) ≤ ρ.m * i.val := Nat.mul_le_mul_left _ c'
      rw [eb, List.getElem!_append_left _ _ _ (by rw [Nat.mul_succ] at this; omega)]; exact h2 k b p c'
    · obtain rfl : k = ⟨i.val, hi'⟩ := Fin.ext c'
      have := p.isLt
      have d1 : (256 * b.val + p.val) / 256 = b.val := by omega
      have e := ht (256 * b.val + p.val) (by omega)
      rw [es, z0 _ (by omega), flatAt, show (256 * b.val + p.val) % 256 = p.val by omega] at e
      simp only [d1] at e
      obtain ⟨b0, -, b2, -⟩ := bf _ (List.getElem_mem b.isLt)
      dsimp only
      rw [eb, List.getElem!_append_right _ _ _ (by omega), h1, Nat.add_sub_cancel_left, e, deref_val, hw, hn, List.getD_eq_getElem _ _ b.isLt,
        Digits.poly, Streamed.digitsOf, Fin.val_ofNat]
      simp only [Fin.getElem_fin]
      rw [Nat.mod_eq_of_lt ((Nat.mod_lt _ b0).trans_le (by omega)), neg_add_eq_sub]
      rfl
  · rintro it it' r e ⟨h1, h2⟩
    unfold content.digits_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, hr.attempts, mul_comm], fun k a p => h2 k a p (k.isLt.trans_eq hr.attempts.symm)⟩
theorem stamped_spec (hX : Computes φ O) (hy : Keyed O y g) (dg : Array U8 64#usize) (hd : dig dg = digestOf O g S c q') (ctr : U16)
    (hc : q'.ctr.bytes = le16 ctr.val) (ctx msg : Slice U8) (h1 : bytes ctx.val = q'.ctx) (h2 : bytes msg.val = q'.msg)
    (short : ctx.val.length ≤ 189) (room : 132 + ctx.val.length + msg.val.length ≤ Usize.max) :
    content.stamped y dg ctr ctx msg ⦃ IsContent O g S c q' ⦄ := by
  have := big; have hr := hy.row
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, wb, -⟩ := sizes ρ hr.mem
  unfold content.stamped group.Group.mu
  simp only [lift, bind_tc_ok]
  refine spec_bind (pack_join_spec _ _ (by simp [Slice.length]; omega)) fun st hst => ?_
  have es : bytes st.val = (digestOf O g S c q').bytes ++ q'.ctr.bytes := by
    rw [hst, bytes_append, Array.val_to_slice, Array.val_to_slice, u16_to_le, ← le16_eq, ← dig_bytes, hd, hc]
  have ls : st.val.length = 66 := by rw [of_bytes es]; simp
  refine spec_bind (pack_join_spec _ _ (by simp [Slice.length, ls]; omega)) fun v hv => ?_
  have lv : v.val.length = 66 + ctx.val.length := by simp [hv, ls]
  refine spec_bind (message_hash_spec hX y.tr _ msg (by simp [Slice.length, lv]; omega) (by simp [Slice.length, lv]; omega)) fun mu hmu => ?_
  have em : dig mu = muAt O g S c q' := dig_of (by
    rw [hmu, hy.tr, deref_val, hv, bytes_append, deref_val, es, h1, h2]
    simp only [muAt, Stamped.muOf, MaskedForm.Tie.value_bind, MaskedForm.Tie.value_pure, value_hf]
    exact congrArg B.bytes (funext fun i => by rw [B.take, B.slice, dif_pos (by omega)]; simp [fipsAt, Stream.cut, stamped]))
  have ek : bytes (Array.to_slice mu).val = (muAt O g S c q').bytes := by rw [Array.val_to_slice, ← dig_bytes, em]
  unfold content.content
  refine spec_bind (stream_spec hr dg _ _ _ ek (by decide)) fun f hf => spec_bind (public_frame hX hf _) fun ss hss => ?_
  have e0 : dig ss = sessionOf O g S c q' := dig_of (by rw [hss, hd]; rfl)
  refine spec_bind (array_index ss _ (by decide)) fun b0 c0 => spec_bind (array_index ss _ (by decide)) fun b1 c1 =>
    spec_bind (array_index ss _ (by decide)) fun b2 c2 => spec_bind (array_index ss _ (by decide)) fun b3 c3 => ?_
  simp only [lift, bind_tc_ok]
  step as ⟨i5, h5, _⟩
  replace h5 : i5.val = 256 := by rw [h5]; simp [U32.size, U32.numBits]
  step as ⟨i6, h6⟩
  have lo : (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]) &&& i6 = 0#u32) ↔ Mldsa87.low ρ.wb (sessionOf O g S c q') = true := by
    have : (Array.make 4#usize [b0, b1, b2, b3]).val = ss.val.take 4 := ext_get (by simp) fun j hj => by
      have : j < 4 := hj
      rw [List.getElem!_take_of_lt _ _ _ this]
      interval_cases j
      exacts [c0, c1, c2, c3]
    rw [UScalar.eq_equiv, UScalar.val_and, h6, h5, u32_from_le, this, show (0#u32).val = 0 from rfl, Mldsa87.low, decide_eq_true_iff, wb, ← e0, le_number, dig,
      take_fixed (n := 64) _ ss.property (by norm_num), ← bytes_take, show (256 - 1 : ℕ) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  refine spec_bind (Pₘ := fun z : Bool × alloc.vec.Vec (Array I16 256#usize) => (z.1 = true ↔ Mldsa87.low ρ.wb (sessionOf O g S c q') = true) ∧
    (z.1 = true → AreDigits z.2.val (digitsAt O g S c q'))) ?_ ?_
  · split
    · rename_i k
      exact spec_bind (digits_spec hX hr dg _ ek) fun d hd' => (spec_ok _).2 ⟨iff_of_true rfl (lo.1 k), fun _ => by rwa [hd] at hd'⟩
    · rename_i k
      exact (spec_ok _).2 ⟨iff_of_false nofun (mt lo.2 k), nofun⟩
  rintro ⟨low, d⟩ ⟨z1, z2⟩
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ Passes O g S c q') ?_ fun b hb => ?_
  · dsimp only at z1 z2 ⊢
    split
    · rename_i k
      exact spec_mono (narrow_spec hr.mem _ _ _ _ hr.attempts (by simp [hr.columns]) hr.tilt (by rw [deref_val]; exact z2 k)) fun r e => by rw [e, Passes, ← z1, k]; simp
    · rename_i k
      exact (spec_ok _).2 (iff_of_false nofun fun p => k (z1.2 p.1))
  step as ⟨w, hw⟩
  exact ⟨hd, by rw [← ek, ← hw], es, em, e0, hb, fun p => z2 (z1.2 p.1)⟩
theorem fresh_spec (hX : Computes φ O) {row : params.Row} (hr : IsRow row ρ) {x : content.Content} (hx : IsContent O g S c q' x) (k : Usize)
    (hk : k.val < ρ.K) : content.fresh row x k
    ⦃ r => r.val.length = 7 ∧ In (-1) 2 r.val ∧ vz 7 r.val = (offsetAt O g S c q' ⟨k.val, hk⟩).vec ⦄ := by
  have := sizes ρ hr.mem
  unfold content.fresh
  refine spec_bind (stream_spec hr x.dg _ _ k (by rw [deref_val]; exact hx.key) (by omega)) fun f hf => spec_bind (public_frame hX hf _) fun b hb =>
    spec_bind (zeros_eq _) fun z hz => ?_
  have : fixed 816 b.val = hs O (.offset (digestOf O g S c q') (muAt O g S c q') ⟨k.val, hk⟩) :=
    inj_B.1 (by rw [bytes_fixed (n := 816) _ b.property, hb, hx.dg]; rfl)
  rw [offsetAt, ← this]
  exact fresh_loop_spec b z ⟨by simp [hz], fun p _ => by rw [hz, coef_zeros]; rfl⟩
omit [rime.Ext] in
theorem pickAt_eq (k : Fin ρ.K) :
    pickAt O g S c q' k = pickOn (fipsAt O) ρ.filt (muAt O g S c q').bytes (cells g.A ρ.hidden (aimAt O g S c q' k)).w1 := by
  unfold pickAt Stamped.pick
  rw [MaskedForm.Tie.value_bind, MaskedForm.Tie.value_map, MaskedForm.Tie.value_bind, MaskedForm.Tie.value_pure, value_hf, value_hf,
    Stamped.pointAt, challenge, pickOn, pickOf]
  split <;> rfl
theorem picks_spec (hX : Computes φ O) (hy : Keyed O y g) (total : Slice U8) (ht : bytes total.val = totalBytes c.total)
    {x : content.Content} (hx : IsContent O g S c q' x) (hp : Passes O g S c q') :
    content.picks y total x ⦃ r => ArePicks O g S c q' r.val ⦄ := by
  have := big; have hr := hy.row; have lk := hr.level.k; have lb := hr.columns; have la := hr.attempts
  obtain ⟨-, tn, n5, -, -, k33, -, m48, h16, -, -, -, -, nu, -⟩ := sizes ρ hr.mem
  have lt : total.val.length = 2560 * ρ.K + 4608 * ρ.m := by rw [of_bytes ht, totalBytes_length hr.mem]
  have w18 : 23 - ρ.nu = 18 := by omega
  have ct : (UScalar.hcast .I32 y.row.t).val = ρ.t := by
    rw [UScalar.hcast_val_eq, hr.t]; exact wrap32 (by rw [Nat.abs_cast]; omega)
  unfold content.picks
  simp only [lift, bind_tc_ok, hr.form, show params.Form.Insts.CoreCmpPartialEqForm.eq .Stamped .Plain = ok false by simp [form_eq], Bool.false_eq_true,
    if_false]
  step as ⟨n1, e1⟩
  replace e1 : n1.val = 8 * ρ.K := by rw [e1, lk, la]
  refine spec_bind (Pₘ := fun x : I32 => x.val = 8192) (by step as ⟨x, e⟩; rw [e]; simp [I32.size, I32.numBits]; decide) fun u1 eu1 => ?_
  step as ⟨h1, eh1⟩
  rw [ct] at eh1
  refine spec_bind (lift_spec total _ n1 u1 h1 (by decide) (by show 32 * 10 * _ ≤ total.val.length; omega) (by omega)
    (by rw [eu1]; decide) (by omega)) fun hi ⟨lh, eh⟩ => spec_bind (highs_len_spec hr) fun a ha => ?_
  step as ⟨s, hs1, _⟩
  step as ⟨n2, e2⟩
  replace e2 : n2.val = 8 * ρ.m := by simpa [lk, lb] using e2
  refine spec_bind (Pₘ := fun x : I32 => x.val = 32) (by step as ⟨x, e⟩; rw [e]; simp [I32.size, I32.numBits]; decide) fun u2 eu2 => ?_
  step as ⟨h2, eh2⟩
  rw [ct] at eh2
  refine spec_bind (lift_spec s _ n2 u2 h2 (by decide) (by show 32 * 18 * _ ≤ s.val.length; rw [hs1, List.length_drop]; omega) (by omega)
    (by rw [eu2]; decide) (by omega)) fun co ⟨lc, ec⟩ => spec_bind (transforms _ _ (by simp [lc]; omega)) fun cols ⟨c1, _, c3⟩ => ?_
  have AC : AreColumns 8 ρ.m cols.val (partsOf c.total).2 := ⟨by simpa [lc, e2] using c1, fun a i _ => by
    have := a.isLt; have := i.isLt
    have h := c3 (8 * a.val + i.val) (by simp [lc]; omega)
    rw [deref_val, show (alloc.vec.Vec.new Poly).val.length = 0 from rfl, zero_add] at h
    suffices e : (fun k : Fin 256 => ((co1 co.val[8 * a.val + i.val]! k : ℤ) : Fq)) = fun k => (partsOf c.total).2 a (finProdFinEquiv (i, k)) by
      rwa [e] at h
    funext k
    have := k.isLt
    have f := field_tops c.total.2 a (finProdFinEquiv (i, k))
    rw [← coef_at _ _ k.isLt, ec _ (by omega), cast_mod, hs1, bytes_drop, ht, totalBytes, List.drop_left' (by rw [tops_length, ha]), eu2, eh2,
      show (partsOf c.total).2 a = decodeSum ρ.t ρ.nu (c.total.2 a) from rfl, decodeSum, ← f, w18, show 2048 * a.val + (finProdFinEquiv (i, k)).val = 256 * (8 * a.val + i.val) + k.val by
        simp [finProdFinEquiv]; ring]
    simp only [nu, show (18#u32).val = 18 from rfl]; push_cast; ring⟩
  unfold content.picks_loop
  refine index_loop _ (fun j (r : alloc.vec.Vec (Option rime.steer.Pick)) => r.val.length = j ∧ ∀ k : Fin ρ.K, k.val < j →
    Option.Rel (fun x p => IsPick (ρ := ρ) x (cells g.A ρ.hidden (aimAt O g S c q' k)) (muAt O g S c q').bytes p) r.val[k.val]! (pickAt O g S c q' k))
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro j it it' r hj e ⟨r1, r2⟩
    have hj' : j.val < ρ.K := la ▸ hj
    unfold content.picks_loop.body
    simp only [e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (fresh_spec hX hr hx j hj') fun f ⟨f1, f2, f3⟩ => ?_
    step as ⟨a1, b1⟩
    step as ⟨a2, b2⟩
    step as ⟨a3, b3⟩
    rw [lk] at b1 b3; rw [b2] at b3
    step as ⟨sl, hsl, lsl⟩
    refine spec_bind (Steer.copy_spec _ (fun _ => rfl) sl) fun v hv => ?_
    have lv : v.val.length = 8 := by rw [hv]; simp only [Slice.length] at lsl; omega
    have ev (i) (hi' : i < 2048) : coef v.val i = coef hi.val (2048 * j.val + i) := by
      rw [hv, hsl, coef, Steer.slice_get _ _ _ _ (by omega) (by omega), coef, b1, show (2048 * j.val + i) / 256 = 8 * j.val + i / 256 by omega,
        show (2048 * j.val + i) % 256 = i % 256 by omega]
    have pr : IsPair (2 ^ 23) ⟨f, v⟩ (vz 7 f.val, vz 8 v.val) := ⟨⟨f1, lv⟩, rfl, in_iff.2 fun i hi => by have := in_iff.1 f2 i hi; push_cast; omega,
      in_iff.2 fun i hi' => by
        have := freeze_lt ((streamOf (bytes total.val)).field 0 10 (2048 * j.val + i) * u1.val + h1.val)
        dsimp only at hi' ⊢
        rw [ev i (by omega), eh _ (by omega)]; rw [q_int] at this ⊢; push_cast; exact ⟨by omega, by omega⟩⟩
    refine spec_bind (image_spec y.a hy.matrix _ pr (by norm_num)) fun w hw => ?_
    have mm : ρ.m * (j.val + 1) ≤ ρ.m * ρ.K := Nat.mul_le_mul_left _ hj'
    have m2 : ρ.m * ρ.K ≤ 48 * 33 := Nat.mul_le_mul m48 k33
    have m3 : ρ.m * (j.val + 1) = ρ.m * j.val + ρ.m := by ring
    have lm : (alloc.vec.Vec.len y.row.bases).val = ρ.m := by simp [lb]
    refine spec_bind (Usize.mul_spec (by rw [lm]; scalar_tac)) fun d1 g1 => spec_bind (Usize.add_spec (by scalar_tac)) fun d2 g2 =>
      spec_bind (Usize.mul_spec (by rw [lm, g2]; scalar_tac)) fun d3 g3 => ?_
    replace g2 : d2.val = j.val + 1 := g2
    rw [lm] at g1 g3; rw [g2] at g3
    obtain ⟨ld, ed⟩ := hx.digits hp
    rw [mul_comm] at ld
    step as ⟨ds, hds, lds⟩
    refine spec_bind (mix_spec hr.mem le_rfl ds _ _ lk (u := digitsAt O g S c q' ⟨j.val, hj'⟩) ⟨by simp only [Slice.length] at lds; omega, fun a p => by
      rw [hds, Steer.slice_get _ _ _ _ (by have := a.isLt; omega) (by omega), g1]; exact ed ⟨j.val, hj'⟩ a p⟩ (deref_val cols ▸ AC)) fun mx hmx => ?_
    have one : (1#i32).val = 1 := rfl
    refine spec_bind (add_mod_spec 1#i32 _ w.slice hw (by simp [Slice.length, hmx.1]) fun i hi' => ?_) fun z hz => ?_
    · have := in_iff.1 hw.2.1 i (by rw [hw.1]; exact hi'); have := in_iff.1 hmx.2.1 i (by rw [hmx.1]; exact hi')
      show |coef w.val i + _| < _ ∧ _
      rw [deref_val, one, one_mul, abs_lt, abs_lt]; rw [q_int] at *; omega
    have aim' : IsVq 8 z.val (aimAt O g S c q' ⟨j.val, hj'⟩) := by
      rw [deref_val, hmx.2.2, one, Int.cast_one, one_smul, image, f3] at hz
      suffices e : modq (vz 8 v.val) = (partsOf c.total).1 ⟨j.val, hj'⟩ by
        dsimp only at hz
        rwa [aimAt, aim, ← e]
      funext i
      have := i.isLt
      rw [modq, vz, ev i i.isLt, eh _ (by omega), cast_mod, ht, eu1, eh1,
        show (partsOf c.total).1 ⟨j.val, hj'⟩ = decodeSum ρ.t 13 (c.total.1 ⟨j.val, hj'⟩) from rfl, decodeSum, ← field_tops c.total.1 ⟨j.val, hj'⟩ i,
        ← field_take _ (n := 256 * ρ.K) (by decide) (by omega), totalBytes, List.take_left' (by rw [tops_length]; show _ = 10 * _; omega)]
      simp only [show (10#u32).val = 10 from rfl]; push_cast; ring
    refine spec_bind (steer_one hX _ y.steer y.row.hidden y.row.filter _ x.mu _ hr.level hy.table (hr.hidden ▸ h16) hr.filter rfl
      (by rw [deref_val]; exact aim')) fun o ho => ?_
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by simp [hr', r1], fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c' | c'
    · rw [hr', List.getElem!_append_left _ _ _ (by omega)]; exact r2 k c'
    · obtain rfl : k = ⟨j.val, hj'⟩ := Fin.ext c'
      rw [hr', List.getElem!_append_right _ _ _ (by omega), r1, Nat.sub_self, List.getElem!_cons_zero, pickAt_eq]
      rwa [hr.hidden, ← dig_bytes, hx.mu] at ho
  · rintro it it' r e ⟨r1, r2⟩
    unfold content.picks_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, r1.trans la, fun k => r2 k (k.isLt.trans_eq la.symm)⟩
end Rime.Mldsa87.StampedTie
