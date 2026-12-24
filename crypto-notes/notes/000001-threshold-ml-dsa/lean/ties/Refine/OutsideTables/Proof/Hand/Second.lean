import Refine.OutsideTables.Proof.Hand.Terms
/-! # The rows of an attempt -/
noncomputable section
namespace Refine.OutsideTables.Proof.Hand
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open outside_tables.key (Share)
open outside_tables.forms (Both)
open outside_tables.batch (Made)
open Refine.SeedEngine.Large (P Fp IsP mulP addP)
open Refine.Frazil (signed residues deg ringBits places Sized)
set_option linter.unusedSimpArgs false
variable {sh : Share} {layer : Layer} {O : Slice Usize} {m : Made} {y : Usize}

theorem add_locked_spec (u : U64) (lock t : Slice U64) {n a} {l v : ℕ → Fp} (hu : IsP u a) (hl : Each IsP 4 lock.val l) (ht : Each IsP n t.val v) (hn : 4 ≤ n) :
    hand.add_locked u lock t ⦃ r => Each IsP n r.val (patch 0 4 (fun c => v c + a * l c) v) ⦄ := by
  unfold hand.add_locked hand.add_locked_loop
  have ll := hl.1
  refine write_loop (ρ := IsP) (n := n) (fun z : Slice U64 => z.val) (fun _ _ => True) 0 v (fun c => v c + a * l c) _ _ _ _ (by simpa using hn) ht trivial ?_ ?_
  · rintro c it it' z hi hb nx - _ h
    simp only [Nat.zero_add] at hi h ⊢
    have hb : c.val < 4 := hb
    simp only [hand.add_locked_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, ex⟩
    step as ⟨k, ek⟩
    refine spec_bind (mulP u k hu (ek ▸ hl.2 _ _)) fun w hw => spec_bind (addP x w (ex ▸ h) hw) fun s hs => ?_
    step as ⟨z', ez⟩
    exact ⟨z', s, rfl, by simp [ez], hs⟩
  · rintro it it' z nx - h
    simp only [hand.add_locked_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem few_rows {p : Profile} (h : Row p) : rows p ≤ 256 ∧ ∀ s < slots p, ∀ t, slots p * t + s < 256 → t < rows p := by
  have z := sizes h
  refine ⟨Nat.div_le_of_le_mul (by nlinarith [z.2.2.2.2.2.2.2.1, Nat.sub_le (256 + slots p) 1, (by omega : 256 + slots p - 1 + 1 = 256 + slots p)]), fun s _ t lt => ?_⟩
  rw [rows, Frazil.ceilDiv, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), Nat.add_mul, mul_comm t]; omega
theorem pack_spec (W : Words64) (hs : FitShare sh) (u : Slice U64) (s : Usize) (wires products : Slice U64) {x w v : ℕ → Fp} (hu : Holds 256 u.val x)
    (lt : s.val < slots sh.record.profile) (hw : Holds (rows sh.record.profile) wires.val w) (hv : Holds (4 * rows sh.record.profile) products.val v) :
    let g (t : ℕ) : Fp := (indicator sh.record.profile s.val sh.me.val).1 0 * if slots sh.record.profile * t + s.val < 256 then x (slots sh.record.profile * t + s.val) else 0
    hand.pack sh u s wires products ⦃ a b => Holds (rows sh.record.profile) a.val (w + g) ∧
      Holds (4 * rows sh.record.profile) b.val (v + fun i => g (i / 4) * (lock sh s.val).1 (i % 4)) ⦄ := by
  intro g
  have row := hs.record.row
  have z := sizes row; have M := umax W; have few := few_rows row
  have lk : s.val < sh.locks.val.length := hs.locks.1 ▸ lt
  have hl := (has_iff.1 (lock_has (Keys.vecs hs) lk)).1
  have lu := Holds.length hu
  unfold hand.pack
  refine spec_bind (indicator_spec W row s sh.me hs.me lt) ?_
  rintro ⟨c, _⟩ ⟨hc, -⟩
  simp only [uncurry_apply_pair]
  step with slots_spec W row as ⟨k, hk⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step with slots_spec W row as ⟨k', hk'⟩
  step as ⟨T, eT⟩
  have fits : ∀ t, t < T.val ↔ slots sh.record.profile * t + s.val < 256 := fun t => by
    rw [eT, hk', Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), Nat.add_mul, mul_comm t]; omega
  unfold hand.pack_loop
  refine index_loop _ (fun t (r : Slice U64 × Slice U64) => Each IsP (rows sh.record.profile) r.1.val (fun i => if i < t then w i + g i else w i) ∧
    Each IsP (4 * rows sh.record.profile) r.2.val fun i => if i < 4 * t then v i + g (i / 4) * (lock sh s.val).1 (i % 4) else v i) _ _ _ _ (by simp)
    ⟨by simpa using holdsP.1 hw, by simpa using holdsP.1 hv⟩ ?_ ?_
  · rintro t it it' ⟨a, b⟩ ht e ⟨ha, hb⟩
    have in256 := (fits _).1 ht
    have tr := few.2 _ lt _ in256
    have la := ha.1; have lb := hb.1
    dsimp only at ha hb la lb
    simp only [hand.pack_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with slots_spec W row as ⟨j, hj⟩
    step as ⟨j1, f1⟩
    rw [hj] at f1
    step as ⟨j2, f2⟩
    step as ⟨d, ed⟩
    refine spec_bind (mulP d c (ed ▸ (holdsP.1 hu).2 _ _) hc) fun q hq => ?_
    have hq : IsP q (g t.val) := by simpa only [g, if_pos in256, f2, f1, mul_comm] using hq
    step as ⟨o, eo⟩
    refine spec_bind (addP o q (y := g t.val) (by simpa only [eo, lt_irrefl, if_false] using ha.2 t.val (by omega)) hq) fun n hn => ?_
    step as ⟨a', ea⟩
    step as ⟨l, el⟩
    step as ⟨j6, f6⟩
    step as ⟨b1, back, eb, _, hback⟩
    refine spec_bind (add_locked_spec q l.p.deref b1 hq (by rw [deref_val, el]; exact hl) (by rw [eb]; exact hb.drop _) (by omega)) fun b2 h2 => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [ea, Slice.set_val_eq]
      exact ha.set _ (by rwa [if_pos (by omega)]) fun i _ ne => if_congr (by omega) rfl rfl
    · dsimp only
      rw [hback]
      refine (hb.splice (y := fun i => if i < 4 * (t.val + 1) then v i + g (i / 4) * (lock sh s.val).1 (i % 4) else v i) (h2.congr fun i _ => ?_) (by omega)).congr
        fun i hi => ?_
      · unfold patch
        dsimp only
        by_cases d : i < 4
        · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), f6, show (4 * t.val + i) / 4 = t.val by omega, show (4 * t.val + i) % 4 = i by omega]; rfl
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · unfold patch
        split
        · rfl
        · exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨a, b⟩ e ⟨ha, hb⟩
    simp only [hand.pack_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have off : ∀ t, ¬ t < T.val → g t = 0 := fun t c => by simp only [g, if_neg (mt (fits t).2 c), mul_zero]
    refine (spec_ok _).2 ⟨_, rfl, holdsP.2 (ha.congr fun i _ => ?_), holdsP.2 (hb.congr fun i _ => ?_)⟩
    · split
      exacts [rfl, by rw [Pi.add_apply, off _ ‹_›, add_zero]]
    · split
      exacts [rfl, by rw [Pi.add_apply, off _ (by omega), zero_mul, add_zero]]
theorem second_spec (H : Toward sh layer O) (M : FitMade sh.record.profile m) (hy : y.val < count m.order 0) (out : alloc.vec.Vec U8) {a b} (ho : out.val.length < 2 ^ 49)
    (ea : (if sh.me.val ∈ sendersOf sh.record.profile m.order.turn.val y.val then
      row sh (keysOf layer) (nats O.val) (.hand (itemOf m 0 y.val)) (0, 1) (rows sh.record.profile, 0) (packedSecond sh m y.val) else some []) = some a)
    (eb : row sh (keysOf layer) (nats O.val) (.hand (itemOf m 0 y.val)) (2, 3) (4 * rows sh.record.profile, 0) (packedLocked sh m y.val) = some b) :
    hand.second (sh, layer) O (m, y) out ⦃ r => bytes r.val = bytes out.val ++ (a ++ b) ∧ (a ++ b).length ≤ 7840 ⦄ := by
  have W := H.words; have row := H.fit.record.row
  have z := sizes row; have big := umax W; have few := (few_rows row).1
  have f := M.order; have lu := M.counts.2.1
  unfold hand.second
  simp only [uncurry_apply_pair]
  step with rows_spec W row as ⟨r, hr⟩
  refine spec_bind (zeros_has (l := (rows sh.record.profile, 0)) _ (hr ▸ isLens_make ..)) fun wires hw => ?_
  step with rows_spec W row as ⟨r', hr'⟩
  step as ⟨r4, h4⟩
  refine spec_bind (zeros_has (l := (4 * rows sh.record.profile, 0)) _ (by rw [← hr', ← h4]; exact isLens_make ..)) fun products hp => ?_
  step with slots_spec W row as ⟨k, hk⟩
  refine spec_bind (Pₘ := fun (q : Both × Both) => Has (rows sh.record.profile, 0) q.1 (packedSecond sh m y.val) ∧
    Has (4 * rows sh.record.profile, 0) q.2 (packedLocked sh m y.val)) ?_ ?_
  · unfold hand.second_loop packedSecond packedLocked
    refine index_loop _ (fun t (q : Both × Both) =>
      Has (rows sh.record.profile, 0) q.1 (∑ s ∈ Finset.range t, indicator sh.record.profile s sh.me.val * (secondAtRow sh m y.val s, 0)) ∧
      Has (4 * rows sh.record.profile, 0) q.2 (∑ s ∈ Finset.range t,
        indicator sh.record.profile s sh.me.val * (fun i => secondAtRow sh m y.val s (i / 4) * (lock sh s).1 (i % 4), 0))) _ _ _ _ (by simp) ⟨hw, hp⟩ ?_ ?_
    · rintro s it it' ⟨a, b⟩ hs e ⟨ha, hb⟩
      simp only [hand.second_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, deref_mut_eq]
      step as ⟨u, eu⟩
      have hu : Holds 256 u.deref.val (cast (m := P) ((m.u.val.map (nats ·.val)).getD y.val [])) := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, deref_val, ← eu]; exact sized_holds (M.u u (eu ▸ List.getElem_mem _))
      refine spec_bind (pack_spec W H.fit u.deref s a.p.slice b.p.slice hu (hk ▸ hs) ha.1 hb.1) ?_
      rintro ⟨a', b'⟩ ⟨h1, h2⟩
      refine (spec_ok _).2 ⟨_, rfl, ⟨Holds.congr h1 fun i _ => ?_, ha.2⟩, Holds.congr h2 fun i _ => ?_, hb.2⟩
      · rw [Finset.sum_range_succ]; rfl
      · rw [Finset.sum_range_succ]; exact congrArg (HAdd.hAdd _) (mul_assoc (G := Fp) _ _ _)
    · rintro it it' ⟨a, b⟩ e h
      simp only [hand.second_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hk ▸ h⟩
  rintro ⟨w, v⟩ ⟨hw, hv⟩
  simp only [uncurry_apply_pair]
  step with senders_spec W row m.order.turn y (by have := f.2.2.2.2.2.1; omega) (by have := f.1; omega) as ⟨S, hS⟩
  rw [contains_eq, bind_tc_ok, deref_val, hS]
  refine spec_bind (Pₘ := fun (o : alloc.vec.Vec U8) => bytes o.val = bytes out.val ++ a ∧ a.length ≤ 1568) ?_ fun o ⟨h1, la⟩ => ?_
  · split at ea <;> rename_i c
    · rw [if_pos (decide_eq_true c)]
      exact spec_mono (row_spec H (.Hand (named m y)) _ out wires_val hw (by simp; omega) (by simp) (by omega) ea) fun _ h =>
        ⟨h, by rw [row_length ea, valLen]; omega⟩
    · rw [if_neg (by simpa using c), spec_ok, ← Option.some.inj ea]; simp
  have := Frazil.Proof.Keys.grown h1
  refine spec_mono (row_spec H (.Hand (named m y)) _ o products_val hv (by simp; omega) (by simp) (by omega) eb) fun _ h =>
    ⟨by rw [h, h1, List.append_assoc], by rw [List.length_append, row_length eb, valLen]; omega⟩
theorem wrap_spec (H : Toward sh layer O) (x : view.Name) (out shown : alloc.vec.Vec U8) {κ tokens b} (hκ : Has (6, 2) tokens κ) (ho : out.val.length < 2 ^ 50)
    (hs : shown.val.length < 2 ^ 50) (e : row sh (keysOf layer) (nats O.val) (.hand (item x)) (9, 9) (0, 2 * keepers sh.record.profile)
      (0, drawK (wrapTape (kidOf sh) (item x) sh.me.val κ.1) 0) = some b) :
    hand.wrap (sh, layer) O (x, tokens) out shown ⦃ r t => bytes r.val = bytes out.val ++ b ∧
      bytes t.val = bytes shown.val ++ (showing (kidOf sh) (item x) sh.me.val 0 (κ.2 0) ++ showing (kidOf sh) (item x) sh.me.val 1 (κ.2 1)) ⦄ := by
  have W := H.words; have row := H.fit.record.row
  have z := sizes row; have big := umax W
  have l2 := (Has.lens hκ).2
  unfold hand.wrap
  simp only [uncurry_apply_pair, lift, bind_tc_ok, deref_mut_eq]
  step with keepers_spec W row as ⟨k, hk⟩
  step as ⟨k2, h2⟩
  refine spec_bind (zeros_has (l := (0, 2 * keepers sh.record.profile)) _ (by rw [← hk, ← h2]; exact isLens_make ..)) fun w hw => ?_
  refine spec_bind (Proof.wrap_spec W _ x _ tokens.p.deref (by rw [deref_val]; exact hκ.1)) fun s g => ?_
  refine spec_bind (mix_k_each g w.k.slice (has_iff.1 hw).2) ?_
  rintro ⟨_, u⟩ ⟨hu, -⟩
  simp only [uncurry_apply_pair]
  have hx : Has (0, 2 * keepers sh.record.profile) ⟨w.p, ⟨u⟩⟩ (0, drawK (wrapTape (kidOf sh) (item x) sh.me.val κ.1) 0) :=
    ⟨hw.1, holdsK.2 (hu.congr fun i _ => by simp only [kidOf, Prod.snd_zero, Pi.zero_apply, Pi.add_apply, zero_add])⟩
  refine spec_bind (row_spec H (.Hand x) _ out (w := (9, 9)) (by simp [streams.WRAP, nats]) hx (by simp) (by simp; omega) ho e) fun o h1 => ?_
  step as ⟨a, ea⟩
  step with show_spec W _ x _ 0#usize a (by simp) as ⟨d, hd⟩
  step with extend_spec shown d.to_slice (by simp; omega) as ⟨t1, e1⟩
  step as ⟨a', ea'⟩
  step with show_spec W _ x _ 1#usize a' (by simp) as ⟨d', hd'⟩
  step with extend_spec t1 d'.to_slice (by simp [e1]; omega) as ⟨t2, e2⟩
  refine ⟨h1, ?_⟩
  rw [e2, e1, bytes_append, bytes_append, to_slice_val, to_slice_val, hd, hd', show elK a = κ.2 0 from ea ▸ (has_iff.1 hκ).2.2 0 _,
    show elK a' = κ.2 1 from ea' ▸ (has_iff.1 hκ).2.2 1 _, List.append_assoc]
  rfl
theorem attempt_spec [X : Ext] {aes : Cipher} (A : Standard X aes) (H : Toward sh layer O) (M : FitMade sh.record.profile m) (hy : y.val < count m.order 0)
    (fresh : Array U8 48#usize) (without) (out shown : alloc.vec.Vec U8) {b} (ho : out.val.length < 2 ^ 48) (hs : shown.val.length < 2 ^ 50)
    (e : attemptBytes sh (keysOf layer) (nats O.val) m (bytes fresh.val) y.val = some b) :
    hand.attempt (sh, layer) (m, y, fresh) O without out shown ⦃ r t => bytes r.val = bytes out.val ++ b.1 ∧ bytes t.val = bytes shown.val ++ b.2 ∧
      b.1.length ≤ 2 ^ 14 ∧ b.2.length ≤ 64 ⦄ := by
  have W := H.words; have row := H.fit.record.row
  have z := sizes row; have big := umax W; have f := M.order
  simp only [attemptBytes, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, pro, ite_bind] at e
  obtain ⟨κ, e0, terms, e1, wires, e2, products, e3, wrap, e4, rfl⟩ := e
  unfold hand.attempt
  simp only [uncurry_apply_pair]
  step with makers_spec W row m.order.turn y (by have := f.2.2.2.2.2.1; omega) (by have := f.1; omega) as ⟨R, hR⟩
  have lR : R.val.length = makers sh.record.profile 1 := by rw [← nats_length, hR]; exact arc_length ..
  step with keepers_spec W row as ⟨k, hk⟩
  step as ⟨G, hG, _⟩
  have hG : nats G.val = keepersOf sh.record.profile m.order.turn.val y.val := by
    rw [keepersOf, ← arc_take _ _ (show _ ≤ makers sh.record.profile 1 by omega), ← makersOf, ← hR, hG, hk]; simp [nats, List.slice, List.map_take]
  rw [contains_eq, bind_tc_ok, hG]
  refine spec_bind (Pₘ := fun (c : Usize) => c.val = if sh.me.val ∈ keepersOf sh.record.profile m.order.turn.val y.val then O.val.length else 0) (by by_cases d : sh.me.val ∈ keepersOf sh.record.profile m.order.turn.val y.val <;> simp [d]) fun c ec => ?_
  step as ⟨O', hO, _⟩
  · rw [ec]; split <;> simp
  have eO : nats O'.val = if sh.me.val ∈ keepersOf sh.record.profile m.order.turn.val y.val then nats O.val else [] := by rw [hO, ec]; split <;> simp [List.slice, nats]
  refine spec_bind (tokens_spec (O := O') ⟨W, H.fit, H.keys, fun j hj => H.signers j (by rw [eO] at hj; split at hj; exacts [hj, nomatch hj])⟩ (named m y) without
    (by rw [eO]; exact e0)) fun tokens hκ => ?_
  rw [contains_eq, bind_tc_ok, deref_val, hR]
  refine spec_bind (Pₘ := fun (o : alloc.vec.Vec U8) => bytes o.val = bytes out.val ++ terms ∧ terms.length ≤ 6176) ?_ fun o1 ⟨h1, l1⟩ => ?_
  · split at e1 <;> rename_i d
    · rw [if_pos (decide_eq_true d)]
      exact terms_spec A H M hy R.deref fresh without out (by rw [deref_val, hR]) hκ (by omega) e1
    · rw [if_neg (by simpa using d), spec_ok, ← Option.some.inj e1]; simp
  have g1 := Frazil.Proof.Keys.grown h1
  refine spec_bind (second_spec H M hy o1 (by omega) e2 e3) fun o2 ⟨h2, l2⟩ => ?_
  have g2 := Frazil.Proof.Keys.grown h2
  by_cases d : sh.me.val ∈ keepersOf sh.record.profile m.order.turn.val y.val
  · rw [if_pos d] at e4
    rw [if_pos (decide_eq_true d), if_pos d]
    refine spec_mono (wrap_spec H (named m y) o2 shown hκ (by omega) hs e4) fun ⟨r, t⟩ ⟨a, c⟩ => ⟨by rw [a, h2, h1]; simp, c, ?_, by simp [showing, Mldsa.read]⟩
    rw [List.append_assoc terms, List.length_append, List.length_append, row_length e4, valLen]; omega
  · rw [if_neg d] at e4
    rw [if_neg (by simpa using d), if_neg d, spec_ok, ← Option.some.inj e4]
    exact ⟨by rw [h2, h1]; simp, by simp, by rw [List.append_nil, List.append_assoc terms, List.length_append]; omega, by simp⟩

end Refine.OutsideTables.Proof.Hand
