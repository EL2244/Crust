import Refine.SeedEngine.Proof.Link.Pass
/-! # add_shared -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
variable {P : Plan} {s : store.Store} {x : Mem} {pt : ℕ → Vec} {u : ℕ → List K} {first : ℕ} {y : Linked} {χ : ℕ → Expo}
  {users : alloc.vec.Vec (Usize × Usize × Usize)} {A : ℕ → Prop} {base : List (alloc.vec.Vec link.Last)} {T : ℕ → ℕ → K}

theorem nats_weights (i : ℕ) : (nats (weightsN P first))[i]! = weightN P first i := by rw [Ladder.nats_get, weightsN_get]
theorem rootTerm_zero {wire c place w : ℕ} {planes F η} {u : List K} (h : Planar P pt wire c planes) (hw : w < (c + 63) / 64)
    (hF : ∀ a < 64, 64 * w + a < c → F a = gen ^ (η (64 * w + a)).val + 1) (j : ℕ) :
    rootTerm 0 (deg P) ((c + 63) / 64) u planes (node P wire).slot.val place w F j = term P pt u wire place w η j := by
  have := rootTerm_pow (k := 0) (u := u) (place := place) (F := F) (η := η) (by norm_num) h hw (by simpa only [pow_zero, pow_one] using hF) j
  rwa [pow_zero, pow_one] at this
/-- The steps of one word, with the rows of the chain. -/
theorem chained_steps (h : Pass P s x pt u first users A) (e : small.Small) (he : IsSmall e (deg P)) (stop n word : Usize)
    (c : link.powers.Chain) (hc : Reaches c (nats (weightsN P first))) (rows : alloc.vec.Vec (Array k.K 64#usize))
    (sums : Slice (alloc.vec.Vec link.Last)) (h0 : Active P u A base T sums.val)
    (hstop : stop.val = users.val.length * bitsN P first) (hn : n.val = wordsN P first) (hw : word.val < wordsN P first)
    (hl : rows.val.length = c.exponents.val.length)
    (hr : ∀ r < rows.val.length, ∀ a < 64, 64 * word.val + a < (numbersAt P first).count.val → SeedEngine.cell rows.val r a =
      (gen ^ (etaBase P y χ first (64 * word.val + a)).val) ^ (nats c.exponents.val)[r]! + 1) :
    link.State.add_shared_loop1_loop2_loop0 ⟨0#usize, stop⟩ P.nodes P.numbers s sums (numbersAt P first).bits e users c n rows word
      ⦃ r e' c' => e' = e ∧ c' = c ∧ Active P u A base
        (fun p j => T p j + ∑ step ∈ range stop.val, uterm P y χ pt u first step word.val p j) r.val ⦄ := by
  have W := h.setting.linking.words
  have um := umax W
  unfold link.State.add_shared_loop1_loop2_loop0
  refine index_loop _ (fun l (z : Slice (alloc.vec.Vec link.Last)) => Active P u A base
    (fun p j => T p j + ∑ step ∈ range l, uterm P y χ pt u first step word.val p j) z.val) _ _ _ _ (by simp) (h0.congr (by simp)) ?_ ?_
  · rintro step it it' v hi e1 f
    simp only [link.State.add_shared_loop1_loop2_loop0.body, e1, bind_tc_ok]
    refine h.open step (by omega) fun p l place i hp hl' hplace hi' hib mem => ?_
    obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := h.wire mem hib
    obtain ⟨m1, m2, m3⟩ := mem_usersTo.1 mem
    rw [← hp] at m1 w7
    rw [← hplace] at w7
    have lv := f.1
    have lw : (nats (weightsN P first)).length = bitsN P first := by rw [nats_length, weightsN_length]
    have row := hc.rows i.val (by omega)
    step with cell_spec c.rows i (by rw [hc.length]; omega) as ⟨o, ho⟩
    rw [← ho, nats_weights] at row
    cases o with
    | none =>
      refine (spec_ok _).2 ⟨_, rfl, f.congr fun p' j => ?_⟩
      rw [sum_range_succ, ← add_assoc, left_eq_add, uterm, ← hi', wterm, term]
      split_ifs
      · refine sum_eq_zero fun a _ => ?_
        rw [eta_pow h mem, show weightN P first i.val = 0 from row, pow_zero, CharTwo.add_self_eq_zero, mul_zero, zero_mul]
      · rfl
      · rfl
    | some r =>
      obtain ⟨-, r1, r2⟩ := row
      dsimp only
      step with numbers_at l (hl' ▸ w1) as ⟨n1, hn1⟩
      rw [hl'] at hn1
      subst hn1
      step with bit_at _ i w2 as ⟨wire, _, hwire, _⟩
      rw [← hwire] at w4 w5 w6
      step with h.setting.planes wire w4 w5 as ⟨d, hd⟩
      step as ⟨planes, hplanes⟩
      rw [← hplanes] at hd
      step with node_at wire w4.1 as ⟨nd, hnd⟩
      subst hnd
      step as ⟨v3, back, hv3, hback⟩
      have tal := (f.2 _ m1).1 (hp ▸ h.active _ mem)
      rw [getElem!_pos v.val _ (by omega), ← hv3] at tal
      have kl : 0 < v3.val.length := List.length_pos_of_ne_nil tal.ne
      obtain ⟨t1, S, t2, t3⟩ := tal.set kl
      step as ⟨L, back1, hL, hback1⟩
      have pl := h.setting.place m1
      have big : 2 ^ ((u p.val).length - 6) ≤ 2 ^ 42 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [← hn] at w7
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      step with cell_spec rows r (by omega) as ⟨a, ha⟩
      step with add_root W (hL ▸ t2) he.1 t1 e.m _ i6 a planes word he.2.1 w6 pl.1 (by omega) hd.length hw as ⟨L', hL'⟩
      subst hback hback1
      refine ⟨_, rfl, ?_⟩
      rw [Slice.set_val_eq]
      refine (f.set m1 (hp ▸ h.active _ mem) (L := v3.set 0#usize L') 
        (by have := t3 L' _ hL'; simp only [pow_zero, pow_one] at this; rw [alloc.vec.Vec.set_val_eq]; exact this)).congr fun p' j => ?_
      rw [sum_range_succ, ← add_assoc]
      congr 1
      simp only [uterm, ← hp]
      split_ifs with c'
      · rw [wterm, ← hi', hp, ← hwire, w3, ← hp, ← hplace, ← hn, ← h4, ← h5, ← h6]
        refine rootTerm_zero hd hw (fun b hb c' => ?_) j
        rw [ha, hp, eta_pow h mem, ← r2]
        exact hr r.val (by omega) b hb c'
      · simp
  · rintro it it' v e1 f
    simp only [link.State.add_shared_loop1_loop2_loop0.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, f⟩

/-- The words of a run, one by one. -/
theorem chained_words (h : Pass P s x pt u first users A) (e : small.Small) (he : IsSmall e (deg P)) (stop n lo : Usize)
    (c : link.powers.Chain) (hc : Reaches c (nats (weightsN P first))) (rows bases : alloc.vec.Vec (Array k.K 64#usize))
    (sums : Slice (alloc.vec.Vec link.Last)) (h0 : Active P u A base T sums.val) (hn : n.val = wordsN P first) {here : ℕ}
    (hstop : stop.val = lo.val + here) (hw : lo.val + here ≤ wordsN P first) (hb : here ≤ bases.val.length)
    (hl : rows.val.length = c.exponents.val.length)
    (hr : ∀ w < here, ∀ a < 64, 64 * (lo.val + w) + a < (numbersAt P first).count.val →
      SeedEngine.cell bases.val w a = gen ^ (etaBase P y χ first (64 * (lo.val + w) + a)).val) :
    link.State.add_shared_loop1_loop2 ⟨lo, stop⟩ P.nodes P.numbers s sums (numbersAt P first).bits e users c n rows bases lo
      ⦃ r e' c' rows' => e' = e ∧ c' = c ∧ rows'.val.length = c.exponents.val.length ∧ Active P u A base (fun p j => T p j +
        ∑ w ∈ range here, ∑ step ∈ range (users.val.length * bitsN P first), uterm P y χ pt u first step (lo.val + w) p j) r.val ⦄ := by
  have W := h.setting.linking.words
  have big := h.steps W
  unfold link.State.add_shared_loop1_loop2
  refine index_loop _ (fun l (z : Slice (alloc.vec.Vec link.Last) × small.Small × link.powers.Chain × alloc.vec.Vec (Array k.K 64#usize)) =>
    lo.val ≤ l ∧ z.2.1 = e ∧ z.2.2.1 = c ∧ z.2.2.2.val.length = c.exponents.val.length ∧ Active P u A base (fun p j => T p j +
      ∑ w ∈ range (l - lo.val), ∑ step ∈ range (users.val.length * bitsN P first), uterm P y χ pt u first step (lo.val + w) p j) z.1.val)
    _ _ _ _ (by omega) ⟨le_rfl, rfl, rfl, hl, h0.congr (by simp)⟩ ?_ ?_
  · rintro word it it' ⟨v, e', c', r⟩ hi e1 ⟨h1, rfl, rfl, h2, f⟩
    dsimp only at h2 f hc hl ⊢
    have l0 : 0 < r.val.length := by rw [h2, hc.count]; omega
    simp only [link.State.add_shared_loop1_loop2.body, e1, bind_tc_ok]
    step as ⟨i, hi'⟩
    step with cell_spec bases i (by omega) as ⟨a, ha⟩
    step as ⟨_, back, _, hback⟩
    subst hback
    simp only [alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok, uncurry_apply_pair]
    have es : (r.set 0#usize a).slice.val = r.val.set 0 a := alloc.vec.Vec.set_val_eq ..
    step with Ladder.runChain_spec hc (r.set 0#usize a).slice (by rw [← h2, es, List.length_set]) as ⟨r', hr1, hr2⟩
    have l1 : r'.val.length = c'.exponents.val.length := by rw [hr1, ← h2, es, List.length_set]
    have hb' : (alloc.vec.Vec.len (numbersAt P first).bits).val = bitsN P first := by simp
    step as ⟨i3, h3⟩
    have h3 : i3.val = users.val.length * bitsN P first := by simpa using h3
    have ew : word.val = lo.val + i.val := by omega
    step with chained_steps (y := y) (χ := χ) h _ he i3 n word _ hc ⟨r'⟩ v f h3 hn (by omega) l1 (fun k hk b hb c'' => by
      rw [vec_mk_val] at hk ⊢
      rw [hr2 k hk b hb, ew, ← hr i.val (by omega) b hb (ew ▸ c'')]
      have : (r.set 0#usize a).slice.val[0]! = bases.val[i.val]! := by
        rw [← ha, es]; exact (Groups.get_set l0 0 a).trans (if_pos rfl)
      rw [SeedEngine.cell, this, SeedEngine.cell]) as ⟨v', e2, c2, he2, hc2, f'⟩
    refine ⟨_, rfl, by omega, he2, hc2, l1, f'.congr fun p j => ?_⟩
    rw [show word.val + 1 - lo.val = i.val + 1 by omega, sum_range_succ, ← hi', h3, ← ew, add_assoc]
  · rintro it it' ⟨v, e', c', r⟩ e1 ⟨h1, rfl, rfl, h2, f⟩
    simp only [link.State.add_shared_loop1_loop2.body, e1, bind_tc_ok]
    rw [hstop, Nat.add_sub_cancel_left] at f
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, h2, f⟩

theorem run_val : link.RUN.val = 64 := by simp [link.RUN]
theorem cell_slice {l t : List (Array k.K 64#usize)} {i : ℕ} (h : t.length ≤ l.length) (hi : i < t.length) (a : ℕ) :
    SeedEngine.cell (l.setSlice! 0 t) i a = SeedEngine.cell t i a := by
  rw [SeedEngine.cell, SeedEngine.cell]; congr 3; simp_lists
/-- The bases of a run of words. -/
theorem run_bases (W : Words64) (L : LinkOk P) (hf : first < P.numbers.val.length) {st g w} (hk : Known P st y) (hw : Expanded P y g χ w)
    (kept lo here : Usize) (h1 : kept.val < P.numbers.val.length) (h2 : Alike P first kept.val)
    (bases : alloc.vec.Vec (Array k.K 64#usize)) (h0 : 0 < here.val) (hb : here.val ≤ bases.val.length)
    (hl : lo.val + here.val ≤ wordsN P first) {v3 : alloc.vec.Vec (Array k.K 64#usize)} (hv3 : v3 = w.bases.val[kept.val]!) {b : Bool}
    (hb' : b = v3.val.isEmpty) :
    (     if b then do
            let t ← Proof.cell w.tables (numbersAt P first).modulus
            let (s, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice (Array k.K 64#usize)) bases ⟨here⟩
            let s1 ← link.State.bases st (numbersAt P first) t lo s
            ok (back s1)
          else do
            let (s, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice (Array k.K 64#usize)) bases ⟨here⟩
            let v4 ← Proof.cell w.bases kept
            let i5 ← lo + here
            let s1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array k.K 64#usize)) v4 ⟨lo, i5⟩
            let s2 ← core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 64#usize k.K.Insts.CoreMarkerCopy) s s1
            ok (back s2)) ⦃ r => r.val.length = bases.val.length ∧ ∀ i < here.val, ∀ a < 64,
      64 * (lo.val + i) + a < (numbersAt P first).count.val →
      SeedEngine.cell r.val i a = gen ^ (etaBase P y χ first (64 * (lo.val + i) + a)).val ⦄ := by
  have lb := hw.bases.1
  have cnt : (numbersAt P first).count.val ≤ 2 ^ 20 := (numbersOk L hf).2.1
  have um := umax W
  have wl : wordsN P first ≤ 2 ^ 20 := by unfold wordsN; omega
  split
  · have lt : (numbersAt P first).modulus.val < w.tables.val.length := hw.tables.1 ▸ number_moduli L hf
    step as ⟨t', e⟩
    have ht' := e ▸ hw.tables.2 _ lt
    step as ⟨s, back, hs1, hs2, hs3⟩
    have ls : s.val.length = here.val := hs2
    step with bases_spec W L hk.at hf ht' lo s (by omega) (by omega) as ⟨s1, h3, h4⟩
    refine ⟨by rw [hs3, List.length_setSlice!], fun i hi a ha c => ?_⟩
    rw [hs3, cell_slice (by omega) (by omega), h4 i (by omega) a ha c]
  · rename_i c
    have ne : v3.val ≠ [] := by simpa [hb'] using c
    have rows := (hw.bases.2 kept.val (by omega)).resolve_left (by rwa [← getElem!_pos w.bases.val _ (by omega), ← hv3])
    rw [← getElem!_pos w.bases.val _ (by omega), ← hv3, ← h2.count L hf h1, ← h2.eta L hf h1] at rows
    have l3 : v3.val.length = wordsN P first := rows.1
    step as ⟨s, back, hs1, hs2, hs3⟩
    have ls : s.val.length = here.val := hs2
    step with cell_spec w.bases kept (by omega) as ⟨v4, hv4⟩
    obtain rfl : v4 = v3 := by rw [hv3, hv4]
    step as ⟨i5, h5⟩
    step as ⟨s1, h6, h7⟩
    have l1 : s1.val.length = here.val := by have : s1.val.length = i5.val - lo.val := h7; omega
    step as ⟨s2, h8⟩
    subst h8
    refine ⟨by rw [hs3, List.length_setSlice!], fun i hi a ha c => ?_⟩
    have := rows.2 _ c
    beta_reduce at this
    rw [show (64 * (lo.val + i) + a) / 64 = lo.val + i by omega, show (64 * (lo.val + i) + a) % 64 = a by omega] at this
    rw [hs3, cell_slice (by omega) (by omega), ← this, SeedEngine.cell, SeedEngine.cell, h6]
    congr 3
    simp_lists

/-- All runs of words. -/
theorem runs_spec (h : Pass P s x pt u first users A) {st g w} (hk : Known P st y) (hw : Expanded P y g χ w) (e : small.Small)
    (he : IsSmall e (deg P)) (kept stop n : Usize) (rooted : Bool) (h1 : kept.val < P.numbers.val.length) (h2 : Alike P first kept.val)
    (hr : rooted = true → (plainOf (weightsN P first)).isSome ∧ ∀ a ∈ usersTo P first (dealers P).length, 16 ≤ (dealerAt P a.1).depth.val)
    (c : link.powers.Chain) (hc : Reaches c (nats (weightsN P first))) (rows bases : alloc.vec.Vec (Array k.K 64#usize))
    (sums : Slice (alloc.vec.Vec link.Last)) (h0 : Active P u A base T sums.val) (hn : n.val = wordsN P first)
    (hstop : stop.val = (wordsN P first + 63) / 64) (hb : bases.val.length = min (wordsN P first) 64)
    (hl : rows.val.length = c.exponents.val.length) :
    link.State.add_shared_loop1 ⟨0#usize, stop⟩ st P.nodes P.numbers w s sums (numbersAt P first).owner (numbersAt P first).count
      (numbersAt P first).bits (numbersAt P first).factors (numbersAt P first).modulus e users kept rooted c n rows bases
      ⦃ r => Active P u A base (fun p j => T p j + ∑ w ∈ range (wordsN P first),
        ∑ step ∈ range (users.val.length * bitsN P first), uterm P y χ pt u first step w p j) r.val ⦄ := by
  have W := h.setting.linking.words
  have L := h.setting.linking.link
  have big := h.steps W
  have um := umax W
  have rv := run_val
  have cnt : (numbersAt P first).count.val ≤ 2 ^ 20 := (numbersOk L h.lt).2.1
  have wl : wordsN P first ≤ 2 ^ 20 := by unfold wordsN; omega
  unfold link.State.add_shared_loop1
  refine index_loop _ (fun l (z : Slice (alloc.vec.Vec link.Last) × small.Small × link.powers.Chain × alloc.vec.Vec (Array k.K 64#usize) ×
      alloc.vec.Vec (Array k.K 64#usize)) => z.2.1 = e ∧ z.2.2.1 = c ∧ z.2.2.2.1.val.length = c.exponents.val.length ∧
      z.2.2.2.2.val.length = min (wordsN P first) 64 ∧ Active P u A base (fun p j => T p j + ∑ w ∈ range (min (wordsN P first) (64 * l)),
        ∑ step ∈ range (users.val.length * bitsN P first), uterm P y χ pt u first step w p j) z.1.val)
    _ _ _ _ (by simp) ⟨rfl, rfl, hl, hb, h0.congr (by simp)⟩ ?_ ?_
  · rintro run it it' ⟨v, e', c', r, b⟩ hi e1 ⟨rfl, rfl, l1, l2, f⟩
    dsimp only at l1 l2 f hc he hl ⊢
    simp only [link.State.add_shared_loop1.body, e1, bind_tc_ok]
    step as ⟨lo, hlo⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    rw [rv] at hlo h3
    have hh : (if i4 < link.RUN then (do let i5 ← link.RUN * run; n - i5) else ok link.RUN) ⦃ r => r.val = min (n.val - lo.val) 64 ⦄ := by
      split
      · step as ⟨i5, h5⟩
        step as ⟨i6, h6⟩
        scalar_tac
      · exact (spec_ok _).2 (by scalar_tac)
    refine spec_bind hh fun here hhere => ?_
    step with cell_spec w.bases kept (by rw [hw.bases.1]; omega) as ⟨v3, hv3⟩
    step as ⟨b0, hb0⟩
    refine spec_bind (run_bases W L h.lt hk hw kept lo here h1 h2 b (by omega) (by omega) (by omega) hv3 hb0) fun b1 ⟨l3, hb1⟩ => ?_
    have hb' : (alloc.vec.Vec.len (numbersAt P first).bits).val = bitsN P first := by simp
    have ex : min (wordsN P first) (64 * (run.val + 1)) = min (wordsN P first) (64 * run.val) + here.val := by omega
    have ex' : min (wordsN P first) (64 * run.val) = lo.val := by omega
    cases rooted with
    | true =>
      simp only [if_true, bind_tc_ok]
      step with flip_rows b1 here (by omega) as ⟨b2, l4, hb2, _⟩
      step as ⟨i6, h6⟩
      have h6 : i6.val = users.val.length * bitsN P first := by simpa using h6
      step with rooted_steps (y := y) (χ := χ) h _ he i6 n lo here b2 v f h6.le hn (by omega) (by omega) (fun _ => ⟨(hr rfl).1, (hr rfl).2,
        fun w hw a ha c => by rw [hb2 w hw a ha, hb1 w hw a ha c]⟩) as ⟨v1, e2, he2, f1⟩
      subst he2
      step with chained_words (y := y) (χ := χ) (here := 0) h _ he lo n lo _ hc r b2 v1 f1 hn rfl (by omega) (by omega) l1 (by simp)
        as ⟨v2, e3, c3, r3, he3, hc3, l5, f2⟩
      refine ⟨_, rfl, he3, hc3, l5, by dsimp only; omega, f2.congr fun p j => ?_⟩
      rw [ex, sum_range_add, ex', h6, sum_comm (s := range (users.val.length * bitsN P first)), range_zero, sum_empty, add_zero, add_assoc]
    | false =>
      simp only [Bool.false_eq_true, if_false, bind_tc_ok]
      step with flip_rows b1 0#usize (by simp) as ⟨b2, l4, _, hb2⟩
      step with rooted_steps (y := y) (χ := χ) h _ he 0#usize n lo here b2 v f (by simp) hn (by omega) (by omega) (by simp)
        as ⟨v1, e2, he2, f1⟩
      subst he2
      step as ⟨i7, h7⟩
      step with chained_words (y := y) (χ := χ) h _ he i7 n lo _ hc r b2 v1 f1 hn h7 (by omega) (by omega) l1
        (fun w hw a ha c => by rw [← hb1 w hw a ha c, SeedEngine.cell, hb2 w (by simp), SeedEngine.cell])
        as ⟨v2, e3, c3, r3, he3, hc3, l5, f2⟩
      refine ⟨_, rfl, he3, hc3, l5, by dsimp only; omega, f2.congr fun p j => ?_⟩
      rw [ex, sum_range_add, ex', range_zero, sum_empty, add_zero, add_assoc]
  · rintro it it' ⟨v, e', c', r, b⟩ e1 ⟨rfl, rfl, l1, l2, f⟩
    simp only [link.State.add_shared_loop1.body, e1, bind_tc_ok]
    rw [show min (wordsN P first) (64 * stop.val) = wordsN P first by omega] at f
    exact (spec_ok _).2 ⟨_, rfl, f⟩

/-- All steps and words add the vectors like first. -/
theorem sum_uterm (L : LinkOk P) (hf : first < P.numbers.val.length) {p : ℕ} (hp : p < (dealers P).length) (j : ℕ) :
    ∑ w ∈ range (wordsN P first), ∑ step ∈ range ((usersTo P first (dealers P).length).length * bitsN P first),
      uterm P y χ pt u first step w p j =
    ∑ l ∈ range (lenAt P p) with Alike P first (numOf P (p, l)), block P y χ pt (u p) (dealerAt P p) l j := by
  rw [← sum_users (fun a => block P y χ pt (u a.1) (dealerAt P a.1) a.2 j) hp, sum_comm, sum_mul_range, ← List.ofFn_getElem_eq_map,
    List.sum_ofFn, sum_range]
  refine sum_congr rfl fun a _ => ?_
  obtain ⟨h1, h2, h3⟩ := mem_usersTo.1 (List.getElem_mem a.isLt)
  have e (i : ℕ) (hi : i < bitsN P first) : userAt P first (a.val * bitsN P first + i) = (usersTo P first (dealers P).length)[a.val] ∧
      (a.val * bitsN P first + i) % bitsN P first = i := by
    refine ⟨?_, by rw [Nat.mul_add_mod_of_lt hi]⟩
    rw [userAt, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
    exact getElem!_pos (usersTo P first (dealers P).length) _ a.isLt
  rw [block, ← h3.bits, ← h3.words L hf (numAt_lt (dealerOk L h1) h2), ← ite_sum_zero_aux]
  refine sum_congr rfl fun i hi => ?_
  rw [← ite_sum_zero_aux]
  refine sum_congr rfl fun w _ => ?_
  rw [uterm, (e i (mem_range.1 hi)).1, (e i (mem_range.1 hi)).2]

theorem cloneRow (a : Array k.K 64#usize) : (core.clone.CloneArray 64#usize k.K.Insts.CoreCloneClone).clone a = ok a := by
  obtain ⟨a', e, h⟩ := spec_imp_exists (core.array.CloneArray.clone_spec k.K.Insts.CoreCloneClone a fun _ _ => cloneK _)
  rw [← h] at e; exact e
/-- Dealer p has a vector like first. -/
def Uses (P : Plan) (first p : ℕ) : Prop := ∃ a ∈ usersTo P first (dealers P).length, a.1 = p
theorem add_shared_spec (h : Setting P s x pt u) {st g w} (hk : Known P st y) (hw : Expanded P y g χ w) (f : Usize)
    (hf : f.val < P.numbers.val.length) (points : Slice (alloc.vec.Vec k.K)) (hl : points.val.length = (dealers P).length)
    (hu : ∀ p < (dealers P).length, elsK (points.val[p]!).val = u p) (sums : Slice (alloc.vec.Vec link.Last)) (done : Slice Bool)
    (hs : sums.val.length = (dealers P).length) (hd : done.val.length = P.numbers.val.length) (ho : Open P u f.val T sums.val) :
    link.State.add_shared st P f w s points sums done ⦃ sums' done' => Active P u (Uses P f.val) sums.val
      (fun p j => T p j + ∑ l ∈ range (lenAt P p) with Alike P f.val (numOf P (p, l)), block P y χ pt (u p) (dealerAt P p) l j) sums'.val ∧
      done'.val.length = P.numbers.val.length ∧ ∀ n < P.numbers.val.length,
        (done'.val[n]! = true ↔ done.val[n]! = true ∨ ∃ a ∈ usersTo P f.val (dealers P).length, numOf P a = n) ⦄ := by
  have W := h.linking.words
  have L := h.linking.link
  have rv := run_val
  unfold link.State.add_shared
  step with link_spec L as ⟨l, hl1, _⟩
  step with numbers_at f hf as ⟨n, hn⟩
  subst hn
  step with small_spec P.terms h.linking.framed.terms as ⟨e, he⟩
  step with plain_spec as ⟨o, ho1, _⟩
  step with users_spec h w hw.bases.1 points hl hu hl1 e he ho (done₀ := done.val) (sums := sums) (done := done)
    (users := alloc.vec.Vec.new _) (kept := f) (rooted := o.isSome)
    ⟨rfl, ⟨hs, fun p _ => ⟨by simp, fun _ => rfl⟩⟩, ⟨hd, by simp⟩, ⟨hf, .refl _⟩, fun c => ⟨by
      rw [weightsN, ← ho1]; simpa using c, by simp⟩⟩ as ⟨w', sums1, done1, users, kept, rooted, hw', F⟩
  subst hw'
  step with weights_of_spec as ⟨v, hv⟩
  step with Ladder.newChain_spec W as ⟨c, hc⟩
  rw [deref_val, hv] at hc
  step with words_spec' as ⟨n, hn⟩
  step with Ladder.roomChain_spec as ⟨rows, hrows, _⟩
  have hh : (if n < link.RUN then ok n else ok link.RUN : Result Usize) ⦃ r => r.val = min n.val 64 ⦄ := by
    split <;> exact (spec_ok _).2 (by scalar_tac)
  refine spec_bind hh fun n1 hn1 => ?_
  step with fromElem_spec _ _ (cloneRow _) n1 as ⟨bases, hb⟩
  step as ⟨stop, hstop⟩
  have pass : Pass P s x pt u f.val users (Uses P f.val) := ⟨h, hf, F.users, fun a ha => ⟨a, ha, rfl⟩⟩
  step with runs_spec (y := y) (χ := χ) pass hk hw e he kept stop n rooted F.kept.1 F.kept.2 F.rooted c hc rows bases sums1 F.sums hn
    (by rw [hstop, rv, hn]; rfl) (by simp [hb, hn1, hn]) hrows as ⟨r, hr⟩
  refine ⟨⟨hr.1, fun p hp => ?_⟩, F.done⟩
  have := hr.2 p hp
  simp only [pass.length, sum_uterm L hf hp] at this
  exact this

end Refine.SeedEngine.Batch.Proof.Link
