import Refine.SeedEngine.Proof.Link.LeavesPut
import Refine.SeedEngine.Proof.Link.Bases
/-! # The leaves of a dealer -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
variable {P : Plan} {s : store.Store} {x : Mem} {d : Dealer} {y : Linked} {χ : ℕ → Expo}

/-- Leaf number n. -/
def leafAt (P : Plan) (y : Linked) (χ : ℕ → Expo) (x : Mem) (d : Dealer) (n : ℕ) : K :=
  ((leafCells P y χ d).map fun c => leaf gen c.2.2 ((x.values c.1).ks.getD c.2.1 0)).getD n 1
theorem filled_eq (h : LinkOk P) (hd : DealerOk P d) : filled (leafWords P d) (leafAt P y χ x d) = leaves P y χ x d := by
  funext b
  rw [filled, leaves, leafAt]
  split_ifs with c
  · rfl
  · rw [List.getD_eq_default _ _ (by rw [List.length_map, cells_length h hd]; omega)]
theorem leafAt_of {n w i η} (e : (leafCells P y χ d)[n]? = some (w, i, η)) :
    leafAt P y χ x d n = 1 + (x.values w).ks.getD i 0 * (gen ^ η.val + 1) := by
  rw [leafAt, List.getD_eq_getElem?_getD, List.getElem?_map, e]; rfl
/-- A lane of put_leaves is the leaf, if the factor is right wherever the wire has a lane. -/
theorem lane_leaf {l : List U64} {c w a : ℕ} {b : U64} {β F G : K} (ha : a < 64) (hb : b = l[w]!) (h0 : ∀ i, c ≤ i → bit l i = false)
    (hβ : β = bitK (bit l (64 * w + a))) (hF : 64 * w + a < c → F = G) : 1 + bitK (b.val.testBit a) * F = 1 + β * G := by
  have e : bit l (64 * w + a) = b.val.testBit a := by
    rw [bit_eq, show (64 * w + a) / 64 = w by omega, show (64 * w + a) % 64 = a by omega, hb]
  rw [hβ, ← e]
  by_cases k : 64 * w + a < c
  · rw [hF k]
  · rw [h0 _ (by omega), bitK_false, zero_mul, zero_mul]

variable {S : Type} {sink : link.tree.Sink S} {I : Finset ℕ → S → Prop}

theorem wires_pour (h : Linking P s x) (hd : DealerOk P d) (hs : Eats sink I (leafWords P d) (leafAt P y χ x d))
    (t : ∀ a ∈ leafWires P d, (x.values a).There) (starts : alloc.vec.Vec Usize) (l words word : Usize) (z : S) (row : Array k.K 64#usize)
    (chain : link.powers.Chain) (rows : alloc.vec.Vec (Array k.K 64#usize)) (hl : l.val < d.numbers.val.length)
    (h1 : l.val < starts.val.length) (h2 : (starts.val[l.val]!).val = startAt P d l.val) (h3 : words.val = wordsN P (numAt d l.val))
    (h4 : word.val < words.val) (hc : Reaches chain (nats ((numbersAt P (numAt d l.val)).bits.val.map (·.2))))
    (hr : rows.val.length = chain.exponents.val.length)
    (hrows : ∀ i < rows.val.length, ∀ a < 64, 64 * word.val + a < (numbersAt P (numAt d l.val)).count.val →
      SeedEngine.cell rows.val i a = (gen ^ (etaBase P y χ (numAt d l.val) (64 * word.val + a)).val) ^ (nats chain.exponents.val)[i]! + 1)
    (hz : Got I (Seen (startAt P d l.val) (bitsN P (numAt d l.val)) words.val word.val 0) z) :
    link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0_loop0_loop0 sink
      ⟨0#usize, alloc.vec.Vec.len (numbersAt P (numAt d l.val)).bits⟩ s z starts row l (numbersAt P (numAt d l.val)).bits chain words rows word
      ⦃ z' _ c => c = chain ∧ Got I (Seen (startAt P d l.val) (bitsN P (numAt d l.val)) words.val (word.val + 1) 0) z' ⦄ := by
  unfold link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0_loop0_loop0
  have W := h.words
  have hn := numAt_lt hd hl
  have um := umax W
  obtain ⟨-, -, -, -, -, big⟩ := depth_facts h.link hd
  have lw := eleven_le h.link hd
  generalize hN : numAt d l.val = N at *
  refine index_loop _ (fun i (r : S × Array k.K 64#usize) => Got I (Seen (startAt P d l.val) (bitsN P N) words.val word.val i) r.1)
    _ _ _ _ (by simp) hz ?_ ?_
  · rintro i it it' ⟨z, row⟩ hi e hz
    have hi : i.val < bitsN P N := by simpa using hi
    have lt := word_lt (P := P) (w := word.val) hl (hN ▸ hi) (by rw [hN]; omega)
    have le : startAt P d (l.val + 1) ≤ endN P d := startAt_mono hl
    have cellAt := fun a (ha : a < 64) => leafAt_of (x := x)
      (cell_number (y := y) (χ := χ) (w := word.val) h.link hd hl (hN ▸ hi) (by rw [hN]; omega) ha)
    rw [hN, ← h3] at lt cellAt
    have hw := hc.rows i.val (by simpa using hi)
    have wt : (nats ((numbersAt P N).bits.val.map (·.2)))[i.val]! = weightN P N i.val := by
      simp [nats, weightN, hi]
    rw [wt] at hw
    simp only [link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0_loop0_loop0.body, e, bind_tc_ok]
    step with cell_spec chain.rows i (by rw [hc.length]; simpa using hi) as ⟨o, ho⟩
    rw [← ho] at hw
    refine spec_bind (show spec _ (fun r : Array k.K 64#usize => ∀ a < 64,
      elK r.val[a]! = leafAt P y χ x d (64 * (startAt P d l.val + i.val * words.val + word.val) + a)) from ?_) fun r hr' => ?_
    · cases o with
      | none =>
        refine (spec_ok _).2 fun a ha => ?_
        rw [cellAt a ha, hw, Nat.cast_zero, zero_mul, pw_zero, CharTwo.add_self_eq_zero, mul_zero, add_zero, Array.repeat_val,
          getElem!_pos _ _ (by simpa using ha), List.getElem_replicate, elK_one]
      | some j =>
        obtain ⟨-, j1, j2⟩ := hw
        dsimp only
        step with cell_spec rows j (by omega) as ⟨f, hf⟩
        step with cell_spec (numbersAt P N).bits i hi as ⟨w, wt, hw⟩
        have ew : w.val = wireN P N i.val := by rw [wireN, ← hw]
        have is := wireN_is h.link hn hi
        step with value_bits h.stands w (ew ▸ is) (t _ (List.mem_append_left _ (ew ▸ hN ▸ wireN_mem hl (hN ▸ hi)))) as ⟨v, v1, v2, v3⟩
        step as ⟨ws, hws⟩
        step with Residue.slice_at_spec ws word (by rw [hws, v1]; unfold wordsN at h3; omega) as ⟨b, hb⟩
        refine spec_mono (put_leaves_spec W row f b) fun r hr a ha => ?_
        rw [hr a ha, cellAt a ha, ← ew]
        refine lane_leaf ha (hws ▸ hb) v2 (v3 _) fun c => ?_
        rw [pw_mul, ← j2, ← hrows j.val (by omega) a ha c, SeedEngine.cell, hf]
    · step with cell_spec starts l h1 as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨c, hc⟩
      step as ⟨p, hp⟩
      have ep : p.val = startAt P d l.val + i.val * words.val + word.val := by rw [hp, hc, hb, ha, h2]
      step with Got.word (p' := Seen (startAt P d l.val) (bitsN P N) words.val word.val (i.val + 1)) hs hz p r (by omega)
        (ep ▸ seen_new h4) (ep ▸ hr') (ep ▸ seen_step hi h4) as ⟨z', hz'⟩
      exact ⟨_, rfl, hz'⟩
  · rintro it it' ⟨z, row⟩ e hz
    simp only [link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hz.congr (seen_next _ _ _ _)⟩

theorem words_pour (h : Linking P s x) (hd : DealerOk P d) (hs : Eats sink I (leafWords P d) (leafAt P y χ x d))
    (t : ∀ a ∈ leafWires P d, (x.values a).There) (bases : alloc.vec.Vec (alloc.vec.Vec (Array k.K 64#usize)))
    (starts : alloc.vec.Vec Usize) (l words : Usize) (z : S) (row : Array k.K 64#usize)
    (chain : link.powers.Chain) (rows : alloc.vec.Vec (Array k.K 64#usize)) (hl : l.val < d.numbers.val.length)
    (h1 : l.val < starts.val.length) (h2 : (starts.val[l.val]!).val = startAt P d l.val) (h3 : words.val = wordsN P (numAt d l.val))
    (hc : Reaches chain (nats ((numbersAt P (numAt d l.val)).bits.val.map (·.2)))) (hr : rows.val.length = chain.exponents.val.length)
    (lb : bases.val.length = P.numbers.val.length)
    (hb : Rows (bases.val[numAt d l.val]!).val (numbersAt P (numAt d l.val)).count.val fun i => gen ^ (etaBase P y χ (numAt d l.val) i).val)
    (hz : Got I (· < startAt P d l.val) z) :
    link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0_loop0 sink ⟨0#usize, words⟩ bases s z d.numbers starts row l
      (numbersAt P (numAt d l.val)).bits chain words rows ⦃ z' _ => Got I (· < startAt P d (l.val + 1)) z' ⦄ := by
  unfold link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0_loop0
  have hn := numAt_lt hd hl
  refine index_loop _ (fun w (r : S × Array k.K 64#usize × link.powers.Chain × alloc.vec.Vec (Array k.K 64#usize)) =>
    r.2.2.1 = chain ∧ r.2.2.2.val.length = chain.exponents.val.length ∧
      Got I (Seen (startAt P d l.val) (bitsN P (numAt d l.val)) words.val w 0) r.1)
    _ _ _ _ (by simp) ⟨rfl, hr, hz.congr (seen_zero _ _ _)⟩ ?_ ?_
  · rintro w it it' ⟨z, row, c, rows⟩ hw e ⟨rfl, hr, hz⟩
    dsimp only at hr hz hc
    have cnt := hc.count
    simp only [link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0_loop0.body, e, bind_tc_ok]
    step with numAt_at l hl as ⟨n, en⟩
    step with cell_spec bases n (by omega) as ⟨v, hv⟩
    rw [en] at hv
    rw [← hv] at hb
    step with cell_spec v w (by rw [hb.1]; unfold wordsN at h3; omega) as ⟨a, ha⟩
    step as ⟨_, back, _, hback⟩
    subst hback
    simp only [alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok, uncurry_apply_pair]
    have ev : (rows.set 0#usize a).slice.val = rows.val.set 0 a := alloc.vec.Vec.set_val_eq rows 0#usize a
    step with Ladder.runChain_spec hc (rows.set 0#usize a).slice (by rw [ev, List.length_set, hr]) as ⟨r, r1, r2⟩
    rw [ev] at r1 r2
    have r0 : r.val.length = c.exponents.val.length := by rw [r1, List.length_set, hr]
    step with wires_pour h hd hs t starts l words w z row c ⟨r⟩ hl h1 h2 h3 hw hc r0 (fun i hi j hj lt => by
      have := hb.2 _ lt
      rw [show (64 * w.val + j) / 64 = w.val by omega, show (64 * w.val + j) % 64 = j by omega] at this
      beta_reduce at this
      rw [vec_mk_val, r2 i hi j hj, ← this, SeedEngine.cell, SeedEngine.cell, ← ha]
      congr 4
      simp_lists) hz as ⟨z', row', c', e1, e2⟩
    exact ⟨_, rfl, e1, r0, e2⟩
  · rintro it it' ⟨z, row, c, rows⟩ e ⟨-, -, hz⟩
    simp only [link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hz.congr fun v => ?_⟩
    rw [startAt_succ hl, ← h3]
    exact seen_end _ _ _ _

theorem numbers_pour (h : Linking P s x) (hd : DealerOk P d) (hs : Eats sink I (leafWords P d) (leafAt P y χ x d))
    (t : ∀ a ∈ leafWires P d, (x.values a).There) (bases : alloc.vec.Vec (alloc.vec.Vec (Array k.K 64#usize)))
    (starts : alloc.vec.Vec Usize) (z : S) (row : Array k.K 64#usize) (h1 : d.numbers.val.length ≤ starts.val.length)
    (h2 : ∀ l ≤ d.numbers.val.length, (starts.val[l]!).val = startAt P d l) (lb : bases.val.length = P.numbers.val.length)
    (hb : ∀ l < d.numbers.val.length, Rows (bases.val[numAt d l]!).val (numbersAt P (numAt d l)).count.val
      fun i => gen ^ (etaBase P y χ (numAt d l) i).val) (hz : I ∅ z) :
    link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0 sink ⟨0#usize, alloc.vec.Vec.len d.numbers⟩ bases P s z d.numbers starts row
      ⦃ z' _ => Got I (· < endN P d) z' ⦄ := by
  unfold link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0
  refine index_loop _ (fun l (r : S × Array k.K 64#usize) => Got I (· < startAt P d l) r.1) _ _ _ _ (by simp)
    ⟨∅, hz, by simp [startAt]⟩ ?_ ?_
  · rintro l it it' ⟨z, row⟩ hl e hz
    have hl : l.val < d.numbers.val.length := by simpa using hl
    have hn := numAt_lt hd hl
    simp only [link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0.body, e, bind_tc_ok]
    step with numAt_at l hl as ⟨n, en⟩
    step with numbers_at (P := P) n (by omega) as ⟨N, hN⟩
    rw [en] at hN
    subst hN
    step with weights_of_spec as ⟨v, hv⟩
    step with Ladder.newChain_spec h.words as ⟨c, hc⟩
    rw [deref_val, hv] at hc
    step with core.num.Usize.div_ceil_spec _ _ (by rw [lanes_val]; omega) as ⟨words, hw⟩
    step with Ladder.roomChain_spec as ⟨rows, hr, _⟩
    step with words_pour h hd hs t bases starts l words z row c rows hl (by omega) (h2 _ hl.le) (by rw [hw, lanes_val]; rfl) hc hr lb
      (hb _ hl) hz as ⟨z', row', e1⟩
    exact ⟨_, rfl, e1⟩
  · rintro it it' ⟨z, row⟩ e hz
    simp only [link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hz⟩

/-- The words of an added wire. -/
theorem added_pour (W : Words64) {n T} (hs : Eats sink I n T) (v starts : alloc.vec.Vec Usize) (j : Usize) (bits : Slice U64)
    (factors : alloc.vec.Vec (Array k.K 64#usize)) (z : S) (row : Array k.K 64#usize) {a : ℕ} (h1 : v.val.length + j.val < starts.val.length)
    (h2 : (starts.val[v.val.length + j.val]!).val = a) (h3 : a + bits.val.length ≤ n) (h4 : n ≤ 2 ^ 42) (h5 : bits.val.length ≤ factors.val.length)
    (hT : ∀ w < bits.val.length, ∀ i < 64, 1 + bitK ((bits.val[w]!).val.testBit i) * SeedEngine.cell factors.val w i = T (64 * (a + w) + i))
    (hz : Got I (· < a) z) : link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop1_loop0 sink ⟨0#usize, Slice.len bits⟩ z v starts row j bits factors
      ⦃ z' _ => Got I (· < a + bits.val.length) z' ⦄ := by
  unfold link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop1_loop0
  have um := umax W
  have := starts.property
  refine index_loop _ (fun w (r : S × Array k.K 64#usize) => Got I (· < a + w) r.1) _ _ _ _ (by simp) hz ?_ ?_
  · rintro w it it' ⟨z, row⟩ hw e hz
    have hw : w.val < bits.val.length := by simpa using hw
    simp only [link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop1_loop0.body, e, bind_tc_ok]
    step with cell_spec factors w (by omega) as ⟨f, hf⟩
    step with Residue.slice_at_spec bits w hw as ⟨b, hb⟩
    step with put_leaves_spec W as ⟨r, hr⟩
    step as ⟨i, hi⟩
    have hi : i.val = v.val.length + j.val := by simpa using hi
    step with cell_spec starts i (by omega) as ⟨c, hc⟩
    rw [hi] at hc
    step as ⟨p, hp⟩
    have ep : p.val = a + w.val := by rw [hp, hc, h2]
    step with Got.word (p' := (· < a + (w.val + 1))) hs hz p r (by omega) (by omega)
      (fun i hi => by rw [hr i hi, ep, ← hT _ hw i hi, hb, hf, SeedEngine.cell]) (fun u => by omega) as ⟨z', hz'⟩
    exact ⟨_, rfl, hz'⟩
  · rintro it it' ⟨z, row⟩ e hz
    simp only [link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hz⟩

theorem rows_lane {v : List (Array k.K 64#usize)} {n w a : ℕ} {f : ℕ → K} (h : Rows v n f) (ha : a < 64) (c : 64 * w + a < n) :
    SeedEngine.cell v w a = f (64 * w + a) := by
  have := h.2 _ c
  rwa [show (64 * w + a) / 64 = w by omega, show (64 * w + a) % 64 = a by omega] at this

theorem more_pour (h : Linking P s x) (hd : DealerOk P d) (hs : Eats sink I (leafWords P d) (leafAt P y χ x d))
    (t : ∀ a ∈ leafWires P d, (x.values a).There) {g w} (hw : Expanded P y g χ w) (starts : alloc.vec.Vec Usize) (z : S)
    (row : Array k.K 64#usize) (more : alloc.vec.Vec (Wire × Usize × Usize))
    (h1 : starts.val.length = d.numbers.val.length + 2 * d.sums.val.length + 1)
    (h2 : ∀ j ≤ 2 * d.sums.val.length, (starts.val[d.numbers.val.length + j]!).val = moreAt P d j) (lm : more.val.length = 2 * d.sums.val.length)
    (hm : ∀ j < 2 * d.sums.val.length, (more.val[j]!).1.val = moreWire d j ∧ (more.val[j]!).2.1 = (sumsAt d (j / 2)).modulus ∧
      (more.val[j]!).2.2.val = j % 2) (hz : Got I (· < endN P d) z) :
    link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop1 sink ⟨0#usize, alloc.vec.Vec.len more⟩ w.fixed s z d.numbers starts row more ⦃ I (range (leafWords P d)) ⦄ := by
  unfold link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop1
  obtain ⟨-, -, -, -, -, big⟩ := depth_facts h.link hd
  have lw := leafWords_eq h.link hd
  refine index_loop _ (fun j (r : S × Array k.K 64#usize) => Got I (· < moreAt P d j) r.1) _ _ _ _ (by simp) hz ?_ ?_
  · rintro j it it' ⟨z, row⟩ hj e hz
    have hj : j.val < 2 * d.sums.val.length := by simpa [lm] using hj
    obtain ⟨m1, m2, m3⟩ := hm _ hj
    have up := moreAt_succ (P := P) (d := d) j.val
    have le := moreAt_mono (P := P) (d := d) (show j.val + 1 ≤ _ from hj)
    have ec : more.index_usize j = ok more.val[j.val]! := by
      obtain ⟨_, e, rfl⟩ := spec_imp_exists (cell_spec more j (by omega))
      rwa [← alloc.vec.Vec.index_slice_index]
    generalize more.val[j.val]! = cj at ec m1 m2 m3
    obtain ⟨u, m, i⟩ := cj
    dsimp only at m1 m2 m3
    simp only [link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, ec, uncurry_apply_pair]
    step with value_bits h.stands u (m1 ▸ (more_is hd hj).1) (m1 ▸ t _ (more_mem hj)) as ⟨v, v1, v2, v3⟩
    step as ⟨ws, hws⟩
    rw [← hws] at v1 v2 v3
    refine spec_bind (fixed_at h.link hd hw hj m2 m3) fun a ha => spec_bind ha fun f hf => ?_
    step with added_pour h.words hs d.numbers starts j ws f z row (a := moreAt P d j.val) (by omega) (h2 _ hj.le) (by omega) big
      (by rw [v1, hf.1]) (fun k hk i hi => by
        rw [show 64 * (moreAt P d j.val + k) + i = 64 * moreAt P d j.val + (64 * k + i) by ring, leafAt_of (cell_more h.link hd hj (by omega))]
        exact lane_leaf hi rfl v2 (m1 ▸ v3 _) (rows_lane hf hi)) hz as ⟨z', row', e1⟩
    exact ⟨_, rfl, by rwa [up, ← v1]⟩
  · rintro it it' ⟨z, row⟩ e hz
    simp only [link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, Got.all (by simpa [lm, lw] using hz)⟩

theorem pours_spec (h : Linking P s x) {g w} (hw : Expanded P y g χ w) (hp : w.dealer.val < (dealers P).length)
    (e : d = dealerAt P w.dealer.val) (t : ∀ a ∈ leafWires P d, (x.values a).There)
    (hb : ∀ l < d.numbers.val.length, Rows (w.bases.val[numAt d l]!).val (numbersAt P (numAt d l)).count.val
      fun i => gen ^ (etaBase P y χ (numAt d l) i).val) :
    Pours link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore w P s (leafWords P d) (leafAt P y χ x d) := by
  have hd : DealerOk P d := e ▸ dealerOk h.link hp
  have um := umax h.words
  have := hd.numbers.2.1
  have := cap_eq
  have ls := sums_length hd
  refine ⟨?_, fun S sink I z hz hs => ?_⟩
  · show link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.words w P ⦃ _ ⦄
    unfold link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.words
    step with link_spec h.link as ⟨l, hl, _⟩
    step with dealer_at hl w.dealer hp as ⟨d', hd'⟩
    obtain rfl : d' = d := hd'.trans e.symm
    step with starts_spec h.words h.link hd as ⟨v, v1, v2, v3⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have eb : b.val = d'.numbers.val.length + 2 * d'.sums.val.length := by scalar_tac
    refine spec_mono (cell_spec v b (by omega)) fun r hr => ?_
    rw [hr, eb, v3 _ le_rfl, leafWords_eq h.link hd]
  · show link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour sink w P s z ⦃ _ ⦄
    unfold link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour
    step with link_spec h.link as ⟨l, hl, _⟩
    step with dealer_at hl w.dealer hp as ⟨d', hd'⟩
    obtain rfl : d' = d := hd'.trans e.symm
    step with starts_spec h.words h.link hd as ⟨v, v1, v2, v3⟩
    step with numbers_pour h hd hs t w.bases v z _ (by omega) v2 hw.bases.1 hb hz as ⟨z', row, e1⟩
    step with added_spec d' ls as ⟨more, lm, hm⟩
    exact more_pour h hd hs t hw v z' row more v1 v3 lm hm e1

end Refine.SeedEngine.Batch.Proof.Link
