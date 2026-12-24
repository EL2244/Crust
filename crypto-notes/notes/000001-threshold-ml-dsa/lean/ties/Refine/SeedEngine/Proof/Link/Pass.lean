import Refine.SeedEngine.Proof.Link.Users
/-! # One pass over the vectors that share their factors -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
variable {P : Plan} {s : store.Store} {x : Mem} {pt : ℕ → Vec} {u : ℕ → List K} {first : ℕ} {y : Linked} {χ : ℕ → Expo}
  {users : alloc.vec.Vec (Usize × Usize × Usize)} {A : ℕ → Prop} {base : List (alloc.vec.Vec link.Last)} {T : ℕ → ℕ → K}

theorem flip_row (rows : alloc.vec.Vec (Array k.K 64#usize)) (i : Usize) (hi : i.val < rows.val.length) :
    link.State.add_shared_loop1_loop0_loop0 ⟨0#usize, link.powers.LANES⟩ rows i ⦃ r => r.val.length = rows.val.length ∧
      (∀ j, j ≠ i.val → r.val[j]! = rows.val[j]!) ∧ ∀ a < 64, SeedEngine.cell r.val i.val a = SeedEngine.cell rows.val i.val a + 1 ⦄ := by
  unfold link.State.add_shared_loop1_loop0_loop0
  have la := lanes_val
  refine index_loop _ (fun l (r : alloc.vec.Vec (Array k.K 64#usize)) => r.val.length = rows.val.length ∧
    (∀ j, j ≠ i.val → r.val[j]! = rows.val[j]!) ∧ (∀ a < l, SeedEngine.cell r.val i.val a = SeedEngine.cell rows.val i.val a + 1) ∧
    ∀ a, l ≤ a → SeedEngine.cell r.val i.val a = SeedEngine.cell rows.val i.val a) _ _ _ _ (by simp)
    ⟨rfl, fun _ _ => rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro l it it' r hl e ⟨h1, h2, h3, h4⟩
    rw [la] at hl
    simp only [link.State.add_shared_loop1_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨a2, back, ha2, hback⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨x2, back1, hx2, hback1⟩
    step as ⟨x3, hx3⟩
    subst hback hback1
    have e1 : r.val[i.val]! = a2 := by rw [ha2]; simp_lists
    have e2 : a2.val[l.val]! = x2 := by rw [hx2]; simp_lists
    have e3 : x = x2 := by rw [hx, hx2]
    have fl : elK x3 = elK x2 + 1 := by
      rw [hx3]; refine Ladder.elK_flip _ _ ?_
      rw [hz, ← e3, UScalar.val_xor, hy]; simp
    have got : (r.set i (a2.set l x3)).val[i.val]! = a2.set l x3 := by simp_lists
    refine ⟨_, rfl, by simp [h1], fun j hj => ?_, fun b hb => ?_, fun b hb => ?_⟩
    · rw [← h2 j hj]; simp_lists
    · rw [SeedEngine.cell, got]
      by_cases c : b = l.val
      · subst c
        rw [← h4 _ le_rfl, SeedEngine.cell, e1, e2, ← fl]; simp_lists
      · rw [← h3 b (by omega), SeedEngine.cell, e1]; simp_lists
    · rw [SeedEngine.cell, got, ← h4 b (by omega), SeedEngine.cell, e1]; simp_lists
  · rintro it it' r e ⟨h1, h2, h3, -⟩
    simp only [link.State.add_shared_loop1_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, fun a ha => h3 a (by omega)⟩
theorem flip_rows (rows : alloc.vec.Vec (Array k.K 64#usize)) (n : Usize) (hn : n.val ≤ rows.val.length) :
    link.State.add_shared_loop1_loop0 ⟨0#usize, n⟩ rows ⦃ r => r.val.length = rows.val.length ∧
      (∀ i < n.val, ∀ a < 64, SeedEngine.cell r.val i a = SeedEngine.cell rows.val i a + 1) ∧ ∀ j, n.val ≤ j → r.val[j]! = rows.val[j]! ⦄ := by
  unfold link.State.add_shared_loop1_loop0
  refine index_loop _ (fun l (r : alloc.vec.Vec (Array k.K 64#usize)) => r.val.length = rows.val.length ∧
    (∀ i < l, ∀ a < 64, SeedEngine.cell r.val i a = SeedEngine.cell rows.val i a + 1) ∧ ∀ j, l ≤ j → r.val[j]! = rows.val[j]!) _ _ _ _
    (by simp) ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2, h3⟩
    simp only [link.State.add_shared_loop1_loop0.body, e, bind_tc_ok]
    step with flip_row r i (by omega) as ⟨s, s1, s2, s3⟩
    refine ⟨_, rfl, s1.trans h1, fun j hj a ha => ?_, fun j hj => (s2 j (by omega)).trans (h3 j (by omega))⟩
    by_cases c : j = i.val
    · subst c; rw [s3 a ha, SeedEngine.cell, h3 _ le_rfl, SeedEngine.cell]
    · rw [← h2 j (by omega) a ha, SeedEngine.cell, s2 j c, SeedEngine.cell]
  · rintro it it' r e h
    simp only [link.State.add_shared_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem add_root (W : Words64) {m slots k words : ℕ} {u : List K} {S L} (h : IsLast L m slots u k S) (hm : Degree m) (hk : k ≤ 256)
    (a slot place : Usize) (factors : Array seed_engine.k.K 64#usize) (planes : Slice U64) (w : Usize) (ha : a.val = m)
    (hs : slot.val < slots) (h6 : 6 ≤ u.length) (hp : place.val < 2 ^ (u.length - 6)) (hl : planes.val.length = m * words)
    (hw : w.val < words) : link.Last.add L (a, slot) place factors planes w ⦃ r => IsLast r m slots u k fun j =>
      S j + rootTerm k m words u planes.val slot.val place.val w.val (fun i => elK factors.val[i]!) j ⦄ :=
  add_spec W h hm hk a slot place factors planes w ha hs h6 hp hl hw
/-- The words of one wire under a root. -/
theorem rooted_words (W : Words64) {m slots k words : ℕ} {u : List K} {S L} (h : IsLast L m slots u k S) (e : small.Small) (he : IsSmall e m)
    (hk : k ≤ 256) (n lo place i here slot : Usize) (bases : alloc.vec.Vec (Array seed_engine.k.K 64#usize)) (planes : Slice U64)
    (hn : n.val = words) (hs : slot.val < slots) (h6 : 6 ≤ u.length) (h48 : u.length ≤ 48)
    (hp : place.val + i.val * words + words ≤ 2 ^ (u.length - 6)) (hl : planes.val.length = m * words) (hw : lo.val + here.val ≤ words)
    (hb : here.val ≤ bases.val.length) :
    link.State.add_shared_loop1_loop1_loop0 ⟨0#usize, here⟩ e n bases lo place i L planes slot ⦃ e' r => e' = e ∧ IsLast r m slots u k
      fun j => S j + ∑ w ∈ range here.val, rootTerm k m words u planes.val slot.val (place.val + i.val * words + (lo.val + w)) (lo.val + w)
        (SeedEngine.cell bases.val w) j ⦄ := by
  have um := umax W
  have big : 2 ^ (u.length - 6) ≤ 2 ^ 42 := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold link.State.add_shared_loop1_loop1_loop0
  refine index_loop _ (fun l r => IsLast r m slots u k fun j => S j + ∑ w ∈ range l, rootTerm k m words u planes.val slot.val
    (place.val + i.val * words + (lo.val + w)) (lo.val + w) (SeedEngine.cell bases.val w) j) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro w it it' r hi e' f
    simp only [link.State.add_shared_loop1_loop1_loop0.body, e', bind_tc_ok]
    subst hn
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step with cell_spec bases w (by omega) as ⟨a, ha⟩
    step as ⟨i5, h5⟩
    step with add_root W f he.1 hk e.m slot i4 a planes i5 he.2.1 hs h6 (by omega) hl (by omega) as ⟨r', hr'⟩
    refine ⟨_, rfl, ?_⟩
    rw [show i4.val = place.val + i.val * n.val + (lo.val + w.val) by omega, h5, ha] at hr'
    simp only [sum_range_succ, ← add_assoc (G := K)]
    exact hr'
  · rintro it it' r e' f
    simp only [link.State.add_shared_loop1_loop1_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, f⟩

/-- The code lists all users of first. -/
structure Pass (P : Plan) (s : store.Store) (x : Mem) (pt : ℕ → Vec) (u : ℕ → List K) (first : ℕ)
    (users : alloc.vec.Vec (Usize × Usize × Usize)) (A : ℕ → Prop) : Prop where
  setting : Setting P s x pt u
  lt : first < P.numbers.val.length
  users : users.val.map (fun a => (a.1.val, a.2.1.val, a.2.2.val)) = (usersTo P first (dealers P).length).map (entry P)
  active : ∀ a ∈ usersTo P first (dealers P).length, A a.1
/-- The user of a step. -/
def userAt (P : Plan) (first step : ℕ) : ℕ × ℕ := (usersTo P first (dealers P).length)[step / bitsN P first]!
/-- What a step adds for word w. -/
def uterm (P : Plan) (y : Linked) (χ : ℕ → Expo) (pt : ℕ → Vec) (u : ℕ → List K) (first step w p j : ℕ) : K :=
  if p = (userAt P first step).1 then wterm P y χ pt (u (userAt P first step).1) (dealerAt P (userAt P first step).1)
    (userAt P first step).2 (step % bitsN P first) w j else 0
theorem Pass.length (h : Pass P s x pt u first users A) : users.val.length = (usersTo P first (dealers P).length).length := by
  simpa using congrArg List.length h.users
theorem Pass.steps (W : Words64) (h : Pass P s x pt u first users A) : users.val.length * bitsN P first ≤ Usize.max := by
  have h1 := usersTo_le (P := P) (first := first) le_rfl
  have h2 := h.setting.linking.link.lengths.2.2.2
  have h3 : bitsN P first < cap := (numbersOk h.setting.linking.link h.lt).2.2.1
  rw [List.take_length, ← h.length] at h1
  rw [cap_eq] at h2 h3
  rw [umax W]
  nlinarith
/-- The reads that open a step. -/
theorem Pass.open (h : Pass P s x pt u first users A) (step : Usize) (hs : step.val < users.val.length * bitsN P first) {β : Type}
    {post : β → Prop} {f : Usize × Usize × Usize → Usize → Result β}
    (hf : ∀ p l place i : Usize, p.val = (userAt P first step.val).1 → l.val = numOf P (userAt P first step.val) →
      place.val = startAt P (dealerAt P p.val) (userAt P first step.val).2 → i.val = step.val % bitsN P first → i.val < bitsN P first →
      userAt P first step.val ∈ usersTo P first (dealers P).length → f (p, l, place) i ⦃ post ⦄) :
    (do let a ← step / alloc.vec.Vec.len (numbersAt P first).bits
        let t ← Proof.cell users a
        let i ← step % alloc.vec.Vec.len (numbersAt P first).bits
        f t i) ⦃ post ⦄ := by
  have hb : (alloc.vec.Vec.len (numbersAt P first).bits).val = bitsN P first := by simp
  have h0 : 0 < bitsN P first := Nat.pos_of_ne_zero fun c => by simp [c] at hs
  have h1 : step.val / bitsN P first < users.val.length := (Nat.div_lt_iff_lt_mul h0).2 hs
  step as ⟨a, ha⟩
  rw [hb] at ha
  step with cell_spec users a (by omega) as ⟨t, ht⟩
  step as ⟨i, hi⟩
  rw [hb] at hi
  have h2 := h.length ▸ h1
  have e := congrArg (·[step.val / bitsN P first]?) h.users
  simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq, entry,
    Prod.mk.injEq] at e
  have e' : userAt P first step.val = (usersTo P first (dealers P).length)[step.val / bitsN P first] :=
    getElem!_pos (usersTo P first (dealers P).length) _ h2
  rw [ha, getElem!_pos users.val _ h1] at ht
  rw [← e', ← ht] at e
  obtain ⟨p, l, place⟩ := t
  exact hf p l place i e.1 e.2.1 (e.1 ▸ e.2.2) hi (hi ▸ Nat.mod_lt _ h0) (e' ▸ List.getElem_mem _)
/-- The wire of a step, its planes and its slot. -/
theorem Pass.wire (h : Pass P s x pt u first users A) {a : ℕ × ℕ} (ha : a ∈ usersTo P first (dealers P).length) {i : ℕ}
    (hi : i < bitsN P first) : numOf P a < P.numbers.val.length ∧ i < bitsN P (numOf P a) ∧ wordsN P (numOf P a) = wordsN P first ∧
      IsWire P (wireN P (numOf P a) i) .Bit (numbersAt P first).count.val ∧ (pt (wireN P (numOf P a) i)).There ∧
      (node P (wireN P (numOf P a) i)).slot.val < P.terms.slots.val ∧
      startAt P (dealerAt P a.1) a.2 + i * wordsN P first + wordsN P first ≤ 2 ^ ((u a.1).length - 6) := by
  obtain ⟨h1, h2, h3⟩ := mem_usersTo.1 ha
  have L := h.setting.linking.link
  have hn := numAt_lt (dealerOk L h1) h2
  have hi' : i < bitsN P (numOf P a) := h3.bits ▸ hi
  have hw := wireN_is L hn hi'
  have e := (h3.words L h.lt hn).symm
  refine ⟨hn, hi', e, h3.count L h.lt hn ▸ hw, h.setting.there _ (dealerAt_mem h1) _ (List.mem_append_left _ (wireN_mem h2 hi')),
    (h.setting.linking.framed.nodes _ hw.1).2.2.2.1, ?_⟩
  have s1 := startAt_succ (P := P) h2
  have s2 : startAt P (dealerAt P a.1) (a.2 + 1) ≤ endN P (dealerAt P a.1) := startAt_mono h2
  have s3 := (h.setting.place h1).2.2.1
  have : (i + 1) * wordsN P first ≤ wordsN P (numOf P a) * bitsN P (numOf P a) := by
    rw [e, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hi'
  rw [Nat.succ_mul] at this
  unfold numOf at this
  omega
theorem bit_at (n : ℕ) (i : Usize) (hi : i.val < bitsN P n) :
    Proof.cell (numbersAt P n).bits i ⦃ a b => a.val = wireN P n i.val ∧ b.val = weightN P n i.val ⦄ :=
  spec_mono (cell_spec _ i hi) fun r h => by subst h; exact ⟨rfl, rfl⟩
theorem eta_pow (h : Pass P s x pt u first users A) {a : ℕ × ℕ} (ha : a ∈ usersTo P first (dealers P).length) (i b : ℕ) :
    gen ^ ((weightN P (numOf P a) i : Expo) * etaBase P y χ (numOf P a) b).val = (gen ^ (etaBase P y χ first b).val) ^ weightN P first i := by
  obtain ⟨h1, h2, h3⟩ := mem_usersTo.1 ha
  have L := h.setting.linking.link
  rw [pw_mul, ← h3.eta L h.lt (numAt_lt (dealerOk L h1) h2), ← h3.weight]

/-- The steps of a run of words, under roots. -/
theorem rooted_steps (h : Pass P s x pt u first users A) (e : small.Small) (he : IsSmall e (deg P)) (stop n lo here : Usize)
    (bases : alloc.vec.Vec (Array k.K 64#usize)) (sums : Slice (alloc.vec.Vec link.Last)) (h0 : Active P u A base T sums.val)
    (hstop : stop.val ≤ users.val.length * bitsN P first) (hn : n.val = wordsN P first) (hw : lo.val + here.val ≤ wordsN P first)
    (hb : here.val ≤ bases.val.length)
    (hr : 0 < stop.val → (plainOf (weightsN P first)).isSome ∧ (∀ a ∈ usersTo P first (dealers P).length, 16 ≤ (dealerAt P a.1).depth.val) ∧
      ∀ w < here.val, ∀ a < 64, 64 * (lo.val + w) + a < (numbersAt P first).count.val →
        SeedEngine.cell bases.val w a = gen ^ (etaBase P y χ first (64 * (lo.val + w) + a)).val + 1) :
    link.State.add_shared_loop1_loop1 ⟨0#usize, stop⟩ P.nodes P.numbers s sums (numbersAt P first).bits e users n bases lo here
      ⦃ r e' => e' = e ∧ Active P u A base
        (fun p j => T p j + ∑ step ∈ range stop.val, ∑ w ∈ range here.val, uterm P y χ pt u first step (lo.val + w) p j) r.val ⦄ := by
  have W := h.setting.linking.words
  unfold link.State.add_shared_loop1_loop1
  refine index_loop _ (fun l (z : Slice (alloc.vec.Vec link.Last) × small.Small) => z.2 = e ∧ Active P u A base
    (fun p j => T p j + ∑ step ∈ range l, ∑ w ∈ range here.val, uterm P y χ pt u first step (lo.val + w) p j) z.1.val) _ _ _ _ (by simp)
    ⟨rfl, h0.congr (by simp)⟩ ?_ ?_
  · rintro step it it' ⟨v, e'⟩ hi e1 ⟨rfl, f⟩
    dsimp only at f
    obtain ⟨r1, r2, r3⟩ := hr (by omega)
    obtain ⟨k0, hk0⟩ := Option.isSome_iff_exists.1 r1
    simp only [link.State.add_shared_loop1_loop1.body, e1, bind_tc_ok]
    refine h.open step (by omega) fun p l place i hp hl hplace hi' hib mem => ?_
    obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := h.wire mem hib
    obtain ⟨m1, m2, m3⟩ := mem_usersTo.1 mem
    rw [← hp] at m1 w7
    rw [← hplace] at w7
    have lv := f.1
    step with numbers_at l (hl ▸ w1) as ⟨n1, hn1⟩
    rw [hl] at hn1
    subst hn1
    step with bit_at _ i w2 as ⟨wire, _, hwire, _⟩
    rw [← hwire] at w4 w5 w6
    step as ⟨v3, back, hv3, hback⟩
    step with bit_at _ i hib as ⟨_, wt, _, hwt⟩
    have mw : wt ∈ weightsN P first := by
      have : wt = (weightsN P first)[i.val]! := UScalar.eq_of_val_eq (by rw [hwt, weightsN_get])
      rw [this, getElem!_pos _ _ (weightsN_length ▸ hib)]; exact List.getElem_mem _
    obtain ⟨p1, p2⟩ := plainOf_some hk0 mw
    step with ilog2_spec wt (by rw [p1]; positivity) as ⟨k1, hk1⟩
    have l2 := log2_lt wt
    step as ⟨k2, hk2⟩
    have hk : k2.val = wt.val.log2 := by rw [← hk1, hk2]; scalar_tac
    have tal := (f.2 _ m1).1 (hp ▸ h.active _ mem)
    rw [getElem!_pos v.val _ (by omega), ← hv3] at tal
    have kl : k2.val < v3.val.length := by
      obtain ⟨most, -, c, t, -⟩ := tal
      have := c (hp ▸ r2 _ mem) _ (hp ▸ m2) k0 (by rw [hp]; exact m3.2 ▸ hk0)
      omega
    obtain ⟨t1, S, t2, t3⟩ := tal.set kl
    step as ⟨L, back1, hL, hback1⟩
    step with h.setting.planes wire w4 w5 as ⟨d, hd⟩
    step as ⟨planes, hplanes⟩
    rw [← hplanes] at hd
    step with node_at wire w4.1 as ⟨nd, hnd⟩
    subst hnd
    have pl := h.setting.place m1
    step with rooted_words W (hL ▸ t2) _ he t1 n lo place i here _ bases planes hn w6 pl.1 pl.2.1 w7 hd.length hw hb as ⟨e2, L', he2, hL'⟩
    subst hback hback1
    refine ⟨_, rfl, he2, ?_⟩
    rw [Slice.set_val_eq]
    refine (f.set m1 (hp ▸ h.active _ mem) (L := v3.set k2 L') (by simpa using t3 L' _ hL')).congr fun p' j => ?_
    rw [sum_range_succ, ← add_assoc]
    congr 1
    simp only [uterm, ← hp]
    split_ifs with c
    · rw [frob_sum]
      refine sum_congr rfl fun w hw' => ?_
      have hw' := mem_range.1 hw'
      rw [wterm, ← hi', hp, ← hwire, w3, ← hp, ← hplace]
      refine rootTerm_pow t1 hd (by unfold wordsN at hw; omega) (fun a ha c' => ?_) j
      rw [r3 w hw' a ha c', frob_add, one_pow, hk, ← p1, hwt, hp, eta_pow h mem]
    · simp
  · rintro it it' ⟨v, e'⟩ e1 ⟨rfl, f⟩
    simp only [link.State.add_shared_loop1_loop1.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, f⟩

end Refine.SeedEngine.Batch.Proof.Link
