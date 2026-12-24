import Refine.SeedEngine.Proof.Numbers.Tables
import Refine.SeedEngine.Proof.Images
/-! # From full parts to the store -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

variable {k : keys.Keys} {P : Plan}

theorem unitEq (a b : program.Unit) : program.Unit.Insts.CoreCmpPartialEqUnit.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [program.Unit.Insts.CoreCmpPartialEqUnit.eq, read_discriminant, program.Unit.read_discriminant, lift]

/-! ## Points in the check ring -/
/-- The weight of the held set number i, in the check ring. -/
def weightL (k : keys.Keys) (slot n i : ℕ) : Lam n :=
  phi (pointZ (degreeOf k.terms) n) (slotZ k.terms n slot) (setAt k i) k.me.val
theorem map_inverse {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {a : R} (h : IsUnit a) : φ (Ring.inverse a) = Ring.inverse (φ a) :=
  (inverse_eq (by rw [← map_mul, Ring.mul_inverse_cancel _ h, map_one])).symm
theorem wordG_lam (hk : Keyed k) {slot i n : ℕ} (hs : slot < k.terms.slots.val) (hi : i < k.sets.val.length) (h1 : 1 ≤ n) (hn : n ≤ 64) :
    along (zetaL (degreeOf k.terms) n) (degreeOf k.terms) (wordG k slot i) = weightL k slot n i := by
  obtain ⟨hm, hd⟩ := degree_of hk.valid
  rw [← embedL_along hm h1, wordG_along hk hs hi hn, weightG, weightL, phi, phi, map_prod]
  refine Finset.prod_congr rfl fun u hu => ?_
  have lt : u < k.terms.n.val := by
    by_contra c
    have := Nat.testBit_lt_two_pow ((setAt_lt hk hi).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt c)))
    simp [(mem_members.1 hu).2] at this
  have e : slotG k.terms n slot = inG _ n (if slot = 0 then 0 else k.terms.n.val + slot) := by
    rw [slotG]; split
    · exact (digits_zero _).symm
    · rfl
  have e' : slotZ k.terms n slot = digits (zetaL (degreeOf k.terms) n) (if slot = 0 then 0 else k.terms.n.val + slot) := by
    rw [slotZ]; split
    · exact (digits_zero _).symm
    · rfl
  rw [map_mul, e, e', pointG, pointG, map_inverse _ (unit_inG hm (by split <;> omega) (by omega) (by split <;> omega)), map_sub, map_sub,
    embedL_digits, embedL_digits, embedL_digits, pointZ, pointZ]
/-- Planes that hold the sums modulo 2^b give the point in h bits. -/
theorem lane_sum (hk : Keyed k) {G : Region} {slot b h : ℕ} (hs : slot < k.terms.slots.val) (h1 : 1 ≤ h) (hb : h ≤ b) (hn : h ≤ 64)
    {x f : ℕ → ℕ} (e : ∀ c < degreeOf k.terms, f c ≡ ∑ i ∈ inFamily k G, x i * wordG k slot i c [MOD 2 ^ b]) :
    along (zetaL (degreeOf k.terms) h) (degreeOf k.terms) f = ∑ i ∈ inFamily k G, weightL k slot h i * x i := by
  rw [along_congr _ fun c hc => cast_of_modEq (two_pow_L hb) (e c hc)]
  rw [Finset.sum_congr rfl fun i hi => by rw [← wordG_lam hk hs (Finset.mem_range.1 (Finset.mem_filter.1 hi).1) h1 hn]]
  simp only [along, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring

/-- d holds count points in h bits, count elements of the check ring, count residues modulo P, or count elements over P. -/
def IsZ (m h count : ℕ) (y : ℕ → Lam h) (d : store.Data) : Prop :=
  ∃ l, d = .Wide l ∧ l.val.length = m * count ∧ Under h l.val ∧ pointsZ m h m count l.val = (List.range count).map y
def IsLs (h count : ℕ) (y : ℕ → Lam h) (d : store.Data) : Prop :=
  ∃ l, d = .L l ∧ l.val.length = count ∧ (∀ a ∈ l.val, Under h a.val) ∧ l.val.map (elL h) = (List.range count).map y
def IsPs (count : ℕ) (y : ℕ → Fp) (d : store.Data) : Prop :=
  ∃ l, d = .Wide l ∧ l.val.length = count ∧ RedP l.val ∧ l.val.map resP = (List.range count).map y
def IsSixes (count : ℕ) (y : ℕ → Six) (d : store.Data) : Prop :=
  ∃ l, d = .Six l ∧ l.val.length = count ∧ RedSix l.val ∧ elsSix l.val = (List.range count).map y

theorem cut_get {a b : List U64} {n : ℕ} (e : nats a = (nats b).map (· % 2 ^ n)) (j : ℕ) : (nats a)[j]! = (nats b)[j]! % 2 ^ n := by
  rw [e]
  by_cases c : j < (nats b).length
  · rw [getElem!_pos _ j (by simpa using c), getElem!_pos (nats b) j c, List.getElem_map]
  · rw [getElem!_neg _ j (by simpa using c), getElem!_neg (nats b) j c]; simp
theorem of_z_spec (w : Usize) (hw : w.val < P.nodes.val.length) {n} (hr : (node P w.val).ring = .Z n) {H h m : ℕ}
    (hH : Plan.held P n ⦃ x => x.val = H ⦄) (h64 : H < 64) (le : h ≤ H) (all : alloc.vec.Vec U64)
    (hl : all.val.length = m * (node P w.val).count.val) (hu : h = H ∨ Under h all.val) {y : ℕ → Lam h}
    (e : ∀ i < (node P w.val).count.val, along (zetaL m h) m (fun c => (nats all.val)[c * (node P w.val).count.val + i]!) = y i) :
    draw.numbers.of_numbers P w all ⦃ IsZ m h (node P w.val).count.val y ⦄ := by
  unfold draw.numbers.of_numbers
  refine spec_bind (node_at w hw) ?_
  rintro _ rfl
  simp only [hr, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind hH fun x hx => ?_
  refine spec_bind (Gr.cut_spec all.slice x (hx ▸ h64)) fun s hs => ?_
  have hs : nats s.val = (nats all.val).map (· % 2 ^ H) := hx ▸ hs
  refine (spec_ok _).2 ⟨_, rfl, ?_, fun v hv => ?_, List.map_congr_left fun i hi => ?_⟩
  · simpa [hl] using congrArg List.length hs
  · have : v.val ∈ nats s.val := List.mem_map_of_mem hv
    rw [hs] at this
    obtain ⟨z, hz, e⟩ := List.mem_map.1 this
    obtain ⟨u, hu', rfl⟩ := List.mem_map.1 hz
    rcases hu with rfl | c
    · exact e ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact e ▸ (Nat.mod_le ..).trans_lt (c u hu')
  · rw [← e i (List.mem_range.1 hi), ← along_mod (two_pow_L le) _ _ fun c => (nats all.val)[c * _ + i]!]
    exact congrArg _ (funext fun c => by rw [vec_mk_val, cut_get hs])
theorem elements_spec (W : Words64) {m} (e : small.Small) (he : IsSmall e m) (n count : Usize) (h1 : 1 ≤ n.val) (hn : n.val < 64)
    (hc : count.val < 2 ^ 32) (all : alloc.vec.Vec U64) (hl : all.val.length = m * (256 * count.val)) :
    draw.numbers.elements e n count all ⦃ l => l.val.length = count.val ∧ ∀ i < count.val, IsL n.val l.val[i]! (∑ a ∈ Finset.range 256,
      genL n.val ^ a * along (zetaL m n.val) m fun c => (nats all.val)[c * (256 * count.val) + (256 * i + a)]!) ⦄ := by
  have um := umax W
  unfold draw.numbers.elements
  refine spec_bind ((inLam_holds W n h1 hn).2.2.2 e m he |>.1) fun z hz => ?_
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (Gr.cut_spec all.slice n hn) fun s hs => ?_
  have hs : nats s.val = (nats all.val).map (· % 2 ^ n.val) := hs
  have ls : s.val.length = m * (256 * count.val) := by simpa [hl] using congrArg List.length hs
  refine spec_bind (show _ ⦃ (l : alloc.vec.Vec lam.Lam) => l.val.length = count.val ∧ ∀ i < count.val,
    IsL n.val l.val[i]! (packL m n.val (256 * count.val) s.val (256 * i)) ⦄ from ?_) fun l ⟨l1, l2⟩ => ?_
  · unfold draw.numbers.elements_loop
    refine index_loop _ (fun j (l : alloc.vec.Vec lam.Lam) => l.val.length = j ∧ ∀ i < j,
      IsL n.val l.val[i]! (packL m n.val (256 * count.val) s.val (256 * i))) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
    · rintro i it it' v hi ee ⟨l, p⟩
      simp only [draw.numbers.elements_loop.body, ee, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      refine spec_bind ((((inLam_holds W n h1 hn).2.2.2 e m he).2 z.deref (by simpa using hz)).2 _ i1 i2 (by simp [ls, e1]) (by omega)) fun r hr => ?_
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, by simp [hv', l], fun c hc => ?_⟩
      rw [hv']
      by_cases h : c = i.val
      · subst h; rw [List.getElem!_append_right _ _ _ (by omega), l, Nat.sub_self]; simpa [e1, e2] using hr
      · rw [List.getElem!_append_left _ _ _ (by omega)]; exact p c (by omega)
    · rintro it it' v ee h
      simp only [draw.numbers.elements_loop.body, ee, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind (wipe_words _) fun _ _ => (spec_ok _).2 ⟨l1, fun i hi => ?_⟩
  convert l2 i hi using 1
  rw [packL, Finset.filter_true_of_mem fun a ha => by have := Finset.mem_range.1 ha; omega]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [laneG, intoL_along he.1 h1, ← along_mod (two_pow_L le_rfl)]
  exact congrArg _ (congrArg _ (funext fun c => (cut_get hs _).symm))
theorem of_l_spec (W : Words64) (hv : Valid P.terms) (w : Usize) (hw : w.val < P.nodes.val.length) {n} (hr : (node P w.val).ring = .L n)
    (h1 : 1 ≤ n.val) (hn : n.val < 64) (hc : (node P w.val).count.val < 2 ^ 32) (all : alloc.vec.Vec U64)
    (hl : all.val.length = deg P * (256 * (node P w.val).count.val)) {y : ℕ → Lam n.val}
    (e : ∀ i < (node P w.val).count.val, ∑ a ∈ Finset.range 256, genL n.val ^ a *
      along (zetaL (deg P) n.val) (deg P) (fun c => (nats all.val)[c * (256 * (node P w.val).count.val) + (256 * i + a)]!) = y i) :
    draw.numbers.of_numbers P w all ⦃ IsLs n.val (node P w.val).count.val y ⦄ := by
  unfold draw.numbers.of_numbers
  refine spec_bind (node_at w hw) ?_
  rintro _ rfl
  simp only [hr]
  refine spec_bind (small_spec _ hv) fun s hs => ?_
  refine spec_bind (node_at w hw) ?_
  rintro _ rfl
  refine spec_bind (elements_spec W s hs n _ h1 hn hc all hl) fun l ⟨l1, l2⟩ => (spec_ok _).2 ⟨_, rfl, l1, fun a ha => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact getElem!_pos l.val i hi ▸ (l2 i (l1 ▸ hi)).1
  · refine List.ext_getElem (by simp [l1]) fun i h1 _ => ?_
    have hi : i < l.val.length := by simpa using h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range, ← e i (l1 ▸ hi), ← getElem!_pos l.val i hi]
    exact (l2 i (l1 ▸ hi)).2
theorem of_p_spec (all : alloc.vec.Vec U64) {count : ℕ} (hl : all.val.length = count) {y : ℕ → Fp} (e : ∀ i < count, IsP all.val[i]! (y i)) :
    draw.of_primes .P all ⦃ IsPs count y ⦄ := by
  unfold draw.of_primes
  rw [ne_of_eq _ (ringEq_eq _ _)]
  simp only [reduceCtorEq, decide_false, Bool.not_false, bind_tc_ok, if_true]
  refine (spec_ok _).2 ⟨_, rfl, hl, redP_of fun i hi => (e i (hl ▸ hi)).1, List.ext_getElem (by simp [hl]) fun i h1 _ => ?_⟩
  have hi : i < all.val.length := by simpa using h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range, ← (e i (hl ▸ hi)).2, getElem!_pos all.val i hi]
theorem of_six_spec (all : alloc.vec.Vec U64) {count : ℕ} (hl : all.val.length = 6 * count) {y : ℕ → Fp}
    (e : ∀ i < 6 * count, IsP all.val[i]! (y i)) :
    draw.of_primes .Six all ⦃ IsSixes count fun i => ∑ c ∈ Finset.range 6, inSix (y (6 * i + c)) * genS ^ c ⦄ := by
  unfold draw.of_primes
  rw [ne_of_eq _ (ringEq_eq _ _)]
  simp only [decide_true, Bool.not_true, bind_tc_ok, Bool.false_eq_true, if_false]
  refine spec_bind (elementsP_spec _) fun l hl' => ?_
  rw [deref_val, hl, Nat.mul_div_cancel_left _ (by norm_num)] at hl'
  have ll : l.val.length = count := by simpa using congrArg List.length hl'
  have is : ∀ i (h : i < l.val.length), IsSix l.val[i] (∑ c ∈ Finset.range 6, inSix (y (6 * i + c)) * genS ^ c) := fun i hi => by
    refine isSix_of (fun c => y (6 * i + c)) (fun c hc => ?_) rfl
    have := congrArg (·[i]?) hl'
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_range (ll ▸ hi), Option.map_some, Option.some.injEq] at this
    rw [this]
    convert e (6 * i + c) (by omega) using 1
    simp [List.getElem!_eq_getElem?_getD, hc]
  refine spec_bind (wipe_words _) fun _ _ => (spec_ok _).2 ⟨_, rfl, ll, fun a ha => ?_, List.ext_getElem (by simp [elsSix, ll]) fun i h1 _ => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact (is i hi).1
  · simp only [elsSix, List.getElem_map, List.getElem_range]
    exact (is i (by simpa [elsSix] using h1)).2

/-! ## The store -/
/-- s' differs from s in the points of the wires in ws, which meet A, and in the values of those in vs, which meet B. -/
structure Frame (A B : ℕ → store.Data → Prop) (ws vs : ℕ → Prop) (s s' : store.Store) : Prop where
  lengths : s'.points.val.length = s.points.val.length ∧ s'.values.val.length = s.values.val.length
  points : ∀ w, (ws w → A w s'.points.val[w]!) ∧ (¬ ws w → s'.points.val[w]! = s.points.val[w]!)
  values : ∀ w, (vs w → B w s'.values.val[w]!) ∧ (¬ vs w → s'.values.val[w]! = s.values.val[w]!)
  rest : s'.publics = s.publics ∧ s'.handed = s.handed ∧ s'.stars = s.stars
variable {A B : ℕ → store.Data → Prop} {ws vs ws' vs' : ℕ → Prop} {s s' s'' : store.Store}
theorem Frame.refl (s : store.Store) : Frame A B (fun _ => False) (fun _ => False) s s :=
  ⟨⟨rfl, rfl⟩, fun _ => ⟨nofun, fun _ => rfl⟩, fun _ => ⟨nofun, fun _ => rfl⟩, rfl, rfl, rfl⟩
theorem Frame.congr (h : Frame A B ws vs s s') (e : ∀ w, ws' w ↔ ws w) (e' : ∀ w, vs' w ↔ vs w) : Frame A B ws' vs' s s' := by
  rwa [show ws' = ws from funext fun w => propext (e w), show vs' = vs from funext fun w => propext (e' w)]
theorem Frame.trans (h : Frame A B ws vs s s') (h' : Frame A B ws' vs' s' s'') :
    Frame A B (fun w => ws w ∨ ws' w) (fun w => vs w ∨ vs' w) s s'' := by
  refine ⟨⟨h'.lengths.1.trans h.lengths.1, h'.lengths.2.trans h.lengths.2⟩, fun w => ⟨fun c => ?_, fun c => ?_⟩, fun w => ⟨fun c => ?_, fun c => ?_⟩,
    h'.rest.1.trans h.rest.1, h'.rest.2.1.trans h.rest.2.1, h'.rest.2.2.trans h.rest.2.2⟩
  · by_cases d : ws' w
    exacts [(h'.points w).1 d, (h'.points w).2 d ▸ (h.points w).1 (c.resolve_right d)]
  · rw [(h'.points w).2 (mt .inr c), (h.points w).2 (mt .inl c)]
  · by_cases d : vs' w
    exacts [(h'.values w).1 d, (h'.values w).2 d ▸ (h.values w).1 (c.resolve_right d)]
  · rw [(h'.values w).2 (mt .inr c), (h.values w).2 (mt .inl c)]
theorem set_one {a : List store.Data} {w : ℕ} (h : w < a.length) {d : store.Data} {A : ℕ → store.Data → Prop} (hd : A w d) (v : ℕ) :
    (v = w → A v (a.set w d)[v]!) ∧ (¬ v = w → (a.set w d)[v]! = a[v]!) := by
  rw [table_set _ _ _ _ h]
  exact ⟨fun c => by rw [if_pos c, c]; exact hd, fun c => if_neg c⟩
theorem Frame.point {w : ℕ} (h : w < s.points.val.length) {d v} (hd : A w d) (e : v.val = s.points.val.set w d) :
    Frame A B (· = w) (fun _ => False) s { s with points := v } :=
  ⟨⟨by simp [e], rfl⟩, fun u => by dsimp only; rw [e]; exact set_one h hd u, fun _ => ⟨nofun, fun _ => rfl⟩, rfl, rfl, rfl⟩
theorem Frame.both {w : ℕ} (h : w < s.points.val.length) (h' : w < s.values.val.length) {d v d' v'} (hd : A w d) (e : v.val = s.points.val.set w d)
    (hd' : B w d') (e' : v'.val = s.values.val.set w d') : Frame A B (· = w) (· = w) s { s with points := v, values := v' } :=
  ⟨⟨by simp [e], by simp [e']⟩, fun u => by dsimp only; rw [e]; exact set_one h hd u, fun u => by dsimp only; rw [e']; exact set_one h' hd' u,
    rfl, rfl, rfl⟩
/-- A loop that pops items, where item p changes the wires in f p and g p. -/
theorem pop_loop {α : Type} (f g : α → ℕ → Prop)
    (body : alloc.vec.Vec α × store.Store → Result (ControlFlow (alloc.vec.Vec α × store.Store) store.Store)) (v : alloc.vec.Vec α)
    (h0 : ∀ u u' t, alloc.vec.Vec.pop Global u = ok (none, u') → body (u, t) = ok (.done t))
    (h : ∀ p ∈ v.val, ∀ u u' (t : store.Store), alloc.vec.Vec.pop Global u = ok (some p, u') → t.points.val.length = s.points.val.length →
      t.values.val.length = s.values.val.length → body (u, t) ⦃ r => ∃ t', r = .cont (u', t') ∧ Frame A B (f p) (g p) t t' ⦄) :
    loop body (v, s) ⦃ Frame A B (fun w => ∃ p ∈ v.val, f p w) (fun w => ∃ p ∈ v.val, g p w) s ⦄ := by
  refine loop.spec_decr_nat (fun z => z.1.val.length) (fun z => ∃ done, v.val = z.1.val ++ done ∧
    Frame A B (fun w => ∃ p ∈ done, f p w) (fun w => ∃ p ∈ done, g p w) s z.2) _ _ _ ?_ ⟨[], by simp, (Frame.refl s).congr (by simp) (by simp)⟩
  rintro ⟨ps, t⟩ ⟨done, e, F⟩
  dsimp only at e F
  obtain ⟨⟨o, ps'⟩, e0, e1, e2⟩ := spec_imp_exists (alloc.vec.Vec.pop_spec Global ps)
  dsimp only at e1 e2
  rcases List.eq_nil_or_concat' ps.val with c | ⟨L, p, c⟩
  · rw [c] at e1 e
    subst e1
    rw [h0 _ _ _ e0]
    exact (spec_ok _).2 (by rwa [e])
  rw [c] at e1 e2 e
  rw [List.getLast?_concat] at e1
  rw [List.dropLast_concat] at e2
  subst e1
  refine spec_mono (h p (by simp [e]) _ _ t e0 F.lengths.1 F.lengths.2) ?_
  rintro _ ⟨t', rfl, F'⟩
  exact ⟨⟨p :: done, by simp [e, e2], (F.trans F').congr (by simp [or_comm]) (by simp [or_comm])⟩, by simp [e2, c]⟩

theorem keep_numbers_spec (parts : alloc.vec.Vec (draw.Part U64))
    (h : ∀ p ∈ parts.val, p.wire.val < s.points.val.length ∧ draw.numbers.of_numbers P p.wire p.points ⦃ A p.wire.val ⦄) :
    draw.numbers.keep_numbers P parts s ⦃ Frame A B (fun w => ∃ p ∈ parts.val, w = p.wire.val) (fun _ => False) s ⦄ := by
  unfold draw.numbers.keep_numbers draw.numbers.keep_numbers_loop
  refine spec_mono (pop_loop (α := draw.Part U64) (fun p w => w = p.wire.val) (fun _ _ => False) _ parts (fun _ _ _ e => ?_)
    fun p hp _ _ t e l _ => ?_) fun _ F => F.congr (fun _ => .rfl) (by simp)
  all_goals simp only [draw.numbers.keep_numbers_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (h p hp).2 fun d hd => ?_
  have := l ▸ (h p hp).1
  step as ⟨_, back, _, e⟩
  exact ⟨_, rfl, Frame.point this hd (by simp [e])⟩
theorem keep_rings_spec (rings : alloc.vec.Vec (alloc.vec.Vec (draw.Part U64))) (h : ∀ parts ∈ rings.val, ∀ p ∈ parts.val,
    p.wire.val < s.points.val.length ∧ draw.numbers.of_numbers P p.wire p.points ⦃ A p.wire.val ⦄) :
    draw.numbers.keep_rings P rings s ⦃ Frame A B (fun w => ∃ parts ∈ rings.val, ∃ p ∈ parts.val, w = p.wire.val) (fun _ => False) s ⦄ := by
  unfold draw.numbers.keep_rings draw.numbers.keep_rings_loop
  refine spec_mono (pop_loop (α := alloc.vec.Vec (draw.Part U64)) (fun parts w => ∃ p ∈ parts.val, w = p.wire.val) (fun _ _ => False) _ rings
    (fun _ _ _ e => ?_) fun parts hp _ _ t e l _ => ?_) fun _ F => F.congr (fun _ => .rfl) (by simp)
  all_goals simp only [draw.numbers.keep_rings_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  exact spec_bind (keep_numbers_spec parts fun p c => l ▸ h parts hp p c) fun _ F => (spec_ok _).2 ⟨_, rfl, F⟩
theorem keep_small_spec (parts : alloc.vec.Vec (draw.Part U32))
    (h : ∀ p ∈ parts.val, p.wire.val < s.points.val.length ∧ A p.wire.val (.Residues p.points)) :
    draw.numbers.keep_small parts s ⦃ Frame A B (fun w => ∃ p ∈ parts.val, w = p.wire.val) (fun _ => False) s ⦄ := by
  unfold draw.numbers.keep_small draw.numbers.keep_small_loop
  refine spec_mono (pop_loop (α := draw.Part U32) (fun p w => w = p.wire.val) (fun _ _ => False) _ parts (fun _ _ _ e => ?_)
    fun p hp _ _ t e l _ => ?_) fun _ F => F.congr (fun _ => .rfl) (by simp)
  all_goals simp only [draw.numbers.keep_small_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  have := l ▸ (h p hp).1
  step as ⟨_, back, _, e⟩
  exact ⟨_, rfl, Frame.point this (h p hp).2 (by simp [e])⟩
theorem keep_primes_spec (parts : alloc.vec.Vec (draw.Part U64)) (own : Bool) (l1 : s.points.val.length = P.nodes.val.length)
    (l2 : s.values.val.length = P.nodes.val.length) (h : ∀ p ∈ parts.val, p.wire.val < P.nodes.val.length ∧ p.values.val.isEmpty = !own ∧
      draw.of_primes (node P p.wire.val).ring p.points ⦃ A p.wire.val ⦄ ∧ (own = true → draw.of_primes (node P p.wire.val).ring p.values ⦃ B p.wire.val ⦄)) :
    draw.numbers.keep_primes P parts s ⦃ Frame A B (fun w => ∃ p ∈ parts.val, w = p.wire.val)
      (fun w => own = true ∧ ∃ p ∈ parts.val, w = p.wire.val) s ⦄ := by
  unfold draw.numbers.keep_primes draw.numbers.keep_primes_loop
  refine spec_mono (pop_loop (α := draw.Part U64) (fun p w => w = p.wire.val) (fun p w => own = true ∧ w = p.wire.val) _ parts (fun _ _ _ e => ?_)
    fun p hp _ _ t e m1 m2 => ?_) fun _ F => F.congr (fun _ => .rfl)
      fun _ => ⟨fun ⟨o, p, a, b⟩ => ⟨p, a, o, b⟩, fun ⟨p, a, o, b⟩ => ⟨o, p, a, b⟩⟩
  all_goals simp only [draw.numbers.keep_primes_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  obtain ⟨h1, h2, h3, h4⟩ := h p hp
  refine spec_bind (node_at p.wire h1) ?_
  rintro _ rfl
  refine spec_bind h3 fun d hd => ?_
  have a1 : p.wire.val < t.points.val.length := by omega
  have a2 : p.wire.val < t.values.val.length := by omega
  step as ⟨_, back, _, e⟩
  step as ⟨b, hb⟩
  rw [h2] at hb
  subst hb
  cases own
  · exact (spec_ok _).2 ⟨_, rfl, (Frame.point a1 hd (by simp [e])).congr (fun _ => .rfl) (by simp)⟩
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]
    refine spec_bind (node_at p.wire h1) ?_
    rintro _ rfl
    refine spec_bind (h4 rfl) fun d1 hd1 => ?_
    step as ⟨_, back1, _, e1⟩
    exact ⟨_, rfl, (Frame.both a1 a2 hd (by simp [e]) hd1 (by simp [e1])).congr (fun _ => .rfl) (by simp)⟩

end Refine.SeedEngine.Batch.Proof.Num
