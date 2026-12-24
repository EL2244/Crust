-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Own.Absorb
import Refine.FlatRegistered.Proof.Same.Middle
/-! # The zerocheck and its closing rounds -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Rust Aggregate.Iop Aggregate.Iop.Inner Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_registered
open Aggregate.Iop.Fields (K)
open Aggregate.Flat (cat)
variable [X : Ext] {c : Ctx} {a k : ℕ} {tr : Reader} {s : St c} {m : Prop}

/-- The claims of the code are those that C carries, for n bits of a slot. -/
structure CarryIs (B : Bool8 K L) (n : ℕ) (C : Carry L) (l : link.BitClaim) (mu sample : Option claims.Sample)
    (message : Option (Array U64 27#usize)) : Prop where
  links : C.links = if mu.isSome then 2 else 1
  sampled : C.sample = sample.isSome
  first : Pt IsL l.slot.val n (C.pl 0) ∧ IsL l.value (C.val 0)
  second : ∀ u ∈ mu, Pt IsL u.slot.val n (C.pl 1) ∧ IsL u.value (C.val 1)
  last : ∀ u ∈ sample, Pt IsL u.slot.val n (C.pl C.links) ∧ IsL u.value (C.val C.links)
  weight : ∀ (al p : ℕ → L) (lw column : Slice e.E) (a5 : e.E), Pt IsL lw.val C.links (drop 6 al) → IsL a5 (al 5) →
    Pt IsL column.val 19 p → boolean.known l mu sample lw a5 column ⦃ r => toL r = C.weight al p ⦄
  msg : ∀ (q : ℕ → L) (row : Slice e.E), Pt IsL row.val 20 q → boolean.public.value message row ⦃ r => toL r = C.msg q ⦄
  circuit : B.c = if message.isSome then Aggregate.Circuit.Rounds.Circ.Slot.Each.eachCirc else Aggregate.Flat.circuit
  absorbed : C.absorbed = linksWords n (C.val 0, C.pl 0) (if mu.isSome then some (C.val 1, C.pl 1) else none)

variable {B : Bool8 K L} {C : Carry L} {n : ℕ} {p : ℕ → L}

omit X in
theorem bool_upto (v : alloc.vec.Vec e.E) (b : Usize) (h : Pt IsL v.val n p) (hb : b.val ≤ n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice e.E) v { «end» := b } ⦃ r => Pt IsL r.val b.val p ⦄ :=
  upto_spec v.slice b h hb
omit X in
theorem bool_from (v : alloc.vec.Vec e.E) (b : Usize) (h : Pt IsL v.val n p) (hb : b.val ≤ n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) v { start := b } ⦃ r =>
      Pt IsL r.val (n - b.val) (drop b.val p) ⦄ :=
  from_spec v.slice b h hb
omit X in
theorem seven_spec : (boolean.fixed.LOG_ROW_SLOTS - 1#usize : Result Usize) ⦃ i => i.val = 7 ⦄ := by
  have h8 : boolean.fixed.LOG_ROW_SLOTS.val = 8 := by simp [global_simps]
  step as ⟨i, hi⟩
  omega
omit X in
theorem log_words : boolean.fixed.LOG_WORDS.val = 13 := by simp [global_simps]
omit X in
theorem inside_spec {len : ℕ} {w : ℕ → L} (base : Usize) (word pj : Slice e.E) (hw : Pt IsL word.val len w)
    (hp : Pt IsL pj.val 13 p) (hl : len ≤ 13) :
    boolean.inside base word pj ⦃ r => toL r = eqv (13 - len) (drop len p) (base.val >>> len) * eqPt len w p ⦄ := by
  unfold boolean.inside
  have e : word.len.val = len := by simpa using hw.1
  have : len < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step with from_spec pj word.len hp (by omega) as ⟨hi, hhi⟩
  step as ⟨i, hi'⟩
  step with eq_at_spec _ _ hhi (by omega) as ⟨x, hx⟩
  step with upto_spec pj word.len hp (by omega) as ⟨lo, hlo⟩
  step with eq_eval_spec _ _ hw (e ▸ hlo) as ⟨y, hy⟩
  step as ⟨r, hr⟩
  rw [hr, hx, hy, hi', e]
omit X in
theorem known_spec (hB : Fixed B) {wp bp cw sw lv : ℕ → L} {cnt : ℕ} (l : link.BitClaim) (mu sample : Option claims.Sample)
    (lw column : Slice e.E) (a5 : e.E) (h1 : Pt IsL l.word.val 10 wp) (h2 : Pt IsL l.bit.val 6 bp)
    (h3 : ∀ u ∈ mu, Pt IsL u.word.val 4 cw ∧ 1 < cnt) (h4 : ∀ u ∈ sample, Pt IsL u.word.val 13 sw) (hl : Pt IsL lw.val cnt lv)
    (h0 : 0 < cnt) (hc : Pt IsL column.val 19 p) : boolean.known l mu sample lw a5 column ⦃ r => toL r =
      lv 0 * (eqPt 6 bp (drop 13 p) * eqPt 10 wp p * eqv 3 (drop 10 p) 7) +
        (∏ k ∈ range 6, (1 + p (13 + k) * (1 + algebraMap K L B.x ^ 2 ^ k))) *
          ((if mu.isSome then lv 1 * (eqv 9 (drop 4 p) 511 * eqPt 4 cw p) else 0) +
            if sample.isSome then toL a5 * eqPt 13 sw p else 0) ⦄ := by
  unfold boolean.known
  have e := log_words
  step with upto_spec column _ hc (e.trans_le (by norm_num)) as ⟨pj, hpj⟩
  step with from_spec column _ hc (e.trans_le (by norm_num)) as ⟨ps, hps⟩
  rw [e] at hpj hps
  refine WP.spec_bind (show _ ⦃ (r : aggregate_flat_verify_registered.e.E) => toL r = if mu.isSome then lv 1 * (eqv 9 (drop 4 p) 511 * eqPt 4 cw p) else 0 ⦄ from ?_) fun x hx => ?_
  · cases mu with
    | none => exact (WP.spec_ok _).2 toL_ZERO
    | some u =>
      obtain ⟨hu, h5⟩ := h3 u rfl
      dsimp only
      step with slice_get hl as ⟨y, hy⟩
      step with MU_AT_spec as ⟨i, hi⟩
      step with inside_spec _ _ _ (deref_val u.word ▸ hu) hpj (by norm_num) as ⟨z, hz⟩
      step as ⟨r, hr⟩
      rw [hr, hy, hz, hi]; rfl
  refine WP.spec_bind (show _ ⦃ (r : aggregate_flat_verify_registered.e.E) => toL r = if sample.isSome then toL a5 * eqPt 13 sw p else 0 ⦄ from ?_) fun y hy => ?_
  · cases sample with
    | none => exact (WP.spec_ok _).2 toL_ZERO
    | some u =>
      dsimp only
      step with eq_eval_spec _ _ (deref_val u.word ▸ h4 u rfl) hpj as ⟨z, hz⟩
      step as ⟨r, hr⟩
      rw [hr, hz]; rfl
  have hb : boolean.fixed.BLOCK_AT.val = 7168 := by simp [global_simps]
  step with slice_get hl as ⟨e1, he1⟩
  step with inside_spec _ _ _ (deref_val l.word ▸ h1) hpj (by norm_num) as ⟨e2, he2⟩
  step as ⟨e3, he3⟩
  step with eq_eval_spec _ _ (deref_val l.bit ▸ h2) hps as ⟨e4, he4⟩
  step as ⟨e5, he5⟩
  step with word_weight_spec hB _ hps as ⟨e6, he6⟩
  step as ⟨e7, he7⟩
  step as ⟨e8, he8⟩
  step as ⟨r, hr⟩
  rw [hr, he8, he7, he6, he5, he4, he3, he2, he1, hx, hy, hb]
  show lv 0 * (eqv 3 (drop 10 p) 7 * eqPt 10 wp p) * _ + _ = _
  simp only [drop]
  ring

omit X in
theorem linear_claim_spec {z : L} {rt al : ℕ → L} {x : boolean.Middle} {M : Middle L} (hx : MiddleIs n C.count z rt x M)
    (v lw : Slice e.E) (hv : Pt IsL v.val 6 al) (hl : Pt IsL lw.val C.links (drop 6 al)) :
    boolean.linear_claim x v lw ⦃ r => toL r = al 0 * M.f 0 + al 1 * M.f 1 + al 2 * M.f 2 + al 3 * M.f 3 + al 4 * M.cb +
      al 5 * M.moved C.links + ∑ i ∈ range C.links, al (6 + i) * M.moved i ⦄ := by
  unfold boolean.linear_claim
  have e : lw.len.val = C.links := by simpa using hl.1
  have e' := hx.moved.1
  have le : C.links ≤ C.count := Nat.le_add_right _ _
  refine WP.spec_bind (show _ ⦃ (r : aggregate_flat_verify_registered.e.E) => toL r = M.moved C.links ⦄ from ?_) fun y hy => ?_
  · split
    · have : lw.len.val < x.moved.val.length := by scalar_tac
      step as ⟨y, hy⟩
      rw [hy, ← e]
      exact hx.moved.get this
    · exact (WP.spec_ok _).2 (toL_ZERO.trans (hx.past _ (by scalar_tac)).symm)
  step with middle_get hx.ends as ⟨f0, h0⟩
  step with middle_get hx.ends as ⟨f1, h1⟩
  step with middle_get hx.ends as ⟨f2, h2⟩
  step with middle_get hx.ends as ⟨f3, h3⟩
  step as ⟨t, ht⟩
  step with dot_spec v t hv (pt_fnL _) as ⟨u, hu⟩
  refine WP.spec_bind (bool_upto x.moved lw.len hx.moved (by omega)) fun w hw => ?_
  step with dot_spec lw w hl hw as ⟨u', hu'⟩
  step as ⟨r, hr⟩
  have hcb : toL x.cb = M.cb := hx.cb
  rw [hr, hu, hu', e, min_self, ht]
  simp [sum_range_succ, fnL, drop, *]

theorem ending_spec {D : Drawn L} {d : boolean.forms.Drawn} {message : Option (Array U64 27#usize)} (hX : Files X)
    (h : Rep c a k tr s m) (hd : DrawnIs B d D) (column : Slice e.E) (hc : Pt IsL column.val 19 p) (left v weight sel : e.E)
    (hm : ∀ (q : ℕ → L) (row : Slice e.E), Pt IsL row.val 20 q → boolean.public.value message row ⦃ r => toL r = C.msg q ⦄)
    (hcirc : B.c = if message.isSome then Aggregate.Circuit.Rounds.Circ.Slot.Each.eachCirc else Aggregate.Flat.circuit) :
    boolean.ending tr d column left (v, weight, sel) message ⦃ o => Agrees (Rep c a (cap - wE)) m (fun _ _ => True) o.1 o.2
      (lastRounds (tape c) B C D p (toL left) (toL v) (toL weight) (toL sel) s) ⦄ := by
  unfold boolean.ending lastRounds
  have hi : boolean.fixed.LOG_INDEX.val = 13 := by simp [global_simps]
  simp only [uncurry_apply_pair]
  step with eq_at_spec _ _ hc (by norm_num) as ⟨e0, h0⟩
  step with rr_spec hd _ hc as ⟨e1, h1⟩
  step as ⟨e2, h2⟩
  step as ⟨e3, h3⟩
  step as ⟨e4, h4⟩
  step as ⟨e5, h5⟩
  step with kr_spec hd as ⟨e6, h6⟩
  step as ⟨e7, h7⟩
  step as ⟨cl, hcl⟩
  step as ⟨i, hi'⟩
  have h20 : i.val = 20 := by omega
  have h0' : toL e0 = eqv 19 p 0 := h0
  have := plains_spec (k' := 0) i h (y := toL left + (B.rr D p + toL weight) * toL v + toL sel * eqv 19 p 0 * B.kr D)
    (by rw [IsL, hcl, h4, h7, h3, h2, h1, h5, h6, h0']) (by decide) (by omega)
  rw [h20] at this
  refine Agrees.seq this ?_ (by rintro ⟨_, _, _⟩ _ rfl; simp [branch_err, residual_err])
  rintro ⟨_, tr1, cl1⟩ row t s m rfl ⟨hrow, hcl1⟩ h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.seq (es_read h 2#usize rfl (by norm_num) (by norm_num)) ?_
    (by rintro ⟨_, _⟩ _ rfl; simp [branch_err, residual_err])
  rintro ⟨_, tr2⟩ f f' s m rfl hf h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have hrow' : Pt IsL (alloc.vec.Vec.deref row).val 20 t.2 := deref_val row ▸ hrow
  step with middle_get hf as ⟨tv, htv⟩
  step with middle_get hf as ⟨kv, hkv⟩
  step with hm _ _ hrow' as ⟨e8, h8⟩
  step as ⟨cs, hcs⟩
  step with wrow_spec hd _ hrow' as ⟨e9, h9⟩
  step as ⟨e10, h10⟩
  step as ⟨e11, h11⟩
  step as ⟨e12, h12⟩
  step as ⟨e13, h13⟩
  step as ⟨e14, h14⟩
  refine Agrees.tested (by rw [h14, h13, h12, h11, h10, h9, hcs, h8, htv, hkv, h0', hcl1]; exact eq_comm) (need_equal_spec _ _ _)
    (fun _ => ?_) (by simp [branch_err, residual_err])
  simp only [branch_ok, bind_tc_ok]
  refine Returns.seq (val := Prod.fst) (rd := Prod.snd) (draw_e_spec (k := cap - wE) (h.mono le_rfl (by decide))) ?_
  rintro ⟨x, tr3⟩ x' s m hx h
  simp only [uncurry_apply_pair]
  step as ⟨e15, h15⟩
  step as ⟨e16, h16⟩
  step as ⟨e17, h17⟩
  step as ⟨e18, h18⟩
  step as ⟨vl, hvl⟩
  step with pinned_spec hX _ _ _ _ hrow' hc as ⟨e19, h19⟩
  step with need_equal_spec as ⟨r, hr⟩
  have hx' : toL x = x' := hx
  have eq : toL e19 = toL vl ↔ (1 + x') * f' 0 + x' * eqv 19 p 0 * f' 1 = Table.closing B.c t.2 p x' := by
    rw [h19, hvl, h18, h17, h16, h15, htv, hkv, h0', hx', hcirc]
    exact eq_comm
  unfold Table.closing at eq
  rw [hr]
  split
  · rw [Soft.need_pos (eq.1 ‹_›)]; exact Agrees.pure trivial h
  · exact Agrees.err.2 (Soft.need_neg (fun c => ‹¬ _› (eq.2 c)) _)

theorem closing_spec {z : L} {q : ℕ → L} {x : boolean.Middle} {M : Middle L} {l : link.BitClaim} {mu sample : Option claims.Sample}
    {message : Option (Array U64 27#usize)} (hX : Files X) (hB : Fixed B) (hC : CarryIs B n C l mu sample message)
    (h : Rep c a cap tr s m) (cnt : Usize) (hn : n ≤ 14) (hs : cnt.val = B.s) (hs' : B.s ≤ 2 ^ n) (lag : alloc.vec.Vec e.E)
    (rt : Slice e.E) (hlag : Pt IsL lag.val 64 (B.lag z)) (hrt : Pt IsL rt.val 8 q) (hx : MiddleIs n C.count z q x M) :
    boolean.closing tr cnt lag rt x l mu sample message ⦃ o => Agrees (Rep c a (cap - wE)) m (fun y o => ClaimIs y n o) o.1 o.2
      (closingRounds (tape c) B n C M s) ⦄ := by
  unfold boolean.closing closingRounds
  have e := log_words
  refine Returns.seq (es_draw (k := wE * 2) (n := 6) 6#usize rfl (h.mono le_rfl (by decide))) ?_
  rintro ⟨al, tr1⟩ a₁ s m hal h
  have hk : ∃ i : Usize, boolean.links mu = ok i ∧ i.val = C.links ∧ i.val ≤ 2 := by
    rw [hC.links]; cases mu
    · exact ⟨1#usize, rfl, rfl, by decide⟩
    · exact ⟨2#usize, rfl, rfl, by decide⟩
  obtain ⟨i, e1, e2, e3⟩ := hk
  simp only [uncurry_apply_pair, e1, bind_tc_ok]
  refine Returns.seq (es_draw (k := 0) i e2 (h.mono le_rfl (by rw [Nat.zero_add]; exact Nat.mul_le_mul_left _ (e2 ▸ e3)))) ?_
  rintro ⟨lw, tr2⟩ a₂ s m hlw h
  have hal' : Pt IsL al.val 6 (cat 6 a₁ a₂) := Pt.congr hal fun j hj => (if_pos hj).symm
  have hlw' : Pt IsL (alloc.vec.Vec.deref lw).val C.links (drop 6 (cat 6 a₁ a₂)) :=
    deref_val lw ▸ Pt.congr hlw fun j _ => by simp [drop, cat]
  simp only [uncurry_apply_pair]
  step with linear_claim_spec hx _ _ (deref_val al ▸ hal') hlw' as ⟨cl, hcl⟩
  step as ⟨j, hj⟩
  have h19 : j.val = 19 := by omega
  have := plains_spec (k' := 0) j h hcl (by decide) (by omega)
  rw [h19] at this
  refine Agrees.seq this ?_ (by rintro ⟨_, _, _⟩ _ rfl; simp [branch_err, residual_err])
  rintro ⟨_, tr3, cl1⟩ col t s m rfl ⟨hcol, hcl1⟩ h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.seq (R := fun _ => IsL) (read_e_spec h) ?_ (by rintro ⟨_, _⟩ _ rfl; simp [branch_err, residual_err])
  rintro ⟨_, tr4⟩ v v' s m rfl hv h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have hcol' : Pt IsL (alloc.vec.Vec.deref col).val 19 t.2 := deref_val col ▸ hcol
  have := hal'.1
  step as ⟨a5, ha5⟩
  step with hC.weight _ _ _ _ a5 hlw' (ha5 ▸ hal'.get (by omega)) hcol' as ⟨wt, hwt⟩
  step with drawn_new_spec (D := ⟨B.lag M.z, cat 6 a₁ a₂, M.rt, M.zt, M.zy⟩) hB lag al rt _ _ (hx.z ▸ hlag) hal' (hx.rt ▸ hrt)
    (deref_val x.zt ▸ hx.zt) hx.lanes as ⟨d, hd⟩
  step with in_use_spec _ cnt (deref_val x.zo ▸ hx.zo) (by omega) (hs ▸ hs') as ⟨sel, hsel⟩
  rw [← hs, ← hsel, ← hwt, ← hv, ← hcl1]
  refine Agrees.seq (ending_spec hX h hd _ hcol' cl1 v wt sel hC.msg hC.circuit) ?_
    (by rintro ⟨_, _⟩ _ rfl; simp [branch_err, residual_err])
  rintro ⟨_, tr5⟩ _ _ s m rfl - h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_bind (bool_from col _ hcol (e.trans_le (by norm_num))) fun ps hps => ?_
  step with alloc.slice.Slice.to_vec_spec aggregate_flat_verify_registered.e.E.Insts.CoreCloneClone ps (fun x _ => clone_eq x) as ⟨ps', hps'⟩
  refine WP.spec_bind (bool_upto col _ hcol (e.trans_le (by norm_num))) fun pj hpj => ?_
  step with alloc.slice.Slice.to_vec_spec aggregate_flat_verify_registered.e.E.Insts.CoreCloneClone pj (fun x _ => clone_eq x) as ⟨pj', hpj'⟩
  subst hps' hpj'
  rw [e] at hps hpj
  exact Agrees.pure ⟨hx.zo, hpj, ⟨_, rfl, hps⟩, rfl⟩ h

omit X in
theorem carry_spec {cnt : ℕ} {pl : ℕ → ℕ → L} {val : ℕ → L} (v : alloc.vec.Vec boolean.Carried) (x : Option claims.Sample)
    (hv : ListIs v.val n cnt pl val) (hc : cnt ≤ 2) (hx : ∀ u ∈ x, Pt IsL u.slot.val n (pl cnt) ∧ IsL u.value (val cnt)) :
    boolean.carry v x ⦃ r => ListIs r.val n (cnt + if x.isSome then 1 else 0) pl val ⦄ := by
  unfold boolean.carry
  cases x with
  | none => exact (WP.spec_ok _).2 hv
  | some u =>
    have h1 := hv.1
    have := usize_big
    simp only [vec_clone_E, bind_tc_ok]
    step as ⟨r, hr⟩
    refine ⟨by simp [hr, h1], fun i hi => ?_⟩
    simp only [hr] at hi ⊢
    by_cases e : i < v.val.length
    · rw [List.getElem_append_left e]; exact hv.2 i e
    · obtain rfl : i = cnt := by simp at hi; omega
      rw [List.getElem_append_right (by omega)]
      simpa using hx u rfl
omit X in
theorem carried_spec {l : link.BitClaim} {mu sample : Option claims.Sample} {message : Option (Array U64 27#usize)}
    (hC : CarryIs B n C l mu sample message) : boolean.carried l mu sample ⦃ r => ListIs r.val n C.count C.pl C.val ⦄ := by
  unfold boolean.carried
  have := usize_big
  simp only [vec_clone_E, bind_tc_ok]
  step as ⟨v, hv⟩
  have h1 : ListIs v.val n 1 C.pl C.val := ⟨by simp [hv], fun i hi => by
    obtain rfl : i = 0 := by simp [hv] at hi; omega
    simpa [hv] using hC.first⟩
  step with carry_spec v mu h1 (by norm_num) hC.second as ⟨w, hw⟩
  have e : (1 + if mu.isSome then 1 else 0) = C.links := by rw [hC.links]; split <;> rfl
  rw [e] at hw
  refine WP.spec_mono (carry_spec w sample hw (by rw [hC.links]; split <;> omega) hC.last) fun r h => ?_
  rwa [Carry.count, hC.sampled]

theorem half_spec (hX : Files X) (hB : Fixed B) (n cnt : Usize) (hn : n.val ≤ 14)
    (hs : cnt.val = B.s) (hs' : B.s ≤ 2 ^ n.val) {l : link.BitClaim} {mu sample : Option claims.Sample}
    {message : Option (Array U64 27#usize)} (hC : CarryIs B n.val C l mu sample message)
    (h : Rep c (a + room n.val) k tr s m) : boolean.half tr n cnt l mu sample message ⦃ r tr' =>
      Agrees (Rep c a (cap - wE)) m (fun x o => ClaimIs x n.val o) r tr' ((tape c).half B n.val C gz gk s) ⦄ := by
  show boolean.half tr n cnt l mu sample message ⦃ o => Agrees (Rep c a (cap - wE)) m (fun x o => ClaimIs x n.val o) o.1 o.2 _ ⦄
  unfold boolean.half
  rw [half_cut, hC.absorbed]
  have hw : wE ≤ 4 := by decide
  refine Returns.seq (val := fun _ => ()) (rd := id)
    (absorb_links_spec h (by omega) l mu (x := (C.val 0, C.pl 0)) (y := (C.val 1, C.pl 1)) hC.first hC.second) ?_
  rintro tr1 _ s m - h
  refine Agrees.seq (res := Prod.fst) (rd := Prod.snd) (R := fun _ _ _ => True) (grind_z h) ?_ (by rintro ⟨_, _⟩ _ rfl; simp [branch_err, residual_err])
  rintro ⟨_, tr2⟩ _ _ s m rfl - h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Returns.seq (es_draw (k := wE * 7) n rfl
    (h.mono le_rfl (le_trans (by nlinarith) (links_left k)))) ?_
  rintro ⟨ro, tr3⟩ r₁ s m hro h
  simp only [uncurry_apply_pair]
  step as ⟨r0, hr0⟩
  step as ⟨t, ht⟩
  refine WP.spec_bind seven_spec fun i h7 => ?_
  refine Returns.seq (es_draw (k := 0) i h7 (h.mono le_rfl (by rw [Nat.zero_add]))) ?_
  rintro ⟨v, tr4⟩ r₂ s m hv h
  have hv1 : v.val.length = 7 := hv.1
  have := usize_big
  simp only [uncurry_apply_pair]
  step with joined_spec e.E.Insts.CoreMarkerCopy clone_eq t (alloc.vec.Vec.deref v) (by simp [ht, hv1]; omega) as ⟨rt, hrt⟩
  have hrt' : Pt IsL (alloc.vec.Vec.deref rt).val 8 fun k => if k = 0 then B.r0 else cat n.val r₁ r₂ (n.val + k - 1) := by
    have h1 : Pt IsL t.val 1 fun _ => B.r0 := ⟨by simp [ht], fun j hj => by
      obtain rfl : j = 0 := by omega
      simpa [ht, IsL, hr0] using R0_eq hB⟩
    rw [deref_val, hrt, deref_val]
    refine (h1.append hv).congr fun j _ => ?_
    rcases j with _ | j
    · rfl
    · simp [cat]
  refine Agrees.seq (res := Prod.fst) (rd := Prod.snd) (R := fun _ (x : alloc.vec.Vec e.E) y => Pt IsL x.val 63 y)
    (read_list_spec h 63#usize (by simp) (by simp)) ?_
    (by rintro ⟨_, _⟩ _ rfl; simp [branch_err, residual_err])
  rintro ⟨_, tr5⟩ g gs s m rfl hg h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.seq (res := Prod.fst) (rd := Prod.snd) (R := fun _ _ _ => True) (grind_k h) ?_ (by rintro ⟨_, _⟩ _ rfl; simp [branch_err, residual_err])
  rintro ⟨_, tr6⟩ _ _ s m rfl - h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Returns.seq (val := Prod.fst) (rd := Prod.snd) (draw_e_spec (k := wE * 3) (h.mono le_rfl (by decide))) ?_
  rintro ⟨z, tr7⟩ z' s m rfl h
  simp only [uncurry_apply_pair]
  step with subspace_values_spec as ⟨av, hav⟩
  step with carried_spec hC as ⟨ls, hls⟩
  have e : (alloc.vec.Vec.len ls).val = C.count := by simpa using hls.1
  have e3 : C.count ≤ 3 := by rw [Carry.count, hC.links]; split <;> split <;> omega
  refine Returns.seq (es_draw (k := 0) _ e (h.mono le_rfl (by rw [Nat.zero_add]; exact Nat.mul_le_mul_left _ e3))) ?_
  rintro ⟨ub, tr8⟩ u s m hu h
  simp only [uncurry_apply_pair]
  step with skip_value_spec hB g hg hav as ⟨sk, hsk⟩
  rw [← hsk]
  refine Agrees.seq (middle_spec hB h _ _ sk _ _ (toL z) (deref_val ro ▸ Pt.congr hro fun j hj => (if_pos hj).symm) hrt'
    (deref_val ls ▸ hls) (deref_val ub ▸ hu)) ?_ (by rintro ⟨_, _⟩ _ rfl; simp [branch_err, residual_err])
  rintro ⟨_, tr9⟩ x M s m rfl hx h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step with lagrange_spec hB hav as ⟨lag, hlag⟩
  exact closing_spec hX hB hC h cnt hn hs hs' lag _ hlag hrt' hx

end Refine.FlatRegistered.Code
