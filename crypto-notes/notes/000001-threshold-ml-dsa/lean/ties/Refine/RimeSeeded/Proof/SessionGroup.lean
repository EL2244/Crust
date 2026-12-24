import Refine.RimeSeeded.Proof.SessionCells
/-! # session.rs: the functions on a group, which signers and the coordinator share -/
noncomputable section
namespace Rime.Tie.Seeded.Signing
attribute [local instance] flagsForm
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Masked (Wraps Req Session Flagged Link Values)
variable [X : rime.Ext] {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ} {y : group.Group} {g : Group (G φ κ)}

theorem mu_spec (hX : Computes φ O) (h : Keyed O y g) (ctx msg : Slice U8) (hc : ctx.val.length < 256)
    (hl : 66 + ctx.val.length + msg.val.length ≤ Usize.max) :
    group.Group.mu y ctx msg ⦃ r => bytes r.val = muAt O g (bytes ctx.val) (bytes msg.val) ⦄ := by
  refine spec_mono (message_hash_spec hX y.tr ctx msg hc hl) fun r hr => ?_
  rw [hr, h.tr, muAt]
  exact (cut_take _ (by norm_num)).symm
theorem put_highs_spec (h : Keyed O y g) (x : arith.Pair) {N : Pair} (hx : IsPair (2 ^ 21) x N) (out : alloc.vec.Vec Poly)
    (hl : out.val.length + 6 ≤ Usize.max) : session.put_highs y x out ⦃ r => ∃ v, r.val = out.val ++ v ∧ v.length = 6 ∧
      ∀ i : Fin (6 * 256), coef v i = (Estimates.encodeHigh (Common.image g.A N) i).val ⦄ := by
  unfold session.put_highs
  refine spec_bind (image_spec y.a h.matrix x hx (by norm_num)) fun w hw => ?_
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (high_all_spec h.row w.slice hw.2.1) fun s ⟨h1, h2⟩ => ?_
  have h6 : s.val.length = 6 := h1.trans hw.1
  refine spec_mono (extend_spec' _ (fun a => ?_) _ _ (by simpa [h6] using hl)) fun r hr => ⟨s.val, by simpa using hr, h6, fun i => ?_⟩
  · obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI32 a fun _ _ => rfl)
    exact e
  · have e := vq_val hw i
    have b := ZMod.val_lt (Common.image g.A N i)
    have := h2 i (by rw [show (w.slice).val = w.val from rfl, hw.1]; exact i.isLt)
    rw [this, show (w.slice).val = w.val from rfl, e, Estimates.encodeHigh, Fin.val_ofNat, Nat.mod_eq_of_lt (by unfold q at b; omega)]
    push_cast; rfl
theorem opened_spec (hX : Computes φ O) (h : Keyed O y g) {b : U16} {j : Fin ρ.n} (hb : IsParty b j) (sd : Slice U8) {s : Seed}
    (hs : bytes sd.val = s.bytes) : session.opened y b sd ⦃ r => bytes r.val =
      first (O.shake256 (Estimates.Repair.Encoding.inputFlags (W := world φ κ) (.commit g.gid j s))) (64 + 1920 * ρ.K) ⦄ := by
  have := sizes ρ h.row.mem; have := big; have hK := h.row.attempts; have hl := of_bytes hs
  unfold session.opened
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_frame "commit" h.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (word_frame a1 _ (by simp at l1; omega)) fun f ⟨a2, l2⟩ => ?_
  refine spec_bind (part_frame a2 _ (by simp at l1 hl; omega)) fun f ⟨a3, _⟩ => ?_
  refine spec_bind (part_len_at h.row) fun n hn => ?_
  step as ⟨m, hm⟩
  step as ⟨k, hk⟩
  refine spec_mono (stream_frame hX a3 k) fun r hr => ?_
  rw [hr, hk, hm, hn, hK, hs, to_slice_val, ← dig_bytes, h.gid, hb]
  rfl

/-! ## Opened sums and picks -/
theorem unpad_spec (pads : Slice (alloc.vec.Vec U8)) (a len : Usize) (x : Slice Poly) (hlen : len.val = 1920)
    (hp : ∀ p ∈ pads.val, a.val + 1920 ≤ p.val.length) (hx : x.val.length = 6) (hx' : In 0 (2 ^ 10) x.val) :
    session.unpad pads a len 10#u32 x ⦃ r => r.val.length = 6 ∧ In 0 (2 ^ 10) r.val ∧ ∀ i < 1536, (coef r.val i : ZMod (2 ^ bits 1)) =
      coef x.val i - ((owned pads.val).map fun p => (((streamOf p).field a.val 10 i : ℕ) : ZMod (2 ^ bits 1))).sum ⦄ := by
  unfold session.unpad session.unpad_loop
  refine index_loop _ (fun k (s : Slice Poly) => s.val.length = 6 ∧ In 0 (2 ^ 10) s.val ∧ ∀ i < 1536, (coef s.val i : ZMod (2 ^ bits 1)) =
    coef x.val i - (((owned pads.val).take k).map fun p => (((streamOf p).field a.val 10 i : ℕ) : ZMod (2 ^ bits 1))).sum)
    _ _ _ _ (by simp) ⟨hx, hx', by simp⟩ ?_ ?_
  · rintro m it it' s hm e ⟨h1, -, h3⟩
    have hm' : m.val < pads.val.length := by simpa using hm
    have hw := hp _ (List.getElem_mem hm')
    have := pads.val[m.val].property
    unfold session.unpad_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨w, ew⟩
    subst ew
    step as ⟨i, hi⟩
    step as ⟨c, hc, hc'⟩
    have lc : c.val.length = 1920 := by simp only [Slice.length] at hc'; omega
    refine spec_bind (pack_take_spec c 10#u32 s.len (by simp) (by simp [h1, lc])) fun pad ⟨p1, p2, _⟩ => ?_
    refine spec_bind (pack_add_wrapped_spec _ _ s 10#u32 (by simp) (by simpa using p1)) fun s' ⟨q1, q2⟩ =>
      (spec_ok _).2 ⟨_, rfl, by simpa [h1] using q1, in_of fun i hi => ?_, fun j hj => ?_⟩
    · rw [q2 i (by simp only [Slice.length] at q1 ⊢; omega)]
      exact ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
    · have f := field_take (n := 192) (b := 10) ((bytes pads.val[m.val].val).drop a.val) (by norm_num) (show j < 8 * 192 from hj)
      rw [q2 j (by simp [Slice.length, h1]; omega), deref_val, p2 j (by simp [h1]; omega), List.take_add_one,
        List.getElem?_eq_getElem (by simpa [owned] using hm'), List.map_append, List.sum_append, ← sub_sub, ← h3 j hj, hc, List.slice,
        bytes_take, bytes_drop, show i.val - a.val = 10 * 192 by omega]
      simp only [show (10#u32).val = 10 from rfl, f, field_drop]
      rw [show (2 : ℤ) ^ 10 = (2 ^ bits 1 : ℕ) by rw [bits_one]; rfl, ZMod.intCast_mod]
      simp [owned, sub_eq_add_neg]
  · rintro it it' s e h
    unfold session.unpad_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [List.take_of_length_le, owned] using h⟩
variable (O g) in
/-- The sum of the pads of the listed parties. -/
def padOf (l : List (Fin ρ.n)) (sd : Fin ρ.n → Seed) : Wraps ρ := (l.map fun j => (hs O (.commit g.gid j (sd j))).2).sum
omit X in
theorem padOf_listOf (S : Finset (Fin ρ.n)) (sd : Fin ρ.n → Seed) : padOf O g (listOf S) sd = ∑ j ∈ S, (hs O (.commit g.gid j (sd j))).2 := by
  rw [padOf, ← List.sum_toFinset _ (listOf_nodup S)]
  congr 1; ext j; simp
omit X in
theorem sum_at {ι α β : Type} [AddMonoid β] (f : ι → α → β) (a : α) : ∀ l : List ι, (l.map f).sum a = (l.map (f · a)).sum
  | [] => rfl
  | x :: l => by simp [sum_at f a l]
theorem opened_sum_spec (h : Keyed O y g) (sum : Slice U8) {sm : Wraps ρ} (hsum : bytes sum.val = wraps sm)
    (pads : Slice (alloc.vec.Vec U8)) {l sd} (hp : ArePads g O pads.val l sd) (k : Usize) (hk : k.val < ρ.K) :
    session.opened_sum y sum pads k ⦃ r => IsVq 6 r.val (Estimates.dec ρ.t (sm ⟨k.val, hk⟩ - padOf O g l sd ⟨k.val, hk⟩)) ⦄ := by
  have := sizes ρ h.row.mem; have := big; have h6 := h.row.level.k
  have ls : sum.val.length = 1920 * ρ.K := by rw [of_bytes hsum, wraps_length]
  unfold session.opened_sum
  refine spec_bind (part_len_at h.row) fun n hn => ?_
  simp only [bits_at h.row, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  rw [hn] at hi hi2
  step as ⟨c, hc, hc'⟩
  have lc : c.val.length = 1920 := by simp only [Slice.length] at hc'; omega
  refine spec_bind (pack_take_spec c 10#u32 _ (by simp) (by simp [h6, lc])) fun x ⟨x1, x2, x3⟩ => ?_
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  rw [hn] at hi3
  refine spec_bind (unpad_spec pads i4 n x.slice hn (fun p hp' => ?_) (x1.trans h6) x3) fun s ⟨s1, s2, s3⟩ => ?_
  · have : bytes p.val ∈ owned pads.val := List.mem_map_of_mem hp'
    rw [hp] at this
    obtain ⟨j, -, e⟩ := List.mem_map.1 this
    rw [of_bytes e.symm, first_length]; omega
  refine spec_bind (open_all_spec h.row s s2) fun r ⟨r1, r2⟩ => (spec_ok _).2 ?_
  have hq : (0 : ℤ) < q := by norm_num [q]
  refine ⟨r1.trans s1, in_of fun i hi => ?_, funext fun j => ?_⟩
  · rw [show (alloc.vec.Vec.mk r).val = r.val from rfl] at hi ⊢
    rw [r2 i (r1 ▸ hi)]
    exact ⟨Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq⟩
  · have hj : j.val < 1536 := j.isLt
    have e : (coef s.val j : ZMod (2 ^ bits 1)) = (sm ⟨k.val, hk⟩ - padOf O g l sd ⟨k.val, hk⟩) j := by
      have f := field_take (n := 192) (b := 10) ((wraps sm).drop i.val) (by norm_num) (show j.val < 8 * 192 from hj)
      rw [s3 j hj, show (x.slice).val = x.val from rfl, x2 j (by omega), hc, List.slice, bytes_take, bytes_drop, hsum,
        show i2.val - i.val = 10 * 192 by omega]
      simp only [show (10#u32).val = 10 from rfl, f, field_drop]
      rw [hi, add_zero, field_wraps sm ⟨k.val, hk⟩ j, hp, List.map_map, padOf, Pi.sub_apply, Int.cast_natCast, ZMod.natCast_zmod_val,
        sum_at, sum_at]
      congr 3; funext p
      simp only [Function.comp, first]
      rw [hi4, hi3, field_first _ ⟨k.val, hk⟩ j, ZMod.natCast_zmod_val]; rfl
    have b := In.coef s2 (i := j) (by omega)
    have e' : coef s.val j = ((sm ⟨k.val, hk⟩ - padOf O g l sd ⟨k.val, hk⟩) j).val := by
      rw [← e, ZMod.val_intCast, Int.emod_eq_of_lt b.1 (by rw [bits_one]; exact b.2)]
    rw [vq, show (alloc.vec.Vec.mk r).val = r.val from rfl, r2 j (by omega), e', ZMod.intCast_mod, Estimates.dec]
    norm_cast
omit X in
theorem pickAt_eq (mu : Bytes) (W : Vec 6 Fq) : pickAt O g mu W = steerAt (hashAt O) g.A g.key ρ.hidden mu W := value_steer ..
theorem steer_all_spec (hX : Computes φ O) (h : Keyed O y g) (mu : Array U8 64#usize) (sum : Slice U8) {sm : Wraps ρ}
    (hsum : bytes sum.val = wraps sm) (pads : Slice (alloc.vec.Vec U8)) {l sd} (hp : ArePads g O pads.val l sd) :
    session.steer_all y mu sum pads ⦃ r => ArePicks g r.val (bytes mu.val) (fun k => Estimates.dec ρ.t (sm k - padOf O g l sd k))
      fun k => pickAt O g (bytes mu.val) (Estimates.dec ρ.t (sm k - padOf O g l sd k)) ⦄ := by
  have := sizes ρ h.row.mem; have := big; have hK := h.row.attempts
  unfold session.steer_all session.steer_first session.steer_first_loop
  refine index_loop _ (fun m (v : alloc.vec.Vec (Option rime.steer.Pick)) => v.val.length = m ∧ ∀ k : Fin ρ.K, k.val < m →
    Option.Rel (fun x z => IsPick x (cells g.A ρ.hidden (Estimates.dec ρ.t (sm k - padOf O g l sd k))) (bytes mu.val) z) v.val[k.val]!
      (pickAt O g (bytes mu.val) (Estimates.dec ρ.t (sm k - padOf O g l sd k)))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro m it it' v hm e ⟨h1, h2⟩
    unfold session.steer_first_loop.body session.steer_one
    simp only [e, bind_tc_ok, bind_assoc_eq]
    refine spec_bind (opened_sum_spec h sum hsum pads hp m (by omega)) fun w hw => ?_
    refine spec_bind (steer_spec hX _ _ _ _ _ mu _ h.row.level h.table (by rw [h.row.hidden]; omega) h.row.filter rfl
      (by simpa using hw)) fun o ho => ?_
    step as ⟨v', hv⟩
    refine ⟨_, rfl, by simp [hv, h1], fun k hk => ?_⟩
    rw [hv]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | c
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
      exact h2 k c
    · have hmK : m.val < ρ.K := by omega
      obtain rfl : k = ⟨m.val, hmK⟩ := Fin.ext c
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by simp [h1]), pickAt_eq]
      simpa [h1, h.row.hidden] using ho
  · rintro it it' v e ⟨h1, h2⟩
    unfold session.steer_first_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1.trans hK, fun k => h2 k (by rw [hK]; exact k.isLt)⟩
section
variable {picks : Slice (Option rime.steer.Pick)} {mu : Bytes} {W : Fin ρ.K → Vec 6 Fq} {p : Fin ρ.K → Option Pick}
omit X in
theorem ArePicks.isSome (h : ArePicks g picks.val mu W p) (k : Fin ρ.K) : (picks.val[k.val]!).isSome = (p k).isSome := by
  have := h.2 k
  generalize picks.val[k.val]! = a, p k = b at this
  cases this <;> rfl
omit X in
theorem some_spec (h : ArePicks g picks.val mu W p) : session.some picks ⦃ r => r = true ↔ ∃ k, (p k).isSome ⦄ := by
  unfold session.some session.some_loop
  refine index_loop _ (fun m (b : Bool) => b = true ↔ ∃ k : Fin ρ.K, k.val < m ∧ (p k).isSome) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro m it it' b hm e hb
    have hm' : m.val < ρ.K := by simpa [h.1] using hm
    unfold session.some_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index picks m (by rw [h.1]; exact hm')) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.or_eq_true, hb, ho, show ∀ o : Option rime.steer.Pick, core.option.Option.is_some o = o.isSome from fun _ => rfl,
      h.isSome ⟨m.val, hm'⟩]
    refine ⟨fun c => c.elim (fun ⟨k, a, b⟩ => ⟨k, by omega, b⟩) fun b => ⟨_, by simp, b⟩, fun ⟨k, a, b⟩ => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 a with c | c
    exacts [.inl ⟨k, c, b⟩, .inr (by rwa [show (⟨m.val, hm'⟩ : Fin ρ.K) = k from Fin.ext c.symm])]
  · intro it it' b e hb
    unfold session.some_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hb.trans ⟨fun ⟨k, _, b⟩ => ⟨k, b⟩, fun ⟨k, b⟩ => ⟨k, by simp [h.1], b⟩⟩⟩
omit X in
theorem hashes_spec (h : ArePicks g picks.val mu W p) (hK : ρ.K ≤ 512) (len : Usize) (hl : len.val = 48) : session.hashes picks len
    ⦃ r => bytes r.val = (List.ofFn fun k => (p k).elim (List.replicate 48 0) (·.ctilde)).flatten ∧ r.val.length = 48 * ρ.K ⦄ := by
  have := big
  unfold session.hashes session.hashes_loop
  refine index_loop _ (fun m (v : alloc.vec.Vec U8) => v.val.length = 48 * m ∧
    bytes v.val = ((List.ofFn fun k => (p k).elim (List.replicate 48 0) (·.ctilde)).take m).flatten) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro m it it' v hm e ⟨h1, h2⟩
    have hm' : m.val < ρ.K := by simpa [h.1] using hm
    unfold session.hashes_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index picks m (by rw [h.1]; exact hm')) fun o ho => ?_
    have c := h.2 ⟨m.val, hm'⟩
    rw [← ho] at c
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hm'), List.flatten_append, ← h2, List.getElem_ofFn]
    generalize p ⟨m.val, _⟩ = z at c ⊢
    cases c with
    | none =>
      unfold session.put_hash
      simp only [bind_assoc_eq]
      refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun u hu => ?_
      step as ⟨v', hv⟩
      · simp [hu.1]; omega
      refine ⟨_, rfl, by simp [hv, hu.1]; omega, ?_⟩
      rw [hv, bytes_append, deref_val, hu.1, hl]; rfl
    | some c =>
      unfold session.put_hash
      have := c.ctilde.2
      step as ⟨v', hv⟩
      · simp; omega
      exact ⟨_, rfl, by simp [hv]; omega, by simp [hv, c.ctilde.1]⟩
  · rintro it it' v e ⟨h1, h2⟩
    unfold session.hashes_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [h.1, List.take_of_length_le] using h2, by simpa [h.1] using h1⟩
theorem challenges_spec (hX : Computes φ O) (h : Keyed O y g) (ssid : Array U8 64#usize) (hp : ArePicks g picks.val mu W p) :
    session.challenges y ssid picks ⦃ r => dig r = labelAt O (dig ssid) p ⦄ := by
  have := sizes ρ h.row.mem; have := big
  unfold session.challenges
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_frame "challenges" h.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (hashes_spec hp (by omega) _ h.row.level.hash) fun v ⟨v1, v2⟩ => ?_
  refine spec_bind (part_frame a1 _ (by simp at l1 ⊢; omega)) fun f ⟨a2, _⟩ => ?_
  refine spec_mono (public_frame hX a2 _) fun r hr => dig_of ?_
  rw [hr, deref_val, v1, to_slice_val, ← dig_bytes]
  rfl
end
end Rime.Tie.Seeded.Signing
