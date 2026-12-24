import Refine.SeedEngineFirm.Proof.Account.Tail
/-! # The coordinator and the holders -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Account
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Book overTwo IsPile ArePiles PileOn Each IsBook)
open Refine.SeedEngine.Batch.Proof.Relay (branch_ok branch_err passed_on)
open Sheet (add_bytes byte_cast four_bytes rings_val lend lend' fits_spec)
open Refine.Mldsa (Gives)
open Sheet (kept_on rules)
variable {v : firm.account.shape.Shape} {s : Shape}

theorem sig_val : firm.claims.SIGNATURE_BYTES.val = 4627 := by unfold firm.claims.SIGNATURE_BYTES; rfl
theorem head_val : firm.account.shape.HEAD.val = 131 := by unfold firm.account.shape.HEAD; rfl
theorem one_at (j : Usize) {n : ℕ} (e : j.val = n) (h : n < 32) : (1#u32 <<< j : Result U32) ⦃ r => r = Build.set (2 ^ n) ⦄ := by
  have : 2 ^ n < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) h
  step as ⟨r, hr⟩
  exact UScalar.eq_of_val_eq ((by rw [hr, e, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by simpa [U32.size, U32.numBits] using this)] : r.val = 2 ^ n).trans
    (u32_mk_val _ this).symm)
theorem from_bytes (b : Slice U8) (a : Usize) (h : a.val ≤ b.val.length) : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b ⟨a⟩
    ⦃ x => bytes x.val = (bytes b.val).drop a.val ∧ x.val.length = b.val.length - a.val ⦄ := by
  step as ⟨x, hx⟩
  simp [hx, bytes_drop]
theorem upto_bytes (b : Slice U8) (a : Usize) (h : a.val ≤ b.val.length) : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) b ⟨a⟩
    ⦃ x => bytes x.val = (bytes b.val).take a.val ⦄ := by
  step as ⟨x, hx⟩
  simp [hx, bytes_take, List.slice]
theorem byte_at (b : Slice U8) (i : Usize) (h : i.val < b.val.length) : Slice.index_usize b i ⦃ x => x.val = ((bytes b.val).getD i.val 0).val ⦄ :=
  spec_mono (Slice.index_usize_spec b i h) fun x e => by rw [bytes_getD h, e]
theorem holds_none (W : Words64) (O : Rosters) {r b} (h : IsRoster r b) (j : Usize) (sm : Array U8 64#usize) (sig : Slice U8) :
    firm.claims.Roster.holds r .Summary j sm (Std.Array.empty U8).to_slice sig ⦃ x => (x = true ↔ Signs b .Summary j.val (bytes sm.val) [] (bytes sig.val)) ⦄ :=
  ((O W).2.2 r b h).2.2 _ j sm _ sig (by simp)

variable (W : Words64) (O : Rosters) {r b} (hr : IsRoster r b) (kid : Array U8 64#usize) (case x : Slice U8)
include W O hr
theorem signed_spec : firm.account.prover.signed r kid case x ⦃ z =>
    Matches (fun a v => (a.1.val, bytes a.2.val) = v) z (signedBy b (bytes kid.val) (bytes case.val) (bytes x.val)) ⦄ := by
  have := umax W
  have := sig_val
  have := head_val
  unfold firm.account.prover.signed signedBy
  simp only [bytes_length]
  step as ⟨n, hn⟩
  split
  · rw [if_pos (.inl (by scalar_tac))]; exact (spec_ok _).2 rfl
  refine spec_bind (most_spec W).2 fun m hm => ?_
  split
  · rw [if_pos (.inr (by scalar_tac))]; exact (spec_ok _).2 rfl
  rw [if_neg (by scalar_tac)]
  refine spec_bind (byte_at x _ (by scalar_tac)) fun j hj => ?_
  simp only [lift, bind_tc_ok]
  step as ⟨e, he⟩
  have he' : e.val = x.val.length - 4627 := by scalar_tac
  refine spec_bind (upto_bytes x e (by omega)) fun u hu => spec_bind (summary_spec kid case u) fun sm hsm => ?_
  refine spec_bind (from_bytes x e (by omega)) fun w hw => spec_bind (holds_none W O hr _ sm w) fun c hc => ?_
  have ej : (UScalar.cast .Usize j).val = ((bytes x.val).getD 0 0).val := by rw [U8.cast_Usize_val_eq, hj]; rfl
  rw [hsm, hu, hw.1, ej, he'] at hc
  split
  · rw [if_pos (hc.1 ‹_›)]; exact (spec_ok _).2 (by rw [← he', ← hu, ← hsm, ← ej]; rfl)
  · rw [if_neg (mt hc.2 ‹_›)]; exact (spec_ok _).2 rfl
/-- The result is the account or the fault y. -/
def Summed (y : Except firm.Fault (ℕ × List Ring × Bytes × Bytes)) (z : core.result.Result firm.account.prover.Account firm.Fault) : Prop := match z, y with
  | .Ok a, .ok v => accountIn a = v
  | .Err e, .error e' => e = e'
  | _, _ => False
theorem summarize_spec (H : Prove.Piled) (B : Prove.Books) {a p y} (ha : IsSheet a p) (room : p.Room 0) (hj : p.j < 32)
    (hy : summarized b (bytes kid.val) (bytes case.val) p (bytes x.val) = some y) : firm.account.prover.summarize r kid case a x ⦃ Summed y ⦄ := by
  have := umax W
  have := sig_val
  have small : entries p.book < 2 ^ 30 := by have := room.2.1; omega
  have one := one_at a.j ha.fixed.2.1 hj
  unfold firm.account.prover.summarize
  refine spec_bind (of_spec W B ha.book.1 ha.book.2.1 small) fun o ho => ?_
  rw [summarized] at hy
  rcases e : shapeOf p.book with _ | s <;> rw [e] at ho hy <;> rcases o with v | _
  · cases ho
  · obtain rfl := Option.some.inj hy; exact (spec_ok _).2 rfl
  swap
  · cases ho
  have := parts_le ho
  refine spec_bind (fits_spec ha none) fun f hf => ?_
  split
  swap
  · rw [Option.filter_some, if_neg fun c => ‹¬ f = true› (hf.2 (of_decide_eq_true c).1)] at hy
    obtain rfl := Option.some.inj hy; exact (spec_ok _).2 rfl
  refine spec_bind (most_spec W).2 fun m hm => ?_
  split
  · rw [Option.filter_some, if_neg (by simp; scalar_tac)] at hy
    obtain rfl := Option.some.inj hy; exact (spec_ok _).2 rfl
  rw [Option.filter_some, if_pos (by simp; exact ⟨hf.1 ‹_›, by scalar_tac⟩)] at hy
  simp only [Option.elim, bytes_length] at hy
  refine spec_bind (parts_spec W ho) fun parts hp => spec_bind (all_bytes_spec W ho parts.deref (by rwa [deref_val]) _ (by simp)) fun n hn => ?_
  have hn : n.val = (s.parts.map partBytes).sum := by simpa using hn
  step as ⟨k, hk⟩
  split
  · rw [if_neg (by scalar_tac)] at hy
    obtain rfl := Option.some.inj hy
    exact spec_bind one fun _ e => (spec_ok _).2 (by rw [e]; rfl)
  have len : x.val.length = n.val + 4627 := by scalar_tac
  rw [if_pos (hn ▸ len), ← hn] at hy
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
  refine spec_bind (tail_of_spec W H ho B kid case ha small (shape_blocks e) x (by omega) hz) fun t ht => ?_
  rcases t with t | c <;> rcases z with c' | z
  · cases ht
  · obtain ⟨rfl, lt⟩ := ht
    simp only [lift, bind_tc_ok]
    generalize hq : summaryOf _ _ (bytes t.val) = q
    refine spec_bind (summary_spec kid case t.deref) fun sm hsm => spec_bind (from_bytes x n (by omega)) fun w hw =>
      spec_bind (holds_none W O hr _ sm w) fun c hc => ?_
    rw [deref_val, hq] at hsm
    rw [hsm, hw.1, ha.fixed.2.1] at hc
    split
    · rw [if_pos (hc.1 ‹_›)]
      refine spec_bind (from_bytes x n (by omega)) fun w' hw' => spec_bind (add_bytes W t w' (by omega)) fun t' ht' => spec_bind (ringsOf_spec W ho) fun g hg => ?_
      exact (spec_ok _).2 (by simp only [Summed, accountIn, hg, hsm, ht'.1, hw'.1, ha.fixed.2.1])
    · rw [if_neg (mt hc.2 ‹_›)]
      exact spec_bind one fun _ e => (spec_ok _).2 (by rw [e]; rfl)
  · obtain rfl : c = c' := ht
    cases c <;> exact spec_bind one fun _ e => (spec_ok _).2 (by simp [Summed, e])
  · cases ht
omit O hr in
theorem marks_spec (C : Certifies) : firm.account.prover.rings x ⦃ z => let mark := ((bytes x.val).getD 2 0).val
    Matches (·.val = ·) z (if 131 ≤ x.val.length ∧ mark ≠ 0 ∧ mark < 64 then .ok (markedBy mark) else .error .Malformed) ⦄ := by
  have := head_val
  have := count_val
  unfold firm.account.prover.rings
  dsimp only
  split
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  have at' : Slice.index_usize x 2#usize ⦃ a => a.val = ((bytes x.val).getD 2 0).val ⦄ := byte_at x _ (by scalar_tac)
  refine spec_bind at' fun a ha => ?_
  split
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  refine spec_bind at' fun c hc => ?_
  step as ⟨d, hd⟩
  rw [Nat.shiftRight_eq_div_pow, this] at hd
  have z : (d != 0#u8) = true ↔ 64 ≤ c.val := by rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, hd]; simp
  split
  · rw [if_neg fun q => by have := z.1 ‹_›; omega]; exact (spec_ok _).2 rfl
  rw [if_pos ⟨by scalar_tac, by rw [← ha]; scalar_tac, by have := mt z.2 ‹_›; omega⟩]
  exact spec_bind at' fun e he => spec_bind ((C W).1 e) fun l hl => (spec_ok _).2 (he ▸ hl)
omit O hr in
theorem digests_spec (a n : Usize) (h : a.val + 64 * n.val ≤ x.val.length) : firm.account.holder.digests x a n ⦃ o => o.val.length = n.val ∧
    ∀ i < o.val.length, bytes o.val[i]!.val = ((bytes x.val).drop (a.val + 64 * i)).take 64 ⦄ := by
  have := x.property
  unfold firm.account.holder.digests firm.account.holder.digests_loop
  refine spec_bind (fromElem_spec _ _ (array_clone _) n) fun o ho => spec_mono (set_loop (·.val) _ (fun i (d : Array U8 64#usize) =>
    bytes d.val = ((bytes x.val).drop (a.val + 64 * i)).take 64) (fun _ => True) _ n o (by simp) (by simp [ho]) trivial ?_ ?_) fun r hr => ?_
  · intro i it it' u _ hi c l _ _
    simp only [firm.account.holder.digests_loop.body, c, bind_tc_ok]
    refine spec_bind (lend u i (by rw [l, ho]; simpa using hi)) fun ⟨d, back⟩ ⟨_, e2⟩ => spec_bind (Polys.lend_array d) fun ⟨s, b2⟩ ⟨e3, e4⟩ => ?_
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨w, hw, lw⟩
    have lw : w.val.length = 64 := by simp [Slice.length] at lw; omega
    refine spec_bind (Polys.copy_spec _ s w (by rw [e3, lw]; simp)) fun t ht => (spec_ok _).2 ⟨_, _, rfl, e2 _, ?_⟩
    rw [ht, e4 w lw, hw, List.slice, bytes_take, bytes_drop, h2, h1, show i5.val - (a.val + 64 * i.val) = 64 by omega]
  · intro it it' u c
    simp [firm.account.holder.digests_loop.body, c]
  · have l : r.val.length = n.val := by rw [hr.1, ho]; simp
    exact ⟨l, fun i hi => hr.2.2.1 i (by simp) (l ▸ hi)⟩
/-- The rings and counts of the values at the end of a tail. -/
def listed (s : Shape) : List (Ring × ℕ) := s.rings.flatMap fun i => [(accountRings[i]!, if s.blocks[i]! = [] then 0 else 1), (accountRings[i]!, 1)]
omit W O hr in
theorem listed_at (s : Shape) : (listed s).length = 2 * s.rings.length ∧ ∀ k (h : k < s.rings.length),
    (listed s)[2 * k]! = (accountRings[s.rings[k]]!, if s.blocks[s.rings[k]]! = [] then 0 else 1) ∧ (listed s)[2 * k + 1]! = (accountRings[s.rings[k]]!, 1) := by
  unfold listed
  generalize s.rings = l
  induction l with
  | nil => exact ⟨rfl, nofun⟩
  | cons a l ih =>
    refine ⟨by simp [ih.1]; omega, fun k h => ?_⟩
    rcases k with _ | k
    exacts [⟨rfl, rfl⟩, ih.2 k (by simpa using h)]
omit O hr in
theorem ends_in_spec (h : IsShape v s) (a : Usize) (ha : a.val = 131 + 64 * (s.levels + 2)) (hx : s.tail ≤ x.val.length) :
    firm.account.holder.ends_in v x a ⦃ o => Matches (fun d y => y.length = (listed s).length ∧ Read (listed s) d.val y) o
      (orElse .Malformed (vectorsIn (listed s) ((bytes x.val).drop a.val))) ⦄ := by
  have := umax W
  have := x.property
  have := h.nodup.2.1
  obtain ⟨l1, l2⟩ := listed_at s
  unfold firm.account.holder.ends_in firm.account.holder.ends_in_loop
  refine span_loop stepsSize _ (fun k (u : Usize × alloc.vec.Vec store.Data) => u.2.val.length = 2 * k ∧ ∃ n, u.1.val = a.val + n ∧
    n = ((s.rings.take k).map fun i => ringBytes accountRings[i]! 1 * if s.blocks[i]! = [] then 1 else 2).sum ∧
    Reading (listed s) ((bytes x.val).drop a.val) (2 * k) n u.2.val) _ _ _ _ ⟨rfl, 0, rfl, rfl, .start ..⟩ ?_ ?_
  · rintro k it it' ⟨at', o⟩ - hk c ⟨h1, n, h2, h3, h4⟩
    rw [len_nats h.rings] at hk
    have le := ((List.take_sublist (k.val + 1) s.rings).map fun i => ringBytes accountRings[i]! 1 * if s.blocks[i]! = [] then 1 else 2).sum_le_sum
      fun _ _ => Nat.zero_le _
    rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append, ← h3, List.map_singleton, List.sum_singleton] at le
    dsimp only at h1 h2 h4
    simp only [firm.account.holder.ends_in_loop.body, c, bind_tc_ok, lift]
    refine spec_bind (h.ring_at k hk) fun i ⟨ei, hi⟩ => spec_bind (rings_at i hi) fun g hg => spec_bind (h.has i _ hi) fun f hf => ?_
    obtain ⟨q1, q2⟩ := l2 _ hk
    rw [← ei, ← hg] at q1 q2 le
    obtain ⟨ok, -, z⟩ := account_ok hi
    rw [← hg] at ok z
    generalize hn : UScalar.cast_fromBool .Usize f = cnt
    have ec : cnt.val = if s.blocks[i.val]! = [] then 0 else 1 := by
      rw [show (0#usize).val = 0 from rfl, List.length_pos_iff] at hf
      rw [← hn]
      cases f
      · rw [if_pos (by_contra fun e => nomatch hf.2 e)]; simp
      · rw [if_neg (hf.1 rfl)]; simp
    have eb : ringBytes g cnt.val = cnt.val * ringBytes g 1 ∧ (ringBytes g 1 * if s.blocks[i.val]! = [] then 1 else 2) = (cnt.val + 1) * ringBytes g 1 ∧
      cnt.val ≤ 1 := by rw [ec]; split_ifs <;> simp [z, Nat.mul_comm]
    rw [eb.2.1, Nat.add_mul] at le
    have tl : a.val + (s.rings.map fun i => ringBytes accountRings[i]! 1 * if s.blocks[i]! = [] then 1 else 2).sum ≤ x.val.length := ha ▸ hx
    refine spec_bind (Pₘ := fun u => match u.1 with
      | .Ok e => e.val = a.val + (n + (cnt.val + 1) * ringBytes g 1) ∧ u.2.val.length = 2 * (k.val + 1) ∧
        Reading (listed s) ((bytes x.val).drop a.val) (2 * (k.val + 1)) (n + (cnt.val + 1) * ringBytes g 1) u.2.val
      | .Err e => e = .Malformed ∧ vectorsIn (listed s) ((bytes x.val).drop a.val) = none) ?_ ?_
    · unfold firm.account.holder.end_in
      refine spec_bind (ringBytes_spec W g _ ok.ok (by simp)) fun len hl => ?_
      replace hl : len.val = ringBytes g 1 := hl
      refine spec_bind (Usize.mul_spec (by rw [hl]; omega)) fun m hm => range_bytes x at' m (by rw [hm, hl]; omega) fun y hy _ => ?_
      refine spec_bind (h4.next W (by omega) cnt (by rw [← get_eq, q1, ec]) ok.ok (by omega) y (by rw [hy, hm, hl, eb.1, List.drop_drop, h2])) fun r1 e1 => ?_
      rcases r1 with u | u <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok]
      swap
      · exact (spec_ok _).2 e1
      refine spec_bind (alloc.vec.Vec.push_spec o u (by omega)) fun o1 p1 => spec_bind (Usize.mul_spec (by rw [hl]; omega)) fun m2 hm2 => ?_
      refine spec_bind (Usize.add_spec (by rw [hm2, hl]; omega)) fun i3 e3 => spec_bind (Usize.add_spec (by simp; omega)) fun i4 e4 => ?_
      replace e4 : i4.val = cnt.val + 1 := e4
      refine spec_bind (Usize.mul_spec (by rw [e4, hl, Nat.add_mul]; omega)) fun i5 e5 => spec_bind (Usize.add_spec (by rw [e5, e4, hl, Nat.add_mul]; omega)) fun i6 e6 => ?_
      rw [e5, e4, hl, Nat.add_mul] at e6
      rw [hm2, hl] at e3
      step as ⟨y2, hy2⟩
      refine spec_bind (e1.next W (by omega) 1#usize (by rw [← get_eq, q2]; rfl) ok.ok (by simp) y2 (by
        rw [hy2, List.slice, bytes_take, bytes_drop, List.drop_drop, eb.1, ← Nat.add_assoc, ← h2, ← e3]; congr 1; simp; omega)) fun r2 e2 => ?_
      rcases r2 with u2 | u2 <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok]
      swap
      · exact (spec_ok _).2 e2
      refine spec_bind (alloc.vec.Vec.push_spec o1 u2 (by simp [p1]; omega)) fun o2 p2 => spec_bind (Usize.add_spec (by simp; omega)) fun i7 e7 => ?_
      replace e7 : i7.val = cnt.val + 1 := e7
      refine spec_bind (Usize.mul_spec (by rw [e7, hl, Nat.add_mul]; omega)) fun i8 e8 => spec_bind (Usize.add_spec (by rw [e8, e7, hl, Nat.add_mul]; omega)) fun i9 e9 => ?_
      refine (spec_ok _).2 ⟨by rw [e9, e8, e7, hl, h2, Nat.add_assoc], by simp [p2, p1, h1]; omega, ?_⟩
      rw [p2, p1, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, ← eb.1]
      exact e2
    rintro ⟨r1, o'⟩ hr
    rcases r1 with e | e <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok, uncurry_apply_pair]
    · refine (spec_ok _).2 (.inl ⟨_, rfl, hr.2.1, _, hr.1, ?_, hr.2.2⟩)
      rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append, ← h3, List.map_singleton, List.sum_singleton, ← ei, ← hg, eb.2.1]
    · exact (spec_ok _).2 (.inr ⟨_, rfl, by rw [hr.2]; exact hr.1⟩)
  · rintro it it' ⟨at', o⟩ c ⟨-, n, -, -, h4⟩
    simp only [firm.account.holder.ends_in_loop.body, c, bind_tc_ok]
    rw [show 2 * max (0#usize).val v.rings.len.val = (listed s).length by rw [l1, len_nats h.rings]; simp] at h4
    obtain ⟨u, h1, h2, h3⟩ := h4.done
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1]; exact ⟨h2, h3⟩⟩

end Refine.SeedEngineFirm.Proof.Account
