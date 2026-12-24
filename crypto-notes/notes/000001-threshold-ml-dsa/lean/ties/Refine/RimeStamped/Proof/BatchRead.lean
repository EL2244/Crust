import Refine.RimeStamped.Proof.BatchBegin
import Refine.Rime87.Proof.SessionModes
/-! # batch.rs: one Sign value -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Batch
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Mldsa87.Encoding Sess
variable {K : ℕ}

/-! ## Responses in a row -/
/-- The number of bits set below n. -/
def cnt (f : ℕ → Bool) (n : ℕ) : ℕ := ((List.range n).filter f).length
theorem cnt_succ (f : ℕ → Bool) (n : ℕ) : cnt f (n + 1) = cnt f n + (f n).toNat := by
  simp only [cnt, List.range_succ, List.filter_append, List.length_append]
  cases h : f n <;> simp [h]
theorem cnt_le (f : ℕ → Bool) (n : ℕ) : cnt f n ≤ n := (List.length_filter_le ..).trans (by simp)
theorem cnt_mono (f : ℕ → Bool) {n m : ℕ} (h : n ≤ m) : cnt f n ≤ cnt f m := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [cnt_succ]; omega
theorem field_at (Y : Bytes) (c i : ℕ) : (streamOf (Y.drop (5152 * c))).field 0 23 i = (streamOf Y).field 0 23 (1792 * c + i) := by
  rw [field_drop, show 1792 * c + i = 8 * (224 * c) + i by ring, field_shift]; congr 1; ring
/-- Response number c of the string Y. -/
def resp (Y : Bytes) (c : ℕ) : Vec 7 Fq := fun i => ((streamOf Y).field 0 23 (1792 * c + i) : ℕ)
theorem told_split (Y : Bytes) (f : ℕ → Bool) : ∀ n, 5152 * cnt f n ≤ Y.length → (∀ i < 1792 * cnt f n, (streamOf Y).field 0 23 i < q) →
    Y.take (5152 * cnt f n) = toldTo (fun m => if f m then some (resp Y (cnt f m)) else none) n
  | 0, _, _ => rfl
  | n + 1, hl, h => by
    rw [cnt_succ] at hl h ⊢
    rw [toldTo_succ, ← told_split Y f n (by omega) fun i hi => h i (by omega)]
    cases e : f n
    · simp [told_none]
    · rw [e, Bool.toNat_true] at hl h
      have := responseBytes_of (Y.drop (5152 * cnt f n)) (by rw [List.length_drop]; omega) fun i hi => by rw [field_at]; exact h _ (by omega)
      simp only [field_at] at this
      rw [if_pos rfl, told_some, Bool.toNat_true, mul_add, mul_one, List.take_add, ← this]; rfl
theorem told_length (z : ℕ → Option (Vec 7 Fq)) : ∀ n, (toldTo z n).length = 5152 * cnt (fun m => (z m).isSome) n
  | 0 => rfl
  | n + 1 => by
    rw [toldTo_succ, List.length_append, told_length z n, cnt_succ]
    cases z n <;> simp [told_none, told_some, mul_add]
theorem told_small (z : ℕ → Option (Vec 7 Fq)) : ∀ n rest, ∀ i < 1792 * cnt (fun m => (z m).isSome) n,
    (streamOf (toldTo z n ++ rest)).field 0 23 i < q
  | 0, _, _, h => absurd h (by simp [cnt])
  | n + 1, rest, i, h => by
    rw [toldTo_succ, List.append_assoc]
    by_cases c : i < 1792 * cnt (fun m => (z m).isSome) n
    · exact told_small z n _ i c
    rw [cnt_succ] at h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
    rw [← field_at, List.drop_left' (told_length z n)]
    cases e : z n with
    | none => simp [e] at h
    | some w =>
      rw [e] at h
      rw [told_some, field_response w rest ⟨j, by simp at h; omega⟩]; exact ZMod.val_lt _

/-! ## Sums and bits by attempt -/
/-- v holds Z, with values from -1 on. -/
def Loose (v : List Poly) (Z : Vec 7 Fq) : Prop := v.length = 7 ∧ In (-1) q v ∧ vq 7 v = Z
theorem loose_of {v Z} (h : IsVq 7 v Z) : Loose v Z := ⟨h.1, fun p hp j hj => ⟨le_trans (by decide) (h.2.1 p hp j hj).1, (h.2.1 p hp j hj).2⟩, h.2.2⟩
theorem add_loose (v acc : Slice Poly) {x y : Vec 7 Fq} (hv : Loose v.val x) (ha : Loose acc.val y) :
    arith.add_mod 1#i32 v acc ⦃ r => IsVq 7 r.val (y + x) ⦄ := by
  refine spec_mono (add_mod_coef _ v acc (hv.1.trans ha.1.symm) fun i hi => ?_) fun r ⟨h1, h2⟩ => ?_
  · have a := in_iff.1 hv.2.1 i (by rw [hv.1, ← ha.1]; exact hi)
    have b := in_iff.1 ha.2.1 i hi
    have : (q : ℤ) = 8380417 := rfl
    rw [show (1#i32).val = 1 from rfl, one_mul, abs_lt]; omega
  · rw [ha.1] at h1 h2
    exact isVq_of h1 h2 fun i => by simp [← ha.2.2, ← hv.2.2, vq]
abbrev Sums (K : ℕ) (l : List (alloc.vec.Vec Poly)) (Z : ℕ → Vec 7 Fq) : Prop := Kept (fun k v => Loose v.val (Z k)) K l
abbrev Bits (K : ℕ) (l : List U8) (f : ℕ → Bool) : Prop := Kept (fun k b => b.val = (f k).toNat) K l
theorem kept_set {T : Type} [Inhabited T] {P P' : ℕ → T → Prop} {l : List T} (h : Kept P K l) {i : ℕ} {x : T} (hx : P' i x)
    (rest : ∀ k, k ≠ i → ∀ y, P k y → P' k y) (hi : i < K) : Kept P' K (l.set i x) := by
  refine ⟨by rw [List.length_set, h.1], fun k hk => ?_⟩
  by_cases c : k = i
  · subst c; simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (h.1 ▸ hi)] using hx
  · simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using rest k c _ (h.2 k hk)
variable [rime.Ext] {f : ℕ → Bool}
theorem counted_spec (hK : K ≤ 256) (bits : Slice U8) (hb : Bits K bits.val f) (picks : Slice (Option rime.steer.Pick)) (hp : picks.val.length = K) :
    batch.counted bits picks ⦃ n fine => n.val = cnt f K ∧ (fine = true ↔ ∀ k < K, f k → (picks.val[k]!).isSome) ⦄ := by
  have := big
  unfold batch.counted batch.counted_loop
  refine index_loop _ (fun i (s : Usize × Bool) => s.1.val = cnt f i ∧ (s.2 = true ↔ ∀ k < i, f k → (picks.val[k]!).isSome)) _ _ _ _
    (by simp) (by simp [cnt]) ?_ ?_
  · rintro i it it' ⟨n, fine⟩ hi e ⟨h1, h2⟩
    have hi : i.val < K := by simpa [hb.1] using hi
    have := cnt_le f i.val; have b := hb.2 _ hi; have := Bool.toNat_le (f i.val)
    dsimp only at h1 h2 b
    unfold batch.counted_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (slice_index _ i (hb.1 ▸ hi)) fun a ha => ?_
    rw [← ha] at b
    step as ⟨n', hn⟩
    refine spec_bind (slice_index _ i (hb.1 ▸ hi)) fun a' ha' => spec_bind (Pₘ := fun c : Bool => c = true ↔ (f i.val → (picks.val[i.val]!).isSome)) ?_
      fun c hc => (spec_ok _).2 ⟨_, rfl, by rw [cnt_succ, ← h1, ← b]; simpa using hn, ?_⟩
    · obtain rfl : a' = a := ha'.trans ha.symm
      split_ifs with z
      · refine (spec_ok _).2 ⟨fun _ c => ?_, fun _ => rfl⟩
        rw [z, c] at b; cases b
      · refine spec_bind (slice_index _ i (by omega)) fun o ho => (spec_ok _).2 ?_
        rw [ho]
        refine ⟨fun h _ => h, fun h => h ?_⟩
        cases c : f i.val
        · rw [c] at b; exact absurd (by scalar_tac) z
        · rfl
    · rw [Bool.and_eq_true, h2, hc]
      exact ⟨fun h k hk => (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (h.1 k) fun c => c ▸ h.2, fun h => ⟨fun k hk => h k (by omega), h _ (by omega)⟩⟩
  · rintro it it' ⟨n, fine⟩ e h
    unfold batch.counted_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hb.1] using h⟩
theorem add_responses_spec (hK : K ≤ 256) (l : Usize) (hl : l.val = 7) (bits : Slice U8) (hb : Bits K bits.val f) (z : Slice Poly) {R : ℕ → Vec 7 Fq}
    (hz : z.val.length = 7 * cnt f K) (hR : ∀ c < cnt f K, Loose ((z.val.drop (7 * c)).take 7) (R c))
    (sums : Slice (alloc.vec.Vec Poly)) (every : Slice U8) {Z E} (hs : Sums K sums.val Z) (he : Bits K every.val E) :
    batch.add_responses l bits z sums every ⦃ sums' every' =>
      Sums K sums'.val (fun k => Z k + if f k then R (cnt f k) else 0) ∧ Bits K every'.val fun k => E k && f k ⦄ := by
  have := big
  let I (i : ℕ) (s : Slice (alloc.vec.Vec Poly) × Slice U8 × Usize) : Prop := s.2.2.val = 7 * cnt f i ∧
    Sums K s.1.val (fun k => Z k + if k < i ∧ f k then R (cnt f k) else 0) ∧ Bits K s.2.1.val fun k => E k && (decide (i ≤ k) || f k)
  unfold batch.add_responses batch.add_responses_loop
  refine index_loop _ I _ _ _ _ (by simp) ⟨by simp [cnt], by simpa using hs, by simpa using he⟩ ?_ ?_
  · rintro i it it' ⟨s, ev, p⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < K := by simpa [hb.1] using hi
    have := cnt_le f K; have b := hb.2 _ hi; have up := cnt_mono f (show i.val + 1 ≤ K from hi)
    rw [cnt_succ] at up
    dsimp only at h1 h2 h3 b
    unfold batch.add_responses_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine spec_bind (slice_index _ i (hb.1 ▸ hi)) fun a ha => ?_
    rw [← ha] at b
    refine spec_bind (Pₘ := fun r : Slice (alloc.vec.Vec Poly) × Usize => r.2.val = 7 * cnt f (i.val + 1) ∧
      Sums K r.1.val fun k => Z k + if k < i.val + 1 ∧ f k then R (cnt f k) else 0) ?_ ?_
    · rw [cnt_succ]
      have other k (hk : k ≠ i.val) : (k < i.val + 1 ∧ f k) ↔ (k < i.val ∧ f k) := and_congr_left' (by omega)
      split_ifs with c
      · have t : f i.val = true := by
          cases d : f i.val
          · rw [d, c] at b; cases b
          · rfl
        rw [t, Bool.toNat_true] at up ⊢
        step as ⟨j, hj⟩
        step as ⟨x, hx⟩
        have := h2.1
        step as ⟨v, back, hv, hback⟩
        simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
        have old := h2.2 _ hi
        dsimp only at old
        rw [if_neg (by simp), add_zero, getElem!_pos _ _ (by omega), ← hv] at old
        refine spec_bind (add_loose x v.slice (x := R (cnt f i.val)) (by
          rw [hx, List.slice, hj, h1, hl, Nat.add_sub_cancel_left]; exact hR _ (by omega)) old) fun s2 h => ?_
        step as ⟨p', hp'⟩
        refine ⟨by omega, ?_⟩
        rw [hback, Slice.set_val_eq]
        exact kept_set h2 (by dsimp only; rw [if_pos ⟨by omega, t⟩]; exact loose_of h)
          (fun k hk y hy => by dsimp only; rwa [if_congr (other k hk) rfl rfl]) hi
      · have t : f i.val = false := by
          cases d : f i.val
          · rfl
          · rw [d] at b; exact absurd (by scalar_tac) c
        refine (spec_ok _).2 ⟨by rw [t]; exact h1, h2.1, fun k hk => ?_⟩
        have := h2.2 k hk
        dsimp only at this ⊢
        by_cases d : k = i.val
        · rw [if_neg (by simp [d])] at this
          rwa [if_neg (by simp [d, t])]
        · rwa [if_congr (other k d) rfl rfl]
    rintro ⟨s', p'⟩ ⟨a1, a2⟩
    refine spec_bind (slice_index _ i (hb.1 ▸ hi)) fun a' ha' => spec_bind (slice_index _ i (h3.1 ▸ hi)) fun w hw => ?_
    have hw' := h3.2 _ hi
    rw [← hw] at hw'
    obtain rfl : a' = a := ha'.trans ha.symm
    simp only [Std.lift, bind_tc_ok]
    have := h3.1
    step as ⟨ev', hev⟩
    refine ⟨_, rfl, a1, a2, ?_⟩
    dsimp only
    rw [hev, Slice.set_val_eq]
    refine kept_set h3 ?_ (fun k hk y hy => by rw [hy]; dsimp only; rw [decide_eq_decide.2 (show i.val ≤ k ↔ i.val + 1 ≤ k by omega)]) hi
    rw [UScalar.val_and, hw', b]
    dsimp only
    cases E i.val <;> cases f i.val <;> simp
  · rintro it it' ⟨s, ev, p⟩ e ⟨-, h2, h3⟩
    unfold batch.add_responses_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    have n : (Slice.len bits).val = K := by simp [hb.1]
    rw [n] at h2 h3
    exact (spec_ok _).2 ⟨_, rfl, ⟨h2.1, fun k hk => by simpa [hk] using h2.2 k hk⟩, h3.1, fun k hk => by simpa [not_le.2 hk] using h3.2 k hk⟩
/-- The value b answers with z, at attempts that have a pick. -/
def Answers (picks : List (Option rime.steer.Pick)) (b : Bytes) (z : Fin K → Option (Vec 7 Fq)) : Prop :=
  b = answerBytes z ∧ ∀ k : Fin K, (z k).isSome → (picks[k.val]!).isSome
theorem take_spec (hK : K ≤ 256) (y : group.Group) (hl : y.row.level.l.val = 7) (j : U16) (b : Slice U8) (picks : Slice (Option rime.steer.Pick))
    (hp : picks.val.length = K) (sums : Slice (alloc.vec.Vec Poly)) (every : Slice U8) {Z E} (hs : Sums K sums.val Z) (he : Bits K every.val E) :
    batch.take y j b picks sums every ⦃ r sums' every' => (∃ z : Fin K → _, r = .Ok () ∧ Answers picks.val (bytes b.val) z ∧
        Sums K sums'.val (fun k => Z k + (onNat z k).getD 0) ∧ Bits K every'.val fun k => E k && (onNat z k).isSome) ∨
      ((∃ e, r = .Err e) ∧ (∀ z : Fin K → _, ¬ Answers picks.val (bytes b.val) z) ∧ sums' = sums ∧ every' = every) ⦄ := by
  have := big
  have bl : b.length = b.val.length := rfl
  unfold batch.take
  refine spec_bind (reader_new_spec _) fun r ⟨r0, _⟩ => spec_bind (MaskedForm.Tie.Sess.codes_at r b _ (by simp [hp]) hK (by omega)) ?_
  rintro ⟨x, r2⟩ ⟨-, ⟨v, g, rfl, hv, pre, at2⟩ | ⟨rfl, no⟩⟩
  swap
  · refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 (.inr ⟨⟨_, rfl⟩, fun z h => no _ (by rw [r0, List.drop_zero, h.1, answerBytes_eq]; exact List.prefix_append _ _), rfl, rfl⟩)
  dsimp only at at2
  rw [r0, List.drop_zero] at pre
  rw [r0, Nat.zero_add] at at2
  obtain ⟨Y, hY⟩ := pre
  have dr : (bytes b.val).drop r2.at.val = Y := by rw [← hY, at2, List.drop_left' (flagBytes_length g)]
  have len : b.val.length = (K + 7) / 8 + Y.length := by rw [← Rust.bytes_length, ← hY, List.length_append, flagBytes_length]
  let f (m : ℕ) : Bool := if h : m < K then g ⟨m, h⟩ else false
  have hb : Bits K v.deref.val f := by rw [deref_val]; exact ⟨hv.1, fun k hk => by simpa [f, hk] using hv.2 ⟨k, hk⟩⟩
  have form (z : Fin K → Option (Vec 7 Fq)) (h : bytes b.val = answerBytes z) :
      f = (fun m => (onNat z m).isSome) ∧ Y = toldTo (onNat z) K := by
    rw [← hY, answerBytes_eq, toldTo_onNat] at h
    obtain ⟨a, c⟩ := List.append_inj h (by simp)
    refine ⟨funext fun m => ?_, c⟩
    simp only [f, onNat, flagBytes_inj a]
    split_ifs <;> rfl
  have := cnt_le f K
  refine try_ok _ _ (spec_bind (counted_spec hK _ hb picks hp) ?_)
  rintro ⟨n, fine⟩ ⟨hn, hf⟩
  step as ⟨i1, hi1⟩
  rw [hl, hn] at hi1
  refine spec_bind (reader_mod_q_spec r2 b i1 (by omega) (by omega)) ?_
  rintro ⟨x, r4⟩ ⟨-, c⟩
  rw [dr, hi1] at c
  have bad {e} (no : ∀ z : Fin K → _, bytes b.val ≠ answerBytes z) : (∃ e', (.Err e : Res Unit) = .Err e') ∧
      (∀ z : Fin K → _, ¬ Answers picks.val (bytes b.val) z) ∧ sums = sums ∧ every = every := ⟨⟨_, rfl⟩, fun z h => no z h.1, rfl, rfl⟩
  have size (z : Fin K → Option (Vec 7 Fq)) (h : bytes b.val = answerBytes z) : Y.length = 5152 * cnt f K := by
    rw [(form z h).1, (form z h).2, told_length]
  split_ifs at c with c1
  swap
  · rw [c.1]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 (.inr (bad fun z h => c1 (by have := size z h; omega)))
  obtain ⟨at4, c⟩ := c
  dsimp only at c
  split_ifs at c with c2
  swap
  · rw [c]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]
    refine (spec_ok _).2 (.inr (bad fun z h => c2 fun i hi => ?_))
    have := told_small (onNat z) K [] i (by rw [← (form z h).1]; omega)
    rwa [List.append_nil, ← (form z h).2] at this
  obtain ⟨w, rfl, w1, w2, w3⟩ := c
  refine try_ok _ _ (spec_bind (reader_done_spec r4 b) fun x hx => ?_)
  split_ifs at hx with c3 <;> subst hx
  swap
  · refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 (.inr (bad fun z h => c3 (by have := size z h; omega)))
  refine try_ok _ _ ?_
  cases fine
  · refine (spec_ok _).2 (.inr ⟨⟨_, rfl⟩, fun z h => absurd (hf.2 fun k hk t => h.2 ⟨k, hk⟩ ?_) nofun, rfl, rfl⟩)
    rw [(form z h.1).1] at t
    simpa [onNat, hk] using t
  let z (m : ℕ) : Option (Vec 7 Fq) := if f m then some (resp Y (cnt f m)) else none
  have nat (k : ℕ) (hk : k < K) : onNat (fun k : Fin K => z k) k = z k := by simp [onNat, hk]
  refine spec_bind (add_responses_spec hK _ hl _ hb _ (R := resp Y) (by rw [deref_val, w1]) (fun c hc => ?_) sums every hs he) ?_
  · rw [deref_val]
    have at' (i : ℕ) (hi : i < 256 * 7) : coef ((w.val.drop (7 * c)).take 7) i = coef w.val (1792 * c + i) := by
      simp only [coef, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (show i / 256 < 7 by omega), List.getElem?_drop,
        show (1792 * c + i) / 256 = 7 * c + i / 256 by omega, show (1792 * c + i) % 256 = i % 256 by omega]
    refine ⟨by simp [w1]; omega, fun p hp j hj => ?_, funext fun i => ?_⟩
    · have := w3 p (List.mem_of_mem_drop (List.mem_of_mem_take hp)) j hj
      exact ⟨le_trans (by decide) this.1, this.2⟩
    · have := i.isLt
      rw [vq, at' i i.isLt, w2 _ (by omega), resp, Int.cast_natCast]
  rintro ⟨s', e'⟩ ⟨a1, a2⟩
  refine (spec_ok _).2 (.inl ⟨fun k => z k, rfl, ⟨?_, fun k t => hf.1 rfl k k.isLt (by simpa [z] using t)⟩,
    ⟨a1.1, fun k hk => ?_⟩, a2.1, fun k hk => ?_⟩)
  · rw [answerBytes_eq, toldTo_fin, ← told_split Y f K (by omega) fun i hi => c2 i (by omega), List.take_of_length_le (by omega), ← hY]
    congr 2; funext k; cases e : g k <;> simp [z, f, e]
  · have := a1.2 k hk
    dsimp only at this ⊢
    rw [nat k hk]
    convert this using 2
    simp only [z]; split_ifs <;> rfl
  · have := a2.2 k hk
    dsimp only at this ⊢
    rw [nat k hk, this]; cases e : f k <;> simp [z, e]
end Rime.Mldsa87.StampedTie.Batch
