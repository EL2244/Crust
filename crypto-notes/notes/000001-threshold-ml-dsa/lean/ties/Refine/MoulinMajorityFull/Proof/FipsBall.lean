import Refine.MoulinMajorityFull.Proof.FipsChal
import Refine.MoulinMajorityFull.Proof.FipsPure
open Common
open Rust
namespace Refine.MoulinMajorityFull.Fips
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games moulin_majority_full Function
variable {t : Xof}

theorem first_get {l : List U8} {n : ℕ} (h : bytes l = Xof.first t n) {i : ℕ} (hi : i < n) : ∃ h' : i < l.length, byte l[i] = t i :=
  have hl := length_of_first h
  ⟨hl ▸ hi, by simpa [bytes, Xof.first, hl, hi] using congrArg (·[i]?) h⟩
theorem past_past (t : Xof) (a b : ℕ) : (t.past a).past b = t.past (a + b) := funext fun i => congrArg t (Nat.add_assoc ..).symm
theorem one_byte {β : Type} {s : hash.Stream} (h : StreamIs s t) (k : hash.Stream → Usize → Result β) (P : β → Prop)
    (hk : ∀ s' (j : Usize), j.val = (t 0).val → StreamIs s' (t.past 1) → k s' j ⦃ P ⦄) :
    (do let (a, s') ← hash.Stream.bytes 1#usize s
        let i ← Array.index_usize a 0#usize
        let j ← Std.lift (UScalar.cast .Usize i)
        k s' j) ⦃ P ⦄ := by
  refine spec_bind (bytes_spec _ h) ?_
  rintro ⟨a, s'⟩ ⟨h1, h2⟩
  obtain ⟨l, e⟩ := first_get h1 (i := 0) one_pos
  refine spec_bind (Array.index_usize_spec a 0#usize l) fun x ex => ?_
  simp only [Std.lift, bind_tc_ok]
  exact hk s' _ (by rw [U8.cast_Usize_val_eq, ex, ← e]; rfl) h2

theorem place_spec {s : hash.Stream} {n : ℕ} (h : StreamIs s (t.past n)) (i : Usize) {M : ℕ} (hM : n ≤ M) (hi : (t M).val ≤ i.val) :
    fips.place s i ⦃ r => ∃ m, n ≤ m ∧ r.1.val = (t m).val ∧ r.1.val ≤ i.val ∧ (∀ k, n ≤ k → k < m → i.val < (t k).val) ∧
      StreamIs r.2 (t.past (m + 1)) ⦄ := by
  unfold fips.place
  refine one_byte h _ _ fun s1 j e1 h1 => ?_
  unfold fips.place_loop
  have key : ∀ d m (s : hash.Stream) (j : Usize), m + d = M → n ≤ m → j.val = (t m).val → (∀ k, n ≤ k → k < m → i.val < (t k).val) →
      StreamIs s (t.past (m + 1)) → loop (fun (x : hash.Stream × Usize) => fips.place_loop.body i x.1 x.2) (s, j) ⦃ r => ∃ m, n ≤ m ∧
        r.1.val = (t m).val ∧ r.1.val ≤ i.val ∧ (∀ k, n ≤ k → k < m → i.val < (t k).val) ∧ StreamIs r.2 (t.past (m + 1)) ⦄ := by
    intro d
    induction d using Nat.strong_induction_on with | _ d ih => ?_
    intro m s j e l ej hb hs
    rw [loop]
    refine spec_bind (Pₘ := fun r => (i.val < j.val ∧ ∃ s1 j1, r = .cont (s1, j1) ∧ j1.val = (t (m + 1)).val ∧
      StreamIs s1 (t.past (m + 1 + 1))) ∨ (j.val ≤ i.val ∧ r = .done (j, s))) ?_ ?_
    · rw [fips.place_loop.body]
      split_ifs with c
      · exact one_byte hs _ _ fun s1 j1 e1 h1 => (spec_ok _).2 (.inl ⟨c, s1, j1, rfl, e1, past_past .. ▸ h1⟩)
      · exact (spec_ok _).2 (.inr ⟨by scalar_tac, rfl⟩)
    · rintro _ (⟨c, s1, j1, rfl, e1, h1⟩ | ⟨c, rfl⟩)
      · have : m ≠ M := fun e => by rw [← e] at hi; omega
        refine ih (d - 1) (by omega) (m + 1) s1 j1 (by omega) (by omega) e1 (fun k l u => ?_) h1
        rcases Nat.lt_succ_iff_lt_or_eq.1 u with u | rfl
        exacts [hb k l u, ej ▸ c]
      · exact (spec_ok (x := (j, s))).2 ⟨m, l, ej, c, hb, hs⟩
  exact key (M - n) n s1 j (by omega) le_rfl e1 (fun k l u => by omega) (past_past .. ▸ h1)

theorem ballRun_skip {n : ℕ} : ∀ d, (∀ k, 8 + n ≤ k → k < 8 + n + d → (ballRun t n).2 < (t k).val) → ballRun t (n + d) = ballRun t n
  | 0, _ => rfl
  | d + 1, h => by
    have := h (8 + (n + d)) (by omega) (by omega)
    rw [← Nat.add_assoc, ballRun, ballRun_skip d fun k l u => h k l (by omega), ballStep, if_neg (by omega)]
theorem signs_bit {a : Array U8 8#usize} (h : bytes a.val = Xof.first t 8) {k : ℕ} (hk : k < 64) :
    (core.num.U64.from_le_bytes a).val.testBit k = (t (k / 8)).val.testBit (k % 8) := by
  obtain ⟨l, e⟩ := first_get h (show k / 8 < 8 by omega)
  have := BitVec.fromLEBytes_getElem! (a.val.map U8.bv) k
  rw [BitVec.getElem!_eq_testBit_toNat, getElem!_pos _ _ (by simpa using l), List.getElem_map] at this
  rw [← e]
  exact this
theorem ints_set {m : ℕ} {l : List I64} {f : ℕ → ℤ} (h : IntsAre l fun k : Fin m => f k) (i : ℕ) (x : I64) :
    IntsAre (l.set i x) fun k : Fin m => update f i x.val k := by
  refine ints_eq (by rw [List.length_set, h.length]) fun k hk => ?_
  have hm : k < m := by rwa [List.length_set, h.length] at hk
  obtain ⟨_, e⟩ := map_get h hm
  rw [wide_lt _ hm, List.getElem_set, update_apply]
  exact (apply_ite IScalar.val ..).trans (if_congr eq_comm rfl e)
theorem first_turn : fips.N - fips.TAU ⦃ i => i.val = 207 ⦄ := by
  have cs := consts
  step as ⟨i, ei⟩
  simpa using ei

variable [X : MoulinMajority.Rust.Ext]
omit X in
theorem parts_one (s : Slice U8) : (parts (Array.make 1#usize [s]).to_slice.val).flatten = bytes s.val := by simp [parts]
omit X in
theorem parts_two (s u : Slice U8) : (parts (Array.make 2#usize [s, u]).to_slice.val).flatten = bytes s.val ++ bytes u.val := by simp [parts]
theorem ball_spec (ct : Array U8 48#usize) (full : Full (X.H (bytes ct.val))) :
    fips.ball ct ⦃ r => IntsAre r.val (sampleInBall (X.H (bytes ct.val))) ⦄ := by
  have ball_loop_spec {t : Xof} (full : (ballRun t 248).2 = 256) {s : hash.Stream} (h : StreamIs s (t.past 8)) {signs : U64}
      (hs : ∀ k < 64, signs.val.testBit k = (t (k / 8)).val.testBit (k % 8)) (a : Usize) (ha : a.val = 207) :
      fips.ball_loop ⟨a, fips.N⟩ s signs (Array.repeat 256#usize 0#i64) ⦃ r =>
        ∃ n, (ballRun t n).2 = 256 ∧ IntsAre r.val fun k : Fin 256 => (ballRun t n).1 k ⦄ := by
    have cs := consts
    unfold fips.ball_loop
    refine range_loop _ 256 (fun i st => ∃ n, StreamIs st.1 (t.past (8 + n)) ∧ (ballRun t n).2 = i ∧
      IntsAre st.2.val fun k : Fin 256 => (ballRun t n).1 k) _ _ _ n_val (by dsimp only; omega)
      ⟨0, h, ha.symm, ints_eq (Array.property _) fun k hk => ?_⟩ ?_ ?_
    · simp only [Array.repeat_val, List.getElem_replicate]
      rw [wide]; split <;> rfl
    · rintro i it it' ⟨s, c⟩ hi e ⟨n, h1, h2, h3⟩
      dsimp only at h1 h3
      have lo := (ballRun_inv t n).1
      obtain ⟨M, hM, hM'⟩ := next_place t full (n := n) (by omega)
      simp only [fips.ball_loop.body, e, bind_tc_ok]
      refine spec_bind (place_spec h1 i hM (h2 ▸ hM')) ?_
      rintro ⟨j, s1⟩ ⟨m, m1, m2, m3, m4, m5⟩
      dsimp only at m2 m3 m5
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le m1
      have skip := ballRun_skip (t := t) d (h2 ▸ m4)
      obtain ⟨lj, ej⟩ := map_get h3 (show j.val < 256 by omega)
      refine spec_bind (Array.index_usize_spec c j lj) fun x ex => ?_
      refine spec_bind (Array.update_spec c i x (by simpa using hi)) fun c1 e1 => ?_
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      simp only [tau_val, n_val] at e2 e3
      step as ⟨i4, e4⟩
      simp only [Std.lift, bind_tc_ok]
      refine spec_bind (Pₘ := fun y => y.val = sign t i.val) ?_ fun y ey => ?_
      · have b : (i4 &&& 1#u64 = 1#u64) ↔ signs.val.testBit i3.val = true := by
          rw [UScalar.eq_equiv, UScalar.val_and, e4, Nat.testBit, Nat.and_comm]; simp [Nat.one_and_eq_mod_two]
        rw [sign, ← hs _ (by omega), show i.val - 207 = i3.val by omega]
        split_ifs with p1 p2 p2 <;> first | exact (spec_ok _).2 rfl | exact absurd (b.1 p1) p2 | exact absurd (b.2 p2) p1
      · refine spec_bind (Array.update_spec c1 j y (by simp; omega)) fun c2 e5 => (spec_ok _).2 ⟨_, rfl, n + d + 1, ?_, ?_⟩
        · simpa only [Nat.add_assoc] using m5
        · have := ints_set (ints_set h3 i.val x) j.val y
          rw [ballRun, skip, ballStep, ← Nat.add_assoc, ← m2, h2, if_pos ⟨hi, m3⟩, e5, e1, Array.set_val_eq, Array.set_val_eq]
          rw [ey, ex, show c.val[j.val].val = _ from ej] at this
          exact ⟨rfl, ex ▸ this⟩
    · rintro it ⟨s, c⟩ e ⟨n, -, h2, h3⟩
      simp only [fips.ball_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨c, rfl, n, h2, h3⟩
  unfold fips.ball
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (shake256_spec _) fun s hs => ?_
  rw [parts_one, Array.val_to_slice] at hs
  refine spec_bind (bytes_spec _ hs) ?_
  rintro ⟨a, s1⟩ ⟨h1, h2⟩
  refine spec_bind first_turn fun i ei => ?_
  replace full : (ballRun (X.shake256 (bytes ct.val)) 248).2 = 256 := (count_eq _).symm.trans (by rw [shake_H]; unfold Full at full; exact full)
  refine spec_mono (ball_loop_spec full h2 (fun k hk => signs_bit h1 hk) i ei) ?_
  rintro r ⟨n, e, hr⟩
  rw [← shake_H, funext (ball_eq _), ← ballRun_end _ e full]
  exact hr
theorem sample_spec (ct : Array U8 48#usize) (full : Full (X.H (bytes ct.val))) :
    fips.Challenge.sample ct ⦃ r => ChallengeIs r (sampleInBall (X.H (bytes ct.val))) ⦄ := by
  unfold fips.Challenge.sample
  exact spec_bind (ball_spec ct full) fun a h => of_spec h
end Refine.MoulinMajorityFull.Fips
