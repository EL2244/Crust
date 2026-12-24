import Refine.SeedEngine.Proof.Draw.SinkRun
/-! # The sink that adds strings -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

variable {OWN : Bool} {len : ℕ} {s0 : draw.Sums OWN}

theorem carries {b : Slice U8} {t : Tape} {base a n : ℕ} (h : bytes b.val = read t (8 * (base + a)) (8 * n)) :
    Carries b (fun j => string t (2 * base + j)) a n := by
  refine ⟨by simpa using congrArg List.length h, fun _ => string_lt _ _, fun w hw => spec_mono (word_spec b h w hw) fun v hv => ?_⟩
  rw [both_val hv, show 2 * (base + a + w.val) = 2 * base + 2 * (a + w.val) by omega, Nat.add_assoc]

theorem take_spec (W : Words64) {t : Tape} {base m : ℕ} (place : Usize) (b : Slice U8)
    (hb : bytes b.val = read t (8 * (base + 2 * place.val)) (8 * (2 * m))) (hl : 2 * (place.val + m) ≤ len) (hc : place.val + m < 2 ^ 56)
    (s : draw.Sums OWN) (h : At (fun j => string t (2 * base + j)) s0 s len (2 * (2 * place.val)) (· < 2 * (2 * place.val))) :
    draw.Sums.Insts.Seed_engineExtSink.take s place b ⦃ s' =>
      At (fun j => string t (2 * base + j)) s0 s' len (2 * (2 * place.val + 2 * m)) (· < 2 * (2 * place.val + 2 * m)) ⦄ := by
  have um := umax W
  have lb : b.val.length = 8 * (2 * m) := by simpa using congrArg List.length hb
  have run : draw.RUN.val = 128 := by unfold draw.RUN; rfl
  have part : ∀ d k, d + k ≤ 2 * m → bytes ((b.val.drop (8 * d)).take (8 * k)) = read t (8 * (base + (2 * place.val + d))) (8 * k) :=
    fun d k hk => by rw [bytes_take, bytes_drop, hb, read_slice _ _ _ _ _ (by omega)]; congr 1; omega
  have loop : draw.Sums.Insts.Seed_engineExtSink.take_loop s place b 0#usize ⦃ s' d => d.val ≤ 2 * m ∧ 2 * m ≤ d.val + 128 ∧
      At (fun j => string t (2 * base + j)) s0 s' len (2 * (2 * place.val + d.val)) (· < 2 * (2 * place.val + d.val)) ⦄ := by
    unfold draw.Sums.Insts.Seed_engineExtSink.take_loop
    refine loop.spec_decr_nat (fun z => 2 * m - z.2.val) (fun z => z.2.val ≤ 2 * m ∧
      At (fun j => string t (2 * base + j)) s0 z.1 len (2 * (2 * place.val + z.2.val)) (· < 2 * (2 * place.val + z.2.val))) _ _ _ ?_
      ⟨by simp, h⟩
    rintro ⟨s, d⟩ ⟨q1, q2⟩
    dsimp only at q1 q2
    simp only [draw.Sums.Insts.Seed_engineExtSink.take_loop.body]
    step as ⟨i, e1⟩
    step as ⟨i2, e2⟩
    have e2 : i2.val = 2 * m := by simp only [Slice.len_val, Slice.length] at e2; omega
    split
    · rename_i c
      have c : i.val < i2.val := c
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      step as ⟨x, e8, e9⟩
      have hx : bytes x.val = read t (8 * (base + i4.val)) (8 * 128) := by
        rw [e8, List.slice, e5, show i7.val - 8 * d.val = 8 * 128 by omega, part _ _ (by omega), e4, e3]
      rw [← e3, ← e4] at q2
      step with run_spec W x i4 (carries hx) le_rfl (by omega) (by omega) s q2 as ⟨s1, q3⟩
      step as ⟨d1, e10⟩
      refine ⟨by omega, ?_, by omega⟩
      rwa [show 2 * place.val + d1.val = i4.val + 128 by omega]
    · rename_i c
      have c : ¬ i.val < i2.val := c
      exact (spec_ok _).2 ⟨q1, show 2 * m ≤ d.val + 128 by omega, q2⟩
  unfold draw.Sums.Insts.Seed_engineExtSink.take
  step with loop as ⟨s1, d, q1, q2, q3⟩
  step as ⟨i, e1⟩
  step as ⟨i1, e2⟩
  step as ⟨i2, e3⟩
  step as ⟨x, e4, e5⟩
  have hx : bytes x.val = read t (8 * (base + i1.val)) (8 * (2 * m - d.val)) := by
    rw [e2, e1, ← part _ _ (by omega), e4, e3, List.take_of_length_le (by simp; omega)]
  rw [← e1, ← e2] at q3
  refine spec_mono (run_spec W x i1 (carries hx) (by omega) (by omega) (by omega) s1 q3) fun s2 q4 => ?_
  rwa [show 2 * place.val + 2 * m = i1.val + (2 * m - d.val) by omega]

/-- One stream joins the sums: each of the 4 count strings from block first on adds its residue, times the weight and plain. -/
theorem pour_sums_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) {OWN : Bool} (reader : long.Reader) {form} (hr : Reads reader form)
    (key : Array U8 64#usize) (first count : Usize) (hc : first.val + count.val < 2 ^ 56) (s : draw.Sums OWN) {len : ℕ} (hs : SumsOk s len)
    (hl : 2 * count.val ≤ len) (h0 : s.refused.val = []) :
    long.Reader.pour_strings (draw.Sums.Insts.Seed_engineLongStrings OWN) reader key first count s ⦃ reader' s' => Reads reader' form ∧
      SumsOk s' len ∧ ∀ n < 2 * len,
        let x : ZMod (2 ^ 64) := if n < 4 * count.val then (residueAt aes form (bytes key.val) (4 * first.val + n) : ℕ) else 0
        pairAt s'.weighed n = pairAt s.weighed n + x * s.weight.val ∧ (OWN = true → pairAt s'.plain n = pairAt s.plain n + x) ⦄ := by
  set t := longTape aes form (bytes key.val) with ht
  set σ := fun j => string t (2 * (2 * first.val) + j) with hσ
  set x := fun j => spare aes form (bytes key.val) false (4 * first.val + j) with hx
  refine spec_mono (pour_strings_spec W A hr key first count s hc
    (I := fun k s' => At σ s s' len (2 * (2 * k)) (· < 2 * (2 * k))) ⟨⟨hs, rfl, by simp⟩, by simp [Marks, h0, nats], by simp⟩
    (draw.Sums.Insts.Seed_engineLongStrings OWN) (short := false)
    (J := fun l i s' => nats s'.refused.val = l ∧ Marks l (fun j => j < 4 * count.val ∧ q ≤ σ j) ∧ Adds s s' len fun j =>
      (if j < 4 * count.val ∧ σ j < q then (σ j : ZMod (2 ^ 64)) else 0) + ((l.take i).count j : ℕ) * (x j : ℕ)) ?_ ?_ ?_ ?_) ?_
  · simp [draw.Sums.Insts.Seed_engineLongStrings.SHORT]
  · intro s1 place b m _ h2 h3 h4
    beta_reduce
    rw [show 2 * (place.val + m) = 2 * place.val + 2 * m by omega]
    exact take_spec W place b (by rw [h4]; congr 1 <;> omega) (by omega) (by omega) s1 h3
  · intro s1 h
    rw [show 2 * (2 * count.val) = 4 * count.val by omega] at h
    refine ⟨_, rfl, h.2.1, h.1.congr fun j _ => ?_⟩
    by_cases c : j < 4 * count.val <;> simp [c]
  · rintro l i s1 ⟨j1, j2, j3⟩
    refine ⟨fun n hn => by have := (j2.mem hn).1; omega, (spec_ok _).2 (by rw [deref_val, j1]), fun place v h1 h2 h3 => ?_⟩
    have ll : l.length = s1.refused.val.length := by rw [← j1, nats_length]
    show draw.Sums.Insts.Seed_engineLongStrings.replace s1 place v ⦃ _ ⦄
    unfold draw.Sums.Insts.Seed_engineLongStrings.replace
    step as ⟨i1, e1⟩
    have e1 : i1.val = l[i] := by subst j1 h1; rw [e1]; simp [nats]
    step as ⟨i2, e2⟩
    have e2 : i2.val = x i1.val := by rw [e2, U32.cast_U64_val_eq, h3, e1, getElem!_pos l i h2]; rfl
    have := (j2.mem (List.getElem_mem h2)).1
    refine spec_mono (sums_add_spec W s1 j3.1 i1 (by omega) i2) fun s2 ⟨a1, a2⟩ => ⟨a2 ▸ j1, j2, j3.trans a1 fun j _ => ?_⟩
    rw [List.take_succ_eq_append_getElem h2, List.count_append, List.count_singleton, ← e1, e2]
    by_cases c : j = i1.val
    · subst c; simp; ring
    · simp [c, Ne.symm c]
  · rintro ⟨r, s1⟩ ⟨h1, l, -, j2, j3⟩
    have : ∀ n, (if n < 4 * count.val then (residueAt aes form (bytes key.val) (4 * first.val + n) : ℕ) else 0 : ZMod (2 ^ 64)) =
        (if n < 4 * count.val ∧ σ n < q then (σ n : ZMod (2 ^ 64)) else 0) + ((l.take l.length).count n : ℕ) * (x n : ℕ) := fun n => by
      have e : σ n = string t (4 * first.val + n) := congrArg (string t) (by omega)
      rw [List.take_length, j2 n, residueAt, ← ht, ← e]
      by_cases c : n < 4 * count.val <;> by_cases d : σ n < q <;> simp [c, d, hx, Nat.not_le.2, Nat.not_lt.1]
    exact ⟨h1, j3.1, fun n hn => by rw [this n]; exact j3.2.2 n hn⟩

end Refine.SeedEngine.Batch.Proof.Draw
