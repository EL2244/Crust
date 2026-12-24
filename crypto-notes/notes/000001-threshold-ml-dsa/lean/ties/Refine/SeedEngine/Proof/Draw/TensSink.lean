import Refine.SeedEngine.Proof.Draw.TensSinkRun
/-! # The sink that adds strings of ten bits -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw.Tens
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

variable {len : ℕ} {s0 : draw.tens.Sums}

theorem take_spec (W : Words64) {t : Tape} {base m : ℕ} (place : Usize) (b : Slice U8)
    (hb : bytes b.val = read t (4 * (base + 4 * place.val)) (4 * (4 * m))) (hl : 4 * (place.val + m) ≤ len) (hc : place.val + m < 2 ^ 56)
    (s : draw.tens.Sums) (h : At (fun j => ten t (3 * base + j)) s0 s len (3 * (4 * place.val)) (· < 3 * (4 * place.val))) :
    draw.tens.Sums.Insts.Seed_engineExtSink.take s place b ⦃ s' =>
      At (fun j => ten t (3 * base + j)) s0 s' len (3 * (4 * place.val + 4 * m)) (· < 3 * (4 * place.val + 4 * m)) ⦄ := by
  have um := umax W
  have run := run_val
  have lb : b.val.length = 4 * (4 * m) := by simpa using congrArg List.length hb
  have all : Carries b.val (fun j => ten t (3 * base + j)) (4 * place.val) (4 * m) :=
    ⟨lb, fun i hi k hk => (tenOf_read hb hi hk).trans (congrArg (ten t) (by omega))⟩
  unfold draw.tens.Sums.Insts.Seed_engineExtSink.take draw.tens.Sums.Insts.Seed_engineExtSink.take_loop
  refine loop.spec_decr_nat (fun z => 16 * m - z.2.val) (fun z => ∃ d, z.2.val = 4 * d ∧ d ≤ 4 * m ∧
    At (fun j => ten t (3 * base + j)) s0 z.1 len (3 * (4 * place.val + d)) (· < 3 * (4 * place.val + d))) _ _ _ ?_ ⟨0, rfl, by simp, h⟩
  rintro ⟨s, f⟩ ⟨d, q0, q1, q2⟩
  dsimp only at q0 q2
  simp only [draw.tens.Sums.Insts.Seed_engineExtSink.take_loop.body]
  split
  · rename_i c
    have c : f.val < b.val.length := by simpa using c
    step as ⟨i2, e2⟩
    have e2 : i2.val = 16 * m - f.val := by simp only [Slice.len_val, Slice.length] at e2; omega
    step as ⟨i3, e3⟩
    refine spec_bind (show _ ⦃ (r : Usize) => r.val = 4 * min (4 * m - d) 1024 ⦄ from ?_) fun l e4 => ?_
    · split <;> rename_i g
      · have g : i2.val < i3.val := g
        step as ⟨r, hr⟩
        simp only [Slice.len_val, Slice.length] at hr; omega
      · have g : ¬ i2.val < i3.val := g
        step as ⟨r, hr⟩
        omega
    step as ⟨i4, e5⟩
    step as ⟨i5, e6⟩
    step as ⟨i6, e7⟩
    step as ⟨i7, e8⟩
    step as ⟨x, e9, e9'⟩
    have e7 : i6.val = 4 * place.val + d := by omega
    have hx : Carries x.val (fun j => ten t (3 * base + j)) i6.val (min (4 * m - d) 1024) := by
      have := all.part (r := d) (m := min (4 * m - d) 1024) (by omega)
      rwa [e9, List.slice, e7, q0, show i7.val - 4 * d = 4 * min (4 * m - d) 1024 by omega]
    step with runs_spec W x i6 hx (by omega) (by omega) (by omega) s (e7 ▸ q2) as ⟨s1, q3⟩
    step as ⟨f1, e10⟩
    refine ⟨⟨d + min (4 * m - d) 1024, by omega, by omega, ?_⟩, by omega⟩
    rwa [e7, Nat.add_assoc] at q3
  · rename_i c
    have c : ¬ f.val < b.val.length := by simpa using c
    obtain rfl : d = 4 * m := by omega
    exact (spec_ok _).2 q2

/-- One stream joins the sums: each of the 12 count strings from block first on adds its residue. -/
theorem pour_sums_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) (reader : long.Reader) {form} (hr : Reads reader form)
    (key : Array U8 64#usize) (first count : Usize) (hc : first.val + count.val < 2 ^ 56) (s : draw.tens.Sums) {len : ℕ} (hs : Room s len)
    (hl : 4 * count.val ≤ len) (h0 : s.refused.val = []) :
    long.Reader.pour_strings draw.tens.Sums.Insts.Seed_engineLongStrings reader key first count s ⦃ reader' s' => Reads reader' form ∧
      Adds s s' len fun n => if n < 12 * count.val then (shortAt aes form (bytes key.val) (12 * first.val + n) : ℕ) else 0 ⦄ := by
  set t := longTape aes form (bytes key.val) with ht
  set σ := fun j => ten t (3 * (4 * first.val) + j) with hσ
  set x := fun j => spare aes form (bytes key.val) true (12 * first.val + j) with hx
  refine spec_mono (pour_strings_spec W A hr key first count s hc
    (I := fun k s' => At σ s s' len (3 * (4 * k)) (· < 3 * (4 * k))) ⟨⟨hs, by simp⟩, by simp [Marks, h0, nats], by simp⟩
    draw.tens.Sums.Insts.Seed_engineLongStrings (short := true)
    (J := fun l i s' => nats s'.refused.val = l ∧ Marks l (fun j => j < 12 * count.val ∧ 1021 ≤ σ j) ∧ Adds s s' len fun j =>
      (if j < 12 * count.val ∧ σ j < 1021 then (σ j : ZMod (2 ^ 32)) else 0) + ((l.take i).count j : ℕ) * (x j : ℕ)) ?_ ?_ ?_ ?_) ?_
  · simp [draw.tens.Sums.Insts.Seed_engineLongStrings.SHORT]
  · intro s1 place b m _ h2 h3 h4
    beta_reduce
    rw [show 4 * (place.val + m) = 4 * place.val + 4 * m by omega]
    exact take_spec W place b (by rw [h4]; congr 1 <;> omega) (by omega) (by omega) s1 h3
  · intro s1 h
    rw [show 3 * (4 * count.val) = 12 * count.val by omega] at h
    refine ⟨_, rfl, h.2.1, h.1.congr fun j _ => ?_⟩
    by_cases c : j < 12 * count.val <;> simp [c]
  · rintro l i s1 ⟨j1, j2, j3⟩
    refine ⟨fun n hn => by have := (j2.mem hn).1; omega, (spec_ok _).2 (by rw [deref_val, j1]), fun place v h1 h2 h3 => ?_⟩
    have ll : l.length = s1.refused.val.length := by rw [← j1, nats_length]
    show draw.tens.Sums.Insts.Seed_engineLongStrings.replace s1 place v ⦃ _ ⦄
    unfold draw.tens.Sums.Insts.Seed_engineLongStrings.replace
    step as ⟨i1, e1⟩
    have e1 : i1.val = l[i] := by subst j1 h1; rw [e1]; simp [nats]
    have e2 : v.val = x i1.val := by rw [h3, e1, getElem!_pos l i h2]; rfl
    have := (j2.mem (List.getElem_mem h2)).1
    refine spec_mono (add_spec s1 j3.1 i1 (by omega) v) fun s2 ⟨a1, a2⟩ => ⟨a2 ▸ j1, j2, j3.trans a1 fun j _ => ?_⟩
    rw [List.take_succ_eq_append_getElem h2, List.count_append, List.count_singleton, ← e1, e2]
    by_cases c : j = i1.val
    · subst c; simp; ring
    · simp [c, Ne.symm c]
  · rintro ⟨r, s1⟩ ⟨h1, l, -, j2, j3⟩
    refine ⟨h1, j3.congr fun n _ => ?_⟩
    have e : σ n = ten t (12 * first.val + n) := congrArg (ten t) (by omega)
    rw [List.take_length, j2 n, shortAt, ← ht, ← e]
    by_cases c : n < 12 * count.val <;> by_cases d : σ n < 1021 <;> simp [c, d, hx, Nat.not_le.2, Nat.not_lt.1]

end Refine.SeedEngine.Batch.Proof.Draw.Tens
