import Sylvanite.Gen.Reduce.Draw
import Sylvanite.Proof.Math.Cost.Samp
import Sylvanite.Proof.Impl.HashView
import Sylvanite.Spec.Lemmas.Eqns.Impl.HashView
/-! draw.rs: the Gaussian by rejection. -/
open Aeneas Aeneas.Std sylvanite_reduce

namespace Sylvanite.Impl.Reduce
open Cost Sampler

/-- The words of a slice, then zeros. -/
def coins (c : Slice U64) (n : ℕ) : Word := (wordsV c.val).getD n 0

theorem coins_val {c : Slice U64} {n : ℕ} (h : n < c.val.length) :
    (coins c n).toNat = c.val[n].val := by
  simp only [coins, wordsV]
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]; rfl

/-- `pass` on the first words of a stream. -/
def passAt (cs : List ℕ) (y : ℕ) (s : ℕ → Word) : Bool :=
  pass cs y (List.ofFn fun i : Fin cs.length => s i)

theorem passAt_cons (c cs y s) : passAt (c :: cs) y s =
    ((y % 2 = 0 || (s 0).toNat < c) && passAt cs (y / 2) fun n => s (n + 1)) := by
  simp only [passAt, List.length_cons, List.ofFn_succ, Cost.pass.eq_1]; rfl

theorem pass_spec (cs c : Slice U64) (y : U64) (o : Usize) (h : o.val + cs.length ≤ c.length) :
    draw.pass cs y c o ⦃ r => r = passAt (cs.val.map (·.val)) y.val fun n => coins c (o.val + n) ⦄ := by
  unfold draw.pass draw.pass_loop
  apply loop.spec_decr_nat (fun p : Bool × U64 × Usize => cs.length - p.2.2.val)
    (fun p => p.2.2.val ≤ cs.length ∧ (p.1 && passAt ((cs.val.map (·.val)).drop p.2.2.val) p.2.1.val
      fun n => coins c (o.val + (p.2.2.val + n))) =
      passAt (cs.val.map (·.val)) y.val fun n => coins c (o.val + n))
  · rintro ⟨k, r, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold draw.pass_loop.body
    dsimp only
    split
    · have hi : i.val < cs.val.length := by scalar_tac
      have hc : o.val + i.val < c.val.length := by scalar_tac
      rw [List.drop_eq_getElem_cons (by simpa using hi), passAt_cons, List.getElem_map,
        Nat.add_zero, coins_val hc] at h2
      step as ⟨i2, hi2⟩
      have : (if i2 = 1#u64 then do
          let i3 ← o + i
          let i4 ← Slice.index_usize c i3
          let i5 ← Slice.index_usize cs i
          if i4 >= i5 then Result.ok false else .ok k
        else Result.ok k) ⦃ k' => k' = (k && (decide (r.val % 2 = 0) ||
          decide (c.val[o.val + i.val].val < cs.val[i.val].val))) ⦄ := by
        split
        · have : r.val % 2 = 1 := by scalar_tac
          step as ⟨i3, hi3⟩
          step as ⟨i4, hi4⟩
          step as ⟨i5, hi5⟩
          simp only [hi3] at hi4
          split <;> simp only [WP.spec_ok] <;> simp [this, ← hi4, ← hi5] <;> scalar_tac
        · have : r.val % 2 = 0 := by scalar_tac
          simp [this]
      step with this as ⟨k', hk⟩
      step as ⟨r1, hr⟩
      step as ⟨i3, hi3⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [← h2, hk, hr, hi3, Bool.and_assoc]
      congr 3; funext n; congr 1; omega
    · have : i.val = cs.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [← h2, this, List.drop_of_length_le (by simp)]
      simp [passAt, Cost.pass.eq_def]
  · exact ⟨by simp, by simp⟩

theorem gauss_words_spec (cs : Slice U64) (n : Usize) (h : cs.length ≤ 64) (hn : n.val ≤ 1024) :
    draw.gauss_words cs n ⦃ r => r.val = n.val * (gaussTries * (cs.length + 1)) ⦄ := by
  unfold draw.gauss_words
  have e : draw.TRIES.val = 2048 := by simp [draw.TRIES]
  have : n.val * draw.TRIES.val = n.val * 2048 := by rw [e]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have hj : j.val = cs.length + 1 := by scalar_tac
  have : i.val * j.val ≤ 1024 * 2048 * 65 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨k, hk⟩
  rw [hk, hj, hi, e, mul_assoc]; rfl

theorem run_retry (cs : List ℕ) (b t : ℕ) (s : ℕ → Word) :
    (retry (gaussTry cs b) (t + 1)).run s =
      if passAt cs ((cand b (s 0)).natAbs ^ 2) (fun n => s (1 + n)) then
        (some (cand b (s 0)), fun n => s (n + (cs.length + 1)))
      else (retry (gaussTry cs b) t).run fun n => s (n + (cs.length + 1)) := by
  simp only [retry, run_bind, gaussTry, run, run_words, passAt, Nat.add_comm 1]
  split_ifs <;> rfl

theorem hcast_val (u : U64) (h : u.val ≤ 2 ^ 30) : (UScalar.hcast .I64 u).val = u.val := by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp) (by simp; omega)

theorem gauss_one_spec (cs c : Slice U64) (b : U32) (o : Usize) (h1 : 1 ≤ b.val) (h2 : b.val ≤ 28)
    (hl : cs.length ≤ 64) (hc : o.val + 2048 * (cs.length + 1) ≤ c.length) :
    draw.gauss_one cs b c o ⦃ r p =>
      (gauss1 (cs.val.map (·.val)) b.val).run (fun n => coins c (n + o.val)) =
        (r.val, fun n => coins c (n + p.val)) ∧
      |r.val| ≤ 2 ^ (b.val - 1) ∧ p.val ≤ o.val + 2048 * (cs.length + 1) ⦄ := by
  unfold draw.gauss_one
  have e : draw.TRIES.val = 2048 := by simp [draw.TRIES]
  have hp : 2 ^ (b.val - 1) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) (by omega)
  have hp0 : 0 < 2 ^ (b.val - 1) := Nat.two_pow_pos _
  step as ⟨i, hi⟩
  step as ⟨h, hh⟩
  have hv : h.val = 2 ^ (b.val - 1) := by
    rw [hh, hi, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)
  have e2 : 2 ^ b.val = 2 * h.val := by
    rw [hv, ← pow_succ']; congr 1; omega
  rw [gauss1, run_bind, run_pure]
  unfold draw.gauss_one_loop
  set L := cs.val.map (·.val)
  have hL : L.length = cs.length := by simp [L]
  generalize hT : (retry (gaussTry L b.val) gaussTries).run (fun n => coins c (n + o.val)) = T
  apply loop.spec_decr_nat (fun p : I64 × Usize × Usize => 2048 - p.2.2.val)
    (fun p => p.2.2.val ≤ 2048 ∧ |p.1.val| ≤ h.val ∧ p.2.1.val ≤ o.val + p.2.2.val * (cs.length + 1) ∧
      Prod.map (·.getD p.1.val) id ((retry (gaussTry L b.val) (2048 - p.2.2.val)).run
        fun n => coins c (n + p.2.1.val)) = (T.1.getD 0, T.2))
  · rintro ⟨r, a, t⟩ ⟨a1, a2, a4, a3⟩
    dsimp only at a1 a2 a3 a4 ⊢
    unfold draw.gauss_one_loop.body
    split
    · have ht : t.val < 2048 := by scalar_tac
      have hb : (t.val + 1) * (cs.length + 1) ≤ 2048 * (cs.length + 1) :=
        Nat.mul_le_mul_right _ ht
      have hM := c.property
      rw [add_mul, one_mul] at hb
      step as ⟨w, hw⟩
      step as ⟨i3, hi3⟩
      step as ⟨u, hu⟩
      have hc0 : cand b.val (coins c (0 + a.val)) = (u.val : ℤ) - h.val := by
        rw [cand, low, Nat.zero_add, coins_val (by scalar_tac), hu, hw, hi3, e2, hv]
        push_cast; rfl
      have ul : u.val < 2 * h.val := by rw [hu, hi3]; exact Nat.mod_lt _ (by omega)
      have : (if u >= h then u - h else h - u) ⦃ x => x.val = ((u.val : ℤ) - h.val).natAbs ⦄ := by
        split
        · step as ⟨x, hx⟩; omega
        · step as ⟨x, hx⟩; scalar_tac
      step with this as ⟨x, hx⟩
      have xl : x.val ≤ 2 ^ 27 := by omega
      have : x.val * x.val ≤ 2 ^ 27 * 2 ^ 27 := Nat.mul_le_mul xl xl
      step as ⟨y, hy⟩
      step as ⟨o1, ho⟩
      step with pass_spec as ⟨k, hk⟩
      rw [show 2048 - t.val = 2048 - (t.val + 1) + 1 by omega, run_retry, hc0, ← hx, sq, ← hy] at a3
      have ek : k = passAt L y.val fun n => coins c (1 + n + a.val) := by
        rw [hk]; congr 1; funext n; congr 1; omega
      rw [← ek, hL] at a3
      have es : ∀ a1 : ℕ, a1 = a.val + (cs.length + 1) →
          (fun n => coins c (n + a1)) = fun n => coins c (n + (cs.length + 1) + a.val) :=
        fun a1 e => funext fun n => by rw [e]; congr 1; ring
      step as ⟨i5, hi5⟩
      have hi5 : i5.val = cs.length + 1 := by scalar_tac
      step as ⟨a1, ha1⟩
      split
      · rename_i hk1
        simp only [hk1, if_true, Prod.map, Option.getD_some, id] at a3
        simp only [lift, bind_tc_ok]
        have v6 := hcast_val u (by omega)
        have v7 := hcast_val h (by omega)
        step as ⟨r1, hr1⟩
        refine ⟨by omega, by rw [abs_le]; omega, by rw [e]; omega, ?_, by omega⟩
        rw [← a3, e, es _ (hi5 ▸ ha1)]
        simp only [Nat.sub_self, retry, run_pure, Prod.map, Option.getD_none, id]
        congr 1; omega
      · rename_i hk1
        simp only [hk1] at a3
        step as ⟨t1, ht1⟩
        refine ⟨by omega, a2, by rw [ht1, add_mul]; omega, ?_, by omega⟩
        rw [← a3, ht1, es _ (hi5 ▸ ha1)]
        simp only [Bool.false_eq_true, if_false]
    · have : t.val = 2048 := by scalar_tac
      simp only [WP.spec_ok]
      rw [this] at a3 a4
      exact ⟨a3.symm, by rw [hv] at a2; exact_mod_cast a2, a4⟩
  · exact ⟨by simp, by simp, by simp, by rw [← hT]; rfl⟩

theorem gauss_spec (cs c : Slice U64) (b : U32) (n : Usize) (h1 : 1 ≤ b.val) (h2 : b.val ≤ 28)
    (hl : cs.length ≤ 64) (hc : n.val * (2048 * (cs.length + 1)) ≤ c.length) :
    draw.gauss cs b n c ⦃ r => r.val.map (·.val) =
        ((rep (gauss1 (cs.val.map (·.val)) b.val) n.val).run fun i => (wordsV c.val).getD i 0).1 ∧
      r.val.length = n.val ∧ ∀ x ∈ r.val, |x.val| ≤ 2 ^ (b.val - 1) ⦄ := by
  unfold draw.gauss draw.gauss_loop
  set p := gauss1 (cs.val.map (·.val)) b.val
  generalize hW : 2048 * (cs.length + 1) = W at hc
  apply loop.spec_decr_nat (fun s : alloc.vec.Vec I64 × Usize × Usize => n.val - s.2.2.val)
    (fun s => s.2.2.val ≤ n.val ∧ s.1.val.length = s.2.2.val ∧ s.2.1.val ≤ s.2.2.val * W ∧
      (∀ x ∈ s.1.val, |x.val| ≤ 2 ^ (b.val - 1)) ∧
      s.1.val.map (·.val) ++ ((rep p (n.val - s.2.2.val)).run fun i => coins c (i + s.2.1.val)).1 =
        ((rep p n.val).run fun i => (wordsV c.val).getD i 0).1)
  · rintro ⟨v, a, i⟩ ⟨a1, a2, a3, a4, a5⟩
    dsimp only at a1 a2 a3 a4 a5 ⊢
    unfold draw.gauss_loop.body
    split
    · have hi : i.val < n.val := by scalar_tac
      have hb : (i.val + 1) * W ≤ n.val * W := Nat.mul_le_mul_right _ hi
      rw [add_mul, one_mul] at hb
      step with gauss_one_spec cs c b a h1 h2 hl (by omega) as ⟨x, q, e1, e2, e3⟩
      step as ⟨v1, hv⟩
      step as ⟨i1, hi1⟩
      rw [show n.val - i.val = n.val - (i.val + 1) + 1 by omega, rep, run_bind, e1, run_bind,
        run_pure] at a5
      refine ⟨by omega, by simp [hv, hi1, a2], by rw [hi1, add_mul]; omega, fun y hy => ?_, ?_,
        by omega⟩
      · rcases List.mem_append.1 (hv ▸ hy) with hy | hy
        exacts [a4 y hy, List.mem_singleton.1 hy ▸ e2]
      · rw [← a5, hv, hi1]; simp
    · have : i.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [this, Nat.sub_self] at a5
      exact ⟨by simpa [rep] using a5, a2.trans this, a4⟩
  · exact ⟨by simp, by simp, by simp, by simp, rfl⟩

end Sylvanite.Impl.Reduce
