import Sylvanite.Gen.Transcript
import Sylvanite.Proof.Impl.HashView
import Sylvanite.Spec.Lemmas.Eqns.Spec.Sampler
/-! The Rust samplers read their word source as the programs of `Spec.Sampler` do. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Challenge
open Sampler

theorem run_bind' {α β} (p : Sampler α) (f : α → Sampler β) (s : ℕ → Word) :
    (p.bind f).run s = (f (p.run s).1).run (p.run s).2 := by
  induction p generalizing s with
  | pure a => rfl
  | word k ih => exact ih _ _

theorem tries_val : transcript.TRIES.val = 256 := by unfold transcript.TRIES; rfl

theorem mask_spec (bits : U32) (hb : bits.val < 64) (i m w v : U64)
    (hi : i.val = 1 <<< bits.val % U64.size) (hm : m.val = i.val - 1)
    (hv : v.val = (w &&& m).val) : v.val = low bits.val w.bv := by
  have h1 : 2 ^ bits.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hb
  have : i.val = 2 ^ bits.val := by
    rw [hi, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using h1)]
  rw [hv, UScalar.val_and, hm, this, Nat.and_two_pow_sub_one_eq_mod]; rfl

variable {X : Type} {inst : xof.Xof X} (S : XofSpec inst)

theorem tries_step {α} (f : Word → Option α) (t : ℕ) (ht : t < 256) (s : ℕ → Word) :
    (tries f (256 - t)).run s = match f (s 0) with
      | some a => (some a, fun n => s (n + 1))
      | none => (tries f (256 - (t + 1))).run fun n => s (n + 1) := by
  rw [show 256 - t = 256 - (t + 1) + 1 by omega, tries, run]
  cases f (s 0) <;> rfl

theorem one_le_shift (bits : U32) (hb : bits.val < 64) : 1 ≤ 1 <<< bits.val % U64.size := by
  have h1 : 2 ^ bits.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hb
  rw [Nat.one_shiftLeft, Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using h1)]
  exact Nat.one_le_two_pow

theorem uniform_spec (x : X) (q : U64) (bits : U32) (hb : bits.val < 64) (hx : S.inv x) :
    transcript.uniform inst x q bits ⦃ r x' => S.inv x' ∧
      (uniform q.val bits.val).run (S.view x) = (r.map (·.val), S.view x') ⦄ := by
  unfold transcript.uniform
  step as ⟨i, hi, _⟩
  have := one_le_shift bits hb
  step as ⟨m, hm⟩
  unfold transcript.uniform_loop
  apply loop.spec_decr_nat (fun (p : X × Option U64 × Usize) => 256 - p.2.2.val)
    (fun p => S.inv p.1 ∧ p.2.2.val ≤ 256 ∧ (p.2.1.isSome → p.2.2.val = 256) ∧
      (uniform q.val bits.val).run (S.view x) =
      match p.2.1 with
      | some v => (some v.val, S.view p.1)
      | none => (tries (fun w => if low bits.val w < q.val then some (low bits.val w) else none)
          (256 - p.2.2.val)).run (S.view p.1))
  · rintro ⟨y, r, t⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold transcript.uniform_loop.body
    have ht := tries_val
    split
    · have hw := S.word y h1
      step with hw as ⟨w, y1, hy1, hw, hv⟩
      step as ⟨v, hv1, hv2⟩
      have hlt : t.val < 256 := by scalar_tac
      have hl := mask_spec bits hb i m w v hi hm hv1
      obtain rfl : r = none := by
        cases r with
        | none => rfl
        | some _ => have := h3 rfl; omega
      dsimp only at h4
      rw [tries_step _ _ hlt, ← hw, ← hl, ← hv] at h4
      step as ⟨b, hb'⟩
      subst hb'
      split
      · rename_i hq
        have hq : v.val < q.val := of_decide_eq_true hq
        simp only [WP.spec_ok]
        rw [if_pos hq] at h4
        exact ⟨hy1, by omega, fun _ => ht, h4, by omega⟩
      · rename_i hq
        have hq : ¬ v.val < q.val := fun h => hq (decide_eq_true h)
        step as ⟨t1, ht1⟩
        rw [if_neg hq] at h4
        refine ⟨hy1, by omega, by simp, ?_, by omega⟩
        rw [ht1]; exact h4
    · have : t.val = 256 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨h1, ?_⟩
      rw [h4, this]
      cases r <;> rfl
  · exact ⟨hx, by simp, by simp, rfl⟩

theorem many_succ {α} (p : Sampler (Option α)) (n : ℕ) (s : ℕ → Word) :
    (many p (n + 1)).run s = match (p.run s).1 with
      | none => (none, (p.run s).2)
      | some a => (((many p n).run (p.run s).2).1.map (a :: ·), ((many p n).run (p.run s).2).2) := by
  rw [many, run_bind']
  cases (p.run s).1 with
  | none => rfl
  | some a => dsimp only; rw [run_bind']; rfl

/-- On failure the contents of `out` are unspecified. -/
theorem uniform_fill_spec (x : X) (q : U64) (bits : U32) (out : Slice U64) (hb : bits.val < 64)
    (hx : S.inv x) :
    transcript.uniform_fill inst x q bits out ⦃ b x' out' => S.inv x' ∧ out'.length = out.length ∧
      (many (uniform q.val bits.val) out.length).run (S.view x) =
        (if b then some (out'.val.map (·.val)) else none, S.view x') ⦄ := by
  unfold transcript.uniform_fill transcript.uniform_fill_loop
  apply loop.spec_decr_nat (fun (p : X × Slice U64 × Bool × Usize) => out.length - p.2.2.2.val)
    (fun p => S.inv p.1 ∧ p.2.1.length = out.length ∧ p.2.2.2.val ≤ out.length ∧
      (p.2.2.1 = false → p.2.2.2.val = out.length) ∧
      (many (uniform q.val bits.val) out.length).run (S.view x) =
      if p.2.2.1 then
        let o := (many (uniform q.val bits.val) (out.length - p.2.2.2.val)).run (S.view p.1)
        (o.1.map (((p.2.1.val.take p.2.2.2.val).map (·.val)) ++ ·), o.2)
      else (none, S.view p.1))
  · rintro ⟨y, o, b, i⟩ ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    unfold transcript.uniform_fill_loop.body
    dsimp only
    split
    · have hlt : i.val < out.length := by scalar_tac
      obtain rfl : b = true := by
        cases b with
        | true => rfl
        | false => have := h4 rfl; omega
      have hu := uniform_spec S y q bits hb h1
      step with hu as ⟨r, y1, hy1, hr⟩
      rw [if_pos rfl, show out.length - i.val = out.length - (i.val + 1) + 1 by omega, many_succ, hr] at h5
      cases r with
      | none =>
        simp only [WP.spec_ok]
        refine ⟨hy1, h2, by simp [h2], by simp [h2], by simpa using h5, ?_⟩
        simp [h2]; omega
      | some v =>
        dsimp only
        step as ⟨s, hs⟩
        step as ⟨i1, hi1⟩
        subst hs
        refine ⟨hy1, by simpa using h2, by omega, by simp, ?_, by omega⟩
        rw [h5, hi1]
        have hl : i.val < o.val.length := by simpa [← h2] using hlt
        simp only [Option.map_some, Option.map_map, if_true, Slice.set_val_eq]
        congr 2
        funext z
        simp [List.take_add_one, List.take_set_of_le, hl]
    · have : i.val = out.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨h1, h2, ?_⟩
      rw [h5, this]
      cases b
      · rfl
      · simp [many, run, ← h2]
  · refine ⟨hx, rfl, by simp, by simp, ?_⟩
    simp

@[step] theorem contains_spec (v : alloc.vec.Vec Usize) (x : Usize) :
    transcript.contains v x ⦃ b => b = decide (x ∈ v.val) ⦄ := by
  unfold transcript.contains transcript.contains_loop
  apply loop.spec_decr_nat (fun (p : Bool × Usize) => v.length - p.2.val)
    (fun p => p.2.val ≤ v.length ∧ p.1 = decide (x ∈ v.val.take p.2.val))
  · rintro ⟨b, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold transcript.contains_loop.body
    dsimp only
    split
    · step as ⟨y, hy⟩
      have hl : i.val < v.val.length := by scalar_tac
      have ht : v.val.take (i.val + 1) = v.val.take i.val ++ [y] := by
        rw [hy, List.take_add_one, List.getElem?_eq_getElem hl]; rfl
      split
      · rename_i he
        step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi1, ht, ← he]; simp
      · rename_i hne
        step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi1, ht, h2]; simp [Ne.symm hne]
    · have : i.val = v.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [h2, this, List.take_length]
  · simp

theorem orderedInsert_mid (x : ℕ) (a b : List ℕ) (ha : ∀ y ∈ a, y < x) (hb : ∀ y ∈ b, x < y) :
    (a ++ b).orderedInsert (· ≤ ·) x = a ++ x :: b := by
  induction a with
  | nil =>
    cases b with
    | nil => rfl
    | cons y b => simp [(hb y (by simp)).le]
  | cons y a ih =>
    have := ha y (by simp)
    simp [not_le.2 this, ih fun z hz => ha z (by simp [hz])]

theorem set_split {α} (w : List α) (i : ℕ) (y : α) (hi : i < w.length) :
    w.set i y = w.take i ++ y :: w.drop (i + 1) := by
  rw [List.set_eq_take_append_cons_drop, if_pos hi]

theorem insert_sorted_spec (v : alloc.vec.Vec Usize) (x : Usize) (hl : v.length < Usize.max)
    (hs : (v.val.map (·.val)).Pairwise (· ≤ ·)) (hx : x ∉ v.val) :
    transcript.insert_sorted v x ⦃ r =>
      r.val.map (·.val) = (v.val.map (·.val)).orderedInsert (· ≤ ·) x.val ⦄ := by
  unfold transcript.insert_sorted
  dsimp only
  step as ⟨v1, hv1⟩
  have hloop : transcript.insert_sorted_loop v1 x v.len ⦃ w i => i.val ≤ v.length ∧
      w.length = v.length + 1 ∧ w.val.take i.val = v.val.take i.val ∧
      w.val.drop (i.val + 1) = v.val.drop i.val ∧ (∀ y ∈ v.val.drop i.val, x.val < y.val) ∧
      ∀ y ∈ v.val.take i.val, y.val ≤ x.val ⦄ := by
    unfold transcript.insert_sorted_loop
    apply loop.spec_decr_nat (fun (p : alloc.vec.Vec Usize × Usize) => p.2.val)
      (fun p => p.2.val ≤ v.length ∧
        p.1.length = v.length + 1 ∧ p.1.val.take p.2.val = v.val.take p.2.val ∧
        p.1.val.drop (p.2.val + 1) = v.val.drop p.2.val ∧ (∀ y ∈ v.val.drop p.2.val, x.val < y.val))
    · rintro ⟨w, i⟩ ⟨h1, h2, h3, h4, h5⟩
      dsimp only at h1 h2 h3 h4 h5 ⊢
      have h1' : i.val ≤ v.val.length := h1
      have h2' : w.val.length = v.val.length + 1 := h2
      unfold transcript.insert_sorted_loop.body
      split
      · step as ⟨j, hj⟩
        step as ⟨y, hy⟩
        have hi : i.val = j.val + 1 := by omega
        have hjv : j.val < v.val.length := by omega
        have hyv : y = v.val[j.val] := by
          have e : (w.val.take i.val)[j.val]? = (v.val.take i.val)[j.val]? := by rw [h3]
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
            List.getElem?_eq_getElem hjv, List.getElem?_eq_getElem (by omega)] at e
          rw [hy]; exact Option.some.inj e
        split
        · rename_i hgt
          have hgt : x.val < y.val := hgt
          step as ⟨y', hy'⟩
          step as ⟨_, back, _, hback⟩
          have hd : v.val.drop j.val = y :: v.val.drop i.val := by
            rw [hyv, hi, List.drop_eq_getElem_cons hjv]
          have hset : (back y').val = v.val.take i.val ++ y :: v.val.drop i.val := by
            rw [hback, alloc.vec.Vec.set_val_eq, set_split _ _ _ (by omega), h3, h4, hy', ← hy]
          have hlen : (v.val.take i.val).length = i.val := by rw [List.length_take]; omega
          refine ⟨by omega, ?_, ?_, ?_, ?_, by omega⟩
          · rw [hback]; simpa using h2
          · rw [hset, List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left (by omega)]
          · rw [hset, ← hi, List.drop_left' hlen, hd]
          · rw [hd]; intro z hz
            rcases List.mem_cons.1 hz with rfl | hz
            exacts [hgt, h5 z hz]
        · rename_i hgt
          have hgt : ¬ x.val < y.val := hgt
          simp only [WP.spec_ok]
          refine ⟨h1, h2, h3, h4, h5, fun z hz => ?_⟩
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hz
          rw [List.length_take] at hk
          rw [List.getElem_take]
          rcases Nat.lt_or_ge k j.val with hkj | hkj
          · have := List.pairwise_iff_getElem.1 (List.pairwise_map.1 hs) k j.val (by omega) hjv hkj
            rw [← hyv] at this; omega
          · obtain rfl : k = j.val := by omega
            rw [← hyv]; omega
      · have : i.val = 0 := by scalar_tac
        simp only [WP.spec_ok]
        exact ⟨h1, h2, h3, h4, h5, by simp [this]⟩
    · simp [hv1]
  step with hloop as ⟨w, i, h1, h2, h3, h4, h5, h6⟩
  step as ⟨_, back, _, hback⟩
  rw [hback, alloc.vec.Vec.set_val_eq, set_split _ _ _ (by scalar_tac), h3, h4]
  conv_rhs => rw [← List.take_append_drop i.val v.val, List.map_append]
  rw [orderedInsert_mid]
  · simp
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    refine lt_of_le_of_ne (h6 z hz) fun e => hx ?_
    rw [← UScalar.eq_of_val_eq e]; exact List.mem_of_mem_take hz
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact h5 z hz

theorem fresh_spec (x : X) (logn : U32) (v : alloc.vec.Vec Usize) (hb : logn.val ≤ 32) (hx : S.inv x) :
    transcript.fresh inst x logn v ⦃ r x' => S.inv x' ∧ (∀ c ∈ r, c ∉ v.val) ∧
      (fresh logn.val (v.val.map (·.val))).run (S.view x) = (r.map (·.val), S.view x') ⦄ := by
  unfold transcript.fresh
  step as ⟨i, hi, _⟩
  have := one_le_shift logn (by omega)
  step as ⟨m, hm⟩
  unfold transcript.fresh_loop
  apply loop.spec_decr_nat (fun (p : X × Option Usize × Usize) => 256 - p.2.2.val)
    (fun p => S.inv p.1 ∧ p.2.2.val ≤ 256 ∧ (p.2.1.isSome → p.2.2.val = 256) ∧
      (∀ c ∈ p.2.1, c ∉ v.val) ∧
      (fresh logn.val (v.val.map (·.val))).run (S.view x) =
      match p.2.1 with
      | some c => (some c.val, S.view p.1)
      | none => (tries (fun w => if low logn.val w ∈ v.val.map (·.val) then none
          else some (low logn.val w)) (256 - p.2.2.val)).run (S.view p.1))
  · rintro ⟨y, r, t⟩ ⟨h1, h2, h3, h5, h4⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    unfold transcript.fresh_loop.body
    simp only [sylvanite_ct.public64, bind_tc_ok]
    have ht := tries_val
    split
    · have hw := S.word y h1
      step with hw as ⟨w, y1, hy1, hw, hv⟩
      step as ⟨u, hu1, hu2⟩
      step as ⟨c, hc⟩
      step as ⟨b, hbb⟩
      have hlt : t.val < 256 := by scalar_tac
      have hl := mask_spec logn (by omega) i m w u hi hm hu1
      have hcu : c.val = u.val := by
        have h32 : u.val < 2 ^ 32 := by
          rw [hl]
          exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) hb)
        rw [hc, UScalar.cast_val_eq, Nat.mod_eq_of_lt]
        refine lt_of_lt_of_le h32 (Nat.pow_le_pow_right (by decide) ?_)
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      have hmem : c.val ∈ v.val.map (·.val) ↔ c ∈ v.val := by
        refine ⟨fun h => ?_, fun h => List.mem_map_of_mem h⟩
        obtain ⟨z, hz, e⟩ := List.mem_map.1 h
        rwa [← UScalar.eq_of_val_eq e]
      obtain rfl : r = none := by
        cases r with
        | none => rfl
        | some _ => have := h3 rfl; omega
      dsimp only at h4
      rw [tries_step _ _ hlt, ← hw, ← hl, ← hv, ← hcu] at h4
      split
      · rename_i hq
        step as ⟨t1, ht1⟩
        rw [if_pos (hmem.2 (by simpa [hbb] using hq))] at h4
        refine ⟨hy1, by omega, by simp, by simp, ?_, by omega⟩
        rw [ht1]; exact h4
      · rename_i hq
        have hq : c ∉ v.val := by simpa [hbb] using hq
        simp only [WP.spec_ok]
        rw [if_neg (fun h => hq (hmem.1 h))] at h4
        exact ⟨hy1, by omega, fun _ => ht, by simpa using hq, h4, by omega⟩
    · have : t.val = 256 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨h1, h5, ?_⟩
      rw [h4, this]
      cases r <;> rfl
  · exact ⟨hx, by simp, by simp, by simp, rfl⟩

theorem positions_spec (x : X) (logn : U32) (l : Usize) (hb : logn.val ≤ 32) (hx : S.inv x) :
    transcript.positions inst x logn l ⦃ r x' => S.inv x' ∧
      (positions logn.val l.val).run (S.view x) = (r.map fun v => v.val.map (·.val), S.view x') ⦄ := by
  unfold transcript.positions
  have hloop : transcript.positions_loop inst x logn l (alloc.vec.Vec.new Usize) true 0#usize
      ⦃ x' v b => S.inv x' ∧ (positions logn.val l.val).run (S.view x) =
        (if b then some (v.val.map (·.val)) else none, S.view x') ⦄ := by
    unfold transcript.positions_loop
    apply loop.spec_decr_nat (fun (p : X × alloc.vec.Vec Usize × Bool × Usize) => l.val - p.2.2.2.val)
      (fun p => S.inv p.1 ∧ p.2.1.length ≤ p.2.2.2.val ∧ p.2.2.2.val ≤ l.val ∧
        (p.2.2.1 = false → p.2.2.2.val = l.val) ∧ (p.2.1.val.map (·.val)).Pairwise (· ≤ ·) ∧
        (positions logn.val l.val).run (S.view x) =
        if p.2.2.1 then (positionsFrom logn.val (l.val - p.2.2.2.val) (p.2.1.val.map (·.val))).run (S.view p.1)
        else (none, S.view p.1))
    · rintro ⟨y, v, b, i⟩ ⟨h1, h2, h3, h4, hs, h5⟩
      dsimp only at h1 h2 h3 h4 hs h5 ⊢
      unfold transcript.positions_loop.body
      split
      · have hlt : i.val < l.val := by scalar_tac
        obtain rfl : b = true := by
          cases b with
          | true => rfl
          | false => have := h4 rfl; omega
        have hu := fresh_spec S y logn v hb h1
        step with hu as ⟨r, y1, hy1, hn, hr⟩
        rw [if_pos rfl, show l.val - i.val = l.val - (i.val + 1) + 1 by omega, positionsFrom,
          run_bind', hr] at h5
        cases r with
        | none =>
          simp only [WP.spec_ok]
          exact ⟨hy1, by omega, le_rfl, by simp, hs, h5, by omega⟩
        | some c =>
          dsimp only
          have hi := insert_sorted_spec v c (by scalar_tac) hs (hn c rfl)
          step with hi as ⟨v1, hv1⟩
          step as ⟨i1, hi1⟩
          have hlen := congrArg List.length hv1
          rw [List.orderedInsert_length, List.length_map, List.length_map] at hlen
          refine ⟨hy1, by scalar_tac, by omega, by simp, ?_, ?_, by omega⟩
          · rw [hv1]; exact hs.orderedInsert _ _
          · rw [h5, hi1, hv1]; rfl
      · have : i.val = l.val := by scalar_tac
        simp only [WP.spec_ok]
        refine ⟨h1, ?_⟩
        rw [h5, this]
        cases b
        · rfl
        · simp [positionsFrom, run]
    · exact ⟨hx, by simp, by simp, by simp, by simp, by simp [positions]⟩
  step with hloop as ⟨x', v, b, h1, h2⟩
  cases b <;> simp only [WP.spec_ok, if_true, Bool.false_eq_true, if_false] <;> exact ⟨h1, h2⟩

end Sylvanite.Impl.Challenge
