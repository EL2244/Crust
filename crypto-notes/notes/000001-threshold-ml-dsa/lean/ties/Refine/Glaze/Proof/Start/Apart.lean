import Refine.Glaze.Proof.Start.Fits
/-! # The test of the pair keys -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

namespace Start
theorem equal_keys_bit (a b : Std.Array U8 32#usize) :
    session.equal_keys a b ⦃ r => r.val = if bytes a.val = bytes b.val then 1 else 0 ⦄ := by
  have loop : session.equal_keys_loop ⟨0#usize, 32#usize⟩ a b 0#u8 ⦃ r => r.val = 0 ↔ bytes a.val = bytes b.val ⦄ := by
    unfold session.equal_keys_loop
    refine index_loop _ (fun u (x : U8) => x.val = 0 ↔ ∀ i < u, a.val[i]! = b.val[i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' o hi e h
      have hi : i.val < 32 := by simpa using hi
      simp only [session.equal_keys_loop.body, e, bind_tc_ok, lift]
      step as ⟨x, ex⟩
      step as ⟨y, ey⟩
      refine ⟨_, rfl, ?_⟩
      rw [UScalar.val_or, Nat.or_eq_zero_iff, h, UScalar.val_xor, Nat.xor_eq_zero_iff, Nat.forall_lt_succ_right, ← UScalar.eq_equiv, ex, ey,
        getElem!_pos a.val i.val (by simpa using hi), getElem!_pos b.val i.val (by simpa using hi)]
    · intro it it' o e h
      simp only [session.equal_keys_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, h.trans ?_⟩
      rw [bytes_inj]
      refine ⟨fun g => List.ext_getElem (by simp) fun i h1 h2 => ?_, fun g i _ => by rw [g]⟩
      have := g i (by simpa using h1)
      rwa [getElem!_pos _ i h1, getElem!_pos _ i h2] at this
  unfold session.equal_keys
  refine spec_bind loop fun d hd => (spec_ok _).2 ?_
  by_cases z : d = 0#u8
  · subst z; rw [if_pos (hd.1 rfl)]; rfl
  · rw [if_neg fun e => z (UScalar.eq_of_val_eq (hd.2 e)), decide_eq_false z]; rfl
theorem equal_keys_spec (a b : Std.Array U8 32#usize) : session.equal_keys a b ⦃ r => r.val = 0 ↔ bytes a.val ≠ bytes b.val ⦄ :=
  spec_mono (equal_keys_bit a b) fun r e => by rw [e]; split <;> simp [*]

theorem others_succ (P : List Bytes) (s : List ℕ) (me k : ℕ) (hk : k < s.length) : others P (s.take (k + 1)) me =
    others P (s.take k) me ++ if s[k] ≠ me ∧ s[k] < P.length then [P[s[k]]!] else [] := by
  rw [List.take_succ_eq_append_getElem hk, others, others, List.filter_append, List.map_append]
  congr 1
  by_cases c : s[k] ≠ me ∧ s[k] < P.length
  · rw [if_pos c, List.filter_cons_of_pos (by simpa using c)]; rfl
  · rw [if_neg c, List.filter_cons_of_neg (by simpa using c)]; rfl
section
variable (pairs : Slice (Std.Array U8 32#usize)) (set : Slice Usize) (me : Usize)
theorem at_set (i : Usize) (hi : i.val < set.val.length) : ∃ x, Slice.index_usize set i = ok x ∧
    x.val = (nats set.val)[i.val]'(by simpa [nats] using hi) := by
  obtain ⟨x, e, h⟩ := spec_imp_exists (Slice.index_usize_spec set i hi)
  exact ⟨x, e, by rw [h]; simp [nats]⟩
theorem at_pairs (j : Usize) (hj : j.val < pairs.val.length) : ∃ a, Slice.index_usize pairs j = ok a ∧
    bytes a.val = (strs pairs.val)[j.val]! := by
  obtain ⟨x, e, h⟩ := spec_imp_exists (Slice.index_usize_spec pairs j hj)
  exact ⟨x, e, by rw [h, getElem!_pos _ _ (by simpa [strs] using hj)]; simp [strs]⟩
theorem repeats_spec (count : Usize) (hc : count.val ≤ set.val.length) (key : Std.Array U8 32#usize) :
    session.repeats pairs set me count key ⦃ r =>
      r.val = 0 ↔ bytes key.val ∉ others (strs pairs.val) ((nats set.val).take count.val) me.val ⦄ := by
  unfold session.repeats session.repeats_loop
  refine index_loop _ (fun u (x : U8) => x.val = 0 ↔ bytes key.val ∉ others (strs pairs.val) ((nats set.val).take u) me.val)
    _ _ _ _ (by simp) (by simp [others]) ?_ ?_
  · intro i it it' o hi e h
    obtain ⟨x, ex, hx⟩ := at_set set i (by omega)
    have nx := others_succ (strs pairs.val) (nats set.val) me.val i.val (by simp [nats]; omega)
    rw [← hx] at nx
    simp only [session.repeats_loop.body, e, bind_tc_ok, lift]
    change spec (do let _ ← Slice.index_usize set i; _) _
    simp only [ex, bind_tc_ok]
    have pl : (strs pairs.val).length = pairs.val.length := by simp [strs]
    split
    · rename_i c1
      have c1 : x.val ≠ me.val := by simpa [UScalar.eq_equiv] using c1
      split
      · rename_i c2
        have c2 : x.val < pairs.val.length := by simpa using c2
        obtain ⟨a, ea, ha⟩ := at_pairs pairs x c2
        simp only [ea, bind_tc_ok]
        refine spec_bind (equal_keys_spec a key) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [nx, if_pos ⟨c1, pl ▸ c2⟩, UScalar.val_or, Nat.or_eq_zero_iff, h, hr, ha, List.mem_append, List.mem_singleton, not_or]
        exact and_congr_right fun _ => not_congr eq_comm
      · rename_i c2
        have c2 : ¬ x.val < pairs.val.length := by simpa using c2
        exact (spec_ok _).2 ⟨_, rfl, by rw [nx, if_neg fun z => c2 (pl ▸ z.2), List.append_nil]; exact h⟩
    · rename_i c1
      have c1 : x.val = me.val := by simpa [UScalar.eq_equiv] using c1
      exact (spec_ok _).2 ⟨_, rfl, by rw [nx, if_neg fun z => z.1 c1, List.append_nil]; exact h⟩
  · intro it it' o e h
    simp only [session.repeats_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem pairs_apart_spec : session.pairs_apart pairs set me ⦃ r => r = true ↔
    let x := others (strs pairs.val) (nats set.val) me.val; .replicate 32 0 ∉ x ∧ x.Nodup ⦄ := by
  have z32 : bytes (Std.Array.repeat 32#usize 0#u8).val = .replicate 32 0 := by rw [Std.Array.repeat_val]; decide
  have loop : session.pairs_apart_loop ⟨0#usize, set.len⟩ pairs set me 0#u8 ⦃ r => r.val = 0 ↔
      let x := others (strs pairs.val) (nats set.val) me.val; .replicate 32 0 ∉ x ∧ x.Nodup ⦄ := by
    unfold session.pairs_apart_loop
    refine index_loop _ (fun u (w : U8) => w.val = 0 ↔ .replicate 32 0 ∉ others (strs pairs.val) ((nats set.val).take u) me.val ∧
      (others (strs pairs.val) ((nats set.val).take u) me.val).Nodup) _ _ _ _ (by simp) (by simp [others]) ?_ ?_
    · intro i it it' o hi e h
      have hi : i.val < set.val.length := by simpa using hi
      obtain ⟨x, ex, hx⟩ := at_set set i hi
      have nx := others_succ (strs pairs.val) (nats set.val) me.val i.val (by simpa [nats] using hi)
      rw [← hx] at nx
      simp only [session.pairs_apart_loop.body, e, bind_tc_ok, lift]
      change spec (do let _ ← Slice.index_usize set i; _) _
      simp only [ex, bind_tc_ok]
      have pl : (strs pairs.val).length = pairs.val.length := by simp [strs]
      split
      · rename_i c1
        have c1 : x.val ≠ me.val := by simpa [UScalar.eq_equiv] using c1
        split
        · rename_i c2
          have c2 : x.val < pairs.val.length := by simpa using c2
          obtain ⟨a, ea, ha⟩ := at_pairs pairs x c2
          simp only [ea, bind_tc_ok]
          refine spec_bind (equal_keys_spec a _) fun r hr => spec_bind (repeats_spec pairs set me i hi.le a) fun t ht =>
            (spec_ok _).2 ⟨_, rfl, ?_⟩
          rw [nx, if_pos ⟨c1, pl ▸ c2⟩, UScalar.val_or, UScalar.val_or, Nat.or_eq_zero_iff, Nat.or_eq_zero_iff, h, hr, ht, z32, ha,
            List.mem_append, List.mem_singleton, not_or, ← List.concat_eq_append, List.nodup_concat]
          tauto
        · rename_i c2
          have c2 : ¬ x.val < pairs.val.length := by simpa using c2
          exact (spec_ok _).2 ⟨_, rfl, by rw [nx, if_neg fun z => c2 (pl ▸ z.2), List.append_nil]; exact h⟩
      · rename_i c1
        have c1 : x.val = me.val := by simpa [UScalar.eq_equiv] using c1
        exact (spec_ok _).2 ⟨_, rfl, by rw [nx, if_neg fun z => z.1 c1, List.append_nil]; exact h⟩
    · intro it it' o e h
      simp only [session.pairs_apart_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [List.take_of_length_le (by simp [nats])] at h
  unfold session.pairs_apart
  refine spec_bind loop fun w hw => ?_
  simp only [ct.open]
  refine (spec_ok _).2 ?_
  rw [← hw, decide_eq_true_iff, UScalar.eq_equiv]
  rfl
end
end Start

end Refine.Glaze
