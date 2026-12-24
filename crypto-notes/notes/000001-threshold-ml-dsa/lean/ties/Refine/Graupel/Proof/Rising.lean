import Refine.Graupel.Proof.Replies
/-! # Rising lists of numbers, and requests -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset

open Coord
theorem rising_spec (l : Slice U8) (least most : Usize) :
    session.rising l least most ⦃ b => (b ↔ (nats l.val).Pairwise (· < ·) ∧ ∀ x ∈ nats l.val, least.val ≤ x ∧ x ≤ most.val) ⦄ := by
  have := usize_big
  unfold session.rising session.rising_loop
  refine index_loop _ (fun k (s : Bool × Usize) =>
    (s.1 ↔ ((nats l.val).take k).Pairwise (· < ·) ∧ ∀ x ∈ (nats l.val).take k, least.val ≤ x ∧ x ≤ most.val) ∧
    (s.1 → least.val ≤ s.2.val ∧ (∀ x ∈ (nats l.val).take k, x < s.2.val) ∧
      ∀ y, least.val ≤ y → (∀ x ∈ (nats l.val).take k, x < y) → s.2.val ≤ y)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' ⟨r, f⟩ hk hn ⟨h1, h2⟩
    dsimp only at h1 h2
    have hk' : k.val < l.val.length := by scalar_tac
    have e : (nats l.val).take (k.val + 1) = (nats l.val).take k.val ++ [l.val[k.val].val] := by
      rw [List.take_add_one]; simp [nats, hk']
    have key : ∀ (r' : Bool) (f' : Usize), f'.val = l.val[k.val].val + 1 →
        (r' ↔ r ∧ f.val ≤ l.val[k.val].val ∧ l.val[k.val].val ≤ most.val) →
        (r' ↔ ((nats l.val).take (k.val + 1)).Pairwise (· < ·) ∧
          ∀ x ∈ (nats l.val).take (k.val + 1), least.val ≤ x ∧ x ≤ most.val) ∧
        (r' → least.val ≤ f'.val ∧ (∀ x ∈ (nats l.val).take (k.val + 1), x < f'.val) ∧
          ∀ y, least.val ≤ y → (∀ x ∈ (nats l.val).take (k.val + 1), x < y) → f'.val ≤ y) := by
      intro r' f' hf hr
      rw [e, hf, hr, List.pairwise_append]
      simp only [List.pairwise_singleton, List.mem_append, List.mem_singleton, forall_eq, true_and]
      refine ⟨⟨fun ⟨a, b, c⟩ => ?_, fun ⟨⟨a, b⟩, c⟩ => ?_⟩, fun ⟨a, b, c⟩ => ?_⟩
      · obtain ⟨u, v, w⟩ := h2 a
        obtain ⟨p, s⟩ := h1.1 a
        refine ⟨⟨p, fun x hx => lt_of_lt_of_le (v x hx) b⟩, ?_⟩
        rintro x (hx | rfl)
        exacts [s x hx, ⟨by omega, c⟩]
      · have hr := h1.2 ⟨a, fun x hx => c x (.inl hx)⟩
        exact ⟨hr, (h2 hr).2.2 _ (c _ (.inr rfl)).1 b, (c _ (.inr rfl)).2⟩
      · obtain ⟨u, v, w⟩ := h2 a
        refine ⟨by omega, ?_, fun y _ hy => hy _ (.inr rfl)⟩
        rintro x (hx | rfl)
        · have := v x hx; omega
        · omega
    simp only [session.rising_loop.body, hn, bind_tc_ok]
    cases r <;> simp only [Bool.false_eq_true, if_false, if_true, bind_tc_ok]
    · step*
    · simp only [bind_assoc_eq]
      step*
      split <;> simp only [bind_assoc_eq, bind_tc_ok] <;> step*
      all_goals exact ⟨_, rfl, key _ _ (by scalar_tac) (by simp; scalar_tac)⟩
  · rintro it it' ⟨r, f⟩ hn ⟨h1, -⟩
    simp only [session.rising_loop.body, hn, bind_tc_ok]
    exact ⟨_, rfl, by simpa [List.take_of_length_le] using h1⟩

/-- A rising list of numbers below n is the sorted list of a set. -/
theorem exists_sorted {n : ℕ} (l : List ℕ) (h : l.Pairwise (· < ·)) (hn : ∀ x ∈ l, x < n) :
    ∃ S : Finset (Fin n), S.sort.map (·.val) = l := by
  let m : List (Fin n) := l.pmap (fun x hx => ⟨x, hx⟩) hn
  have e : m.map (·.val) = l := by simp [m, List.map_pmap]
  have hm : m.Pairwise (· < ·) := by rw [← e, List.pairwise_map] at h; exact h
  refine ⟨m.toFinset, ?_⟩
  rw [← e, (List.toFinset_sort _ (hm.imp ne_of_lt)).2 (hm.imp le_of_lt)]
theorem sorted_lt {n : ℕ} (S : Finset (Fin n)) : (S.sort.map (·.val)).Pairwise (· < ·) := by
  rw [List.pairwise_map]; exact S.sortedLT_sort.pairwise
theorem nats_of_attempts {l : List U8} {I : Finset Attempt} : bytes l = attemptBytes I ↔ nats l = I.sort.map (·.val) := by
  have e (x : List U8) : nats x = (bytes x).map (·.val) := by simp [nats, bytes]
  have e' : (attemptBytes I).map (·.val) = I.sort.map (·.val) := by
    simp only [attemptBytes, List.map_map]
    exact List.map_congr_left fun a _ => by have := a.2; simp; omega
  rw [e, ← e']
  exact ⟨fun h => by rw [h], fun h => List.map_injective_iff.2 Fin.val_injective h⟩

@[step] theorem valid_request_spec (l : Slice U8) (size : Usize) (t : Task) (h : size.val = 7 * (t.extra + 1)) :
    session.valid_request l size ⦃ b => (b ↔ ∃ I, bytes l.val = attemptBytes I ∧ I.Nonempty ∧ ∀ a ∈ I, t.Has a) ⦄ := by
  have ht := t.extra.2
  unfold session.valid_request
  step as ⟨b, hb⟩
  split
  · have : l.val = [] := by simp_all
    simp only [spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro I e hI
    have h1 := congrArg List.length e
    have := hI.card_pos
    rw [attemptBytes_length, bytes_length] at h1
    simp_all
  · have hl : l.val ≠ [] := by simp_all
    step as ⟨m, hm⟩
    refine spec_mono (rising_spec l _ m) fun b hb => hb.trans ⟨fun ⟨a, c⟩ => ?_, fun ⟨I, e, _, hI⟩ => ?_⟩
    · obtain ⟨I, e⟩ := exists_sorted (n := 56) _ a fun x hx => by have := c x hx; omega
      refine ⟨I, nats_of_attempts.2 e.symm, ?_, fun x hx => ?_⟩
      · rw [nonempty_iff_ne_empty]; rintro rfl; simp [nats] at e; exact hl e
      · have := c x.val (e ▸ List.mem_map_of_mem ((mem_sort _).2 hx)); unfold Task.Has; omega
    · rw [nats_of_attempts.1 e]
      refine ⟨sorted_lt I, fun x hx => ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      have := hI a ((mem_sort _).1 ha); unfold Task.Has at this; simp; omega

@[step] theorem prefixed_spec (context message : Slice U8) (h : context.length ≤ 255) (hm : message.length + 321 ≤ Usize.max) :
    session.prefixed context message ⦃ y => bytes y.val = formatted (bytes context.val) (bytes message.val) ⦄ := by
  unfold session.prefixed
  step*
  all_goals try (simp_all [alloc.vec.Vec.with_capacity]; scalar_tac)
  have : byte i5 = Fin.ofNat 256 context.val.length := Fin.ext (by simp [*])
  rw [y_post, out3_post, out2_post, out1_post]
  simp [formatted, alloc.vec.Vec.with_capacity, this]; rfl

variable (C : Setting) in
@[step] theorem z_mask_spec (rid : Str 64#usize) (n : Usize) (i : U8) (k : Slice U8) (a : Attempt) (j : Party) (uk : Key)
    (hn : n.val = a.val) (hi : Names i j) (hk : Are k.val uk) :
    @session.z_mask C.X rid n i k ⦃ v => nats v.val.val = vals (C.O (.zMask (dig rid) a j uk)) ⦄ := by
  unfold session.z_mask
  step as ⟨m, hm⟩
  exact C.oracles.mask_z _ _ _ _ _ _ _ _ hn hi hk hm
end Refine.Graupel
