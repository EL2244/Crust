import Sylvanite.Gen.Reduce.Trie
import Sylvanite.Proof.Impl.ReduceTrieMath
/-! The trie code computes the finite map. -/
open Aeneas Aeneas.Std sylvanite_reduce

namespace Sylvanite.Impl.Trie
open trie
variable {V : Type}

@[simp] theorem dval {α} (v : alloc.vec.Vec α) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

@[step] theorem bit_spec (k : Slice U8) (j : Usize) (r : U32) (hr : r.val ≤ 8) :
    trie.bit k j r ⦃ b => b = bitAt k.val (9 * j.val + r.val) ⦄ := by
  have e1 : (9 * j.val + r.val) / 9 = j.val := by omega
  have e2 : (9 * j.val + r.val) % 9 = r.val := by omega
  unfold trie.bit bitAt
  simp only [e1, e2]
  split
  · have : ¬ j.val < k.val.length := by scalar_tac
    simp [this]
  · have hj : j.val < k.val.length := by scalar_tac
    split
    · have : r.val = 0 := by scalar_tac
      simp [hj, this]
    · have : r.val ≠ 0 := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      simp only [hj, this, dif_pos, decide_false, Bool.false_or, ← h2]
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide, ← Nat.shiftRight_eq_div_pow,
        UScalar.eq_equiv, h4]
      simp [h3, hx, Nat.and_one_is_mod, hj]

@[step] theorem next_spec (j : Usize) (r : U32) (hr : r.val ≤ 8) (hj : r.val = 8 → j.val < Usize.max) :
    trie.next j r ⦃ j' r' => 9 * j'.val + r'.val = 9 * j.val + r.val + 1 ∧ r'.val ≤ 8 ⦄ := by
  unfold trie.next
  split
  · step as ⟨i, hi⟩; scalar_tac
  · step as ⟨i, hi⟩; scalar_tac

@[step] theorem same_spec (a b : Slice U8) : trie.same a b ⦃ r => r = decide (a.val = b.val) ⦄ := by
  unfold trie.same trie.same_loop
  apply loop.spec_decr_nat (fun (p : Bool × Usize) => a.length - p.2.val)
    (fun p => p.2.val ≤ a.length ∧ (p.1 = true → a.length = b.length ∧
      a.val.take p.2.val = b.val.take p.2.val) ∧ (p.1 = false → a.val ≠ b.val))
  · rintro ⟨o, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold trie.same_loop.body
    split
    · rename_i ho
      obtain ⟨l, e⟩ := h2 ho
      dsimp only
      split
      · have hi : i.val < a.val.length := by scalar_tac
        have hi' : i.val < b.val.length := by scalar_tac
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        step as ⟨j, hj⟩
        refine ⟨by scalar_tac, fun h => ⟨l, ?_⟩, fun h e => ?_, by scalar_tac⟩
        · rw [hj, List.take_add_one, List.take_add_one, e]
          simp_all
        · simp_all
      · have hi : i.val = a.val.length := by scalar_tac
        have hi' : i.val = b.val.length := by scalar_tac
        rw [List.take_of_length_le hi.ge, List.take_of_length_le hi'.ge] at e
        simp [e]
    · simp [h3 (by simp_all)]
  · refine ⟨by simp, fun h => ⟨by scalar_tac, by simp⟩, fun h e => ?_⟩
    simp [Slice.len, e] at h

theorem down_done {t : Trie V} {k : Key} {p} (h : 9 * k.length < p) : down t k p = t := by
  cases t <;> simp [down, h]

@[step] theorem descend_spec (t : Trie V) (k : Slice U8) :
    trie.descend t k ⦃ r => r = down t k.val 0 ⦄ := by
  unfold trie.descend trie.descend_loop
  apply loop.spec_decr_nat (fun (p : Trie V × Usize × U32 × Bool) =>
      if p.2.2.2 then 9 * k.length + 2 - (9 * p.2.1.val + p.2.2.1.val) else 0)
    (fun p => p.2.2.1.val ≤ 8 ∧ (p.2.2.2 = true → 9 * p.2.1.val + p.2.2.1.val ≤ 9 * k.length) ∧
      down p.1 k.val (9 * p.2.1.val + p.2.2.1.val) = down t k.val 0 ∧
      (p.2.2.2 = false → down p.1 k.val (9 * p.2.1.val + p.2.2.1.val) = p.1))
  · rintro ⟨cur, j, r, go⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold trie.descend_loop.body
    split
    · rename_i hg
      have h2 := h2 hg
      simp only [hg, if_true]
      split
      · simp [h1, ← h3, down]; scalar_tac
      · simp [h1, ← h3, down]; scalar_tac
      · rename_i lo hi
        step as ⟨b, hb⟩
        have : (if b = true then Result.ok hi else .ok lo) ⦃ c => c = if b then hi else lo ⦄ := by
          split <;> simp
        step with this as ⟨c, hc⟩
        step as ⟨j1, r1, e1, e2⟩
        refine ⟨e2, fun h => by scalar_tac, ?_, fun h => down_done (by scalar_tac), ?_⟩
        · rw [← h3, down, if_pos (by scalar_tac), e1, hc, hb]; split <;> rfl
        · split <;> scalar_tac
    · simp [← h3, h4 (by simp_all)]
  · simp

@[step] theorem get_spec (t : Trie V) (k : Slice U8) : trie.get t k ⦃ r => r = look t k.val ⦄ := by
  unfold trie.get
  step as ⟨c, hc⟩
  rw [look, find, ← hc]
  split
  · simp [leafVal]
  · step as ⟨b, hb⟩
    split <;> simp_all [leafVal]
  · simp [leafVal]

/-- The search stops here. -/
def Stop (t : Trie V) (k : Key) (p : ℕ) : Prop := ∀ lo hi, t = .Branch lo hi → 9 * k.length < p

theorem open_spec (t : Trie V) (k : alloc.vec.Vec U8) (v : V) :
    trie.open t k.deref ⦃ cur path j r => r.val ≤ 8 ∧ Stop cur k.val (9 * j.val + r.val) ∧
      plug (ins k v cur (9 * j.val + r.val)) path = ins k v t 0 ∧
      depth path = 9 * j.val + r.val ∧ depth path ≤ 9 * k.val.length + 1 ⦄ := by
  unfold trie.open trie.open_loop
  apply loop.spec_decr_nat (fun (p : Trie V × Path V × Usize × U32 × Bool) =>
      if p.2.2.2.2 then 9 * k.val.length + 2 - (9 * p.2.2.1.val + p.2.2.2.1.val) else 0)
    (fun p => p.2.2.2.1.val ≤ 8 ∧
      (p.2.2.2.2 = true → 9 * p.2.2.1.val + p.2.2.2.1.val ≤ 9 * k.val.length) ∧
      (p.2.2.2.2 = false → Stop p.1 k.val (9 * p.2.2.1.val + p.2.2.2.1.val)) ∧
      plug (ins k v p.1 (9 * p.2.2.1.val + p.2.2.2.1.val)) p.2.1 = ins k v t 0 ∧
      depth p.2.1 = 9 * p.2.2.1.val + p.2.2.2.1.val ∧ depth p.2.1 ≤ 9 * k.val.length + 1)
  · rintro ⟨cur, path, j, r, go⟩ ⟨h1, h2, h4, h3, h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6 ⊢
    have hk : k.deref.val = k.val := dval k
    unfold trie.open_loop.body
    split
    · rename_i hg
      have h2 := h2 hg
      simp only [hg, if_true]
      split
      · simp [h1, h3, h5, Stop]; omega
      · simp [h1, h3, h5, Stop]; omega
      · rename_i lo hi
        step as ⟨b, hb⟩
        have : (if b = true then Result.ok (hi, lo, path) else .ok (lo, hi, path)) ⦃ c o p =>
            c = (if b then hi else lo) ∧ o = (if b then lo else hi) ∧ p = path ⦄ := by
          split <;> simp
        step with this as ⟨c, o, p, hc, ho, hp⟩
        step as ⟨j1, r1, e1, e2⟩
        refine ⟨e2, fun h => by scalar_tac, fun h _ _ _ => by scalar_tac, ?_, ?_, ?_, ?_⟩
        · rw [← h3, ins, if_pos h2, e1, hc, ho, hp, hb, plug, hk, fork]; split <;> rfl
        · simp [depth, hp, h5, e1]
        · simp [depth, hp, h5]; omega
        · split <;> scalar_tac
    · simp [h1, h3, h5, h4 (by simp_all)]; omega
  · simp [plug, depth]

theorem share_spec (p : Path V) (k x : Slice U8) (j : Usize) (r : U32) (new old : Trie V)
    (hr : r.val ≤ 8) (hd : depth p = 9 * j.val + r.val) (hd' : depth p ≤ 9 * k.val.length + 1) :
    trie.share p k x j r ⦃ p' b => depth p' ≤ 9 * k.val.length + 1 ∧ plug (fork b new old) p' =
      plug (split k.val x.val new old (9 * k.val.length - (9 * j.val + r.val)) (9 * j.val + r.val)) p ⦄ := by
  unfold trie.share
  have : trie.share_loop k x p j r ⦃ p' j' r' => r'.val ≤ 8 ∧ depth p' ≤ 9 * k.val.length + 1 ∧
      plug (fork (bitAt k.val (9 * j'.val + r'.val)) new old) p' =
      plug (split k.val x.val new old (9 * k.val.length - (9 * j.val + r.val)) (9 * j.val + r.val)) p ⦄ := by
    unfold trie.share_loop
    apply loop.spec_decr_nat (fun (s : Path V × Usize × U32) =>
        9 * k.val.length - (9 * s.2.1.val + s.2.2.val))
      (fun s => s.2.2.val ≤ 8 ∧ depth s.1 = 9 * s.2.1.val + s.2.2.val ∧
        depth s.1 ≤ 9 * k.val.length + 1 ∧
        plug (split k.val x.val new old (9 * k.val.length - (9 * s.2.1.val + s.2.2.val))
          (9 * s.2.1.val + s.2.2.val)) s.1 =
        plug (split k.val x.val new old (9 * k.val.length - (9 * j.val + r.val)) (9 * j.val + r.val)) p)
    · rintro ⟨q, i, s⟩ ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4 ⊢
      unfold trie.share_loop.body
      dsimp only
      split
      · have hi : i.val < k.val.length := by scalar_tac
        obtain ⟨n, hn⟩ : ∃ n, 9 * k.val.length - (9 * i.val + s.val) = n + 1 :=
          ⟨9 * k.val.length - (9 * i.val + s.val) - 1, by omega⟩
        rw [hn, split] at h4
        step as ⟨b, hb⟩
        step as ⟨b1, hb1⟩
        split
        · rename_i e
          step as ⟨j1, r1, e1, e2⟩
          rw [if_pos (by rw [← hb, ← hb1, e])] at h4
          refine ⟨e2, by simp [depth, h2, e1], by simp [depth]; omega, ?_, by omega⟩
          rw [← h4, plug, e1, hb, show 9 * k.val.length - (9 * i.val + s.val + 1) = n by omega]
        · rename_i e
          rw [if_neg (by rw [← hb, ← hb1]; exact e)] at h4
          simp [h1, h3, h4]
      · have hi : 9 * k.val.length - (9 * i.val + s.val) = 0 := by scalar_tac
        rw [hi, split] at h4
        simp [h1, h3, h4]
    · exact ⟨hr, hd, hd', rfl⟩
  step with this as ⟨p', j', r', h1, h2, h3⟩
  step as ⟨b, hb⟩
  simp [h2, h3, hb]

@[step] theorem close_spec (t : Trie V) (p : Path V) : trie.close t p ⦃ r => r = plug t p ⦄ := by
  unfold trie.close trie.close_loop
  apply loop.spec_decr_nat (fun (s : Trie V × Path V × Bool) => if s.2.2 then depth s.2.1 + 1 else 0)
    (fun s => plug s.1 s.2.1 = plug t p ∧ (s.2.2 = false → s.2.1 = .Top))
  · rintro ⟨c, q, go⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold trie.close_loop.body
    split
    · split
      · simp_all
      · split <;> simp_all [plug, fork, depth]
    · have := h2 (by simp_all); subst this; simpa [plug] using h1
  · simp

theorem set_eq (t : Trie V) (k : alloc.vec.Vec U8) (v : V) : trie.set t k v ⦃ r => r = ins k v t 0 ⦄ := by
  unfold trie.set
  step with open_spec t k v as ⟨cur, path, j, r, h1, h2, h3, h4, h5⟩
  have hk : ∀ k : alloc.vec.Vec U8, k.deref.val = k.val := dval
  split
  · step; simp_all [ins]
  · rename_i x w
    step as ⟨b, hb⟩
    split
    · step; simp_all [ins]
    · step with share_spec _ _ _ _ _ (.Leaf k v) (.Leaf x w) as ⟨p, b1, e1, e2⟩
      rw [ins, if_neg (by simp_all)] at h3
      split <;> step <;> simp_all [fork]
  · rename_i lo hi
    have := h2 lo hi rfl
    rw [ins, if_neg (by omega)] at h3
    step; simp_all

@[step] theorem set_spec (t : Trie V) (k : alloc.vec.Vec U8) (v : V) (h : Ok t) :
    trie.set t k v ⦃ r => Ok r ∧ ∀ y, look r y = if y = k.val then some v else look t y ⦄ :=
  WP.spec_mono (set_eq t k v) fun _ e => e ▸ ins_ok h k v

end Sylvanite.Impl.Trie
