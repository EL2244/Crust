import Refine.Pingo.Proof.Seeds.Weigh
/-! # Batches of four sets -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Sd
open Finset

theorem lacking_spec (s : seeds.Seeds) (b : seeds.Batch) (h : Fine s b) (p : Usize) (hp : p.val < 32) :
    seeds.Seeds.lacking s b p ⦃ r => ∀ l < 4, (r.val[l]!).val = if (setOf s (idx b l)).testBit p.val then 0 else wt b l ⦄ := by
  unfold seeds.Seeds.lacking seeds.Seeds.lacking_loop
  have e := lanes_val
  refine index_loop _ (fun k (x : Std.Array I64 4#usize) => ∀ l < 4, (x.val[l]!).val =
    if l < k ∧ (setOf s (idx b l)).testBit p.val then 0 else wt b l) _ _ _ _ (by simp) (fun l _ => by simp [wt]) ?_ ?_
  · intro i it it' x hi hn hx
    have hi : i.val < 4 := by omega
    have f := (h _ hi).1
    simp only [seeds.Seeds.lacking_loop.body, hn, lift, bind_tc_ok]
    step as ⟨j, hj⟩
    have vj : idx b i.val = j.val := by rw [idx, bang _ _ (by rw [b.sets.property]; exact hi), hj]
    rw [vj] at f
    step as ⟨u, hu⟩
    have vu : setOf s j.val = u.val := by rw [setOf, bang _ _ f, hu]
    step as ⟨y, hy⟩
    have t : (y &&& 1#u32 = 1#u32) ↔ (setOf s (idx b i.val)).testBit p.val := by
      rw [vj, vu, UScalar.eq_equiv, UScalar.val_and, hy, Nat.testBit, Nat.and_comm]
      show 1 &&& _ = 1 ↔ _
      simp only [Nat.one_and_eq_mod_two, bne_iff_ne]; omega
    split
    · rename_i c
      step as ⟨z, hz⟩
      refine ⟨z, rfl, fun l hl => ?_⟩
      by_cases d : l = i.val
      · rw [hz, d, if_pos ⟨by omega, t.1 c⟩, Array.set_val_eq, List.set_getElem!_eq _ _ _ _ ⟨by rw [x.property]; exact hi, rfl⟩]; rfl
      · rw [hz, Array.set_val_eq, List.set_getElem!_ne _ _ _ _ (by omega), hx l hl]
        exact if_congr (and_congr_left fun _ => by omega) rfl rfl
    · rename_i c
      refine (spec_ok _).2 ⟨x, rfl, fun l hl => (hx l hl).trans (if_congr ?_ rfl rfl)⟩
      by_cases d : l = i.val
      · subst d; simp [mt t.2 c]
      · exact and_congr_left fun _ => by omega
  · intro it it' x hn hx
    simp only [seeds.Seeds.lacking_loop.body, hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, fun l hl => by simpa [e, hl] using hx l hl⟩

/-- Before the turn k: the batches hold the admitted sets below k, and the last one has its first n lanes in use. -/
def Filling (s : seeds.Seeds) (p : ℕ → Prop) (k : ℕ) (bs : List seeds.Batch) (n : ℕ) : Prop :=
  (∀ b ∈ bs, Fine s b) ∧ (∀ g, across bs g = ∑ i ∈ range k with p i, g i) ∧ bs.length ≤ k ∧ n ≤ 4 ∧
  (n < 4 → ∃ pre b, bs = pre ++ [b] ∧ ∀ l, n ≤ l → l < 4 → live b l = 0)

theorem Filling.put {s p k pre b n} (hb : ∀ c ∈ pre ++ [b], Fine s c) (hg : ∀ g, across (pre ++ [b]) g = ∑ i ∈ range k with p i, g i)
    (hl : (pre ++ [b]).length ≤ k + 1) (hn : n < 4) (hz : ∀ l, n ≤ l → l < 4 → live b l = 0) (hk : k < s.sets.length) (hp : p k)
    (b' : seeds.Batch) (h1 : ∀ l, idx b' l = if l = n then k else idx b l) (h2 : ∀ l, wt b' l = if l = n then weightOf s k else wt b l)
    (h3 : ∀ l, live b' l = if l = n then -1 else live b l) : Filling s p (k + 1) (pre ++ [b']) (n + 1) := by
  refine ⟨fun c hc => ?_, fun g => ?_, by simpa using hl, hn, fun _ => ⟨pre, b', rfl, fun l h4 h5 => ?_⟩⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact hb c (List.mem_append_left _ hc)
    · obtain rfl := List.mem_singleton.1 hc
      intro l hl
      have := hb b (by simp) l hl
      rw [h1, h2, h3]
      split
      · exact ⟨hk, .inl ⟨rfl, rfl⟩⟩
      · exact this
  · rw [range_add_one, filter_insert, if_pos hp, sum_insert (by simp), ← hg, across_snoc, across_snoc, add_left_comm]
    congr 1
    have m : n ∈ range 4 := mem_range.2 hn
    rw [← add_sum_erase _ _ m, ← add_sum_erase _ _ m, h1, h3, if_pos rfl, if_pos rfl, hz n le_rfl hn]
    simp only [neg_neg, one_mul, neg_zero, zero_mul, zero_add, add_right_inj]
    exact sum_congr rfl fun l hl => by rw [h1, h3, if_neg (ne_of_mem_erase hl), if_neg (ne_of_mem_erase hl)]
  · rw [h3, if_neg (by omega)]; exact hz l (by omega) h5

theorem set_four {α : Type} [Inhabited α] (a : Std.Array α 4#usize) (n : Usize) (x : α) (hn : n.val < 4) (l : ℕ) :
    (a.set n x).val[l]! = if l = n.val then x else a.val[l]! := by
  rw [Array.set_val_eq]
  split
  · rename_i c; rw [c, List.set_getElem!_eq _ _ _ _ ⟨by rw [a.property]; exact hn, rfl⟩]
  · rw [List.set_getElem!_ne _ _ _ _ (by omega)]

theorem rep_four {α : Type} [Inhabited α] (x : α) (l : ℕ) (hl : l < 4) : (Array.repeat 4#usize x).val[l]! = x := by
  rcases l with _ | _ | _ | _ | l <;> first | rfl | omega

theorem batches_spec (s : seeds.Seeds) (h : Wf s) (o : U32) :
    seeds.Seeds.batches s o ⦃ r => Batched s (fun i => setOf s i &&& o.val = 0) r.val ⦄ := by
  generalize hp : (fun i => setOf s i &&& o.val = 0) = p
  unfold seeds.Seeds.batches
  have e := lanes_val
  have hc := h.count
  have hw := h.weights
  have big := @usize_big
  step as ⟨a, ha⟩
  have : a.val ≤ 2 ^ 16 := by rw [ha]; exact (Nat.div_le_self _ _).trans (by simpa using hc)
  step
  unfold seeds.Seeds.batches_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec seeds.Batch × Usize) => Filling s p k x.1.val x.2.val)
    _ _ _ _ (by simp) ⟨by simp, by simp [across], by simp, e.le, by simp [e]⟩ ?_ ?_
  · rintro i it it' ⟨v, n⟩ hi hn ⟨f1, f2, f3, f4, f5⟩
    have hi : i.val < s.sets.val.length := by simpa using hi
    dsimp only at f1 f2 f3 f4 f5
    simp only [seeds.Seeds.batches_loop.body, hn, lift, bind_tc_ok]
    step as ⟨u, hu⟩
    have t : (u &&& o = 0#u32) ↔ p i.val := by
      rw [← hp]; dsimp only; rw [setOf, bang _ _ hi, ← hu, UScalar.eq_equiv, UScalar.val_and]; rfl
    split
    · rename_i c
      refine spec_bind (Pₘ := fun r : alloc.vec.Vec seeds.Batch × Usize => r.2.val < 4 ∧ ∃ pre b, r.1.val = pre ++ [b] ∧
        (∀ c ∈ pre ++ [b], Fine s c) ∧ (∀ g, across (pre ++ [b]) g = ∑ j ∈ range i.val with p j, g j) ∧
        (pre ++ [b]).length ≤ i.val + 1 ∧ ∀ l, r.2.val ≤ l → l < 4 → live b l = 0) ?_ ?_
      · split
        · step as ⟨v', hv'⟩
          have z : ∀ l < 4, live ⟨Array.repeat 4#usize i, Array.repeat 4#usize 0#i64, Array.repeat 4#usize 0#i64⟩ l = 0 := fun l hl => by
            rw [live, rep_four _ _ hl]; rfl
          refine ⟨by simp, v.val, _, hv', fun c hc => ?_, fun g => ?_, by simpa using f3, fun l _ => z l⟩
          · rcases List.mem_append.1 hc with hc | hc
            · exact f1 c hc
            · obtain rfl := List.mem_singleton.1 hc
              intro l hl
              refine ⟨?_, .inr ⟨z l hl, ?_⟩⟩
              · rw [idx, rep_four _ _ hl]; exact hi
              · rw [wt, rep_four _ _ hl]; rfl
          · rw [across_snoc, f2, sum_eq_zero (s := range 4) fun l hl => by rw [z l (mem_range.1 hl)]; simp, add_zero]
        · rename_i d
          have d : n.val < 4 := lt_of_le_of_ne f4 fun x => d (by rw [UScalar.eq_equiv, x, e])
          obtain ⟨pre, b, e1, e2⟩ := f5 d
          exact (spec_ok _).2 ⟨d, pre, b, e1, e1 ▸ f1, e1 ▸ f2, e1 ▸ (by omega), e2⟩
      · rintro ⟨v1, m⟩ ⟨g1, pre, b, g2, g3, g4, g5, g6⟩
        dsimp only at g1 g2 g6 ⊢
        have l1 : v1.val.length = pre.length + 1 := by simp [g2]
        step as ⟨last, hlast⟩
        have hlast : last.val = pre.length := by simp [l1] at hlast; omega
        have get : ∀ (w : alloc.vec.Vec seeds.Batch) c, w.val = pre ++ [c] → ∀ hh, w.val[last.val]'hh = c := fun w c e _ => by
          simp [e, hlast]
        have put : ∀ (w : alloc.vec.Vec seeds.Batch) c c', w.val = pre ++ [c] → (w.set last c').val = pre ++ [c'] := fun w c c' e => by
          simp [e, hlast]
        step as ⟨b0, k0, p0, q0⟩
        rw [get _ _ g2] at p0
        subst p0 q0
        step as ⟨a0, r0⟩
        step as ⟨x, hx⟩
        have w1 := put _ _ { b0 with sets := a0 } g2
        have l2 : last.val < (v1.set last { b0 with sets := a0 }).val.length := by simp [w1, hlast]
        step as ⟨b1, k1, p1, q1⟩
        rw [get _ _ w1] at p1
        subst p1 q1
        step as ⟨a1, r1⟩
        have w2 := put _ _ { sets := a0, weights := a1, live := b0.live } w1
        have l3 := congrArg List.length w2
        step as ⟨b2, k2, p2, q2⟩
        rw [get _ _ w2] at p2
        subst p2 q2
        step as ⟨a2, r2⟩
        step as ⟨m', hm'⟩
        refine ⟨_, rfl, ?_⟩
        show Filling s _ _ (alloc.vec.Vec.set _ last _).val m'.val
        rw [put _ _ _ w2, hm']
        refine Filling.put g3 g4 g5 g1 g6 hi (t.1 c) _ (fun l => ?_) (fun l => ?_) fun l => ?_
        · rw [idx, r0, set_four _ _ _ g1]; split <;> rfl
        · rw [wt, r1, set_four _ _ _ g1]; split
          · rw [weightOf, bang _ _ (hi.trans_eq hw.symm), hx]
          · rfl
        · rw [live, r2, set_four _ _ _ g1]; split <;> rfl
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, f1, fun g => ?_, by dsimp only; omega, f4, f5⟩
      rw [range_add_one, filter_insert, if_neg (mt t.2 c)]; exact f2 g
  · rintro it it' ⟨v, n⟩ hn ⟨f1, f2, -⟩
    simp only [seeds.Seeds.batches_loop.body, hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, f1, by simpa using f2⟩

end Sd
end Refine.Pingo
