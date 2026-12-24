import Refine.MoulinMajority.Proof.Packed.Layout
import Refine.MoulinMajority.Proof.Rounding.Base
import Rust.MoulinMajority.Funs.PackedDealing
import Moulin.Proof.Signer.Whole.AlgRingRoot
/-! # dealing.rs: a dealing's values at its targets -/
noncomputable section
namespace Refine.Moulin.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Aeneas.Std.ControlFlow
open Moulin.Engine (nth)
open Refine.Moulin.Audit (Tab Is tab_slice tab_vec)
variable {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m)

theorem dot_tab {a b : Slice F} {K : ℕ} {f g : ℕ → ZMod m} (ha : Tab (Is L) a.val K f) (hb : Tab (Is L) b.val K g) :
    dotOf L.val a.val b.val = ∑ k ∈ range K, f k * g k := by
  unfold dotOf
  rw [ha.1, hb.1, min_self]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.1 hk
  rw [List.getD_eq_getElem _ _ (by simp [ha.1, hk]), List.getD_eq_getElem _ _ (by simp [hb.1, hk]), List.getElem_map, List.getElem_map,
    (ha.2 k (ha.1 ▸ hk)).2, (hb.2 k (hb.1 ▸ hk)).2]
theorem dot_spec {a b : Slice F} {K : ℕ} {f g : ℕ → ZMod m} (ha : Tab (Is L) a.val K f) (hb : Tab (Is L) b.val K g) (hK : K < 2 ^ 32) :
    I.dot a b ⦃ r => Is L r (∑ k ∈ range K, f k * g k) ⦄ :=
  spec_mono (L.dot a b (fun x hx => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (ha.2 i hi).1)
    (fun x hx => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (hb.2 i hi).1) (by rw [ha.1, hb.1, min_self]; exact hK))
    fun r h => ⟨h.1, h.2.trans (dot_tab L ha hb)⟩

variable {L}
/-- evaluate: each target's value of dealing g is its weighted column less what it held, and each extra value is a weighted column.
R holds the values before, nodes and targets are positions, and w t is row t of the weights. -/
theorem evaluate_spec (rows : Slice F) (count g : Usize) (nodes targets : alloc.vec.Vec Usize) (weights : Slice (alloc.vec.Vec F))
    (extra : Slice F) {N : ℕ} {R : ℕ → ZMod m} (hr : Tab (Is L) rows.val N R) {w : ℕ → ℕ → ZMod m}
    (hw : ∀ t (ht : t < weights.val.length), Tab (Is L) weights.val[t].val nodes.val.length (w t))
    (hwl : targets.val.length + extra.val.length ≤ weights.val.length) (hK : nodes.val.length < 2 ^ 32)
    (hn : ∀ a ∈ nats nodes.val, count.val * a + g.val < N) (ht : ∀ a ∈ nats targets.val, count.val * a + g.val < N)
    (hd : (nats targets.val).Nodup) (hc : 0 < count.val) (hg : g.val < count.val) :
    let col (a : ℕ) := R (count.val * (nats nodes.val).getD a 0 + g.val)
    let T := targets.val.length
    packed.dealing.evaluate I rows count g (nodes, targets) weights extra ⦃ r =>
      Tab (Is L) r.1.val N (fun n => if ∃ t < T, count.val * (nats targets.val).getD t 0 + g.val = n then
        ∑ a ∈ range nodes.val.length, w (((nats targets.val).idxOf ((n - g.val) / count.val))) a * col a - R n else R n) ∧
      Tab (Is L) r.2.val extra.val.length (fun e => ∑ a ∈ range nodes.val.length, w (T + e) a * col a) ⦄ := by
  intro col T
  have lr := hr.1
  have mx : N ≤ Usize.max := lr ▸ rows.property
  set tg : ℕ → ℕ := fun t => (nats targets.val).getD t 0 with etg
  have ntg (t) (h : t < T) : (nats targets.val).getD t 0 = targets.val[t].val := by
    rw [List.getD_eq_getElem _ _ (by simpa [nats] using h)]; simp [nats]
  have ntn (a) (h : a < nodes.val.length) : (nats nodes.val).getD a 0 = nodes.val[a].val := by
    rw [List.getD_eq_getElem _ _ (by simpa [nats] using h)]; simp [nats]
  have tin (t) (h : t < T) : count.val * targets.val[t].val + g.val < N := ht _ (by simp [nats]; exact ⟨_, List.getElem_mem h, rfl⟩)
  have nin (a) (h : a < nodes.val.length) : count.val * nodes.val[a].val + g.val < N := hn _ (by simp [nats]; exact ⟨_, List.getElem_mem h, rfl⟩)
  show (do
    let column ← secret.Secret.new (alloc.vec.Vec.Insts.Moulin_coreSecretWipe I.zeroizeDefaultIsZeroesInst) (alloc.vec.Vec.with_capacity F nodes.len)
    let column1 ← packed.dealing.evaluate_loop0 I ⟨0#usize, nodes.len⟩ rows count g nodes column
    let rows1 ← packed.dealing.evaluate_loop1 I ⟨0#usize, targets.len⟩ rows count g weights targets column1
    let extra1 ← packed.dealing.evaluate_loop2 I ⟨0#usize, extra.len⟩ weights extra targets column1
    ok (rows1, extra1)) ⦃ _ ⦄
  rw [secret_new, bind_tc_ok]
  have first : packed.dealing.evaluate_loop0 I ⟨0#usize, nodes.len⟩ rows count g nodes (alloc.vec.Vec.with_capacity F nodes.len) ⦃ c =>
      Tab (Is L) (show alloc.vec.Vec F from c).val nodes.val.length col ⦄ := by
    unfold packed.dealing.evaluate_loop0
    refine index_loop _ (fun p (c : alloc.vec.Vec F) => Tab (Is L) c.val p col) _ _ _ _ (by simp) (by simpa [alloc.vec.Vec.with_capacity] using Tab.nil col) ?_ ?_
    · intro p it it' c hp e J
      have hp : p.val < nodes.val.length := by simpa using hp
      have := J.1
      simp only [packed.dealing.evaluate_loop0.body, e, bind_tc_ok]
      step as ⟨a, ea⟩
      have := nin p.val hp
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      refine spec_bind (tab_slice rows i2 hr (by rw [e2, e1, ea]; exact this)) fun x hx => ?_
      refine spec_bind (secret_push _ c x (by scalar_tac)) fun c' ec => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [ec]; refine J.push ?_
      rw [show col p.val = R i2.val by simp only [col]; rw [ntn _ hp, e2, e1, ea]]; exact hx
    · intro it it' c e J
      simp only [packed.dealing.evaluate_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using J⟩
  refine spec_bind first fun c hcol => ?_
  have gc : Goods L (show alloc.vec.Vec F from c).val := fun x hx => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (hcol.2 i hi).1
  -- the targets
  have second : packed.dealing.evaluate_loop1 I ⟨0#usize, targets.len⟩ rows count g weights targets c ⦃ r =>
      Tab (Is L) r.val N (fun n => if ∃ t < T, count.val * tg t + g.val = n then
        ∑ a ∈ range nodes.val.length, w ((nats targets.val).idxOf ((n - g.val) / count.val)) a * col a - R n else R n) ⦄ := by
    unfold packed.dealing.evaluate_loop1
    refine index_loop _ (fun p (r : Slice F) => Tab (Is L) r.val N (fun n => if ∃ t < p, count.val * tg t + g.val = n then
        ∑ a ∈ range nodes.val.length, w ((nats targets.val).idxOf ((n - g.val) / count.val)) a * col a - R n else R n)) _ _ _ _ (by simp)
      (hr.congr fun n _ => by simp) ?_ ?_
    · intro p it it' r hp e J
      have hp : p.val < T := by simpa using hp
      have lr' := J.1
      simp only [packed.dealing.evaluate_loop1.body, e, bind_tc_ok, secret_deref]
      step as ⟨wt, ewt⟩
      refine spec_bind (dot_spec L (a := wt.deref) (b := c.deref) (K := nodes.val.length) (by rw [deref_val, ewt]; exact hw p.val (by omega))
        (by rwa [deref_val]) hK) fun d hdt => ?_
      step as ⟨a, ea⟩
      have ti := tin p.val hp
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      have old : ¬ ∃ t < p.val, count.val * tg t + g.val = i2.val := by
        rintro ⟨t, h1, h2⟩
        rw [e2, e1, ea, ← ntg _ hp] at h2
        have e3 : tg t = tg p.val := Nat.eq_of_mul_eq_mul_left hc (by simp only [etg] at h2 ⊢; omega)
        have lt : t < (nats targets.val).length := by simp [nats]; omega
        have lp : p.val < (nats targets.val).length := by simpa [nats] using hp
        simp only [etg, List.getD_eq_getElem _ _ lt, List.getD_eq_getElem _ _ lp] at e3
        exact absurd ((List.Nodup.getElem_inj_iff hd).1 e3) (by omega)
      refine spec_bind (tab_slice r i2 J (by rw [e2, e1, ea]; exact ti)) fun x hx => ?_
      rw [if_neg old] at hx
      refine spec_bind (L.sub d x hdt.1 hx.1) fun y hy => ?_
      step as ⟨a', ea'⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      rw [show i5 = i2 from UScalar.eq_of_val_eq (by rw [e5, e4, ea', e2, e1, ea])]
      step as ⟨r', er'⟩
      refine ⟨_, rfl, ?_⟩
      rw [er', Slice.set_val_eq]
      refine J.set ?_ fun n hn ne => ?_
      · refine ⟨hy.1, ?_⟩
        rw [hy.2, hdt.2, hx.2, if_pos ⟨p.val, by omega, by simp only [etg]; rw [e2, e1, ea, ntg _ hp]⟩]
        have ix : (nats targets.val).idxOf ((i2.val - g.val) / count.val) = p.val := by
          rw [e2, e1, ea, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hc, show targets.val[p.val].val = (nats targets.val)[p.val]'(by simpa [nats] using hp) by simp [nats]]
          exact hd.idxOf_getElem _ _
        rw [ix]
      · congr 1
        refine propext ⟨fun ⟨t, h1, h2⟩ => ⟨t, by omega, h2⟩, fun ⟨t, h1, h2⟩ => ⟨t, ?_, h2⟩⟩
        by_contra c'
        obtain rfl : t = p.val := by omega
        exact ne (by rw [← h2, e2, e1, ea]; simp only [etg]; rw [ntg _ hp])
    · intro it it' r e J
      simp only [packed.dealing.evaluate_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using J⟩
  refine spec_bind second fun r1 hr1 => ?_
  have third : packed.dealing.evaluate_loop2 I ⟨0#usize, extra.len⟩ weights extra targets c ⦃ r =>
      Tab (Is L) r.val extra.val.length (fun e => ∑ a ∈ range nodes.val.length, w (T + e) a * col a) ⦄ := by
    unfold packed.dealing.evaluate_loop2
    refine index_loop _ (fun p (r : Slice F) => r.val.length = extra.val.length ∧ ∀ i (h : i < r.val.length), i < p →
      Is L r.val[i] (∑ a ∈ range nodes.val.length, w (T + i) a * col a)) _ _ _ _ (by simp) ⟨rfl, fun _ _ h => absurd h (by simp)⟩ ?_ ?_
    · rintro p it it' r hp e ⟨lr2, J⟩
      have hp : p.val < extra.val.length := by simpa using hp
      simp only [packed.dealing.evaluate_loop2.body, e, bind_tc_ok, secret_deref]
      step as ⟨i1, e1⟩
      step as ⟨wt, ewt⟩
      refine spec_bind (dot_spec L (a := wt.deref) (b := c.deref) (K := nodes.val.length) (by rw [deref_val, ewt]; exact hw _ (by scalar_tac))
        (by rwa [deref_val]) hK) fun d hdt => ?_
      step as ⟨r', er'⟩
      refine ⟨_, rfl, by simp [er', lr2], fun i hi hip => ?_⟩
      simp only [er', Slice.set_val_eq, List.getElem_set]
      split
      · subst_vars; rw [e1] at hdt; simpa using hdt
      · exact J i (by simpa [er'] using hi) (by scalar_tac)
    · rintro it it' r e ⟨lr2, J⟩
      simp only [packed.dealing.evaluate_loop2.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, lr2, fun i hi => J i (lr2 ▸ hi) (by simp at *; omega)⟩
  refine spec_bind third fun r2 hr2 => (spec_ok _).2 ⟨hr1, hr2⟩
end Refine.Moulin.Packed
