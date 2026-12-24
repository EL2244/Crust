import Refine.GlazeSamples.Proof.Share.Small
/-! # The polynomials of a dealer -/
noncomputable section
namespace Refine.GlazeSamples.Share.Own
open GlazeLasting GlazeLasting.Setup GlazeLasting.Setup.Share
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Classical Finset
open Common (Bytes)
open Mldsa (Gives)
open Glaze (F Flow Runs Words64 Vec draws text)
open MoulinUnaided (Word fp_add fp_sub fp_zero fp_centred)
open MoulinUnaided.Wire (Holding packMod write_values_p)
open MoulinUnaided.Ring (big)
attribute [local irreducible] Glaze.Runs
variable [X : glaze_lasting_samples.Ext] [A : Arith.Laws] {s : glaze_lasting_samples.setup.shape.Shape} {a : Ask} {p : pairs.Pairs} {π : Pairs}

/-- Stream k has given m draws. -/
def At (st : List mldsa.keccak.Stream) (fl : ℕ → Flow) (k m : ℕ) : Prop := ∃ q, draws (drawQ (fl k)) m 0 = some q ∧ ∃ z ∈ st[k]?, Gives z (fl k) q.2
theorem batch_val : glaze_lasting_samples.setup.share.BATCH.val = 64 := by simp [glaze_lasting_samples.setup.share.BATCH]
theorem fill_spec {β} {y : Option β} (fl : ℕ → Flow) (t c : Usize) (m n : ℕ) (ht : 1 ≤ t.val ∧ t.val ≤ 32) (hc : c.val ≤ 64 ∧ m + c.val ≤ n)
    (hy : ∀ k < t.val - 1, drawsQ (fl k) n = none → y = none) (st : Vec mldsa.keccak.Stream) (kn : Vec zq.Zq)
    (h1 : st.val.length = t.val - 1 ∧ kn.val.length = t.val * 64) (h2 : ∀ k < t.val - 1, At st.val fl k m) :
    Goes y (glaze_lasting_samples.setup.share.spread_loop2_loop0 ⟨1#usize, t⟩ st kn c) fun r => (r.1.val.length = t.val - 1 ∧ r.2.val.length = t.val * 64) ∧
      ∀ k < t.val - 1, At r.1.val fl k (m + c.val) ∧ ∀ x < c.val, IsZ r.2.val[(k + 1) * 64 + x]! (nth (fl k) (m + x)) := by
  have := big32; have b := batch_val
  unfold glaze_lasting_samples.setup.share.spread_loop2_loop0
  refine Goes.loop _ (fun i (r : Vec mldsa.keccak.Stream × Vec zq.Zq) => (r.1.val.length = t.val - 1 ∧ r.2.val.length = t.val * 64) ∧ ∀ k < t.val - 1,
    if k + 1 < i then At r.1.val fl k (m + c.val) ∧ ∀ x < c.val, IsZ r.2.val[(k + 1) * 64 + x]! (nth (fl k) (m + x)) else At r.1.val fl k m) _ _ _ _ (by simpa using ht.1)
    ⟨h1, fun k hk => by rw [if_neg (by simp)]; exact h2 k hk⟩ ?_ ?_
  · rintro i it it' ⟨u, v⟩ i1 i2 e ⟨⟨l1, l2⟩, k2⟩
    have i1 : 1 ≤ i.val := by simpa using i1
    dsimp only at l1 l2 k2
    simp only [glaze_lasting_samples.setup.share.spread_loop2_loop0.body, e, moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
    apply Goes.step; step as ⟨j, hj⟩
    apply Goes.step; step as ⟨z, hz, hb⟩
    obtain ⟨z, back⟩ := z
    dsimp only at hz hb
    apply Goes.step; step as ⟨a1, e1⟩
    apply Goes.step; step as ⟨a2, e2⟩
    rw [b] at e1 e2
    apply Goes.step; step as ⟨a3, e3⟩
    apply Goes.step; step as ⟨w, w1, w2, w3⟩
    obtain ⟨w, wb⟩ := w
    dsimp only at w1 w2 w3
    have := k2 j.val (by omega)
    rw [if_neg (by omega)] at this
    obtain ⟨q, q1, z0, q0, q2⟩ := this
    obtain rfl : z = z0 := by rw [hz]; exact (List.getElem?_eq_some_iff.1 q0).2
    have lw : w.length = c.val := by rw [w2, e3, e1, e2]; simp
    have tot : n = m + c.val + (n - (m + c.val)) := by omega
    refine Goes.bind (Goes.of (A.fill z w q2) fun no => hy j.val (by omega) ?_) fun ⟨z', w'⟩ ⟨r, r1, r2, r3⟩ => .inr ((spec_ok _).2 ⟨_, rfl, ?_⟩)
    · rw [drawsQ, tot, draws_add, draws_add, q1, Option.bind_some, ← lw, no]; rfl
    rw [lw] at r1
    have all : draws (drawQ (fl j.val)) (m + c.val) 0 = some (q.1 ++ r.1, r.2) := by rw [draws_add, q1, Option.bind_some, r1]; rfl
    have lq := Glaze.draws_length q1; have lr := Glaze.draws_length r1; have lw' : w'.val.length = c.val := r2.length.trans lr
    have ev : (wb w').val = v.val.setSlice! a1.val w'.val := by rw [w3]; exact Slice.setSlice!_val ..
    dsimp only at r2 r3 ⊢
    refine ⟨by rw [hb]; simpa using l1, by rw [ev, List.length_setSlice!, l2], fun k hk => ?_⟩
    have k3 := k2 k hk
    simp only [At, hb, alloc.vec.Vec.set_val_eq, ev] at k3 ⊢
    by_cases c1 : k = j.val
    · subst c1
      rw [if_pos (by omega)]
      refine ⟨⟨_, all, z', List.getElem?_set_self (by omega), r3⟩, fun x hx => ?_⟩
      rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), ← nth_eq all (by omega), show (j.val + 1) * 64 + x - a1.val = x by omega,
        getElem!_pos (q.1 ++ r.1) _ (by simp; omega), List.getElem_append_right (by omega), ← getElem!_pos r.1 _ (by omega), show m + x - q.1.length = x by omega]
      exact r2.get! (by omega)
    rw [List.getElem?_set_ne (Ne.symm c1)]
    by_cases c2 : k + 1 < i.val
    · rw [if_pos c2] at k3
      rw [if_pos (by omega)]
      exact ⟨k3.1, fun x hx => by rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]; exact k3.2 x hx⟩
    · rw [if_neg c2] at k3; rwa [if_neg (by omega)]
  · rintro it it' ⟨u, v⟩ e ⟨l, k2⟩
    simp only [glaze_lasting_samples.setup.share.spread_loop2_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun k hk => by have := k2 k hk; rwa [if_pos (by omega)] at this⟩
/-- R lists of n words hold V below m, and zero from there on. -/
def Upto (o : List (Vec zq.Zq)) (R n : ℕ) (V : ℕ → ℕ → ZQ) (m : ℕ → ℕ) : Prop :=
  o.length = R ∧ ∀ r < R, o[r]!.val.length = n ∧ ∀ x < n, IsZ o[r]!.val[x]! (if x < m r then V r x else 0)
theorem rows_spec (wt : Vec zq.Zq) (o : Vec (Vec zq.Zq)) (kn : Vec zq.Zq) (f x : Usize) {R n} (κ : ℕ → ZQ) (ω V : ℕ → ℕ → ZQ)
    (ht : s.threshold.val ≤ 32 ∧ R ≤ 32 ∧ kn.val.length = s.threshold.val * 64 ∧ wt.val.length = s.threshold.val * R) (hx : x.val < 64 ∧ f.val * 64 + x.val < n ∧ n < 2 ^ 20)
    (hk : ∀ k < s.threshold.val, IsZ kn.val[k * 64 + x.val]! (κ k)) (hw : ∀ r < R, ∀ k < s.threshold.val, IsZ wt.val[s.threshold.val * r + k]! (ω r k))
    (hV : ∀ r, V r (f.val * 64 + x.val) = ∑ k ∈ range s.threshold.val, κ k * ω r k) (ho : Upto o.val R n V fun _ => f.val * 64 + x.val) :
    glaze_lasting_samples.setup.share.spread_loop2_loop1_loop0 s ⟨0#usize, o.len⟩ wt o kn f x ⦃ r => Upto r.val R n V fun _ => f.val * 64 + x.val + 1 ⦄ := by
  have := big32; have b := batch_val
  unfold glaze_lasting_samples.setup.share.spread_loop2_loop1_loop0
  refine index_loop _ (fun i (u : Vec (Vec zq.Zq)) => Upto u.val R n V fun r => f.val * 64 + x.val + if r < i then 1 else 0) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
  · intro r it it' u hr e ⟨k1, k2⟩
    have hr : r.val < R := by simpa [ho.1] using hr
    have m1 : s.threshold.val * (r.val + 1) ≤ s.threshold.val * R := Nat.mul_le_mul_left _ hr
    have m2 : s.threshold.val * R ≤ 32 * 32 := Nat.mul_le_mul ht.1 ht.2.1
    have m3 := Nat.mul_add_one s.threshold.val r.val
    simp only [glaze_lasting_samples.setup.share.spread_loop2_loop1_loop0.body, e, moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
    step as ⟨i, hi⟩; step as ⟨i1, e1⟩; step as ⟨i2, e2⟩
    rw [e1] at e2
    step as ⟨w, w1, w2⟩
    have lw : w.val.length = s.threshold.val := by have : w.val.length = _ := w2; omega
    step with through_spec kn.deref w x hx.1 κ (ω r.val) (by rw [lw, deref_val]; omega) (fun k hk' => ⟨by rw [deref_val]; exact hk k (lw ▸ hk'), by
      have := hw _ hr k (lw ▸ hk')
      rw [w1, List.getElem!_slice _ _ _ _ (by omega), hi]; exact this⟩) as ⟨z, hz⟩
    step as ⟨v, back, hv, hb⟩
    step as ⟨i3, e3⟩; step as ⟨i4, e4⟩
    rw [b] at e3
    have lv := (k2 _ hr).1
    rw [getElem!_pos u.val _ (by omega), ← hv] at lv
    step as ⟨_, back1, _, hb1⟩
    refine ⟨_, rfl, by rw [hb]; simpa using k1, fun r' hr' => ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, set_get _ _ _ _ (by omega)]
    by_cases c : r' = r.val
    · rw [if_pos c, hb1, alloc.vec.Vec.set_val_eq, c]
      refine ⟨by simpa using lv, fun y hy => ?_⟩
      simp only [Nat.lt_succ_self, if_true]
      have := (k2 _ hr).2 y hy
      rw [getElem!_pos u.val _ (by omega), ← hv] at this
      simp only [lt_irrefl, if_false] at this
      rw [set_get _ _ _ _ (by omega)]
      split <;> rename_i d
      · rw [if_pos (by omega), d, e4, e3, hV, ← lw]; exact hz
      · rwa [if_congr (show _ ↔ y < f.val * 64 + x.val + 0 by omega) rfl rfl]
    · simp only [if_neg c, show r' < r.val + 1 ↔ r' < r.val by omega]; exact k2 r' hr'
  · intro it it' u e ⟨k1, k2⟩
    simp only [glaze_lasting_samples.setup.share.spread_loop2_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k1, fun r hr => by simpa only [show r < o.len.val by simpa [ho.1] using hr, if_true] using k2 r hr⟩
theorem columns_spec (w : Slice moulin_mpc.ring.int192.I192) (wt : Vec zq.Zq) (o : Vec (Vec zq.Zq)) (kn : Vec zq.Zq) (f c : Usize) {R} (κ ω V : ℕ → ℕ → ZQ)
    (ht : 1 ≤ s.threshold.val ∧ s.threshold.val ≤ 32 ∧ R ≤ 32 ∧ kn.val.length = s.threshold.val * 64 ∧ wt.val.length = s.threshold.val * R)
    (hc : c.val ≤ 64 ∧ f.val * 64 + c.val ≤ w.val.length ∧ w.val.length < 2 ^ 20) (h0 : ∀ x, κ 0 x = -((big w.val[x]! : ℤ) : ZQ))
    (hk : ∀ k < s.threshold.val - 1, ∀ x < c.val, IsZ kn.val[(k + 1) * 64 + x]! (κ (k + 1) (f.val * 64 + x)))
    (hw : ∀ r < R, ∀ k < s.threshold.val, IsZ wt.val[s.threshold.val * r + k]! (ω r k)) (hV : ∀ r x, V r x = ∑ k ∈ range s.threshold.val, κ k x * ω r k)
    (ho : Upto o.val R w.val.length V fun _ => f.val * 64) : glaze_lasting_samples.setup.share.spread_loop2_loop1 s ⟨0#usize, c⟩ w wt o kn f ⦃ r =>
      Upto r.1.val R w.val.length V (fun _ => f.val * 64 + c.val) ∧ r.2.val.length = s.threshold.val * 64 ⦄ := by
  have := big32; have b := batch_val
  unfold glaze_lasting_samples.setup.share.spread_loop2_loop1
  refine index_loop _ (fun i (u : Vec (Vec zq.Zq) × Vec zq.Zq) => Upto u.1.val R w.val.length V (fun _ => f.val * 64 + i) ∧ u.2.val.length = s.threshold.val * 64 ∧
    ∀ k < s.threshold.val - 1, ∀ x < c.val, IsZ u.2.val[(k + 1) * 64 + x]! (κ (k + 1) (f.val * 64 + x))) _ _ _ _ (by simp) ⟨ho, ht.2.2.2.1, hk⟩ ?_ ?_
  · rintro x it it' ⟨u, v⟩ hx e ⟨k1, k2, k3⟩
    dsimp only at k1 k2 k3
    simp only [glaze_lasting_samples.setup.share.spread_loop2_loop1.body, e, moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
    step as ⟨i, hi⟩
    rw [b] at hi
    step as ⟨i1, e1⟩; step as ⟨z0, e0⟩; step as ⟨z, hz⟩
    step with A.neg hz as ⟨z1, hz1⟩
    step as ⟨_, back, _, hb⟩
    have keep : ∀ k < s.threshold.val - 1, ∀ y < c.val, IsZ (back z1).val[(k + 1) * 64 + y]! (κ (k + 1) (f.val * 64 + y)) := fun k hk y hy => by
      rw [hb, alloc.vec.Vec.set_val_eq, set_get _ _ _ _ (by omega), if_neg (by omega)]; exact k3 k hk y hy
    have lb : (back z1).val.length = s.threshold.val * 64 := by rw [hb]; simpa using k2
    step with rows_spec wt u (back z1) f x (κ · (f.val * 64 + x.val)) ω V ⟨ht.2.1, ht.2.2.1, lb, ht.2.2.2.2⟩ (by omega) (fun k hk => by
      rcases k with _ | k
      · rw [hb, alloc.vec.Vec.set_val_eq, set_get _ _ _ _ (by omega), if_pos (by omega), h0, ← hi, ← e1, getElem!_pos w.val _ (by omega), ← e0]; exact hz1
      · exact keep k (by omega) _ hx) hw (fun r => hV r _) k1 as ⟨u', hu⟩
    exact ⟨_, rfl, hu, lb, keep⟩
  · rintro it it' ⟨u, v⟩ e ⟨k1, k2, -⟩
    simp only [glaze_lasting_samples.setup.share.spread_loop2_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k1, k2⟩
theorem batches_spec {β} {y : Option β} (fl : ℕ → Flow) (w : Slice moulin_mpc.ring.int192.I192) (st : Vec mldsa.keccak.Stream) (wt : Vec zq.Zq) (o : Vec (Vec zq.Zq))
    (kn : Vec zq.Zq) (b : Usize) {R} (κ ω V : ℕ → ℕ → ZQ) (hb : b.val = (w.val.length + 63) / 64 ∧ w.val.length < 2 ^ 20)
    (ht : 1 ≤ s.threshold.val ∧ s.threshold.val ≤ 32 ∧ R ≤ 32 ∧ kn.val.length = s.threshold.val * 64 ∧ wt.val.length = s.threshold.val * R)
    (hy : ∀ k < s.threshold.val - 1, drawsQ (fl k) w.val.length = none → y = none) (h0 : ∀ x, κ 0 x = -((big w.val[x]! : ℤ) : ZQ)) (h1 : ∀ k, κ (k + 1) = nth (fl k))
    (hs : st.val.length = s.threshold.val - 1 ∧ ∀ k < s.threshold.val - 1, At st.val fl k 0)
    (hw : ∀ r < R, ∀ k < s.threshold.val, IsZ wt.val[s.threshold.val * r + k]! (ω r k)) (hV : ∀ r x, V r x = ∑ k ∈ range s.threshold.val, κ k x * ω r k)
    (ho : Upto o.val R w.val.length V fun _ => 0) : Goes y (glaze_lasting_samples.setup.share.spread_loop2 s ⟨0#usize, b⟩ w st wt o kn) fun r =>
      Upto r.val R w.val.length V (fun _ => w.val.length) ∧ ∀ k < s.threshold.val - 1, (draws (drawQ (fl k)) w.val.length 0).isSome := by
  have := big32; have bv := batch_val
  unfold glaze_lasting_samples.setup.share.spread_loop2
  refine Goes.loop _ (fun i (u : Vec mldsa.keccak.Stream × Vec (Vec zq.Zq) × Vec zq.Zq) => (u.1.val.length = s.threshold.val - 1 ∧ u.2.2.val.length = s.threshold.val * 64) ∧
    (∀ k < s.threshold.val - 1, At u.1.val fl k (min (i * 64) w.val.length)) ∧ Upto u.2.1.val R w.val.length V fun _ => min (i * 64) w.val.length) _ _ _ _ (by simp)
    ⟨⟨hs.1, ht.2.2.2.1⟩, by simpa using hs.2, by simpa using ho⟩ ?_ ?_
  · rintro f it it' ⟨u, v, z⟩ - hf e ⟨k1, k2, k3⟩
    dsimp only at k1 k2 k3
    rw [show min (f.val * 64) w.val.length = f.val * 64 by omega] at k2 k3
    simp only [glaze_lasting_samples.setup.share.spread_loop2.body, e, bind_tc_ok]
    apply Goes.step; step as ⟨i1, e1⟩
    rw [bv] at e1
    apply Goes.step; step as ⟨i2, e2⟩
    refine Goes.step (spec_mono (P₀ := fun c : Usize => f.val * 64 + c.val = min ((f.val + 1) * 64) w.val.length) ?_ fun c hc => ?_)
    · split
      · step as ⟨i4, e4⟩; step as ⟨i5, e5⟩; scalar_tac
      · exact (spec_ok _).2 (by scalar_tac)
    refine Goes.bind (fill_spec fl s.threshold c (f.val * 64) w.val.length ⟨ht.1, ht.2.1⟩ (by omega) hy u z k1 k2) fun ⟨u', z'⟩ ⟨g1, g2⟩ => .inr ?_
    step with columns_spec w wt v z' f c κ ω V ⟨ht.1, ht.2.1, ht.2.2.1, g1.2, ht.2.2.2.2⟩ (by omega) h0 (fun k hk x hx => h1 k ▸ (g2 k hk).2 x hx) hw hV k3 as ⟨v', z'', g3, g4⟩
    exact ⟨_, rfl, g1.1, g4, fun k hk => hc ▸ (g2 k hk).1, hc ▸ g3⟩
  · rintro it it' ⟨u, v, z⟩ e ⟨-, k2, k3⟩
    dsimp only at k2 k3
    rw [show min (b.val * 64) w.val.length = w.val.length by omega] at k2 k3
    simp only [glaze_lasting_samples.setup.share.spread_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k3, fun k hk => by obtain ⟨q, q1, -⟩ := k2 k hk; simp [q1]⟩

end Refine.GlazeSamples.Share.Own
