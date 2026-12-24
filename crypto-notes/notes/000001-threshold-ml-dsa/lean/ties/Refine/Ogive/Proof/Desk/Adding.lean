import Refine.Ogive.Proof.Desk.Sums
/-! # Both halves of each sum, in turn -/
noncomputable section
namespace Refine.Ogive.Desk
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)

/-- The second place whose part enters half e of a sum. The first is place e. -/
def second (f : Form) (e : ℕ) : ℕ := if e = 0 ∨ f = .three then 2 else 3
section
variable (c : Coordinator) (replies : List Bytes)
/-- Half m mod 2 of the sum of attempt m / 2. -/
def sumAt (m : ℕ) : Step Bytes := do
  let a ← must .malformed (halfAt c replies (m / 2) (m % 2))
  let b ← must .malformed (halfAt c replies (m / 2) (second c.g.τ.form (m % 2)))
  pure (c.g.τ.row.enc (plus c.g.τ.row.m a b))
def sumsTo : ℕ → Step Bytes
  | 0 => .ok []
  | m + 1 => do pure ((← sumsTo m) ++ (← sumAt c replies m))
/-- The sum of attempt j, as the specification writes it. -/
def bothAt (j : ℕ) : Step Bytes := do
  need (∀ p < c.g.τ.width, (halfAt c replies j p).isSome) .malformed
  let y := addHalves c.g.τ.form c.g.τ.row.m fun p => (halfAt c replies j p).getD []
  pure (c.g.τ.row.enc y.1 ++ c.g.τ.row.enc y.2)
theorem bothAt_eq (j : ℕ) :
    bothAt c replies j = sumAt c replies (2 * j) >>= fun u => sumAt c replies (2 * j + 1) >>= fun v => pure (u ++ v) := by
  have e1 : 2 * j % 2 = 0 := by omega
  have e2 : (2 * j + 1) % 2 = 1 := by omega
  have e3 : 2 * j / 2 = j := by omega
  have e4 : (2 * j + 1) / 2 = j := by omega
  have three (p : ℕ → Prop) : (∀ i < 3, p i) ↔ p 0 ∧ p 1 ∧ p 2 := by simp only [Nat.forall_lt_succ_right]; simp [and_assoc]
  have four (p : ℕ → Prop) : (∀ i < 4, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 := by rw [Nat.forall_lt_succ_right, three]; simp only [and_assoc]
  unfold bothAt sumAt need addHalves second Terms.width
  rw [e1, e2, e3, e4]
  by_cases f : c.g.τ.form = .three <;> cases h0 : halfAt c replies j 0 <;> cases h2 : halfAt c replies j 2 <;>
    cases h1 : halfAt c replies j 1 <;> cases h3 : halfAt c replies j 3 <;> simp [f, h0, h1, h2, h3, must, three, four]
theorem sumsTo_eq (K : ℕ) : sumsTo c replies (2 * K) = List.flatten <$> (List.range K).mapM (bothAt c replies) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, sumsTo, sumsTo, ih, List.range_succ, List.mapM_append, List.mapM_cons, bothAt_eq]
    cases (List.range K).mapM (bothAt c replies) <;> cases sumAt c replies (2 * K) <;> cases sumAt c replies (2 * K + 1) <;>
      simp [Functor.map, Except.map]
theorem sumsTo_error {m n : ℕ} {w : Why} (h : sumsTo c replies m = .error w) (hn : m ≤ n) : sumsTo c replies n = .error w := by
  induction hn with
  | refl => exact h
  | step _ ih => rw [sumsTo, ih]; rfl
end
variable [X : ogive.Ext] {y : coordinator.Coordinator} {c : Coordinator}
variable (h : IsDesk y c) (replies : Slice (alloc.vec.Vec U8)) {K : ℕ} (hl : Long c (owned replies.val) K)
include h hl
theorem sum_spec (m : Usize) (hm : m.val < 2 * K) : coordinator.sum y replies m ⦃ r =>
    Gave (fun v b => Same v b ∧ v.val.length ≤ 960) r (sumAt c (owned replies.val) m.val) ⦄ := by
  have := usize_big
  have hw := c.g.τ.width_cases
  unfold coordinator.sum group.Group.row group.Group.form sumAt
  simp only [bind_tc_ok]
  refine spec_bind (sources_spec _) fun s hs => ?_
  rw [h.g.terms.form] at hs
  have get (i : Usize) (hi : i.val = m.val % 2) : s.index_usize i ⦃ a => nats a.val = [m.val % 2, second c.g.τ.form (m.val % 2)] ⦄ := by
    step as ⟨a, ha⟩
    have := congrArg (·[i.val]!) hs
    have l : i.val < s.val.length := by simp; omega
    simp only [getElem!_pos (s.val.map (nats ·.val)) i.val (by simpa using l), List.getElem_map] at this
    rw [ha, this, hi, second]
    rcases Nat.mod_two_eq_zero_or_one m.val with e | e <;> simp [e]
  have pick (a : Array Usize 2#usize) (k : Usize) (hk : k.val < 2) : a.index_usize k ⦃ x => x.val = (nats a.val)[k.val]! ⦄ := by
    step as ⟨x, hx⟩
    rw [nats_get _ (by simpa using hk), hx, getElem!_pos]
  refine spec_bind (Usize.rem_spec _ (by simp)) fun i hi => spec_bind (get i (by simpa using hi)) fun a ha =>
    spec_bind (pick a 0#usize (by simp)) fun p hp => spec_bind (Usize.div_spec _ (by simp)) fun j hj => ?_
  rw [ha] at hp
  have hp : p.val = m.val % 2 := hp
  have hj : j.val = m.val / 2 := hj
  refine spec_bind (part_spec h replies hl p j (by omega) (by omega)) fun r hr => ?_
  rw [hp, hj] at hr
  refine try_bind hr (fun e => passed_on e) fun u U eu hu => ?_
  refine spec_bind (Usize.rem_spec _ (by simp)) fun i hi => spec_bind (get i (by simpa using hi)) fun a ha =>
    spec_bind (pick a 1#usize (by simp)) fun q hq => spec_bind (Usize.div_spec _ (by simp)) fun j hj => ?_
  rw [ha] at hq
  have hq : q.val = second c.g.τ.form (m.val % 2) := hq
  have hj : j.val = m.val / 2 := hj
  refine spec_bind (part_spec h replies hl q j (by
    rw [hq, second]; split
    · omega
    · rename_i k; rcases hw with w | w
      · exact absurd (.inr w.1) k
      · omega) (by omega)) fun r hr => ?_
  rw [hq, hj] at hr
  refine try_bind hr (fun e => passed_on e) fun v V ev hv => ?_
  have shape {p U w} (e : must w (halfAt c (owned replies.val) (m.val / 2) p) = .ok U) : U.length = 768 ∧ ∀ x ∈ U, x < c.g.τ.row.m := by
    cases k : halfAt c (owned replies.val) (m.val / 2) p with
    | none => rw [k] at e; cases e
    | some _ => rw [k] at e; cases e; exact (dec_shape h.g.terms.row.1 k).2
  obtain ⟨l1, b1⟩ := shape eu
  obtain ⟨l2, b2⟩ := shape ev
  subst hu hv
  have hb := Row.h_bounds h.g.terms.row.1
  refine spec_bind half_w fun n hn => spec_bind (sum_loop_spec h u v n hn (by simpa using l1) (by simpa using l2) b1 b2) fun x hx => ?_
  have lx : (nats x.val).length = 768 := by rw [hx]; simp only [plus, List.length_zipWith, l1, l2]; rfl
  refine spec_bind (put_half_spec h.g.terms.row _ _ (by simpa using lx) ?_ (by simp; omega)) fun o ho => (spec_ok _).2 ?_
  · rw [deref_val, hx]
    intro z hz
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    simp only [plus, List.getElem_zipWith]
    exact Nat.mod_lt _ (by omega)
  · rw [deref_val] at ho
    have ho : bytes o.val = c.g.τ.row.enc (nats x.val) := ho
    exact ⟨by rw [← hx]; exact ho, by rw [← bytes_length, ho, enc_length h.g.terms.row.1 lx]; omega⟩
theorem sums_spec (k : Usize) (hk : k.val = K) : coordinator.sums y replies k ⦃ r =>
    Gave (fun v b => Same v b ∧ v.val.length < 2 ^ 20) r (List.flatten <$> (List.range K).mapM (bothAt c (owned replies.val))) ⦄ := by
  have := usize_big
  have := hl.1
  rw [← sumsTo_eq]
  unfold coordinator.sums coordinator.sums_loop
  step as ⟨n, hn⟩
  refine span_loop stepsSize _ (fun m (o : alloc.vec.Vec U8) => sumsTo c (owned replies.val) m = .ok (bytes o.val) ∧
    o.val.length ≤ 960 * m) _ _ _ _ ⟨rfl, by simp⟩ ?_ ?_
  · rintro m it it' o - hm e ⟨g1, g2⟩
    show coordinator.sums_loop.body y replies it o ⦃ _ ⦄
    unfold coordinator.sums_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (sum_spec h replies hl m (by omega)) fun r hr => ?_
    rcases hr.cases with ⟨v, b, rfl, eb, hv, lv⟩ | ⟨w, rfl, ew⟩
    · simp only [branch_ok, bind_tc_ok]
      refine spec_bind (extend_spec _ _ (by rw [deref_val]; omega)) fun o' ho => (spec_ok _).2 (.inl ⟨_, rfl, ?_, ?_⟩)
      · rw [sumsTo, g1, eb, ho, deref_val, bytes_append, hv]; rfl
      · rw [ho, deref_val, List.length_append]; omega
    · simp only [branch_err, residual_err, bind_tc_ok]
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [sumsTo_error c _ (m := m.val + 1) (w := why w) (by rw [sumsTo, g1, ew]; rfl) (by omega)]
      rfl
  · rintro it it' o e ⟨g1, g2⟩
    show coordinator.sums_loop.body y replies it o ⦃ _ ⦄
    unfold coordinator.sums_loop.body
    simp only [e, bind_tc_ok]
    have en : max (0#usize).val n.val = 2 * K := by simp; omega
    rw [en] at g1 g2
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [g1]
    exact ⟨rfl, by omega⟩
end Refine.Ogive.Desk
