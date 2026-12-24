import Refine.MoulinMajorityFull.Proof.PackedRunBlockBase
import Rust.MoulinMajorityFull.Funs.Batch
open Moulin moulin_majority_full.program
open moulin_majority_full.dist moulin_majority_full.hadamard
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open moulin_majority_full.program (Program)
open Classical
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} {n : ℕ}

def AllWired (c : program.Program) (m : Prog) (x : List program.Wires) (n : ℕ) (f : ℕ → ℕ → Fp) : Prop :=
  ∀ i (h : i < x.length), Wired c m x[i] n (f i)
theorem AllWired.went {c' m' k x f} (h : AllWired c m x n f) (g : Went pts c m c' m' k) : AllWired c' m' x n f :=
  fun i hi => (h i hi).went g

theorem scaled_spec (h : Is c m) (f : m.Fine pts) (x : Slice program.Wires) (factors : Slice field.Fp) {g : ℕ → ℕ → Fp} {a : ℕ → Fp}
    (hx : AllWired c m x.val n g) (ha : Fps factors.val x.val.length a) (sp : Space m (x.val.length * n)) :
    packed.prepare.scaled c x factors ⦃ r => ∃ m', Did pts c m r.2 m' (x.val.length * n) [] 0 0 ∧ m'.kept = m.kept ∧
      r.1.val.length = x.val.length ∧ AllWired r.2 m' r.1.val n fun i j => a i * g i j ⦄ := by
  unfold packed.prepare.scaled packed.prepare.scaled_loop
  refine span_loop _ (fun p (z : program.Program × alloc.vec.Vec program.Wires) => ∃ m', Did pts c m z.1 m' (p * n) [] 0 0 ∧ m'.kept = m.kept ∧
    z.2.val.length = p ∧ AllWired z.1 m' z.2.val n fun i j => a i * g i j) _ _ _ _ (by simp)
    ⟨m, .refl h f _, rfl, by simp [alloc.vec.Vec.with_capacity], fun i hi => by simp [alloc.vec.Vec.with_capacity] at hi⟩ ?_ ?_
  · rintro p it it' ⟨c1, v⟩ _ hp e ⟨m1, d1, k1, l1, w1⟩
    have hp : p.val < x.val.length := by simpa using hp
    have hf : p.val < factors.val.length := ha.1 ▸ hp
    simp only [packed.prepare.scaled_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    step as ⟨fa, hfa⟩
    have ha' : Fp1 fa (a p.val) := by have := ha.2 p.val hp; rwa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hf, Option.getD_some, ← hfa] at this
    refine spec_bind (number_spec fa _ ha') fun b hb => ?_
    simp only [Std.lift, bind_tc_ok]
    have sp1 : Space m1 n := sp.rest d1 (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hp)
    refine spec_bind (lane_spec d1.went.is d1.went.fine (hw ▸ (hx p.val hp).went d1.went) hb sp1.1 _ rfl) ?_
    rintro ⟨w2, c2⟩ ⟨m2, d2, k2, h2⟩
    dsimp only at l1 ⊢
    step as ⟨v2, hv2⟩
    refine ⟨_, rfl, m2, (d1.trans d2).cast (by rw [Nat.succ_mul]) rfl rfl rfl, k2.trans k1, by simp [hv2, l1], fun i hi => ?_⟩
    simp only [hv2] at hi ⊢
    by_cases hl : i < v.val.length
    · rw [List.getElem_append_left hl]; exact (w1 i hl).went d2.went
    · have : i = p.val := by simp at hi; omega
      subst this
      rw [List.getElem_append_right (by omega)]
      simpa using Wired.of_holds h2 c2
  · rintro it it' ⟨c1, v⟩ e I
    simp only [packed.prepare.scaled_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩

theorem by_value_spec (h : Is c m) (f : m.Fine pts) (x : Slice program.Wires) {g : ℕ → ℕ → Fp} {e : ℕ} (he : x.val.length = e) (e0 : 0 < e)
    (hx : AllWired c m x.val n g) (sp : Space m (e * n)) :
    packed.prepare.by_value c x ⦃ r => ∃ m', Did pts c m r.2 m' (e * n) [] 0 0 ∧ m'.kept = m.kept ∧
      Wired r.2 m' r.1 (e * n) fun q => g (q % e) (q / e) ⦄ := by
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have s2 := sp.1.2
  let at' (q : ℕ) : ℕ := (wv (x.val.getD (q % e) default)).get m.lists (q / e)
  unfold packed.prepare.by_value packed.prepare.by_value_loop0
  step as ⟨w0, hw0⟩
  step with Wires.len_spec (hw0 ▸ (hx 0 (by omega)).isW) as ⟨len, hlen⟩
  have hlen : len.val = n := hlen.trans (hw0 ▸ (hx 0 (by omega)).len)
  step as ⟨i1, hi1⟩
  refine spec_bind (span_loop _ (fun p (v : alloc.vec.Vec program.Wire) => v.val.map (·.val) = (List.range (e * p)).map at')
    (fun v : alloc.vec.Vec program.Wire => v.val.map (·.val) = (List.range (e * n)).map at') _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_) fun v hv => ?_
  · intro j it it' v _ hj eq I
    have hj : j.val < n := hlen ▸ hj
    have hej : e * j.val + e ≤ e * n := Nat.mul_le_mul_left e hj
    simp only [packed.prepare.by_value_loop0.body, eq, bind_tc_ok, packed.prepare.by_value_loop0_loop0]
    refine spec_bind (span_loop _ (fun p (u : alloc.vec.Vec program.Wire) => u.val.map (·.val) = (List.range (e * j.val + p)).map at')
      (fun u : alloc.vec.Vec program.Wire => u.val.map (·.val) = (List.range (e * (j.val + 1))).map at') _ _ _ (by simp) (by simpa using I) ?_ ?_)
      fun u hu => (spec_ok _).2 ⟨_, rfl, hu⟩
    · intro i jt jt' u _ hi eq' J
      have hi : i.val < x.val.length := by simpa using hi
      have lu : u.val.length = e * j.val + i.val := by simpa using congrArg List.length J
      simp only [packed.prepare.by_value_loop0_loop0.body, eq', bind_tc_ok]
      step as ⟨w, hw⟩
      have W := hx i.val hi
      step with at_spec h (hw ▸ W.isW) (hw ▸ W.has.made) j (by rw [hw, W.len]; exact hj) as ⟨w1, hw1⟩
      step as ⟨u2, hu2⟩
      refine ⟨_, rfl, ?_⟩
      rw [hu2, List.map_append, J, ← Nat.add_assoc, List.range_succ, List.map_append]
      simp only [List.map_cons, List.map_nil, at', Nat.mul_add_mod, Nat.mod_eq_of_lt (he ▸ hi), Nat.mul_add_div e0,
        Nat.div_eq_of_lt (he ▸ hi), Nat.add_zero, List.getD_eq_getElem _ _ hi, hw1, hw]
    · intro jt jt' u eq' J
      simp only [packed.prepare.by_value_loop0_loop0.body, eq', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [J, Nat.mul_succ]; simp [he]⟩
  · intro it it' v eq I
    simp only [packed.prepare.by_value_loop0.body, eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hlen ▸ I⟩
  have hd : (alloc.vec.Vec.deref v).val.map (·.val) = (List.range (e * n)).map at' := by
    rw [← hv]; simp [alloc.vec.Vec.deref]
  have W (q : ℕ) (hq : q < e * n) : q % e < x.val.length ∧ q / e < n := ⟨by rw [he]; exact Nat.mod_lt _ e0, Nat.div_lt_of_lt_mul hq⟩
  refine spec_mono (list_spec h _ (by rw [hd]; show _ + _ < _; simpa using s2)) ?_
  rintro ⟨r, c1⟩ ⟨i1, w1, e1⟩
  rw [hd] at i1 w1
  have a1 := list_adds f ((List.range (e * n)).map at')
  simp only [List.length_map, List.length_range] at a1
  refine ⟨_, .of_adds f ⟨i1, e1, a1⟩, rfl, w1.1 ▸ w1, w1.1 ▸ list_has (by simp) fun q hq => ?_, w1.1 ▸ list_ready fun z hz => ?_⟩
  · rw [List.getD_eq_getElem _ _ (by simpa using hq)]
    simp only [List.getElem_map, List.getElem_range, at', List.getD_eq_getElem _ _ (W q hq).1]
    exact (hx _ (W q hq).1).has.val _ (W q hq).2
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
    have hq := List.mem_range.1 hq
    have Wq := hx _ (W q hq).1
    simp only [at', List.getD_eq_getElem _ _ (W q hq).1]
    exact Bool.eq_false_iff.2 fun hh => Wq.ready ⟨_, by rw [Wq.len]; exact (W q hq).2, hh⟩

theorem fps_snoc {l : List U64} {f : ℕ → Fp} {x : U64} (h : Fps l n f) (hx : Fp1 x (f n)) : Fps (l ++ [x]) (n + 1) f := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  by_cases h' : i < n
  · have := h.2 i h'
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (h.1 ▸ h')] using this
  · obtain rfl : i = n := by omega
    simpa [List.getElem!_eq_getElem?_getD, ← h.1] using hx
theorem halves_spec (w : Slice I64) : packed.prepare.halves w ⦃ v => Fps v.val w.val.length fun i => ((w.val[i]!).val : Fp) * 2⁻¹ ⦄ := by
  unfold packed.prepare.halves packed.prepare.halves_loop
  refine span_loop _ (fun p (v : alloc.vec.Vec field.Fp) => Fps v.val p fun i => ((w.val[i]!).val : Fp) * 2⁻¹) _ _ _ _ (by simp)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · intro p it it' v _ hp e I
    have hp : p.val < w.val.length := by simpa using hp
    have l := I.1
    simp only [packed.prepare.halves_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step with from_i64_spec x as ⟨a, ha⟩
    step with half_const_spec as ⟨b, hb⟩
    step with mul_spec a b _ _ ha hb as ⟨y, hy⟩
    step as ⟨v2, hv2⟩
    refine ⟨_, rfl, hv2 ▸ fps_snoc I ?_⟩
    rwa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some, ← hx]
  · intro it it' v e I
    simp only [packed.prepare.halves_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem slice_wired {w : program.Wires} {f : ℕ → Fp} (h : Is c m) (hw : Circ.Holds m w n fun _ => f) (a b : Usize) (ab : a.val < b.val) (hb : b.val ≤ n) :
    program.Wires.slice w ⟨a, b⟩ ⦃ r => Circ.Holds m r (b.val - a.val) fun _ => after a.val f ⦄ := by
  have top := lt_missing h (hw.has.val a.val (by omega)).1
  refine spec_mono (Wires.slice_spec (hw.isW c) ⟨a, b⟩ ab.le (hw.has.len ▸ hb) ?_) fun r hr => ?_
  · simp only [Wv.get, hw.plain, if_true] at top
    simp only [hw.plain, ne_eq, not_true_eq_false, if_false]; omega
  · have e : wv r = (wv w).slice a.val b.val := hr.1.symm
    exact ⟨by rw [e]; exact hw.plain, e ▸ hw.has.slice ab.le hb, e ▸ ready_slice hw.ready (hw.has.len ▸ hb)⟩

theorem runs_const : packed.prepare.RUNS ⦃ r => r.val = 22 ⦄ := by
  unfold packed.prepare.RUNS SIGNS BITS; step*

theorem runs_spec (h : Is c m) {a d : program.Wires} {fa fd : ℕ → Fp} (ha : Circ.Holds m a n fun _ => fa) (hd : Circ.Holds m d n fun _ => fd)
    (cc b : Usize) (c0 : 0 < cc.val) (hn : 44 * cc.val * (22 * b.val + 22) ≤ n) (hn' : n < 2 ^ 32) :
    packed.prepare.runs a d cc b ⦃ r =>
      (∀ j (hj : j < r.1.val.length), Circ.Holds m r.1.val[j] (44 * cc.val) fun _ => after (44 * cc.val * (22 * b.val + j)) fa) ∧
      ∀ j (hj : j < r.2.val.length), Circ.Holds m r.2.val[j] (44 * cc.val) fun _ => after (44 * cc.val * (22 * b.val + j)) fd ⦄ := by
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hP : PALEY.val = 44 := by unfold PALEY; rfl
  have hb : 22 * b.val + 22 ≤ n := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hn
  have hc : 44 * cc.val ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hn
  unfold packed.prepare.runs packed.prepare.runs_loop
  step with runs_const as ⟨r, hr⟩
  refine span_loop _ (fun p (z : Std.Array program.Wires 22#usize × Std.Array program.Wires 22#usize) =>
      (∀ j (hj : j < z.1.val.length), j < p → Circ.Holds m z.1.val[j] (44 * cc.val) fun _ => after (44 * cc.val * (22 * b.val + j)) fa) ∧
      ∀ j (hj : j < z.2.val.length), j < p → Circ.Holds m z.2.val[j] (44 * cc.val) fun _ => after (44 * cc.val * (22 * b.val + j)) fd)
    _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro j it it' ⟨x, y⟩ _ hj e ⟨I, J⟩
    have hj : j.val < 22 := hr ▸ hj
    have hat : 44 * cc.val * (22 * b.val + j.val) + 44 * cc.val ≤ n :=
      le_trans (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)) hn
    simp only [packed.prepare.runs_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step with runs_const as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    have h3' : i3.val = 22 * b.val + j.val := by rw [h3, h2, h1]
    have hi' : i.val = 44 * cc.val := by rw [hi, hP]
    step as ⟨s, hs⟩
    rw [hi', h3'] at hs
    step as ⟨i4, h4⟩
    rw [hP] at h4
    step as ⟨i5, h5⟩
    refine spec_bind (slice_wired h ha s i5 (by omega) (by omega)) fun w hw => ?_
    step as ⟨x1, hx1⟩
    step as ⟨i6, h6⟩
    rw [hP] at h6
    step as ⟨i7, h7⟩
    refine spec_bind (slice_wired h hd s i7 (by omega) (by omega)) fun w1 hw1 => ?_
    step as ⟨y1, hy1⟩
    rw [show i5.val - s.val = 44 * cc.val by omega, hs] at hw
    rw [show i7.val - s.val = 44 * cc.val by omega, hs] at hw1
    refine ⟨_, rfl, fun q hq hq' => ?_, fun q hq hq' => ?_⟩
    · simp only [hx1, Std.Array.set_val_eq, List.getElem_set]
      split
      · next e => exact e ▸ hw
      · exact I q _ (by omega)
    · simp only [hy1, Std.Array.set_val_eq, List.getElem_set]
      split
      · next e => exact e ▸ hw1
      · exact J q _ (by omega)
  · rintro it it' ⟨x, y⟩ e ⟨I, J⟩
    simp only [packed.prepare.runs_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj => I j hj (by simp at hj; omega), fun j hj => J j hj (by simp at hj; omega)⟩
end Refine.MoulinMajorityFull.PackedRun
