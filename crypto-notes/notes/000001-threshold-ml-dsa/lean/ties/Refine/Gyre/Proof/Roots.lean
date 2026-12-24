import Refine.Gyre.Proof.Field
import Refine.Mldsa.Proof.Ring
/-! # Square roots, sixteen at a time -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
abbrev Lanes := Array U32 16#usize
/-- The sixteen words are the values of `f`. -/
def Lanes.Are (a : Lanes) (f : ℕ → Fq) : Prop := ∀ j < 16, Is a.val[j]! (f j)
variable {a b : Lanes} {f g : ℕ → Fq}

theorem read_lane {j : Usize} (hj : j.val < 16) {v : Fq} (h : Is a.val[j.val]! v) : Array.index_usize a j ⦃ x => Is x v ⦄ := by
  step as ⟨x, hx⟩
  rwa [hx, ← getElem!_pos a.val j.val]
theorem lanes_mul_spec (ha : a.Are f) (hb : b.Are g) : field.lanes_mul a b ⦃ r => Lanes.Are r fun j => f j * g j ⦄ := by
  unfold field.lanes_mul field.lanes_mul_loop
  refine spec_mono (fill_loop _ (fun j v => Is v (f j * g j)) _ _ _ (by simp) (by simp) ?_ ?_) fun r h j hj => h.1 j (by simp) hj
  · intro j it it' x _ hj e _ _
    have hj : j.val < 16 := hj
    simp only [field.lanes_mul_loop.body, e, bind_tc_ok]
    refine spec_bind (read_lane hj (ha _ hj)) fun u hu => spec_bind (read_lane hj (hb _ hj)) fun v hv =>
      spec_bind (mul_is hu hv) fun w hw => ?_
    step as ⟨y, hy⟩
    exact ⟨w, hw, by rw [hy]⟩
  · intro it it' x e
    simp [field.lanes_mul_loop.body, e]
theorem lanes_square_spec (ha : a.Are f) (k : U32) : field.lanes_square a k ⦃ r => Lanes.Are r fun j => f j ^ 2 ^ k.val ⦄ := by
  unfold field.lanes_square field.lanes_square_loop
  refine span_loop steps32 _ (fun i (x : Lanes) => x.Are fun j => f j ^ 2 ^ i) _ _ _ _ (by simpa using ha) ?_ ?_
  · intro i it it' x _ _ e h
    simp only [field.lanes_square_loop.body, e, bind_tc_ok]
    refine spec_bind (lanes_mul_spec h h) fun y hy => (spec_ok _).2 (.inl ⟨y, rfl, fun j hj => (hy j hj).of_eq ?_⟩)
    beta_reduce
    rw [← pow_add, pow_succ, mul_two]
  · intro it it' x e h
    simp only [field.lanes_square_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, by simpa using h⟩
theorem next_i32 (it : core.ops.range.Range I32) : core.iter.range.IteratorRange.next core.iter.range.StepI32 it
    ⦃ (o : Option I32) (it' : core.ops.range.Range I32) => (if it.start.val < it.end.val then
      o = some it.start ∧ it'.start.val = it.start.val + 1 else o = none ∧ it'.start = it.start) ∧ it'.end = it.end ⦄ := by
  have e1 : core.iter.range.StepI32.partialOrdInst.lt it.start it.end = ok (decide (it.start.val < it.end.val)) := rfl
  have e2 : core.iter.range.StepI32.cloneInst.clone it.start = ok it.start := rfl
  unfold core.iter.range.IteratorRange.next
  rw [e1, e2]
  by_cases h : it.start.val < it.end.val
  · have h1 : it.start.val + 1 ≤ IScalar.max .I32 := by scalar_tac
    simp only [h, decide_true, if_true, bind_tc_ok]
    have key : core.iter.range.IScalarStep.forward_checked it.start 1#usize ⦃ o => ∃ n, o = some n ∧ n.val = it.start.val + 1 ⦄ := by
      unfold core.iter.range.IScalarStep.forward_checked
      rw [dif_pos (by simpa using h1)]
      exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    refine spec_bind key ?_
    rintro _ ⟨n, rfl, hn⟩
    simp [hn]
  · simp [h]
theorem root_loop0_spec (ha : a.Are f) :
    field.lanes_root_loop0 { start := 0#i32, «end» := 8#i32 } a a ⦃ r => Lanes.Are r fun j => f j ^ 511 ⦄ := by
  unfold field.lanes_root_loop0
  refine loop.spec_decr_nat (fun s : core.ops.range.Range I32 × Lanes => (8 - s.1.start.val).toNat)
    (fun s => s.1.end = 8#i32 ∧ ∃ k : ℕ, k ≤ 8 ∧ s.1.start.val = k ∧ s.2.Are fun j => f j ^ (2 ^ (k + 1) - 1)) _ _ _ ?_
    ⟨rfl, 0, by omega, rfl, by simpa using ha⟩
  rintro ⟨it, w⟩ ⟨h1, k, hk, h2, h3⟩
  dsimp only at h1 h2 h3
  show field.lanes_root_loop0.body a it w ⦃ _ ⦄
  unfold field.lanes_root_loop0.body
  refine spec_bind (next_i32 it) ?_
  rintro ⟨o, it'⟩ ⟨e1, e2⟩
  dsimp only at e1 e2 ⊢
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    have hk' : k < 8 := by scalar_tac
    refine spec_bind (lanes_mul_spec h3 h3) fun y hy => spec_bind (lanes_mul_spec hy ha) fun z hz => (spec_ok _).2
      ⟨⟨e2, k + 1, hk', by dsimp only; omega, fun j hj => (hz j hj).of_eq ?_⟩, by dsimp only; omega⟩
    have : 0 < 2 ^ (k + 1) := by positivity
    beta_reduce
    rw [← pow_add, ← pow_succ, pow_succ 2 (k + 1)]; congr 1; omega
  · obtain ⟨rfl, -⟩ := e1
    obtain rfl : k = 8 := by scalar_tac
    exact (spec_ok _).2 h3
theorem root_turn_spec {r t test : Lanes} {c c2 : U32} {R T S : ℕ → Fq} {γ : Fq} (hr : r.Are R) (ht : t.Are T) (hs : test.Are S)
    (hc : Is c γ) (hc2 : Is c2 (γ * γ)) :
    field.lanes_root_loop1_loop0 { start := 0#usize, «end» := 16#usize } r t c c2 test ⦃ r' t' =>
      Lanes.Are r' (fun j => if S j ≠ 1 then R j * γ else R j) ∧ Lanes.Are t' fun j => if S j ≠ 1 then T j * (γ * γ) else T j ⦄ := by
  unfold field.lanes_root_loop1_loop0
  refine index_loop _ (fun k (s : Lanes × Lanes) => s.1.Are (fun j => if j < k ∧ S j ≠ 1 then R j * γ else R j) ∧
    s.2.Are fun j => if j < k ∧ S j ≠ 1 then T j * (γ * γ) else T j) _ _ _ _ (by simp) ⟨by simpa using hr, by simpa using ht⟩ ?_ ?_
  · rintro j it it' ⟨r, t⟩ hj e ⟨h1, h2⟩
    have hj : j.val < 16 := hj
    simp only [field.lanes_root_loop1_loop0.body, e, bind_tc_ok]
    have pick {u w : U32} {ω : Fq} (hu : Is u (S j.val)) (hw : Is w ω) :
        (if u = 1#u32 then ok 1#u32 else ok w : Result U32) ⦃ z => Is z (if S j.val ≠ 1 then ω else 1) ⦄ := by
      have := hu.eq_iff is_one
      by_cases h : S j.val = 1
      · rw [if_pos (this.2 h), if_neg (not_not.2 h)]; exact (spec_ok _).2 is_one
      · rw [if_neg (mt this.1 h), if_pos h]; exact (spec_ok _).2 hw
    have upd {x : Lanes} {F : ℕ → Fq} {ω : Fq} {z : U32} (hx : x.Are fun i => if i < j.val ∧ S i ≠ 1 then F i * ω else F i)
        (hz : Is z ((if j.val < j.val ∧ S j.val ≠ 1 then F j.val * ω else F j.val) * if S j.val ≠ 1 then ω else 1)) :
        Lanes.Are (x.set j z) fun i => if i < j.val + 1 ∧ S i ≠ 1 then F i * ω else F i := by
      intro i hi
      by_cases c : i = j.val
      · subst c
        rw [show (x.set j z).val[j.val]! = z by simp_lists]
        refine hz.of_eq ?_
        by_cases h : S j.val = 1 <;> simp [h]
      · rw [show (x.set j z).val[i]! = x.val[i]! by simp_lists]
        exact (hx i hi).of_eq (if_congr (and_congr_left' (by omega)) rfl rfl)
    refine spec_bind (read_lane hj (h2 _ hj)) fun u hu => spec_bind (read_lane hj (hs _ hj)) fun v hv =>
      spec_bind (pick hv hc2) fun w hw => spec_bind (mul_is hu hw) fun z hz => ?_
    step as ⟨t', et⟩
    refine spec_bind (read_lane hj (h1 _ hj)) fun u' hu' => spec_bind (read_lane hj (hs _ hj)) fun v' hv' =>
      spec_bind (pick hv' hc) fun w' hw' => spec_bind (mul_is hu' hw') fun z' hz' => ?_
    step as ⟨r', er⟩
    exact ⟨_, rfl, er ▸ upd h1 hz', et ▸ upd h2 hz⟩
  · rintro it it' ⟨r, t⟩ e ⟨h1, h2⟩
    simp only [field.lanes_root_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj => (h1 j hj).of_eq (if_congr (and_iff_right hj) rfl rfl),
      fun j hj => (h2 j hj).of_eq (if_congr (and_iff_right hj) rfl rfl)⟩
/-- The smaller of a value and its negative. -/
def lower (x : Fq) : Fq := if q / 2 < x.val then -x else x
/-- The state of the loop after `k` turns. -/
def turns (x : Fq × Fq × Fq) (k : ℕ) : Fq × Fq × Fq := (List.range k).foldl shanksStep x
theorem turns_succ (x : Fq × Fq × Fq) (k : ℕ) : turns x (k + 1) = shanksStep (turns x k) k := by
  simp only [turns, List.range_succ, List.foldl_concat]
theorem turns_zero (x : Fq × Fq × Fq) : turns x 0 = x := rfl
theorem shanks_eq (g : Fq) : shanks g = (turns (1938117, g ^ 511 * g, g ^ 511 * (g ^ 511 * g)) 12).2.1 := by rw [shanks, turns]
attribute [local irreducible] turns shanks
theorem root_loop1_spec {r t : Lanes} {c : U32} {R T : ℕ → Fq} {γ₀ : Fq} (hr : r.Are R) (ht : t.Are T) (hc : Is c γ₀)
    (st : ℕ → ℕ → Fq × Fq × Fq) (z : ∀ j, st j 0 = (γ₀, R j, T j)) (hs : ∀ j k, st j (k + 1) = shanksStep (st j k) k)
    {ρ : ℕ → Fq} (hρ : ∀ j, (st j 12).2.1 = ρ j) :
    field.lanes_root_loop1 { start := 0#u32, «end» := 12#u32 } r t c ⦃ x =>
      Lanes.Are x ρ ⦄ := by
  unfold field.lanes_root_loop1
  replace z (j : ℕ) : st j (0#u32).val = (γ₀, R j, T j) := z j
  refine span_loop steps32 _ (fun k (s : Lanes × Lanes × U32) => s.1.Are (fun j => (st j k).2.1) ∧
    s.2.1.Are (fun j => (st j k).2.2) ∧ ∃ γ, Is s.2.2 γ ∧ ∀ j, (st j k).1 = γ) _ _ _ _ 
    ⟨by simpa only [z] using hr, by simpa only [z] using ht, γ₀, hc, fun j => by rw [z]⟩ ?_ ?_
  · rintro i it it' ⟨r, t, c⟩ _ hi e ⟨h1, h2, γ, h3, h4⟩
    have hi : i.val < 12 := hi
    simp only [field.lanes_root_loop1.body, e, bind_tc_ok]
    refine spec_bind (mul_is h3 h3) fun c2 hc2 => ?_
    step as ⟨k, hk⟩
    refine spec_bind (lanes_square_spec h2 k) fun test ht => spec_bind (root_turn_spec h1 h2 ht h3 hc2) ?_
    rintro ⟨r', t'⟩ ⟨h5, h6⟩
    have es (j : ℕ) : st j (i.val + 1) = shanksStep (st j i.val) i.val := hs _ _
    have ek : k.val = 11 - i.val := by scalar_tac
    refine (spec_ok _).2 (.inl ⟨_, rfl, fun j hj => (h5 j hj).of_eq ?_, fun j hj => (h6 j hj).of_eq ?_, γ * γ, hc2, fun j => ?_⟩) <;>
      beta_reduce <;> rw [es, shanksStep, h4] <;> (try rw [ek]) <;> split_ifs <;> rfl
  · rintro it it' ⟨r, t, c⟩ e ⟨h1, -⟩
    have hm : max (0#u32).val (12#u32).val = 12 := by decide
    generalize max (0#u32).val (12#u32).val = n at h1 hm
    subst hm
    simp only [field.lanes_root_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj => (h1 j hj).of_eq (hρ j)⟩
theorem root_loop2_spec (h1 : a.Are f) :
    field.lanes_root_loop2 { start := 0#usize, «end» := 16#usize } a ⦃ r => Lanes.Are r fun j => lower (f j) ⦄ := by
  unfold field.lanes_root_loop2
  refine spec_mono (fill_loop _ (fun j v => Is v (lower (f j))) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r h j hj => h.1 j (by simp) hj
  · intro j it it' x _ hj e _ rest
    have hj : j.val < 16 := hj
    have hx : Is x.val[j.val]! (f j.val) := rest j.val (.inr le_rfl) ▸ h1 _ hj
    have hq := Mldsa.Q_val
    simp only [field.lanes_root_loop2.body, e, bind_tc_ok]
    refine spec_bind (read_lane hj hx) fun u hu => ?_
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have key : (if u > i2 then do let i4 ← Array.index_usize x j; mldsa.ring.Q - i4 else Array.index_usize x j : Result U32) ⦃ z =>
        Is z (lower (f j.val)) ⦄ := by
      have hv := hu.val
      generalize f j.val = s at *
      unfold lower
      split
      · rw [if_pos (by unfold q; scalar_tac)]
        refine spec_bind (read_lane hj hx) fun u' hu' => ?_
        have := hu'.1; have := hu'.val
        step as ⟨z, hz⟩
        refine ⟨by unfold q; scalar_tac, ?_⟩
        rw [hz, hq, Nat.cast_sub (by unfold q at *; omega), hu'.2]
        exact zero_sub s
      · rw [if_neg (by unfold q; scalar_tac)]
        exact read_lane hj hx
    refine spec_bind key fun z hz => ?_
    step as ⟨y, hy⟩
    exact ⟨z, hz, by rw [hy]⟩
  · intro it it' x e
    simp [field.lanes_root_loop2.body, e]
theorem is_start : Is 1938117#u32 1938117 := (is_lit _ 1938117 rfl (by decide)).of_eq Nat.cast_ofNat
def lane (f : ℕ → Fq) (j k : ℕ) : Fq × Fq × Fq := turns (1938117, f j ^ 511 * f j, f j ^ 511 * (f j ^ 511 * f j)) k
theorem lanes_root_spec (ha : a.Are f) : field.lanes_root a ⦃ r => Lanes.Are r fun j => lower (shanks (f j)) ⦄ := by
  unfold field.lanes_root
  exact spec_bind (root_loop0_spec ha) fun w hw => spec_bind (lanes_mul_spec hw ha) fun r hr =>
    spec_bind (lanes_mul_spec hw hr) fun t ht => spec_bind (root_loop1_spec hr ht is_start (lane f)
      (fun j => by rw [lane, turns_zero]) (fun j k => by rw [lane, lane, turns_succ]) (ρ := fun j => shanks (f j))
      fun j => by rw [lane, shanks_eq]) fun _ => root_loop2_spec
theorem roots_spec {v : Slice U32} {n : Usize} (hv : Reads v.val n.val f) (hn : n.val < 2 ^ 30) :
    field.roots v n ⦃ r => Reads r.val n.val fun i => lower (shanks (f i)) ⦄ := by
  unfold field.roots field.roots_loop0
  step as ⟨i, _⟩
  step as ⟨m, hm⟩
  let F (i : ℕ) : Fq := if i < n.val then f i else 0
  refine index_loop _ (fun k (s : alloc.vec.Vec U32) => Has s.val (16 * k) fun i => lower (shanks (F i))) _ _ _ _ (by simp)
    has_nil ?_ ?_
  · intro b it it' o hb e h
    simp only [field.roots_loop0.body, e, bind_tc_ok, field.roots_loop0_loop0]
    refine spec_bind (index_loop _ (fun k (x : Lanes) => x.Are fun j => if j < k then F (16 * b.val + j) else 0)
      (fun x : Lanes => x.Are fun j => F (16 * b.val + j)) _ _ _ (by simp)
      (fun j hj => by rw [Mldsa.repeat_get _ _ _ hj]; exact is_zero) ?_ ?_) fun g hg => ?_
    · intro j it it' x hj e hx
      have hj : j.val < 16 := hj
      simp only [field.roots_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      split
      · step as ⟨i3, e3⟩
        step as ⟨i4, e4⟩
        have hlt : 16 * b.val + j.val < n.val := by scalar_tac
        refine spec_bind (read_slice hv (k := 16 * b.val + j.val) (by omega) hlt) fun z hz => ?_
        step as ⟨y, hy⟩
        refine ⟨_, rfl, fun i hi => ?_⟩
        by_cases c : i = j.val
        · subst c
          beta_reduce
          rw [hy, show (x.set j z).val[j.val]! = z by simp_lists, if_pos (by omega)]
          exact hz.of_eq (if_pos hlt).symm
        · rw [hy, show (x.set j z).val[i]! = x.val[i]! by simp_lists]
          exact (hx i hi).of_eq (if_congr (by omega) rfl rfl)
      · have hge : ¬ 16 * b.val + j.val < n.val := by scalar_tac
        refine (spec_ok _).2 ⟨_, rfl, fun i hi => (hx i hi).of_eq ?_⟩
        by_cases c : i = j.val
        · subst c; beta_reduce; rw [if_neg (by omega), if_pos (by omega)]; exact (if_neg hge).symm
        · exact if_congr (by omega) rfl rfl
    · intro it it' x e hx
      simp only [field.roots_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, fun j hj => (hx j hj).of_eq (if_pos hj)⟩
    refine spec_bind (lanes_root_spec hg) fun r hr => ?_
    have := h.1
    step as ⟨s, es⟩
    refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by rw [es]; scalar_tac)) fun o' eo => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [eo, es, mul_add]
    exact h.append ⟨by simp, fun i hi => by rw [to_slice_val]; exact hr i hi⟩
  · intro it it' o e h
    simp only [field.roots_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, (h.reads.mono (by omega)).congr fun i hi => by simp only [F, if_pos hi]⟩
theorem lower_sq (x : Fq) : lower x * lower x = x * x := by unfold lower; split_ifs <;> ring
theorem lower_root {g : Fq} (h : IsSquare g) : lower (shanks g) = Gyre.Circuit.root g := by
  refine (root_eq ((lower_sq _).trans (shanks_sq h)) ?_).symm
  have := ZMod.val_lt (shanks g)
  unfold lower
  split_ifs with c
  · rw [ZMod.neg_val]; split_ifs <;> unfold q at * <;> omega
  · omega
end Refine.Gyre
