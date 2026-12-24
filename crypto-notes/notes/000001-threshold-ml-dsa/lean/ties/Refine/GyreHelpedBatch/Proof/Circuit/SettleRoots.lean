import Refine.GyreHelpedBatch.Proof.Circuit.Tools
import Refine.GyreHelpedBatch.Statement.Pack
/-! # Roots of the opened squares and cubes -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
variable [Wide] {κ : ℕ} {t : Fq}
/-- The words `l` hold `f 0, …, f (n - 1)`. -/
def Cells (l : List U32) (n : ℕ) (f : ℕ → Fq) : Prop := l.length = n ∧ ∀ i < n, Is l[i]! (f i)
omit [Wide] in
theorem Cells.holds {l n f} (h : Cells l n f) : Holds l ((List.range n).map f) :=
  holds_iff.2 ⟨by simp [h.1], fun i hi => by simpa using h.2 i (by simpa using hi)⟩
omit [Wide] in
theorem cells_of {l n f} (h : Holds l ((List.range n).map f)) : Cells l n f :=
  ⟨by simpa using h.length, fun i hi => by
    have := h.get (i := i) (by simpa using hi)
    rwa [List.getElem_map, List.getElem_range] at this⟩
/-- The flags `v` are those of `v₀`, set also at the lanes of the places below `n` where `p` holds. -/
def Flags (κ : ℕ) (v₀ v : List Bool) (n : ℕ) (p : ℕ → Prop) : Prop :=
  v.length = κ ∧ ∀ s < κ, (v[s]! = true ↔ v₀[s]! = true ∨ ∃ i < n, i % κ = s ∧ p i)
omit [Wide] in
theorem Flags.keep {v₀ v n p} (h : Flags κ v₀ v n p) (hp : ¬ p n) : Flags κ v₀ v (n + 1) p :=
  ⟨h.1, fun s hs => by
    rw [h.2 s hs]
    refine or_congr_right ⟨fun ⟨i, a, b⟩ => ⟨i, by omega, b⟩, fun ⟨i, a, b⟩ => ⟨i, ?_, b⟩⟩
    by_contra c; exact hp ((by omega : i = n) ▸ b.2)⟩
omit [Wide] in
theorem Flags.set {v₀ v n p} (h : Flags κ v₀ v n p) (hk : 0 < κ) (hp : p n) : Flags κ v₀ (v.set (n % κ) true) (n + 1) p :=
  ⟨by simp [h.1], fun s hs => by
    rw [get_set (by rw [h.1]; exact Nat.mod_lt _ hk)]
    split_ifs with e
    · exact ⟨fun _ => .inr ⟨n, by omega, e.symm, hp⟩, fun _ => rfl⟩
    · rw [h.2 s hs]
      refine or_congr_right ⟨fun ⟨i, a, b⟩ => ⟨i, by omega, b⟩, fun ⟨i, a, b⟩ => ⟨i, ?_, b⟩⟩
      by_contra c; exact e ((by omega : i = n) ▸ b.1.symm)⟩
/-- The words below `k` hold `f`. -/
def Upto (l : List U32) (n k : ℕ) (f : ℕ → Fq) : Prop := l.length = n ∧ ∀ i < k, Is l[i]! (f i)
omit [Wide] in
theorem Upto.set {l n k f y} (h : Upto l n k f) (hk : k < n) (hy : Is y (f k)) : Upto (l.set k y) n (k + 1) f :=
  ⟨by simp [h.1], fun i hi => by
    rw [get_set (by rw [h.1]; exact hk)]
    split_ifs with e
    · exact e ▸ hy
    · exact h.2 i (by omega)⟩

/-- One turn of a loop that takes roots. -/
def rootTurn (F : U32 → Result (Option U32)) (k : Usize) (v : alloc.vec.Vec U32) (iter : Span) (v1 : alloc.vec.Vec Bool)
    (roots : alloc.vec.Vec U32) :
    Result (ControlFlow (Span × alloc.vec.Vec Bool × alloc.vec.Vec U32) (alloc.vec.Vec Bool × alloc.vec.Vec U32)) := do
  let (o, iter1) ← nextOf iter
  match o with
  | none => ok (.done (v1, roots))
  | some i =>
    let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i
    let o1 ← F i1
    let r ← match o1 with
            | none => ok 0#u32
            | some r1 => ok r1
    let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) roots i
    let roots1 := index_mut_back r
    let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) roots1 i
    if i2 = 0#u32
    then
      let i3 ← i % k
      let (_, index_mut_back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v1 i3
      let v2 := index_mut_back1 true
      ok (.cont (iter1, v2, roots1))
    else ok (.cont (iter1, v1, roots1))
theorem root_loop {F : U32 → Result (Option U32)} {ρ : Fq → Fq} (hF : ∀ a x, Is a x → F a ⦃ r => Is (r.getD 0#u32) (ρ x) ⦄)
    (k n : Usize) (hk : k.val = κ) (h0 : 0 < κ) (v : alloc.vec.Vec U32) (o : ℕ → Fq) (hv : Cells v.val n.val o)
    (vd : alloc.vec.Vec Bool) (hd : vd.val.length = κ) (rs : alloc.vec.Vec U32) (hr : rs.val.length = n.val) :
    loop (fun (x : Span × alloc.vec.Vec Bool × alloc.vec.Vec U32) => rootTurn F k v x.1 x.2.1 x.2.2) (⟨0#usize, n⟩, vd, rs)
      ⦃ vd' rs' => Flags κ vd.val vd'.val n.val (fun i => ρ (o i) = 0) ∧ Cells rs'.val n.val fun i => ρ (o i) ⦄ := by
  refine index_loop _ (fun i (x : alloc.vec.Vec Bool × alloc.vec.Vec U32) =>
    Flags κ vd.val x.1.val i (fun i => ρ (o i) = 0) ∧ Upto x.2.val n.val i fun i => ρ (o i)) _ _ _ _ (by simp)
    ⟨⟨hd, by simp⟩, hr, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨h1, h2⟩
    simp only [rootTurn, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with vec_get v i (by rw [hv.1]; exact hi) as ⟨a, ha⟩
    refine spec_bind (hF a _ (ha ▸ hv.2 _ hi)) fun r hr => ?_
    refine spec_bind (Pₘ := fun z => z = r.getD 0#u32) (by cases r <;> exact (spec_ok _).2 rfl) ?_
    rintro _ rfl
    step with vmut y i (by rw [h2.1]; exact hi) as ⟨_, back, hb⟩
    have h3 := hb (r.getD 0#u32) ▸ h2.set hi hr
    step with vec_get (back (r.getD 0#u32)) i (by rw [h3.1]; exact hi) as ⟨b, eb⟩
    have z := Is.eq_zero (eb ▸ h3.2 i.val (by omega))
    split_ifs with c
    · step with umod i k (by omega) as ⟨m, hm⟩
      step with vmut x m (by rw [h1.1, hm, hk]; exact Nat.mod_lt _ h0) as ⟨_, back', hb'⟩
      refine ⟨_, rfl, ?_, h3⟩
      simp only [hb', hm, hk]; exact h1.set h0 (z.1 c)
    · exact (spec_ok _).2 ⟨_, rfl, h1.keep fun q => c (z.2 q), h3⟩
  · rintro it it' ⟨x, y⟩ e ⟨h1, h2⟩
    simp only [rootTurn, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
omit [Wide] in
theorem roots0_eq (it k v v1 rs) : circuit.Attempts.roots_loop0 it k v v1 rs =
    loop (fun (x : Span × alloc.vec.Vec Bool × alloc.vec.Vec U32) => rootTurn field.low_root k v x.1 x.2.1 x.2.2) (it, v1, rs) := rfl
omit [Wide] in
theorem cubes0_eq (it k v v1 rs) : circuit.Attempts.cube_roots_loop0 it k v v1 rs =
    loop (fun (x : Span × alloc.vec.Vec Bool × alloc.vec.Vec U32) => rootTurn field.cube_root k v x.1 x.2.1 x.2.2) (it, v1, rs) := rfl
omit [Wide] in
theorem low_root_is (hR : Roots) (a x) (h : Is a x) : field.low_root a ⦃ r => Is (r.getD 0#u32) (sqRoot x) ⦄ := by
  refine spec_mono (hR.2 a x h).2.2.1 fun r hr => ?_
  unfold sqRoot
  split_ifs at hr ⊢
  · cases r <;> simp at hr; exact hr
  · cases r <;> simp at hr; exact is_zero
omit [Wide] in
theorem cube_iff (x : Fq) : (x ^ 1862315) ^ 3 = x ↔ ∃ y : Fq, y ^ 3 = x := by
  refine ⟨fun h => ⟨_, h⟩, fun ⟨y, e⟩ => ?_⟩
  by_cases h : y = 0
  · subst h e; simp
  · have : y ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h
    rw [← e, ← pow_mul, ← pow_mul, show 3 * (1862315 * 3) = (q - 1) * 2 + 3 by norm_num [q], pow_add, pow_mul, this]; simp
omit [Wide] in
theorem cube_root_is (hR : Roots) (a x) (h : Is a x) : field.cube_root a ⦃ r => Is (r.getD 0#u32) (cubeRoot x) ⦄ := by
  refine spec_mono (hR.2 a x h).2.2.2 fun r hr => ?_
  unfold cubeRoot
  by_cases c : x ≠ 0 ∧ ∃ y : Fq, y ^ 3 = x
  · rw [if_pos c] at hr; rw [if_pos ((cube_iff x).2 c.2)]
    cases r <;> simp at hr; exact hr
  · rw [if_neg c] at hr
    obtain rfl : r = none := by simpa using hr
    split_ifs with d
    · obtain rfl : x = 0 := by by_contra z; exact c ⟨z, (cube_iff x).1 d⟩
      rw [zero_pow (by norm_num)]; exact is_zero
    · exact is_zero
omit [Wide] in
theorem sqRoot_zero (x : Fq) : sqRoot x = 0 ↔ x = 0 ∨ ¬ IsSquare x := by
  unfold sqRoot
  split_ifs with h
  · have : Gyre.Circuit.root x * Gyre.Circuit.root x = x := by
      obtain ⟨y, e⟩ := h
      refine (epsilon_spec (p := fun s : Fq => s.val ≤ q / 2 ∧ s * s = x) ?_).2
      by_cases c : y.val ≤ q / 2
      · exact ⟨y, c, e.symm⟩
      · refine ⟨-y, ?_, by rw [neg_mul_neg, e]⟩
        rw [ZMod.neg_val]; split_ifs <;> simp only [q] at c ⊢ <;> omega
    exact ⟨fun e => .inl (by rw [← this, e, mul_zero]), fun e => mul_self_eq_zero.1 (this.trans (e.resolve_right (not_not.2 h)))⟩
  · simp [h]
omit [Wide] in
theorem cubeRoot_zero (x : Fq) : cubeRoot x = 0 ↔ x = 0 ∨ ¬ ∃ y : Fq, y ^ 3 = x := by
  unfold cubeRoot
  split_ifs with h
  · exact ⟨fun e => .inl (by rw [← h, e]; simp), fun e => by rw [e.resolve_right (not_not.2 ((cube_iff x).1 h)), zero_pow (by norm_num)]⟩
  · simp [← cube_iff, h]
omit [Wide] in
theorem inverses_cells (hR : Roots) (v : alloc.vec.Vec U32) {n f} (h : Cells v.val n f) (hn : n < 2 ^ 32) :
    field.inverses v.deref ⦃ r => Cells r.val n fun i => (f i)⁻¹ ⦄ :=
  spec_mono (hR.1 _ _ (deref_val v ▸ h.holds : Holds v.deref.val ((List.range n).map f)) (by simpa [GyreHelped.Small] using hn)) fun _ e =>
    cells_of (by rwa [List.map_map] at e)
/-- The points of the rows of a table. -/
theorem roots1_spec (w : shows.View) (hw : IsView κ w t) (k n : Usize) (hk : k.val = κ) (h2 : κ ≤ 128) (hn : n.val ≤ 2 ^ 17)
    (v p : alloc.vec.Vec U32) (f : ℕ → Fq) (hv : Cells v.val (n.val * κ) f) (hp : p.val.length = n.val) :
    circuit.Attempts.roots_loop1 ⟨0#usize, n⟩ w k v p ⦃ r => Cells r.val n.val fun i => At κ t fun s => f (i * κ + s) ⦄ := by
  refine index_loop _ (fun i (x : alloc.vec.Vec U32) => Upto x.val n.val i fun i => At κ t fun s => f (i * κ + s)) _ _ _ _ (by simp)
    ⟨hp, by simp⟩ ?_ ?_
  · intro i it it' x hi e h
    have b : (i.val + 1) * κ ≤ n.val * κ := Nat.mul_le_mul_right _ hi
    have b' := idx_small hn h2
    have b'' : i.val * κ ≤ (i.val + 1) * κ := Nat.mul_le_mul_right _ (by omega)
    simp only [circuit.Attempts.roots_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with umul i k (by rw [hk]; omega) as ⟨a, ha⟩
    step with uadd i 1#usize (by simp; omega) as ⟨j, hj⟩
    have hj : j.val = i.val + 1 := by simpa using hj
    step with umul j k (by rw [hk, hj]; omega) as ⟨c, hc⟩
    rw [hk] at ha hc; rw [hj] at hc
    step with vrange v a c (by omega) (by rw [hv.1]; omega) as ⟨s, hs⟩
    step with view_at hw s (fun s => f (i.val * κ + s)) (by
      rw [hs, ha, hc]; exact holds_row (by rw [hv.1]; exact b) fun s => hv.2 _ (idx_lt hi s.2)) as ⟨y, hy⟩
    step with vmut x i (by rw [h.1]; exact hi) as ⟨_, back, hb⟩
    exact ⟨_, rfl, hb y ▸ h.set hi hy⟩
  · intro it it' x e h
    simp only [circuit.Attempts.roots_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem roots2_spec (k n : Usize) (hk : k.val = κ) (h2 : κ ≤ 128) (hn : n.val = 4608 * κ) (p v : alloc.vec.Vec U32) (f : ℕ → Fq)
    (hv : Cells v.val (85334 * κ) f) (hp : p.val.length = n.val) :
    circuit.Attempts.roots_loop2 ⟨0#usize, n⟩ k p v ⦃ r => Cells r.val n.val fun i => f (80726 * κ + i) ⦄ := by
  refine index_loop _ (fun i (x : alloc.vec.Vec U32) => Upto x.val n.val i fun i => f (80726 * κ + i)) _ _ _ _ (by simp)
    ⟨hp, by simp⟩ ?_ ?_
  · intro i it it' x hi e h
    simp only [circuit.Attempts.roots_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair, test_bits_eq]
    step with umul 80726#usize k (by simp [hk]; omega) as ⟨a, ha⟩
    have ha : a.val = 80726 * κ := by simpa [hk] using ha
    step with uadd a i (by omega) as ⟨j, hj⟩
    step with vec_get v j (by rw [hv.1]; omega) as ⟨y, hy⟩
    step with vmut x i (by rw [h.1]; exact hi) as ⟨_, back, hb⟩
    exact ⟨_, rfl, hb y ▸ h.set hi (by rw [hy, hj, ha]; exact hv.2 _ (by omega))⟩
  · intro it it' x e h
    simp only [circuit.Attempts.roots_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem cubes10_spec (k j : Usize) (hk : k.val = κ) (h2 : κ ≤ 128) (hj : j.val < 5632) (v one two : alloc.vec.Vec U32) (f : ℕ → Fq)
    (hv : Cells v.val (5632 * κ) f) {c : U32} {γ : Fq} (hc : Is c γ) (h1 : one.val.length = κ) (h1' : two.val.length = κ) :
    circuit.Attempts.cube_roots_loop1_loop0 ⟨0#usize, k⟩ k v c one two j ⦃ a b =>
      Cells a.val κ (fun s => γ * f (j.val * κ + s)) ∧ Cells b.val κ fun s => γ * f (j.val * κ + s) * f (j.val * κ + s) ⦄ := by
  refine spec_mono (index_loop _ (fun i (x : alloc.vec.Vec U32 × alloc.vec.Vec U32) => Upto x.1.val κ i (fun s => γ * f (j.val * κ + s)) ∧
    Upto x.2.val κ i fun s => γ * f (j.val * κ + s) * f (j.val * κ + s)) (fun (x : alloc.vec.Vec U32 × alloc.vec.Vec U32) => Upto x.1.val κ κ (fun s => γ * f (j.val * κ + s)) ∧
    Upto x.2.val κ κ fun s => γ * f (j.val * κ + s) * f (j.val * κ + s)) _ _ _ (by simp) ⟨⟨h1, by simp⟩, h1', by simp⟩ ?_ ?_)
    fun ⟨_, _⟩ h => h
  · rintro i it it' ⟨x, y⟩ hi e ⟨g1, g2⟩
    rw [hk] at hi
    have b := idx_lt hj hi
    simp only [circuit.Attempts.cube_roots_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with umul j k (by rw [hk]; omega) as ⟨a, ha⟩
    rw [hk] at ha
    step with uadd a i (by omega) as ⟨m, hm⟩
    step with vec_get v m (by rw [hv.1]; omega) as ⟨z, hz⟩
    have hz : Is z (f (j.val * κ + i.val)) := by rw [hz, hm, ha]; exact hv.2 _ b
    step with mul_is hc hz as ⟨p, hp⟩
    step with vmut x i (by rw [g1.1]; exact hi) as ⟨_, back, hb⟩
    have g3 := hb p ▸ g1.set hi hp
    step with vec_get (back p) i (by rw [g3.1]; exact hi) as ⟨p', hp'⟩
    step with mul_is (hp' ▸ g3.2 i.val (by omega)) hz as ⟨u, hu⟩
    step with vmut y i (by rw [g2.1]; exact hi) as ⟨_, back', hb'⟩
    exact ⟨_, rfl, g3, hb' u ▸ g2.set hi hu⟩
  · rintro it it' ⟨x, y⟩ e h
    simp only [circuit.Attempts.cube_roots_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hk ▸ h⟩
omit [Wide] in
theorem Cells.lanes {l : List U32} {f : ℕ → Fq} (h : Cells l κ f) : Holds l (ofFn fun s : Fin κ => f s) :=
  holds_ofFn h.1 fun s => h.2 _ s.2
theorem cubes1_spec (w : shows.View) (hw : IsView κ w t) (k : Usize) (hk : k.val = κ) (h2 : κ ≤ 128)
    (p p' v one two : alloc.vec.Vec U32) (f : ℕ → Fq) (hv : Cells v.val (5632 * κ) f) {c : U32} {γ : Fq} (hc : Is c γ)
    (h1 : one.val.length = κ) (h1' : two.val.length = κ) (hp : p.val.length = 5632) (hp' : p'.val.length = 5632) :
    circuit.Attempts.cube_roots_loop1 ⟨0#usize, 5632#usize⟩ w k p p' v c one two ⦃ a b =>
      Cells a.val 5632 (fun i => At κ t fun s => γ * f (i * κ + s)) ∧
      Cells b.val 5632 fun i => At κ t fun s => γ * f (i * κ + s) * f (i * κ + s) ⦄ := by
  refine index_loop _ (fun i (x : alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32) =>
    Upto x.1.val 5632 i (fun i => At κ t fun s => γ * f (i * κ + s)) ∧
    Upto x.2.1.val 5632 i (fun i => At κ t fun s => γ * f (i * κ + s) * f (i * κ + s)) ∧
    x.2.2.1.val.length = κ ∧ x.2.2.2.val.length = κ) _ _ _ _ (by simp) ⟨⟨hp, by simp⟩, ⟨hp', by simp⟩, h1, h1'⟩ ?_ ?_
  · rintro i it it' ⟨x, y, a, b⟩ hi e ⟨g1, g2, g3, g4⟩
    have hi : i.val < 5632 := by simpa using hi
    simp only [circuit.Attempts.cube_roots_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with cubes10_spec k i hk h2 hi v a b f hv hc g3 g4 as ⟨a', b', ha, hb⟩
    step with view_at hw a'.deref _ (deref_val a' ▸ ha.lanes) as ⟨u, hu⟩
    step with vmut x i (by rw [g1.1]; exact hi) as ⟨_, back, e1⟩
    step with view_at hw b'.deref _ (deref_val b' ▸ hb.lanes) as ⟨u', hu'⟩
    step with vmut y i (by rw [g2.1]; exact hi) as ⟨_, back', e2⟩
    exact ⟨_, rfl, e1 u ▸ g1.set hi hu, e2 u' ▸ g2.set hi hu', ha.1, hb.1⟩
  · rintro it it' ⟨x, y, a, b⟩ e h
    simp only [circuit.Attempts.cube_roots_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h.1, h.2.1⟩
omit [Wide] in
theorem copy_spec (n : Usize) (v p : alloc.vec.Vec U32) (f : ℕ → Fq) (hv : Cells v.val n.val f) (hp : p.val.length = n.val) :
    circuit.Attempts.settle_loop ⟨0#usize, n⟩ v p ⦃ r => Cells r.val n.val f ⦄ := by
  refine index_loop _ (fun i (x : alloc.vec.Vec U32) => Upto x.val n.val i f) _ _ _ _ (by simp) ⟨hp, by simp⟩ ?_ ?_
  · intro i it it' x hi e h
    simp only [circuit.Attempts.settle_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with vec_get v i (by rw [hv.1]; exact hi) as ⟨y, hy⟩
    step with vmut x i (by rw [h.1]; exact hi) as ⟨_, back, hb⟩
    exact ⟨_, rfl, hb y ▸ h.set hi (hy ▸ hv.2 _ hi)⟩
  · intro it it' x e h
    simp only [circuit.Attempts.settle_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end Refine.GyreHelpedBatch.Attempt
