import Refine.GlazeJoined.Proof.Steer.Base
/-! # Table::new and set_t0 -/
noncomputable section
namespace Refine.GlazeJoined.Steers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow Finset
open Common (Bytes Fq q modpm)
open Fips204 (R Rq real decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop Poly intProduct read_spec set_get Gives Took)
open Glaze (Vec Ints Small ip setOf cellsOf Q_val N_val)
open Glaze.Steering (Key File FileIs grid sign turn product centring centredScore near commitment challenge Admits keyOf spreadOf)
open Glaze.Steer (lay Has u32 i64 k_le FirstIs slice_read rows_spec clone_array)
open Glaze.Ans (q_eq get_set)
open Glaze.Comb (vec_read format_set)

theorem image_spec (first : Slice Poly) (n : ℕ) (col : ℕ → ℕ → ℤ) (h : FirstIs first.val n col) (y : Std.Array I32 256#usize)
    (f : ℕ → ℤ) (hy : ∀ p < 256, (y.val[p]!).val = f p) :
    steer.image first y ⦃ v => Has u32 v.val n fun k => product (col k) f ⦄ :=
  (show steer.image first y = glaze.steer.image first y from rfl) ▸ Glaze.Steer.image_spec first n col h y f hy

theorem low_spec (t0 : Slice Ints) (h : ∀ x ∈ t0.val, ∀ v ∈ ip x, -4095 ≤ v ∧ v ≤ 4096) (v : Vec (Std.Array I16 768#usize))
    (hv : v.val.length = t0.val.length) : steer.Table.set_t0_loop0 ⟨0#usize, t0.len⟩ v t0 ⦃ u => LowIs u.val (t0.val.map ip) t0.val.length ⦄ := by
  have hD : steer.DROP = 6#u32 := by unfold steer.DROP; rfl
  have cut (r i : ℕ) (hr : r < t0.val.length) (hi : i < 256) : (cutLow (t0.val.map ip)[r]!)[i]! = (((t0.val[r]!).val[i]!).val + 32) / 64 ∧
      -4095 ≤ ((t0.val[r]!).val[i]!).val ∧ ((t0.val[r]!).val[i]!).val ≤ 4096 := by
    have e : (ip t0.val[r]!)[i] = ((t0.val[r]!).val[i]!).val := by rw [ip, Vector.getElem_ofFn]
    rw [getElem!_pos (t0.val.map ip) r (by simpa using hr), List.getElem_map, ← getElem!_pos t0.val r hr, cutLow, getElem!_pos _ i hi,
      Vector.getElem_map, e]
    exact ⟨rfl, e ▸ h _ (by rw [getElem!_pos t0.val r hr]; exact List.getElem_mem _) _ (Vector.getElem_mem hi)⟩
  let new (r j : ℕ) (x : I16) : Prop := x.val = lay (fun i => (cutLow (t0.val.map ip)[r]!)[i]!) j
  unfold steer.Table.set_t0_loop0
  refine index_loop _ (fun k (u : Vec _) => Stage (fun _ _ _ => True) new t0.val.length k 0 u.val) _ _ _ _ (by simp)
    (Stage.start hv fun _ _ _ _ => trivial) ?_ ?_
  · intro r it it' u hr e a
    have hr : r.val < t0.val.length := by simpa using hr
    simp only [steer.Table.set_t0_loop0.body, e, bind_tc_ok]
    unfold steer.Table.set_t0_loop0_loop0
    refine spec_bind (index_loop _ (fun i (u : Vec _) => Stage (fun _ _ _ => True) new t0.val.length r.val i u.val)
      (fun u => Stage (fun _ _ _ => True) new t0.val.length r.val 768 u.val) _ _ _ (by simp) a ?_ ?_) fun u' b => (spec_ok _).2 ⟨_, rfl, b.next⟩
    · intro i it it' u hi e a
      have hi : i.val < 768 := hi
      have lu := a.1
      simp only [steer.Table.set_t0_loop0_loop0.body, e, bind_tc_ok, lift, hD]
      step as ⟨i1, e1⟩
      step with slice_read t0 r hr as ⟨row, er⟩
      step with read_spec row i1 (by rw [e1]; exact Nat.mod_lt _ (by decide)) as ⟨x, ex⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      obtain ⟨c1, c2, c3⟩ := cut r.val (i.val % 256) hr (Nat.mod_lt _ (by decide))
      rw [← er, ← e1, ← ex] at c1 c2 c3
      have e4' : i4.val = 32 := by rw [e4, e3]; simp [I64.size, I64.numBits]; decide
      have e5 : (core.num.I64.wrapping_add x i4).val = x.val + 32 := by
        rw [core.num.I64.wrapping_add_val_eq, e4']; exact Int.bmod_eq_of_le (by simp [IScalar.size, IScalarTy.numBits]; omega)
          (by simp [IScalar.size, IScalarTy.numBits]; omega)
      step as ⟨i6, e6⟩
      have e6' : i6.val = (x.val + 32) / 64 := by rw [e6, e5, Scalar.shr_eq]; rfl
      have et : (IScalar.cast .I16 i6).val = (x.val + 32) / 64 := by
        rw [IScalar.cast_val_eq, e6']; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]; omega) (by simp [IScalarTy.numBits]; omega)
      generalize IScalar.cast .I16 i6 = t at et
      step as ⟨i7, e7⟩
      refine spec_bind (?_ : WP.spec _ fun y : I16 => new r.val i.val y) fun y hy => ?_
      · simp only [new, lay_mod _ _ hi, ← e1, c1, ← e7]
        split
        · rename_i c; rw [spec_ok, if_pos (by rw [c]; rfl), et]
        · rename_i c
          rw [spec_ok, if_neg (fun d => c (by scalar_tac)), core.num.I16.wrapping_sub_val_eq, et, show (0#i16 : I16).val = 0 from rfl, zero_sub]
          exact Int.bmod_eq_of_le (by simp [IScalar.size, IScalarTy.numBits]; omega) (by simp [IScalar.size, IScalarTy.numBits]; omega)
      step as ⟨a1, back, ea, eb⟩
      step as ⟨a2, e2⟩
      exact ⟨_, rfl, by rw [eb, e2, ea, alloc.vec.Vec.set_val_eq]; exact a.set _ hi hy⟩
    · intro it it' u e a
      simp only [steer.Table.set_t0_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a⟩
  · intro it it' u e a
    simp only [steer.Table.set_t0_loop0.body, e, bind_tc_ok]
    have a : Stage (fun _ _ _ => True) new t0.val.length t0.val.length 0 u.val := by simpa using a
    refine (spec_ok _).2 ⟨_, rfl, a.done.1, fun r hr => ⟨a.done.2 r hr, fun i hi => ?_⟩⟩
    obtain ⟨c1, c2, c3⟩ := cut r i hr hi
    rw [c1, abs_le]; omega
theorem set_t0_spec (T : steer.Table) (t0 : Slice Ints) (h : ∀ x ∈ t0.val, ∀ v ∈ ip x, -4095 ≤ v ∧ v ≤ 4096) :
    T.set_t0 t0 ⦃ T' => T' = { T with t0 := T'.t0 } ∧ LowIs T'.t0.val (t0.val.map ip) t0.val.length ⦄ := by
  unfold steer.Table.set_t0
  step with fresh_rows core.clone.CloneI16 (fun _ => rfl) 0#i16 t0.len as ⟨v, lv, _⟩
  step with low_spec t0 h v (by simpa using lv) as ⟨u, hu⟩
  exact hu

/-- The second column of A, laid out as (-a, a). -/
theorem second_row (v : Vec (Std.Array U32 512#usize)) (r : Usize) (hr : r.val < v.val.length) (a : Poly) (ha : Red a) :
    steer.Table.new_loop0_loop0 ⟨0#usize, 256#usize⟩ v r a ⦃ u => u.val.length = v.val.length ∧ (∀ k ≠ r.val, u.val[k]! = v.val[k]!) ∧
      ∀ j < 512, u32 (u.val[r.val]!).val[j]! = lay (fun i => u32 a.val[i]!) j % q ⦄ := by
  unfold steer.Table.new_loop0_loop0
  refine index_loop _ (fun i (u : Vec _) => u.val.length = v.val.length ∧ (∀ k ≠ r.val, u.val[k]! = v.val[k]!) ∧
    ∀ j < 512, j % 256 < i → u32 (u.val[r.val]!).val[j]! = lay (fun i => u32 a.val[i]!) j % q) _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, nofun⟩ ?_ ?_
  · rintro i it it' u hi e ⟨a1, a2, a3⟩
    have hi : i.val < 256 := hi
    simp only [steer.Table.new_loop0_loop0.body, e, bind_tc_ok]
    step with read_spec a i hi as ⟨x, ex⟩
    have hx : x.val < q := ex ▸ ha _ hi
    step with Mldsa.sub_spec 0#u32 x (by decide) hx as ⟨y, y1, y2⟩
    step as ⟨r1, back, er, eb⟩
    step as ⟨r2, e2⟩
    step with read_spec a i hi as ⟨x', ex'⟩
    have l1 : (back r2).val.length = u.val.length := by rw [eb, alloc.vec.Vec.set_val_eq, List.length_set]
    step as ⟨r3, back', er', eb'⟩
    step as ⟨i4, e4⟩
    step as ⟨r4, e5⟩
    have g (k : ℕ) : (back' r4).val[k]! = if k = r.val then r4 else u.val[k]! := by
      rw [eb', alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega), eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
      split <;> rfl
    have e3 : r3 = r2 := by rw [er']; simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set_self]
    refine ⟨_, rfl, by rw [eb', alloc.vec.Vec.set_val_eq, List.length_set, l1, a1], fun k hk => by rw [g, if_neg hk, a2 k hk], fun j hj hj' => ?_⟩
    rw [g, if_pos rfl, e5, set_get _ _ _ _ (show i4.val < 512 by omega), e3, e2, set_get _ _ _ _ (by omega : i.val < 512), er,
      ← getElem!_pos u.val r.val (by omega)]
    by_cases c : j = i4.val
    · rw [if_pos c, c, e4, lay, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, ex']
      exact (Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha _ hi)).symm
    · rw [if_neg c]
      by_cases d : j = i.val
      · rw [if_pos d, d, lay, if_pos hi]
        exact residue y1 (by rw [y2, ← ex]; simp [u32])
      · rw [if_neg d]; exact a3 j hj (by omega)
  · rintro it it' u e ⟨a1, a2, a3⟩
    simp only [steer.Table.new_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a1, a2, fun j hj => a3 j hj (Nat.mod_lt _ (by decide))⟩
theorem columns_spec {k l : ℕ} (m : mldsa.ring.Matrix) (A : Vector (Vector Rq l) k) (h : IsMatrix m A) (hl : 2 ≤ l) (n : Usize) (hn : n.val = k)
    (first : Vec Poly) (h1 : first.val = []) (v : Vec (Std.Array U32 512#usize)) (hv : v.val.length = k) :
    let col (s r i : ℕ) : ℤ := ((Fips204.intt (A[r]!)[s]!)[i]!).val
    steer.Table.new_loop0 ⟨0#usize, n⟩ m first v ⦃ f u => FirstIs f.val k (col 0) ∧ u.val.length = k ∧
      ∀ r < k, ∀ j < 512, u32 (u.val[r]!).val[j]! = lay (col 1 r) j % q ⦄ := by
  intro col
  obtain ⟨-, -, k8, l7, hm⟩ := h
  have entry (r s : ℕ) (hr : r < k) (hs : s < l) : Red ((m.rows.val[r]!).val[s]!) ∧ rq ((m.rows.val[r]!).val[s]!) = (A[r]!)[s]! := by
    obtain ⟨a, b⟩ := hm ⟨r, hr⟩
    refine ⟨a.2 s hs, ?_⟩
    rw [getElem!_pos A r hr, getElem!_pos A[r] s hs, ← show _ = A[r] from b, Mldsa.vq, Vector.getElem_ofFn]
  unfold steer.Table.new_loop0
  refine index_loop _ (fun r (s : Vec Poly × Vec (Std.Array U32 512#usize)) => FirstIs s.1.val r (col 0) ∧ s.2.val.length = k ∧
    ∀ r' < r, ∀ j < 512, u32 (s.2.val[r']!).val[j]! = lay (col 1 r') j % q) _ _ _ _ (by simp) ⟨⟨by rw [h1]; rfl, nofun⟩, hv, nofun⟩ ?_ ?_
  · rintro r it it' ⟨f, u⟩ hr e ⟨⟨a1, a2⟩, a3, a4⟩
    dsimp only at a1 a2 a3 a4
    rw [hn] at hr
    simp only [steer.Table.new_loop0.body, e, bind_tc_ok]
    step with read_spec m.rows r (by omega : r.val < 8) as ⟨row, er⟩
    step with read_spec row 0#usize (by decide) as ⟨x0, e0⟩
    have big : f.val.length < Usize.max := by have := usize_big; omega
    step as ⟨f', ef⟩
    step with read_spec m.rows r (by omega : r.val < 8) as ⟨row', er'⟩
    step with read_spec row' 1#usize (by decide) as ⟨x1, e1⟩
    obtain ⟨b1, b2⟩ := entry r.val 0 hr (by omega)
    obtain ⟨c1, c2⟩ := entry r.val 1 hr (by omega)
    rw [← er] at b1 b2; rw [← er'] at c1 c2
    rw [show row.val[0]! = x0 from e0.symm] at b1 b2; rw [show row'.val[1]! = x1 from e1.symm] at c1 c2
    step with Mldsa.intt_spec x1 c1 as ⟨y, y1, y2⟩
    step with second_row u r (by omega) y y1 as ⟨u', u1, u2, u3⟩
    refine ⟨_, rfl, ⟨by rw [ef]; simp [a1], fun x hx => ?_⟩, u1.trans a3, fun x hx j hj => ?_⟩
    · rw [ef, Glaze.Steer.Tab.snoc_get, a1]
      split
      · rename_i c; subst c; exact ⟨b1, fun i => by rw [b2]⟩
      · exact a2 x (by omega)
    · by_cases c : x = r.val
      · subst c
        have : ∀ i < 256, u32 y.val[i]! = col 1 r.val i := fun i hi => by
          simp only [col]
          rw [← c2, ← y2, getElem!_pos (rq y) i hi, rq, Vector.getElem_ofFn, ZMod.val_cast_of_lt (y1 i hi)]
        rw [u3 j hj, lay_mod _ _ (by omega), lay_mod _ _ (by omega), this _ (Nat.mod_lt _ (by decide))]
      · dsimp only; rw [u2 x c]; exact a4 x (by omega) j hj
  · rintro it it' ⟨f, u⟩ e a
    simp only [steer.Table.new_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ a⟩

/-- The image of v0 and its coarse phases, laid out as (-a, a, -a). -/
theorem moved_spec (im : Vec Poly) (k : ℕ) (g : ℕ → ℕ → ℤ) (h : Has u32 im.val k g) (hg : ∀ r i, 0 ≤ g r i ∧ g r i < q) (n : Usize) (hn : n.val = k)
    (v : Vec (Std.Array U32 768#usize)) (w : Vec (Std.Array U16 768#usize)) (hv : v.val.length = k) (hw : w.val.length = k) :
    steer.Table.new_loop1 ⟨0#usize, n⟩ im v w ⦃ v' w' => (v'.val.length = k ∧ ∀ r < k, ∀ j < 768, u32 (v'.val[r]!).val[j]! = lay (g r) j % q) ∧
      w'.val.length = k ∧ ∀ r < k, ∀ j < 768, (((w'.val[r]!).val[j]!).val : ℤ) =
        256 * Glaze.Steering.coarse (lay (fun i => Glaze.Steering.phase (g r i)) j) ⦄ := by
  let P (r j : ℕ) (x : U32) : Prop := u32 x = lay (g r) j % q
  let Q (r j : ℕ) (x : U16) : Prop := (x.val : ℤ) = 256 * Glaze.Steering.coarse (lay (fun i => Glaze.Steering.phase (g r i)) j)
  let I (r i : ℕ) (s : Vec (Std.Array U32 768#usize) × Vec (Std.Array U16 768#usize)) : Prop :=
    Stage (fun _ _ _ => True) P k r i s.1.val ∧ Stage (fun _ _ _ => True) Q k r i s.2.val
  unfold steer.Table.new_loop1
  refine index_loop _ (I · 0) _ _ _ _ (by simp) ⟨.start hv fun _ _ _ _ => trivial, .start hw fun _ _ _ _ => trivial⟩ ?_ ?_
  · rintro r it it' ⟨v, w⟩ hr e a
    rw [hn] at hr
    simp only [steer.Table.new_loop1.body, e, bind_tc_ok]
    unfold steer.Table.new_loop1_loop0
    refine spec_bind (index_loop _ (I r.val) (I r.val 768) _ _ _ (by simp) a ?_ ?_) fun ⟨v', w'⟩ b => (spec_ok _).2 ⟨_, rfl, b.1.next, b.2.next⟩
    · rintro i it it' ⟨v, w⟩ hi e ⟨a, b⟩
      have hi : i.val < 768 := hi
      have lv : v.val.length = k := a.1
      have lw : w.val.length = k := b.1
      simp only [steer.Table.new_loop1_loop0.body, e, bind_tc_ok]
      step with vec_read im r (by rw [h.1]; exact hr) as ⟨row, er⟩
      step as ⟨i1, e1⟩
      step with read_spec row i1 (by rw [e1]; exact Nat.mod_lt _ (by decide)) as ⟨x, ex⟩
      have gx : u32 x = g r.val (i.val % 256) := by rw [ex, er, e1]; exact h.2 _ hr _ (Nat.mod_lt _ (by decide))
      have hx : x.val < q := by have := hg r.val (i.val % 256); dsimp only [u32] at gx; omega
      step as ⟨i2, e2⟩
      refine spec_bind (?_ : WP.spec _ (P r.val i.val)) fun y hy => ?_
      · simp only [P, lay_mod _ _ hi, ← e2, ← gx]
        split
        · rename_i c; rw [spec_ok, if_pos (by rw [c]; rfl)]; exact (Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hx)).symm
        · rename_i c
          step with Mldsa.sub_spec 0#u32 x (by decide) hx as ⟨y, y1, y2⟩
          rw [if_neg (fun d => c (by scalar_tac))]
          exact residue y1 (by rw [y2]; simp [u32])
      step as ⟨a3, back, ea, eb⟩
      step as ⟨a4, e4⟩
      step as ⟨i3, e3⟩
      refine spec_bind (?_ : WP.spec _ fun z : U16 => (z.val : ℤ) = lay (fun i => Glaze.Steering.phase (g r.val i)) i.val % 2 ^ 16) fun z hz => ?_
      · have pr := Glaze.Steer.Tab.phase_range x.val
        simp only [lay_mod _ _ hi, ← e3, ← gx]
        split
        · rename_i c
          step with phase_spec x hx as ⟨z, ez⟩
          rw [if_pos (by rw [c]; rfl), ez, u32]; omega
        · rename_i c
          step with phase_spec x hx as ⟨z, ez⟩
          rw [if_neg (fun d => c (by scalar_tac)), Glaze.Steer.Tab.neg16, ez]
      step with coarse_spec z as ⟨c, ec⟩
      step as ⟨a5, back', ea', eb'⟩
      step as ⟨a6, e6⟩
      refine ⟨_, rfl, by dsimp only; rw [eb, e4, ea, alloc.vec.Vec.set_val_eq]; exact a.set _ hi hy, ?_⟩
      dsimp only
      rw [eb', e6, ea', alloc.vec.Vec.set_val_eq]
      exact b.set _ hi (by simp only [Q]; rw [ec, Glaze.Steer.Tab.coarse_congr (w := lay (fun i => Glaze.Steering.phase (g r.val i)) i.val) (by rw [hz, Int.emod_emod_of_dvd _ dvd_rfl])])
    · rintro it it' ⟨v, w⟩ e a
      simp only [steer.Table.new_loop1_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a⟩
  · rintro it it' ⟨v, w⟩ e ⟨a, b⟩
    simp only [steer.Table.new_loop1.body, e, bind_tc_ok]
    rw [hn] at a b
    exact (spec_ok _).2 ⟨_, rfl, a.done, b.done⟩

end Refine.GlazeJoined.Steers
