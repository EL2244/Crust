import Refine.Graupel.Proof.Layout
/-! # The public matrices of the lock -/
noncomputable section
namespace Refine.Graupel.Matrices
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset Result ControlFlow
variable (C : Setting)

/-! ## The matrices -/
abbrev Polys := alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec I64))
def IsPoly (p : alloc.vec.Vec I64) (g : Fin 256 → ℤ) : Prop := p.val.length = 256 ∧ ∀ i : Fin 256, p.val[i.val]!.val = g i
/-- Row r holds its first f r polynomials. -/
def Filled (all : Polys) (rows : ℕ) (G : ℕ → ℕ → Fin 256 → ℤ) (f : ℕ → ℕ) : Prop :=
  all.val.length = rows ∧ ∀ r < rows, all.val[r]!.val.length = f r ∧ ∀ n < f r, IsPoly all.val[r]!.val[n]! (G r n)
/-- The values hold the four columns from n on. -/
def Drawn (values : List U64) (rows : ℕ) (G : ℕ → ℕ → Fin 256 → ℤ) (n : ℕ) : Prop :=
  values.length = rows * 1024 ∧ ∀ r < rows, ∀ c < 4, ∀ i : Fin 256,
    (values[(r * 4 + c) * 256 + i.val]!.val : ℤ) - 384 = G r (n + c) i ∧ |G r (n + c) i| ≤ 384
theorem Filled.congr {all : Polys} {rows : ℕ} {G : ℕ → ℕ → Fin 256 → ℤ} {f g : ℕ → ℕ} (h : Filled all rows G f)
    (e : ∀ r < rows, f r = g r) : Filled all rows G g := ⟨h.1, fun r hr => e r hr ▸ h.2 r hr⟩

theorem hcast_small (x : U64) (h : x.val < 2 ^ 62) : (UScalar.hcast .I64 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp) (by simp; omega)

theorem polynomial_spec (values : zeroize.Zeroizing (alloc.vec.Vec U64)) (row column : Usize) (rows n : ℕ)
    (G : ℕ → ℕ → Fin 256 → ℤ) (hv : Drawn values.val.val rows G n) (hr : row.val < rows) (hc : column.val < 4) (h : rows ≤ 64) :
    lock.matrices_loop0_loop0_loop0_loop0 ⟨0#usize, graupel_fhe.kernel.ROW⟩ values row column
      (alloc.vec.Vec.with_capacity I64 graupel_fhe.kernel.ROW) ⦃ p => IsPoly p (G row.val (n + column.val)) ⦄ := by
  have := usize_big
  have hl := hv.1
  unfold lock.matrices_loop0_loop0_loop0_loop0
  refine index_loop _ (fun j (p : alloc.vec.Vec I64) => p.val.length = j ∧ ∀ i : Fin 256, i.val < j →
    p.val[i.val]!.val = G row.val (n + column.val) i) _ _ _ _ (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], by simp⟩ ?_ ?_
  · rintro j it it' p hj en ⟨h1, h2⟩
    have hj' : j.val < 256 := by unfold graupel_fhe.kernel.ROW at hj; exact hj
    obtain ⟨e1, e2⟩ := hv.2 _ hr _ hc ⟨j.val, hj'⟩
    rw [abs_le] at e2
    unfold lock.matrices_loop0_loop0_loop0_loop0.body lock.COLUMNS graupel_fhe.kernel.ROW gate.P
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have e3 : i3.val = (row.val * 4 + column.val) * 256 + j.val := by omega
    rw [← e3, getElem!_pos values.val.val _ (by omega), ← hi4] at e1
    step as ⟨i5, hi5⟩
    have e5 : i5.val = i4.val := by rw [hi5]; exact hcast_small _ (by omega)
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    have e7 : i7.val = 384 := by rw [hi7, hcast_small _ (by omega)]; omega
    step as ⟨i8, hi8⟩
    step as ⟨p', hp'⟩
    refine ⟨_, rfl, by simp [hp', h1], fun t ht => ?_⟩
    rw [hp']
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with a | a
    · rw [← h2 t a]; simp_lists
    · obtain rfl : t = ⟨j.val, hj'⟩ := Fin.ext a
      rw [← e1]; simp_lists; omega
  · rintro it it' p en ⟨h1, h2⟩
    unfold lock.matrices_loop0_loop0_loop0_loop0.body
    unfold graupel_fhe.kernel.ROW at h1 h2
    simp only [en, bind_tc_ok]
    step*
    exact ⟨_, rfl, h1, fun i => h2 i i.2⟩

theorem columns_spec (all : Polys) (values : zeroize.Zeroizing (alloc.vec.Vec U64)) (row : Usize) (rows n : ℕ)
    (G : ℕ → ℕ → Fin 256 → ℤ) (hv : Drawn values.val.val rows G n) (hr : row.val < rows) (h : rows ≤ 64) (hn : n ≤ 16)
    (ha : Filled all rows G fun r => if r < row.val then n + 4 else n) :
    lock.matrices_loop0_loop0_loop0 ⟨0#usize, lock.COLUMNS⟩ all values row ⦃ a =>
      Filled a rows G fun r => if r < row.val + 1 then n + 4 else n ⦄ := by
  have := usize_big
  unfold lock.matrices_loop0_loop0_loop0 lock.COLUMNS
  refine index_loop _ (fun c (a : Polys) => Filled a rows G fun r => if r < row.val then n + 4 else if r = row.val then n + c else n)
    _ _ _ _ (by simp) (ha.congr fun r _ => by simp) ?_ ?_
  · rintro c it it' a hc en ⟨h1, h2⟩
    have hc' : c.val < 4 := hc
    obtain ⟨e1, e2⟩ := h2 _ hr
    simp only [lt_irrefl, if_false, if_true] at e1 e2
    unfold lock.matrices_loop0_loop0_loop0.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    step with polynomial_spec values row c rows n G hv hr hc' h as ⟨p, hp⟩
    step as ⟨v, back, hv1, hb⟩
    rw [getElem!_pos a.val _ (by omega), ← hv1] at e1 e2
    step as ⟨v1, hv2⟩
    refine ⟨_, rfl, by simp [hb, h1], fun r hr' => ?_⟩
    by_cases e : r = row.val
    · subst e
      have : (back v1).val[row.val]! = v1 := by rw [hb]; simp_lists
      rw [this, hv2]
      simp only [lt_irrefl, if_false, if_true]
      refine ⟨by simp [e1, add_assoc], fun m hm => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (show m < n + c.val + 1 from hm) with a | rfl
      · have := e2 m a; simp_lists; simpa [getElem!_pos v.val m (by omega)] using this
      · simp_lists; exact hp
    · have : (back v1).val[r]! = a.val[r]! := by rw [hb]; simp_lists
      rw [this]
      simpa only [e, if_false] using h2 r hr'
  · rintro it it' a en h1
    unfold lock.matrices_loop0_loop0_loop0.body
    simp only [en, bind_tc_ok]
    step*
    refine ⟨_, rfl, h1.congr fun r _ => ?_⟩
    split_ifs <;> first | rfl | omega

theorem rows_spec (all : Polys) (values : zeroize.Zeroizing (alloc.vec.Vec U64)) (rows : Usize) (n : ℕ)
    (G : ℕ → ℕ → Fin 256 → ℤ) (hv : Drawn values.val.val rows.val G n) (h : rows.val ≤ 64) (hn : n ≤ 16)
    (ha : Filled all rows.val G fun _ => n) :
    lock.matrices_loop0_loop0 ⟨0#usize, rows⟩ all values ⦃ a => Filled a rows.val G fun _ => n + 4 ⦄ := by
  unfold lock.matrices_loop0_loop0
  refine index_loop _ (fun c (a : Polys) => Filled a rows.val G fun r => if r < c then n + 4 else n)
    _ _ _ _ (by simp) (ha.congr fun r _ => by simp) ?_ ?_
  · rintro c it it' a hc en h1
    unfold lock.matrices_loop0_loop0.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    step with columns_spec a values c rows.val n G hv hc h hn h1 as ⟨a', ha'⟩
    exact ⟨_, rfl, ha'⟩
  · rintro it it' a en h1
    unfold lock.matrices_loop0_loop0.body
    simp only [en, bind_tc_ok]
    step*
    exact ⟨_, rfl, h1.congr fun r hr => if_pos hr⟩

/-- Column n of row r of the five matrices side by side. -/
def sideBySide (B : Fin 5 → LockMatrix) (r n : ℕ) (i : Fin 256) : ℤ :=
  (B (.ofNat 5 (n / 4)) (.ofNat 64 r) (.ofNat 4 n) i).valMinAbs
theorem matrixValues_get (B : LockMatrix) (r : Fin 64) (c : Fin 4) (i : Fin 256) :
    (matrixValues B).length = 65536 ∧ (matrixValues B)[(r.val * 4 + c.val) * 256 + i.val]? = some (B r c i).valMinAbs := by
  have l1 : ∀ c : Fin 256 → ZP, (List.ofFn fun i => (c i).valMinAbs).length = 256 := fun c => List.length_ofFn
  have l2 : ∀ r : LockRow ZP, ((List.ofFn r).flatMap fun c => List.ofFn fun i => (c i).valMinAbs).length = 1024 := fun r => by
    rw [flatMap_const_length l1, List.length_ofFn]
  refine ⟨by rw [matrixValues, flatMap_const_length l2, List.length_ofFn], ?_⟩
  rw [matrixValues, show (r.val * 4 + c.val) * 256 + i.val = 1024 * r.val + (256 * c.val + i.val) by ring,
    flatMap_const_get l2 _ _ _ (B r) (by rw [List.getElem?_ofFn, dif_pos r.2]) (by omega),
    flatMap_const_get l1 _ _ _ (B r c) (by rw [List.getElem?_ofFn, dif_pos c.2]) i.2, List.getElem?_ofFn, dif_pos i.2]

theorem powers_spec : gate.POWERS ⦃ a => ∀ k : ℕ, k < 4 → a.val[k]!.val = 769 ^ k ⦄ := by
  unfold gate.POWERS gate.P
  step*
  intro k hk
  interval_cases k <;> simp [*]

theorem matrix_spec (context : lock.Context) (k rows : Usize) (a : Attempt) (v' : Fin P4) (hk : k.val < 5)
    (ha : context.attempt.val = a.val) (hv : context.v.val = v'.val) (h : rows.val ≤ 64) :
    @lock.matrix C.X context k rows ⦃ v => Drawn v.val.val rows.val (sideBySide fun j =>
      C.O (.lockMatrix (dig context.batch) a (fixed 48 context.c_tilde.val) (lockTag j v'))) (4 * k.val) ⦄ := by
  have := usize_big
  unfold lock.matrix lock.COLUMNS graupel_fhe.kernel.ROW hash.lock_matrix
  have digit : (if k < 4#usize then do
      let a ← gate.POWERS; let i ← 3#usize - k; let i1 ← Array.index_usize a i; let i2 ← context.v / i1
      let i3 ← i2 % gate.P; let i4 ← lift (UScalar.cast .Usize i3); ok (context, some i4) else ok (context, none)) ⦃ y =>
      y.1 = context ∧ y.2.map (·.val) = (lockTag ⟨k.val, hk⟩ v').map (·.2.val) ⦄ := by
    unfold gate.P lockTag
    split
    · have k4 : k.val < 4 := by scalar_tac
      step with powers_spec as ⟨w, hw⟩
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have e1 := hw i.val (by omega)
      rw [getElem!_pos w.val _ (by scalar_tac), ← hi1] at e1
      have : 0 < i1.val := e1 ▸ by positivity
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      have l3 : i3.val < 769 := hi3 ▸ Nat.mod_lt _ (by decide)
      have e4 : i4.val = i3.val := by rw [hi4, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
      rw [dif_pos k4]
      simp only [Option.map_some, digitP, ZMod.val_natCast, e4, hi3, hi2, e1, hv, show i.val = 3 - k.val by omega]
    · have k4 : ¬ k.val < 4 := by scalar_tac
      simp [k4]
  step with digit as ⟨ctx, d, h1, h2⟩
  subst h1
  step as ⟨s, hs⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  refine spec_mono (C.oracles.lock_matrix _ _ s k d i1 a (fixed 48 ctx.c_tilde.val) (lockTag ⟨k.val, hk⟩ v') ha
    (by rw [Are, ofFn_fixed 48 _ ctx.c_tilde.property, hs]; simp) (by by_cases a : k.val < 4 <;> simp [lockTag, a]; omega) h2 (by omega))
    fun v hv => ?_
  set B := C.O (.lockMatrix (dig ctx.batch) a (fixed 48 ctx.c_tilde.val) (lockTag ⟨k.val, hk⟩ v'))
  have len : v.val.val.length = rows.val * 1024 := by
    have := congrArg List.length hv
    rw [List.length_map, nats_length, List.length_take, (matrixValues_get B 0 0 0).1] at this
    omega
  refine ⟨len, fun r hr c hc t => ?_⟩
  have e : sideBySide (fun j => C.O (.lockMatrix (dig ctx.batch) a (fixed 48 ctx.c_tilde.val) (lockTag j v'))) r
      (4 * k.val + c) t = (B ⟨r, by omega⟩ ⟨c, hc⟩ t).valMinAbs := by
    rw [sideBySide, show Fin.ofNat 5 ((4 * k.val + c) / 4) = ⟨k.val, hk⟩ from Fin.ext (by simp; omega),
      show Fin.ofNat 64 r = ⟨r, by omega⟩ from Fin.ext (by simp; omega),
      show Fin.ofNat 4 (4 * k.val + c) = ⟨c, hc⟩ from Fin.ext (by simp; omega)]
  rw [e]
  refine ⟨?_, by
    have : _ ≤ 384 := ZMod.natAbs_valMinAbs_le (B ⟨r, by omega⟩ ⟨c, hc⟩ t)
    rw [Int.abs_eq_natAbs]; exact_mod_cast this⟩
  have e2 := congrArg (·[(r * 4 + c) * 256 + t.val]?) hv
  have lt : (r * 4 + c) * 256 + t.val < rows.val * 1024 := by omega
  simp only [List.getElem?_take, if_pos (show (r * 4 + c) * 256 + t.val < i1.val by omega),
    (matrixValues_get B ⟨r, by omega⟩ ⟨c, hc⟩ t).2, nats, List.getElem?_map] at e2
  rw [List.getElem?_eq_getElem (by omega)] at e2
  rw [getElem!_pos v.val.val _ (by omega)]
  simpa using e2

theorem clone_new {T : Type} (i : core.clone.Clone T) :
    alloc.vec.CloneVec.clone i (alloc.vec.Vec.new T) = ok (alloc.vec.Vec.new T) := by
  obtain ⟨v, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := i.clone) (s := (alloc.vec.Vec.new T).slice) (fun x hx => absurd (show x ∈ (alloc.vec.Vec.new T).val from hx) (by simp)))
  simp only [alloc.vec.CloneVec.clone, e, bind_tc_ok, ← h]

theorem matrices_spec (context : lock.Context) (rows : Usize) (a : Attempt) (v' : Fin P4)
    (ha : context.attempt.val = a.val) (hv : context.v.val = v'.val) (h : rows.val ≤ 64) :
    @lock.matrices C.X context rows ⦃ all => Filled all rows.val (sideBySide fun j =>
      C.O (.lockMatrix (dig context.batch) a (fixed 48 context.c_tilde.val) (lockTag j v'))) fun _ => 20 ⦄ := by
  unfold lock.matrices
  step as ⟨all, hall⟩
  · exact clone_new _
  unfold lock.matrices_loop0 graupel_fhe.lock.LOCK_KEYS
  refine index_loop _ (fun k (x : Polys) => Filled x rows.val (sideBySide fun j =>
    C.O (.lockMatrix (dig context.batch) a (fixed 48 context.c_tilde.val) (lockTag j v'))) fun _ => 4 * k) _ _ _ _ (by simp)
    ⟨by simp [hall], fun r hr => by simp [hall, hr]⟩ ?_ ?_
  · rintro k it it' x hk en h1
    have hk' : k.val < 5 := hk
    unfold lock.matrices_loop0.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    step with matrix_spec C context k rows a v' hk' ha hv h as ⟨values, hvalues⟩
    step with rows_spec x values rows _ _ hvalues h (by omega) h1 as ⟨y, hy⟩
    exact ⟨_, rfl, hy⟩
  · rintro it it' x en h1
    unfold lock.matrices_loop0.body
    simp only [en, bind_tc_ok]
    step*

theorem scales_spec : lock.scales ⦃ a => ∀ n : ℕ, n < 20 → a.val[n]!.val = 769 ^ (n / 4 % 4) ⦄ := by
  unfold lock.scales graupel_fhe.lock.LOCK_KEYS lock.COLUMNS
  step as ⟨n, hn⟩
  unfold lock.scales_loop
  refine spec_mono (fill_loop _ (fun i (x : U64) => x.val = 769 ^ (i / 4 % 4)) _ _ _ (by simp) (by scalar_tac) ?_ ?_)
    fun r hr i hi => hr.1 i (by simp) (by omega)
  · rintro i it it' x - hi en - -
    unfold lock.scales_loop.body lock.COLUMNS
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    step with powers_spec as ⟨w, hw⟩
    step as ⟨i0, hi0⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨x', hx'⟩
    have e1 := hw i1.val (by omega)
    rw [getElem!_pos w.val _ (by scalar_tac), ← hi2] at e1
    exact ⟨i2, by rw [e1, hi1, hi0], by rw [hx']⟩
  · rintro it it' x en
    unfold lock.scales_loop.body
    simp only [en, bind_tc_ok]
    step*
end Refine.Graupel.Matrices
