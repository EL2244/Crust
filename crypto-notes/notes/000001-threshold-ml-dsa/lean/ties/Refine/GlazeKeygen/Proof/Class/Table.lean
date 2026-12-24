import Refine.GlazeKeygen.Proof.Class.Base
/-! # The weights beta and W -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
namespace Cl

/-- The number of pairs (g, a) with g below s. -/
def off (idle s : ℕ) : ℕ := ∑ g ∈ Finset.Ico 1 s, min g (idle + 1)
theorem off_succ (idle s : ℕ) (h : 1 ≤ s) : off idle (s + 1) = off idle s + (s - (s - 1 - idle)) := by
  rw [off, Finset.sum_Ico_succ_top h, ← off]; omega
theorem off_mono (idle : ℕ) {s t : ℕ} (h : s ≤ t) : off idle s ≤ off idle t := Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right h)
theorem place_of : ∀ m ≤ 9, ∀ idle ≤ 8, ∀ s < m, ∀ a < m,
    ((List.range' 1 (m - 1)).flatMap fun s => ((range s).filter (s - 1 - idle ≤ ·)).map (s, ·)).idxOf (s, a) =
      if 1 ≤ s ∧ s - 1 - idle ≤ a ∧ a < s then off idle s + (a - (s - 1 - idle)) else off idle m := by
  decide +kernel
def cell (v : List (Vec I64)) (s a : ℕ) : ℤ := ((v[s]!).val[a]!).val
/-- v is a square of side m with the values f. -/
def Square (v : List (Vec I64)) (m : ℕ) (f : ℕ → ℕ → ℤ) : Prop := v.length = m ∧ ∀ s < m, (v[s]!).val.length = m ∧ ∀ a < m, cell v s a = f s a
theorem Square.congr {v m f g} (h : Square v m f) (e : ∀ s < m, ∀ a < m, f s a = g s a) : Square v m g :=
  ⟨h.1, fun s hs => ⟨(h.2 s hs).1, fun a ha => e s hs a ha ▸ (h.2 s hs).2 a ha⟩⟩
theorem Square.set {v m f} (h : Square v m f) {s a : ℕ} (hs : s < m) (ha : a < m) (y : I64) (w : Vec I64) (hw : w.val = (v[s]!).val.set a y) :
    Square (v.set s w) m fun s' a' => if s' = s ∧ a' = a then y.val else f s' a' := by
  refine ⟨by simp [h.1], fun s' hs' => ?_⟩
  unfold cell
  rw [Pingo.Sto.bang_set _ _ _ _ (h.1 ▸ hs)]
  by_cases e : s' = s
  · subst e
    rw [if_pos rfl, hw]
    refine ⟨by rw [List.length_set, (h.2 _ hs).1], fun a' ha' => ?_⟩
    rw [Pingo.Sto.bang_set _ _ _ _ ((h.2 _ hs).1 ▸ ha)]
    by_cases e : a' = a
    · simp [e]
    · rw [if_neg e]; exact ((h.2 _ hs).2 a' ha').trans (if_neg fun c => e c.2).symm
  · rw [if_neg e]
    exact ⟨(h.2 _ hs').1, fun a' ha' => ((h.2 _ hs').2 a' ha').trans (if_neg fun c => e c.1).symm⟩
theorem Square.get {v : List (Vec I64)} {m f} (h : Square v m f) {s a : ℕ} (hs : s < m) (ha : a < m) :
    ∃ (h1 : s < v.length) (h2 : a < v[s].val.length), v[s].val[a].val = f s a := by
  have h1 : s < v.length := h.1 ▸ hs
  have := h.2 s hs
  rw [getElem!_pos v s h1] at this
  refine ⟨h1, this.1 ▸ ha, ?_⟩
  rw [← this.2 a ha, cell, getElem!_pos v s h1, getElem!_pos _ a (this.1 ▸ ha)]
theorem zeros_spec {T} (c : core.clone.Clone T) (a : T) (n : Usize) (h : c.clone a = ok a) :
    alloc.vec.from_elem c a n ⦃ v => v.val = List.replicate n.val a ⦄ := by
  step as ⟨v, hv, _⟩; exact hv
theorem sat_sub (a b : Usize) : (core.num.Usize.saturating_sub a b).val = a.val - b.val :=
  (usize_mk_val _ (by have := a.hBounds; scalar_tac)).trans (by simp)
theorem min_spec (a b : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize a b ⦃ r => r.val = min a.val b.val ⦄ := by step*
theorem mul_in {a b A B : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B :=
  abs_mul a b ▸ mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
theorem fits64 {v : ℤ} (h : |v| ≤ 2 ^ 62) : I64.min ≤ v ∧ v ≤ I64.max := by
  have := abs_le.1 h
  simp only [I64.min, I64.max, I64.numBits, IScalarTy.numBits]; omega
theorem small_choose : ∀ n ≤ 8, ∀ k ≤ 8, n.choose k ≤ 70 := by decide

variable [pingo.Keys]
theorem row_loop (line : Vec I32) (m idle : ℕ) (hm : m ≤ 9) (hl : line.val.length = off idle m) (B : ℕ → ℕ → ℤ)
    (hB : ∀ s < m, ∀ a < m, B s a = if 1 ≤ s ∧ s - 1 - idle ≤ a ∧ a < s then (ints line.val).getD (off idle s + (a - (s - 1 - idle))) 0 else 0)
    (s lo next : Usize) (h1 : 1 ≤ s.val) (hs : s.val < m) (hlo : lo.val = s.val - 1 - idle) (hn : next.val = off idle s.val) (v : Vec (Vec I64))
    (hv : Square v.val m fun s' a => if s' < s.val then B s' a else 0) : class.Class.beta_loop0_loop0 ⟨lo, s⟩ line v next s ⦃ w n =>
      n.val = off idle (s.val + 1) ∧ Square w.val m fun s' a => if s' < s.val + 1 then B s' a else 0 ⦄ := by
  have o1 := off_succ idle s.val h1
  have o2 := off_mono idle (show s.val + 1 ≤ m by omega)
  unfold class.Class.beta_loop0_loop0
  refine index_loop _ (fun k (y : Vec (Vec I64) × Usize) => lo.val ≤ k ∧ y.2.val = off idle s.val + (k - lo.val) ∧
    Square y.1.val m fun s' a => if s' < s.val ∨ (s' = s.val ∧ a < k) then B s' a else 0) _ _ _ _ (by omega) ⟨le_rfl, by simpa using hn,
      hv.congr fun s' hs' a ha => ?_⟩ ?_ ?_
  · by_cases e : s' < s.val
    · simp [e]
    · rw [if_neg e]; split
      · rename_i c; obtain ⟨rfl, c⟩ := c.resolve_left e; rw [hB _ hs a ha, if_neg (by omega)]
      · rfl
  · rintro a it it' ⟨w, n⟩ ha e ⟨l, hn, q⟩
    dsimp only at hn q
    have : line.val.length ≤ Usize.max := by scalar_tac
    simp only [class.Class.beta_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨y, hy⟩
    step with Pingo.Sto.umut w s (q.1 ▸ hs) as ⟨r, back, hr, hb⟩
    step with Pingo.Sto.umut r a (by rw [hr, (q.2 _ hs).1]; omega) as ⟨_, back', _, hb'⟩
    step as ⟨n', hn'⟩
    refine ⟨_, rfl, by omega, by dsimp only; omega, ?_⟩
    dsimp only
    rw [hb]
    refine (q.set hs (show a.val < m by omega) _ _ (by rw [hb', hr])).congr fun s' hs' a' ha' => ?_
    by_cases c : s' = s.val ∧ a' = a.val
    · obtain ⟨rfl, rfl⟩ := c
      rw [if_pos ⟨rfl, rfl⟩, if_pos (.inr ⟨rfl, by omega⟩), hB _ hs' _ ha', if_pos ⟨h1, by omega, ha⟩, ← hlo, ← hn,
        List.getD_eq_getElem _ _ (by simp; omega)]
      have : (IScalar.cast .I64 y).val = y.val := by scalar_tac
      rw [this, hy]; simp [ints]
    · rw [if_neg c]; congr 1; apply propext; omega
  · rintro it it' ⟨w, n⟩ e ⟨l, hn, q⟩
    simp only [class.Class.beta_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, by dsimp only at hn ⊢; omega, q.congr fun s' hs' a ha => ?_⟩
    by_cases c : s' = s.val ∧ s.val ≤ a
    · obtain ⟨rfl, c⟩ := c
      rw [if_neg (by omega), if_pos (by omega), hB _ hs' _ ha, if_neg (by omega)]
    · congr 1; apply propext; omega
theorem omega_spec (v : Slice (Vec I64)) (m : ℕ) (hm : m ≤ 9) (B : ℕ → ℕ → ℤ) (hv : Square v.val m B) (hB : ∀ s < m, ∀ a < s, |B s a| < 2 ^ 31)
    (j : Usize) (hj : j.val < m) : class.omega v j ⦃ r => |r.val| ≤ 81 * 2 ^ 44 ∧
      r.val = ∑ s ∈ Finset.Ico 1 m, ∑ b ∈ Finset.range s, B s b * ((m - j.val - 1).choose b * j.val.choose (s - 1 - b) : ℕ) ⦄ := by
  have lm : (Slice.len v).val = m := by simpa using hv.1
  unfold class.omega class.omega_loop0
  generalize Slice.len v = M at lm
  refine index_loop _ (fun k (o : I64) => 1 ≤ k ∧ |o.val| ≤ 9 * k * 2 ^ 44 ∧
    o.val = ∑ s ∈ Finset.Ico 1 k, ∑ b ∈ Finset.range s, B s b * ((m - j.val - 1).choose b * j.val.choose (s - 1 - b) : ℕ)) _ _ _ _
    (by show 1 ≤ _; omega) ⟨le_rfl, by simp, by simp⟩ ?_ ?_
  · rintro s it it' o hs e ⟨h1, b0, q⟩
    simp only [class.omega_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    have hs : s.val < m := lm ▸ hs
    have inner : class.omega_loop0_loop0 ⟨0#usize, s⟩ v j M o s ⦃ r => |r.val| ≤ (9 * s.val + s.val) * 2 ^ 44 ∧
        r.val = o.val + ∑ b ∈ Finset.range s.val, B s.val b * ((m - j.val - 1).choose b * j.val.choose (s.val - 1 - b) : ℕ) ⦄ := by
      unfold class.omega_loop0_loop0
      refine index_loop _ (fun k (y : I64) => |y.val| ≤ (9 * s.val + k) * 2 ^ 44 ∧
        y.val = o.val + ∑ b ∈ Finset.range k, B s.val b * ((m - j.val - 1).choose b * j.val.choose (s.val - 1 - b) : ℕ)) _ _ _ _
        (by simp) ⟨by simpa using b0, by simp⟩ ?_ ?_
      · rintro a it it' y ha e ⟨b1, q⟩
        obtain ⟨g1, g2, g⟩ := hv.get hs (show a.val < m by omega)
        simp only [class.omega_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
        step as ⟨w, hw⟩
        subst hw
        step as ⟨z, hz⟩
        step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        step with choose_spec i2 a (by omega) (by omega) as ⟨i3, e3⟩
        step as ⟨i4, e4⟩
        step as ⟨i5, e5⟩
        step with choose_spec j i5 (by omega) (by omega) as ⟨i6, e6⟩
        have c3 : i3.val ≤ 70 := e3 ▸ small_choose _ (by omega) _ (by omega)
        have c6 : i6.val ≤ 70 := e6 ▸ small_choose _ (by omega) _ (by omega)
        have c7 : i3.val * i6.val ≤ 4900 := Nat.mul_le_mul c3 c6
        have big := usize_big
        have : i3.val * i6.val ≤ Usize.max := by omega
        step as ⟨i7, e7⟩
        have e8 : (UScalar.hcast .I64 i7).val = i7.val := by
          rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
        have bz : |z.val| < 2 ^ 31 := by rw [hz, g]; exact hB _ hs _ ha
        have bp : |z.val * (UScalar.hcast .I64 i7).val| ≤ 2 ^ 44 := by
          rw [abs_mul, e8, abs_of_nonneg (show (0 : ℤ) ≤ i7.val by positivity)]
          have : (i7.val : ℤ) ≤ 4900 := by exact_mod_cast e7 ▸ c7
          nlinarith [abs_nonneg z.val]
        have s8 : (s.val : ℤ) ≤ 8 := by omega
        have a8 : (a.val : ℤ) ≤ 8 := by omega
        have p1 := abs_le.1 bp
        have p2 := abs_le.1 b1
        have : I64.min ≤ z.val * (UScalar.hcast .I64 i7).val ∧ z.val * (UScalar.hcast .I64 i7).val ≤ I64.max := by
          simp only [I64.min, I64.max, I64.numBits, IScalarTy.numBits]; omega
        step as ⟨i9, e9⟩
        rw [← e9] at p1
        have : I64.min ≤ y.val + i9.val ∧ y.val + i9.val ≤ I64.max := by
          simp only [I64.min, I64.max, I64.numBits, IScalarTy.numBits]; omega
        step as ⟨y', ey⟩
        refine ⟨_, rfl, abs_le.2 (by push_cast; omega), ?_⟩
        rw [ey, q, Finset.sum_range_succ, e9, e8, e7, e3, e6, e2, e1, e5, e4, hz, g, lm, add_assoc]
      · rintro it it' y e q
        simp only [class.omega_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, q⟩
    step with inner as ⟨r, r1, r2⟩
    exact ⟨_, rfl, by omega, r1.trans (by push_cast; omega), by rw [r2, q, Finset.sum_Ico_succ_top h1]⟩
  · rintro it it' o e ⟨-, b0, q⟩
    simp only [class.omega_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, b0.trans ?_, lm ▸ q⟩
    have : (M.val : ℤ) ≤ 9 := by exact_mod_cast lm ▸ hm
    omega

variable {x c} (h : IsClass x c) (size : Usize) (hs : size.val ∈ c.sizes)
include h hs
theorem _root_.Refine.GlazeKeygen.IsClass.beta : x.beta size ⦃ v => Square v.val c.m (c.beta size.val) ⦄ := by
  have f := h.facts
  have s1 := f.sizes
  have s2 := f.listed.2.2.2.1 _ hs
  have m : c.m = c.N - c.T + 1 := rfl
  unfold class.Class.beta
  step with IsClass.m h as ⟨M, hM⟩
  step with IsClass.n h as ⟨n, hn⟩
  step as ⟨idle, hi⟩
  step with h.weights size hs as ⟨line, hl⟩
  have ll : line.val.length = off idle.val c.m := by rw [← ints_length, hl, f.tables.2 _ hs, off, hi, hn]
  have hB : ∀ s < c.m, ∀ a < c.m, c.beta size.val s a = if 1 ≤ s ∧ s - 1 - idle.val ≤ a ∧ a < s then
      (ints line.val).getD (off idle.val s + (a - (s - 1 - idle.val))) 0 else 0 := fun s h1 a h2 => by
    simp only [Class.beta]
    rw [← hl, ← hn, ← hi, place_of c.m (by omega) idle.val (by omega) s h1 a h2]
    split
    · rfl
    · exact List.getD_eq_default _ _ (by simp [ll])
  step with zeros_spec core.clone.CloneI64 0#i64 M rfl as ⟨z, hz⟩
  step with zeros_spec (core.clone.CloneallocvecVec core.clone.CloneI64) z M (clone_vec _ (fun _ => rfl) z) as ⟨v, hv⟩
  unfold class.Class.beta_loop0
  refine index_loop _ (fun k (y : Vec (Vec I64) × Usize) => 1 ≤ k ∧ y.2.val = off idle.val k ∧
    Square y.1.val c.m fun s a => if s < k then c.beta size.val s a else 0) _ _ _ _ (by show 1 ≤ _; omega) ⟨le_rfl, by simp [off], ?_⟩ ?_ ?_
  · refine ⟨by simp [hv, hM], fun s h1 => ?_⟩
    have e : v.val[s]! = z := by rw [hv, getElem!_pos _ s (by simp; omega), List.getElem_replicate]
    refine ⟨by simp [e, hz, hM], fun a h2 => ?_⟩
    rw [cell, e, hz, getElem!_pos _ a (by simp; omega), List.getElem_replicate]
    show (0 : ℤ) = if s < 1 then c.beta size.val s a else 0
    split
    · rw [hB s h1 a h2, if_neg (by omega)]
    · rfl
  · rintro s it it' ⟨w, next⟩ h1 e ⟨l, e1, q⟩
    simp only [class.Class.beta_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨i, ei⟩
    have lo : (core.num.Usize.saturating_sub i idle).val = s.val - 1 - idle.val := by rw [sat_sub, ei]
    step with row_loop line c.m idle.val (by omega) ll _ hB s _ next l (by omega) lo e1 w q as ⟨w', n', a1, a2⟩
    exact ⟨_, rfl, by omega, a1, a2⟩
  · rintro it it' ⟨w, next⟩ e ⟨-, -, q⟩
    simp only [class.Class.beta_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q.congr fun s h1 a _ => if_pos (by omega)⟩
theorem _root_.Refine.GlazeKeygen.IsClass.table : x.table size ⦃ t =>
    t.val.map (ints ·.val) = (range c.m).map fun a => (range (min a (c.N - size.val) + 1)).map (c.W size.val a) ⦄ := by
  have f := h.facts
  have s1 := f.sizes
  have s2 := f.listed.2.2.2.1 _ hs
  have m : c.m = c.N - c.T + 1 := rfl
  have hB := ((figures h.listed).2.2.2 _ hs).2.1
  have big := usize_big
  have D : (1 : ℤ) ≤ c.D ∧ (c.D : ℤ) ≤ 2520 := by exact_mod_cast And.intro s1.2.2.2.2.1 s1.2.2.2.2.2.1
  unfold class.Class.table
  step with IsClass.m h as ⟨M, hM⟩
  step with IsClass.n h as ⟨n, hn⟩
  step as ⟨idle, hi⟩
  step with IsClass.scale h as ⟨d, hd⟩
  step with IsClass.beta h size hs as ⟨v, hv⟩
  step as ⟨i1, e1⟩
  have upper : class.Class.table_loop0 ⟨0#usize, i1⟩ M idle d v (alloc.vec.Vec.with_capacity (Vec I64) M) ⦃ t =>
      t.val.map (ints ·.val) = (range i1.val).map fun a => (range (min a (c.N - size.val) + 1)).map (c.W size.val a) ⦄ := by
    unfold class.Class.table_loop0
    refine index_loop _ (fun k (t : Vec (Vec I64)) =>
      t.val.map (ints ·.val) = (range k).map fun a => (range (min a (c.N - size.val) + 1)).map (c.W size.val a)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro a it it' t ha e q
      have lt : t.val.length = a.val := by simpa using congrArg List.length q
      simp only [class.Class.table_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      step with min_spec a idle as ⟨i, ei⟩
      step as ⟨i2, e2⟩
      have row : class.Class.table_loop0_loop0 ⟨0#usize, i2⟩ d v a (alloc.vec.Vec.with_capacity I64 M) ⦃ r =>
          ints r.val = (range i2.val).map (c.W size.val a.val) ⦄ := by
        unfold class.Class.table_loop0_loop0
        refine index_loop _ (fun k (r : Vec I64) => ints r.val = (range k).map (c.W size.val a.val)) _ _ _ _ (by simp) (by simp [ints]) ?_ ?_
        · intro j it it' r hj e q
          have lr : r.val.length = j.val := by simpa using congrArg List.length q
          obtain ⟨g1, g2, g⟩ := hv.get (show a.val + 1 < c.m by omega) (show a.val - j.val < c.m by omega)
          have b := (hB _ (show a.val + 1 < c.m by omega) (a.val - j.val) (by omega)).le
          simp only [class.Class.table_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
          step as ⟨u, eu⟩
          step as ⟨a1, ea⟩
          step as ⟨w, hw⟩
          step as ⟨a2, eb⟩
          have ew : w = v.val[a.val + 1] := by simp only [hw, ea]
          subst ew
          step as ⟨z, hz⟩
          have ez : z.val = c.beta size.val (a.val + 1) (a.val - j.val) := by rw [← g]; simp only [hz, eb]
          have := fits64 ((mul_in (show |u.val| ≤ 2520 by rw [eu, hd]; exact abs_le.2 (by omega)) (ez ▸ b : |z.val| ≤ 2 ^ 31)).trans (by norm_num))
          step as ⟨y, ey⟩
          step as ⟨r', er⟩
          refine ⟨_, rfl, ?_⟩
          rw [List.range_succ, List.map_append, ← q, er]
          simp [ints, Class.W, if_pos (show a.val + 1 < c.m by omega), ey, eu, hd, ez]
        · intro it it' r e q
          simp only [class.Class.table_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
          exact (spec_ok _).2 ⟨_, rfl, q⟩
      step with row as ⟨r, hr⟩
      step as ⟨t', et⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.range_succ (n := a.val), List.map_append, ← q, et, List.map_append, List.map_singleton, List.map_singleton, hr, e2, ei, hi, hn]
    · intro it it' t e q
      simp only [class.Class.table_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, q⟩
  step with upper as ⟨t, ht⟩
  step as ⟨i2, e2⟩
  step with min_spec i2 idle as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  have last : class.Class.table_loop1 ⟨0#usize, i4⟩ M d v (alloc.vec.Vec.with_capacity I64 M) ⦃ r =>
      ints r.val = (range i4.val).map (c.W size.val (c.m - 1)) ⦄ := by
    unfold class.Class.table_loop1
    refine index_loop _ (fun k (r : Vec I64) => ints r.val = (range k).map (c.W size.val (c.m - 1))) _ _ _ _ (by simp) (by simp [ints]) ?_ ?_
    · intro j it it' r hj e q
      have lr : r.val.length = j.val := by simpa using congrArg List.length q
      simp only [class.Class.table_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      step as ⟨u, eu⟩
      have eh : (UScalar.hcast .I64 u).val = u.val := by
        rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
      have : (UScalar.hcast .I64 u).val ≠ 0 := by rw [eh]; omega
      have : ¬ (d.val = I64.min ∧ (UScalar.hcast .I64 u).val = -1) := by rw [eh]; omega
      step as ⟨p, ep⟩
      have ep : p.val = (c.D / (c.m - j.val) : ℕ) := by rw [ep, eh, hd, eu, hM]; rfl
      have bp : 0 ≤ p.val ∧ p.val ≤ 2520 := by
        rw [ep]; exact ⟨by positivity, by exact_mod_cast (Nat.div_le_self ..).trans s1.2.2.2.2.2.1⟩
      have w30 : class.WEIGHT.val = 30 := by simp [class.WEIGHT]
      step as ⟨g, eg⟩
      have eg : g.val = 2 ^ 30 * p.val := by
        rw [eg, w30, Int.shiftLeft_eq, mul_comm]; exact Int.bmod_eq_of_le (by simp [I64.size, I64.numBits]; omega) (by simp [I64.size, I64.numBits]; omega)
      step with omega_spec (alloc.vec.Vec.deref v) c.m (by omega) _ (by rw [deref_val]; exact hv) hB j (by omega) as ⟨o, bo, eo⟩
      have bd := mul_in (show |d.val| ≤ 2520 by rw [hd]; exact abs_le.2 (by omega)) bo
      have := fits64 (bd.trans (by norm_num))
      step as ⟨y, ey⟩
      have := fits64 (v := g.val - y.val) (by rw [← ey] at bd; have := abs_le.1 bd; exact abs_le.2 (by omega))
      step as ⟨z, ez⟩
      step as ⟨r', er⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.map_append, ← q, er, List.map_singleton, Class.W, if_neg (by omega), ← eo, ← ep, ← eg, ← hd, ← ey, ← ez]
      simp [ints]
    · intro it it' r e q
      simp only [class.Class.table_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, q⟩
  step with last as ⟨r, hr⟩
  have lt : t.val.length = i1.val := by simpa using congrArg List.length ht
  step as ⟨t', et⟩
  rw [et, show c.m = i1.val + 1 by omega, List.range_succ, List.map_append, List.map_append, ht, List.map_singleton, List.map_singleton, hr,
    e4, e3, e2, hi, hn, hM, e1, hM]
end Cl
end Refine.GlazeKeygen
