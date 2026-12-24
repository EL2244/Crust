import Refine.Pingo.Proof.Steering.Base
/-! # The first offset of least score -/
noncomputable section
namespace Refine.Pingo.St
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow Finset
open Common (Bytes Fq q)
open _root_.JointTest (Rules bestOffset largest offsetVec)
open Refine.Glaze.Steer (Has Upto u32 row_set rows_spec)
open Refine.Glaze.Play (key65 Cols)
open Refine.Glaze.Steering (phase coarse turn sign grid)
open Refine.Mldsa (Poly read_spec set_get)
open Refine.Glaze.Ans (get_set q_eq)
open Ch
open Refine.Glaze.Steer.Tab (Best coarse_range coarse_congr add16)
abbrev b8 (x : U8) : ℤ := x.val
/-- The cost of one place. -/
def cost (r u : ℤ) : ℤ := max (r - min (u % 256) (256 - u % 256)) 0 ^ 2
theorem cost_le {r : ℤ} (h0 : 0 ≤ r) (h : r ≤ 61) (u) : 0 ≤ cost r u ∧ cost r u ≤ 3721 := by
  unfold cost
  have : 0 ≤ max (r - min (u % 256) (256 - u % 256)) 0 ∧ max (r - min (u % 256) (256 - u % 256)) 0 ≤ 61 := by omega
  exact ⟨by positivity, by nlinarith⟩

theorem Nat.sum_range_mul_comm' (f : ℕ → ℤ) (n m : ℕ) : ∑ i ∈ range (n * m), f i = ∑ p ∈ range m, ∑ i ∈ range n, f (n * p + i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
theorem gaps (T : steer.Table) (a : Std.Array U8 256#usize) (b : Slice U8) (hb : b.val.length = 256) (part : Usize) (hp : part.val < 8) (x) :
    steer.Table.edges_loop0_loop0 ⟨0#usize, 32#usize⟩ T a b part x ⦃ y => y.1 = T ∧ ∀ i < 32,
      b8 y.2.val[i]! ^ 2 = cost T.near.val (b8 a.val[32 * part.val + i]! + b8 b.val[32 * part.val + i]!) ∧ b8 y.2.val[i]! ≤ T.near.val ⦄ := by
  unfold steer.Table.edges_loop0_loop0
  refine index_loop _ (fun n (y : Std.Array U8 32#usize) => ∀ i < n,
    b8 y.val[i]! ^ 2 = cost T.near.val (b8 a.val[32 * part.val + i]! + b8 b.val[32 * part.val + i]!) ∧ b8 y.val[i]! ≤ T.near.val) _ _ _ _ (by simp) nofun ?_ ?_
  · intro i it it' y hi e h
    have hi : i.val < 32 := hi
    obtain ⟨j, ej, hj⟩ := times 32#usize part (by simp; omega)
    obtain ⟨m, em, hm⟩ := plus j i (by simp at hj; omega)
    have hm : m.val = 32 * part.val + i.val := by rw [hm, hj]; rfl
    simp only [steer.Table.edges_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, ej, em, lift, rd a m (by simp; omega), rds b m (by omega), hm,
      core.num.U8.wrapping_neg]
    generalize hs0 : a.val[32 * part.val + i.val]! = s
    generalize hs : b.val[32 * part.val + i.val]! = t
    have u1 := core.num.U8.wrapping_add_val_eq s t
    generalize core.num.U8.wrapping_add s t = u at u1
    have u2 : (⟨-u.bv⟩ : U8).val = (256 - u.val) % 256 := by
      show (-u.bv).toNat = _
      rw [BitVec.toNat_neg]; simp only [UScalarTy.numBits, UScalar.bv_toNat]
    generalize (⟨-u.bv⟩ : U8) = v at u2
    step as ⟨w, ew⟩
    rw [upd (N := 32#usize) _ i _ hi, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun n hn => ?_⟩
    rw [set_get (N := 32#usize) _ _ _ _ hi]
    split_ifs with c
    · have z : (core.num.U8.saturating_sub T.near w).val = T.near.val - w.val := by 
        have := T.near.hBounds
        simp only [core.num.U8.saturating_sub, UScalar.saturating_sub, UScalarTy.numBits] at this ⊢
        show (BitVec.ofNat 8 _).toNat = _
        rw [BitVec.toNat_ofNat]; omega
      have ew : w.val = min u.val v.val := by rw [ew]; simp only [core.cmp.impls.OrdU8.min]; split <;> scalar_tac
      subst c
      rw [hs0, hs, cost, b8, z, ew]
      simp only [UScalar.size, UScalarTy.numBits] at u1
      refine ⟨?_, by omega⟩
      congr 1; simp only [b8]; omega
    · exact h n (by omega)
  · intro it it' y e h
    simp only [steer.Table.edges_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩

theorem squares (x : Std.Array U8 32#usize) (s : Std.Array U16 32#usize) (h : ∀ i < 32, (s.val[i]!).val + (x.val[i]!).val ^ 2 < 2 ^ 16) :
    steer.Table.edges_loop0_loop1 ⟨0#usize, 32#usize⟩ s x ⦃ y => ∀ i < 32, (y.val[i]!).val = (s.val[i]!).val + (x.val[i]!).val ^ 2 ⦄ := by
  unfold steer.Table.edges_loop0_loop1
  refine index_loop _ (fun n (y : Std.Array U16 32#usize) => ∀ i < 32, (y.val[i]!).val = (s.val[i]!).val + if i < n then (x.val[i]!).val ^ 2 else 0)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' y hi e g
    have hi : i.val < 32 := hi
    simp only [steer.Table.edges_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift, rd y i hi, rd x i hi]
    rw [upd (N := 32#usize) _ i _ hi, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun n hn => ?_⟩
    rw [set_get (N := 32#usize) _ _ _ _ hi]
    by_cases c : n = i.val
    · have g1 := g _ hi
      have h1 := h _ hi
      have c8 : (UScalar.cast .U16 x.val[i.val]!).val = (x.val[i.val]!).val := by scalar_tac
      rw [if_pos c, c, if_pos (by omega), core.num.U16.wrapping_add_val_eq, core.num.U16.wrapping_mul_val_eq, c8, g1, if_neg (by omega), ← pow_two]
      simp only [UScalar.size, UScalarTy.numBits]; omega
    · rw [if_neg c, g n hn]; congr 1; split_ifs <;> first | rfl | omega
  · intro it it' y e g
    simp only [steer.Table.edges_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun i hi => by rw [g i hi, if_pos (by simpa using hi)]⟩

theorem edges_spec (T : steer.Table) (hn : T.near.val ≤ 61) (a : Std.Array U8 256#usize) (b : Slice U8) (hb : 256 ≤ b.val.length) :
    steer.Table.edges T a b ⦃ r => (r.val : ℤ) = ∑ i ∈ range 256, cost T.near.val (b8 a.val[i]! + b8 b.val[i]!) ⦄ := by
  unfold steer.Table.edges
  step as ⟨b1, e1, l1⟩
  have g (i : ℕ) (hi : i < 256) : b1.val[i]! = b.val[i]! := by
    rw [e1, getElem!_pos _ _ (by simp; omega), getElem!_pos b.val _ (by omega)]; simp
  have l1 : b1.val.length = 256 := by simpa using l1
  generalize hf : (fun i : ℕ => cost T.near.val (b8 a.val[i]! + b8 b.val[i]!)) = f
  have fr (i : ℕ) : 0 ≤ f i ∧ f i ≤ 3721 := hf ▸ cost_le (by omega) (by omega) _
  have one : steer.Table.edges_loop0 ⟨0#usize, 8#usize⟩ T a b1 (Array.repeat 32#usize 0#u16) ⦃ s =>
      ∀ i < 32, ((s.val[i]!).val : ℤ) = ∑ p ∈ range 8, f (32 * p + i) ⦄ := by
    unfold steer.Table.edges_loop0
    refine index_loop _ (fun n (y : steer.Table × Std.Array U16 32#usize) => y.1 = T ∧ ∀ i < 32, ((y.2.val[i]!).val : ℤ) = ∑ p ∈ range n, f (32 * p + i))
      _ _ _ _ (by simp) ⟨rfl, fun i hi => by rw [Mldsa.repeat_get _ _ _ hi]; rfl⟩ ?_ ?_
    · rintro p it it' ⟨_, s⟩ hp e ⟨rfl, h⟩
      have hp : p.val < 8 := hp
      simp only [steer.Table.edges_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (gaps _ a b1 l1 p hp _) ?_
      rintro ⟨_, x⟩ ⟨rfl, hx⟩
      have sq (i : ℕ) (hi : i < 32) : (((x.val[i]!).val ^ 2 : ℕ) : ℤ) = f (32 * p.val + i) := by
        rw [← hf]; dsimp only; rw [← g _ (by omega), ← (hx i hi).1]; push_cast; rfl
      refine spec_bind (squares x s fun i hi => ?_) fun y hy => (spec_ok _).2 ⟨_, rfl, rfl, fun i hi => ?_⟩
      · have := (Glaze.Steer.Tab.sum_range_le p.val fun j => fr (32 * j + i)).2
        have := fr (32 * p.val + i)
        have := h i hi; have := sq i hi
        dsimp only at *; omega
      · dsimp only; rw [hy i hi, sum_range_succ, ← h i hi, ← sq i hi]; push_cast; rfl
    · rintro it it' ⟨_, s⟩ e ⟨-, h⟩
      simp only [steer.Table.edges_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind one fun s hs => ?_
  unfold steer.Table.edges_loop1
  refine index_loop _ (fun n (y : U32) => (y.val : ℤ) = ∑ i ∈ range n, ((s.val[i]!).val : ℤ) ∧ y.val ≤ n * 2 ^ 16) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2⟩
    have hi : i.val < 32 := hi
    simp only [steer.Table.edges_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift, rd s i hi]
    have c : (UScalar.cast .U32 s.val[i.val]!).val = (s.val[i.val]!).val := by scalar_tac
    have := (s.val[i.val]!).hBounds
    have w := core.num.U32.wrapping_add_val_eq y (UScalar.cast .U32 s.val[i.val]!)
    simp only [UScalar.size, UScalarTy.numBits, c] at w this
    exact (spec_ok _).2 ⟨_, rfl, by rw [sum_range_succ, ← h1]; omega, by omega⟩
  · rintro it it' y e ⟨h, -⟩
    simp only [steer.Table.edges_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h, show (32#usize).val = 32 from rfl, sum_congr rfl fun i hi => hs i (mem_range.1 hi), sum_comm, show 256 = 32 * 8 from rfl, Nat.sum_range_mul_comm']

variable {T : steer.Table} {k : Pub} {dev : ℕ} {t0 : List Fips204.R} (W : ℕ → ℕ → ℤ)
/-- The coarse place of the image under X^b, and the score of a row. -/
def spot (k : Pub) (b r i : ℕ) : ℤ := coarse (phase (W r i) + turn (fun j => phase (col k 1 r j)) b i + 2048)
def rowScore (k : Pub) (dev b e r : ℕ) : ℤ :=
  ∑ i ∈ range 256, cost (reach dev) (spot W k b r i + coarse (sign e * turn (fun j => phase (col k 0 r j)) (e % 256) i))
theorem reach_eq : Glaze.Steering.reach (key65 dev (col k) t0) = reach dev := by
  have e : ((dev : ℤ) ^ 2 + ((49 : ℕ) : ℤ) * 2 ^ 26 / 12).toNat = dev ^ 2 + 49 * 2 ^ 26 / 12 := Int.toNat_natCast (dev ^ 2 + 49 * 2 ^ 26 / 12)
  rw [Glaze.Steering.reach, show (key65 dev (col k) t0).P.tau = 49 from rfl, e, reach]
  norm_cast
theorem score_eq (b e : ℕ) : Glaze.Steering.offsetScore (key65 dev (col k) t0) W (b, e) = ∑ r ∈ range 6, rowScore W k dev b e r := by
  rw [Glaze.Steering.offsetScore, reach_eq]; rfl
theorem row_le (h : TableIs T k dev) (b e r) : 0 ≤ rowScore W k dev b e r ∧ rowScore W k dev b e r ≤ 256 * 3721 :=
  Glaze.Steer.Tab.sum_range_le 256 fun _ => cost_le (by omega) (by have := h.near.2; omega) _
theorem ext_first (f : ℕ → ℤ) (e i : ℕ) (he : e < 512) (hi : i < 256) : -Ch.ext f (512 - e + i) = sign e * turn f (e % 256) i := by
  unfold Ch.ext sign turn
  split_ifs <;> first | (exfalso; omega) | (simp only [neg_neg, one_mul, neg_mul, neg_inj]; exact congrArg f (by omega))
theorem ext_second (f : ℕ → ℤ) (b i : ℕ) (hb : b < 8) (hi : i < 256) : Ch.ext f (256 - b + i) = turn f b i := by
  unfold Ch.ext turn
  split_ifs <;> first | (exfalso; omega) | exact congrArg f (by omega) | exact congrArg (-f ·) (by omega)
abbrev Spots := Std.Array (Std.Array U8 256#usize) 6#usize

theorem score_spec (h : TableIs T k dev) (best : U32) (c : Spots) (b : ℕ) (hc : Has b8 c.val 6 (spot W k b)) (e : Usize) (he : e.val < 512) :
    steer.Table.best_offset_loop1_loop1_loop0 T best c e 0#u32 0#usize ⦃ y => y.1 = T ∧
      (y.2.val < best.val ↔ ∑ r ∈ range 6, rowScore W k dev b e.val r < best.val) ∧
      (y.2.val < best.val → (y.2.val : ℤ) = ∑ r ∈ range 6, rowScore W k dev b e.val r) ⦄ := by
  unfold steer.Table.best_offset_loop1_loop1_loop0
  refine loop.spec_decr_nat (fun y => 6 - y.2.val) (fun y => y.2.val ≤ 6 ∧ (y.1.val : ℤ) = ∑ r ∈ range y.2.val, rowScore W k dev b e.val r) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro ⟨s, r⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  have part := Glaze.Steer.Tab.sum_range_le r.val (row_le W h b e.val)
  simp only [steer.Table.best_offset_loop1_loop1_loop0.body, K_eq, bind_tc_ok]
  split
  · rename_i d
    have d : r.val < 6 := d
    split
    · obtain ⟨j, ej, hj⟩ := minus 512#usize e (by simp; omega)
      have hj : j.val = 512 - e.val := hj
      simp only [rd c r d, rdv T.first r (by have := h.lens.1; simp at this; omega), ej, bind_tc_ok]
      have la : ((T.first.val[r.val]!).val).length = 768 := (T.first.val[r.val]!).property
      step as ⟨sl, es, ls⟩
      have es : sl.val = (T.first.val[r.val]!).val.drop j.val := by simpa using es
      step with edges_spec T (h.near.1 ▸ h.near.2) _ sl (by rw [es, List.length_drop]; omega) as ⟨x, ex⟩
      have ex : (x.val : ℤ) = rowScore W k dev b e.val r.val := by
        rw [ex, rowScore, h.near.1]
        refine sum_congr rfl fun i hi => ?_
        have hi := mem_range.1 hi
        rw [hc.2 _ d i hi, es, getElem!_pos _ i (by rw [List.length_drop]; omega), List.getElem_drop, ← getElem!_pos _ _ (by omega), b8,
          h.first _ d _ (by omega), hj, ext_first _ _ _ he hi]
      have := row_le W h b e.val r.val
      step as ⟨s', es'⟩
      step as ⟨r', er'⟩
      exact ⟨by omega, by rw [er', sum_range_succ, ← h2, ← ex, es']; push_cast; rfl, by omega⟩
    · rename_i g
      have g : ¬ s.val < best.val := g
      have : ∑ r ∈ range r.val, rowScore W k dev b e.val r ≤ ∑ r ∈ range 6, rowScore W k dev b e.val r :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h1) fun _ _ _ => (row_le W h _ _ _).1
      exact (spec_ok _).2 ⟨rfl, by dsimp only; omega, fun z => absurd z g⟩
  · rename_i d
    have d : ¬ r.val < 6 := d
    rw [show r.val = 6 by omega] at h2
    exact (spec_ok _).2 ⟨rfl, by dsimp only; omega, fun _ => h2⟩

/-- o is the first offset of least score m among l. -/
def Least (f : ℕ × ℕ → ℤ) (l : List (ℕ × ℕ)) (m : ℤ) (o : ℕ × ℕ) : Prop :=
  o = (l.argmin f).getD (0, 0) ∧ m = (l.argmin f).elim (2 ^ 32 - 1) f
theorem scan_spec (h : TableIs T k dev) (c : Spots) (b : Usize) (hc : Has b8 c.val 6 (spot W k b.val)) (f : ℕ × ℕ → ℤ)
    (hf : ∀ e, f (b.val, e) = ∑ r ∈ range 6, rowScore W k dev b.val e r) (m : U32) (i j : Usize) (h0 : Least f (grid b.val 512) m.val (i.val, j.val)) :
    steer.Table.best_offset_loop1_loop1 ⟨0#usize, 512#usize⟩ T m i j c b ⦃ y => y.1 = T ∧
      Least f (grid (b.val + 1) 512) y.2.1.val (y.2.2.1.val, y.2.2.2.val) ⦄ := by
  unfold steer.Table.best_offset_loop1_loop1
  refine index_loop _ (fun e (s : steer.Table × U32 × Usize × Usize) => s.1 = T ∧
    Least f (grid b.val 512 ++ (List.range e).map (b.val, ·)) s.2.1.val (s.2.2.1.val, s.2.2.2.val)) _ _ _ _ (by simp) ⟨rfl, by simpa using h0⟩ ?_ ?_
  · rintro e it it' ⟨_, s, i, j⟩ he e' ⟨rfl, a1, a2⟩
    dsimp only at a1 a2
    simp only [steer.Table.best_offset_loop1_loop1.body, e', bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (score_spec W h s c b.val hc e he) ?_
    rintro ⟨_, r⟩ ⟨rfl, r1, r2⟩
    dsimp only at r1 r2
    have top := (Glaze.Steer.Tab.sum_range_le 6 (row_le W h b.val e.val)).2
    rw [← hf] at r1 r2 top
    rw [List.range_succ, List.map_append, ← List.append_assoc]
    generalize grid b.val 512 ++ (List.range e.val).map (b.val, ·) = l at a1 a2
    have step : (l ++ [e.val].map (b.val, ·)).argmin f = if f (b.val, e.val) < s.val then some (b.val, e.val) else l.argmin f := by
      rw [List.map_singleton, List.argmin_concat, a2]
      cases l.argmin f with
      | none => exact (if_pos (top.trans_lt (show ((6 : ℕ) : ℤ) * (256 * 3721) < 2 ^ 32 - 1 by decide))).symm
      | some o => rfl
    simp only [uncurry_apply_pair]
    split <;> rename_i d
    · exact (spec_ok _).2 ⟨_, rfl, rfl, by rw [Least, step, if_pos (r1.1 d)]; exact ⟨rfl, r2 d⟩⟩
    · exact (spec_ok _).2 ⟨_, rfl, rfl, by rw [Least, step, if_neg (mt r1.2 d)]; exact ⟨a1, a2⟩⟩
  · rintro it it' ⟨_, s, i, j⟩ e' ⟨rfl, a⟩
    simp only [steer.Table.best_offset_loop1_loop1.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rw [Glaze.Steer.Tab.grid_succ]; exact a⟩

/-- Two loops that fill six rows of 256 words with f. -/
theorem fill_row {ty β : Type} [Inhabited ty] (val : ty → ℤ) (f : ℕ → ℤ) (r : Usize) (hr : r.val < 6) (v : Std.Array (Std.Array ty 256#usize) 6#usize)
    (body : Span × _ → Result (ControlFlow (Span × _) β)) (out : _ → β)
    (hs : ∀ (i : Usize) it it' (u : Std.Array (Std.Array ty 256#usize) 6#usize), i.val < 256 → nextOf it = ok (some i, it') →
      body (it, u) ⦃ y => ∃ (u' : Std.Array _ 6#usize) (x : ty), y = cont (it', u') ∧ u'.val = poked u.val r.val i x ∧ val x = f i.val ⦄)
    (hd : ∀ it it' u, nextOf it = ok (none, it') → body (it, u) = ok (done (out u))) (F : ℕ → ℕ → ℤ) (hF : F r.val = f) (hv : Upto val 6 F r.val v.val) :
    loop body (⟨0#usize, 256#usize⟩, v) ⦃ y => ∃ u, y = out u ∧ Upto val 6 F (r.val + 1) u.val ⦄ := by
  refine index_loop _ (fun n (u : Std.Array _ 6#usize) => Upto val 6 F r.val u.val ∧ ∀ i < n, val (u.val[r.val]!).val[i]! = f i) _ _ _ _ (by simp) ⟨hv, nofun⟩ ?_ ?_
  · rintro i it it' u hi e ⟨a1, a2⟩
    refine spec_mono (hs i it it' u hi e) ?_
    rintro _ ⟨u', x, rfl, eu, ex⟩
    have g := poked_get u.val (r := r.val) (i := i) x (by rw [a1.1]; exact hr) hi
    refine ⟨_, rfl, ⟨u'.property, fun r' hr' j hj => ?_⟩, fun j hj => ?_⟩
    · rw [eu, g, if_neg (by omega)]; exact a1.2 r' hr' j hj
    · rw [eu, g]
      by_cases c : j = i.val
      · rw [if_pos ⟨rfl, c⟩, ex, c]
      · rw [if_neg (fun h => c h.2)]; exact a2 j (by omega)
  · rintro it it' u e ⟨a1, a2⟩
    rw [hd it it' u e]
    refine (spec_ok _).2 ⟨_, rfl, u, rfl, a1.1, fun r' hr' j hj => ?_⟩
    by_cases c : r' = r.val
    · rw [c, hF]; exact a2 j hj
    · exact a1.2 r' (by omega) j hj

abbrev b16 (x : U16) : ℤ := x.val
theorem best_spec (h : TableIs T k dev) (w : Slice Poly) (hw : Has u32 w.val 6 W) :
    steer.Table.best_offset T w ⦃ b e => (b.val, e.val) = Glaze.Steering.best (key65 dev (col k) t0) W ⦄ := by
  unfold steer.Table.best_offset
  simp only [K_eq, bind_tc_ok]
  have one : ∀ v, steer.Table.best_offset_loop0 ⟨0#usize, 6#usize⟩ w v ⦃ u => Has b16 u.val 6 fun r i => (phase (W r i) + 2048) % 2 ^ 16 ⦄ := fun v => by
    unfold steer.Table.best_offset_loop0
    refine index_loop _ (fun r (u : Std.Array _ 6#usize) => Upto b16 6 (fun r i => (phase (W r i) + 2048) % 2 ^ 16) r u.val) _ _ _ _ (by simp) ⟨v.property, nofun⟩ ?_ ?_
    · intro r it it' u hr e a
      simp only [steer.Table.best_offset_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (fill_row b16 _ r hr u _ id ?_ ?_ _ rfl a) ?_
      · intro i it it' u hi e
        obtain ⟨back, x, y⟩ := poke_arr u r hr
        simp only [steer.Table.best_offset_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, rds w r (by rw [hw.1]; exact hr), lift]
        rw [rd (N := 256#usize) _ i hi, bind_tc_ok]
        step with phase_spec as ⟨p, hp⟩
        rw [x, bind_tc_ok, uncurry_apply_pair, upd (N := 256#usize) _ i _ hi, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, _, rfl, y _ _, by rw [b16, add16, hp, ← hw.2 _ hr _ hi]; rfl⟩
      · intro it it' u e; simp only [steer.Table.best_offset_loop0_loop0.body, e, bind_tc_ok, id]; rfl
      · rintro _ ⟨u, rfl, g⟩; exact (spec_ok _).2 ⟨_, rfl, g⟩
    · intro it it' u e a
      simp only [steer.Table.best_offset_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a⟩
  refine spec_bind (one _) fun ph hp => ?_
  have two (b : Usize) (hb : b.val < 8) (v) : steer.Table.best_offset_loop1_loop0 ⟨0#usize, 6#usize⟩ T ph v b ⦃ y => y.1 = T ∧ Has b8 y.2.val 6 (spot W k b.val) ⦄ := by
    unfold steer.Table.best_offset_loop1_loop0
    refine index_loop _ (fun r (u : steer.Table × Spots) => u.1 = T ∧ Upto b8 6 (spot W k b.val) r u.2.val) _ _ _ _ (by simp) ⟨rfl, v.property, nofun⟩ ?_ ?_
    · rintro r it it' ⟨T', u⟩ hr e ⟨eT, a⟩
      obtain rfl : T = T' := eT.symm
      simp only [steer.Table.best_offset_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (fill_row b8 _ r hr u _ (fun u => (T, u)) ?_ ?_ _ rfl a) ?_
      · intro i it it' u hi e
        obtain ⟨back, x, y⟩ := poke_arr u r hr
        obtain ⟨j, ej, hj⟩ := minus 256#usize b (by simp; omega)
        have hj : j.val = 256 - b.val := hj
        obtain ⟨m, em, hm⟩ := plus j i (by omega)
        simp only [steer.Table.best_offset_loop1_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, rd ph r hr, lift, ej, em,
          rdv T.second r (by have := h.lens.2; have hr : r.val < 6 := hr; simp at this; omega)]
        rw [rd (N := 256#usize) _ i hi, bind_tc_ok, rd (N := 512#usize) _ m (by simp; omega), bind_tc_ok]
        step with coarse_word as ⟨p, hq⟩
        rw [x, bind_tc_ok, uncurry_apply_pair, upd (N := 256#usize) _ i _ hi, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, _, rfl, y _ _, ?_⟩
        rw [b8, hq, add16, show ((ph.val[r.val]!).val[i.val]!.val : ℤ) = _ from hp.2 _ hr _ hi, h.second _ hr _ (by omega), hm, hj, ext_second _ _ _ hb hi]
        exact coarse_congr (by dsimp only; omega)
      · intro it it' u e; simp only [steer.Table.best_offset_loop1_loop0_loop0.body, e, bind_tc_ok]; rfl
      · rintro _ ⟨u, rfl, g⟩; exact (spec_ok _).2 ⟨_, rfl, rfl, g⟩
    · rintro it it' ⟨_, u⟩ e ⟨rfl, a⟩
      simp only [steer.Table.best_offset_loop1_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, a⟩
  unfold steer.Table.best_offset_loop1
  refine index_loop _ (fun b (s : steer.Table × U32 × Usize × Usize × Spots) => s.1 = T ∧
    Least (Glaze.Steering.offsetScore (key65 dev (col k) t0) W) (grid b 512) s.2.1.val (s.2.2.1.val, s.2.2.2.1.val)) _ _ _ _ (by simp) ⟨rfl, rfl, rfl⟩ ?_ ?_
  · rintro b it it' ⟨_, m, i, j, c⟩ hb e ⟨rfl, a⟩
    simp only [steer.Table.best_offset_loop1.body, e, K_eq, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (two b hb c) ?_
    rintro ⟨_, c'⟩ ⟨rfl, hc⟩
    refine spec_bind (scan_spec W h c' b hc _ (score_eq W b.val) m i j a) ?_
    rintro ⟨_, m', i', j'⟩ ⟨rfl, g⟩
    exact (spec_ok _).2 ⟨_, rfl, rfl, g⟩
  · rintro it it' ⟨_, m, i, j, c⟩ e ⟨-, a⟩
    simp only [steer.Table.best_offset_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a.1⟩

end Refine.Pingo.St
