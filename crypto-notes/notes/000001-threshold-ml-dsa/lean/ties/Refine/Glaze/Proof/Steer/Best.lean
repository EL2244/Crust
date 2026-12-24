import Refine.Glaze.Proof.Steer.Centre
import Refine.Glaze.Proof.Steer.Offset
import Refine.Glaze.Proof.Steer.Image
/-! # The best offset of SteerC -/
noncomputable section
namespace Refine.Glaze.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow Finset Steering
open Common (Bytes Fq q modpm)
open Fips204 (R Rq)
open Mldsa (par rq Red Poly)
open Ans (q_eq)
open Comb (vec_read)
open Tab

theorem turned_spec (a : Ints) (f : ℕ → ℤ) (e i : Usize) (he : e.val < 256) (hi : i.val < 256)
    (ha : ∀ j < 256, (a.val[j]!).val = f j ∧ |f j| ≤ 2 ^ 31) : steer.turned a e i ⦃ y => y.val = turn f e.val i.val ∧ |y.val| ≤ 2 ^ 31 ⦄ := by
  unfold steer.turned turn
  split
  · rename_i c
    have c : e.val ≤ i.val := c
    step as ⟨j, ej⟩
    step with Mldsa.read_spec a j (by show _ < 256; omega) as ⟨y, ey⟩
    rw [if_pos c, ey, (ha _ (by omega)).1, ej]; exact ⟨rfl, (ha _ (by omega)).2⟩
  · rename_i c
    have c : ¬ e.val ≤ i.val := c
    step as ⟨j0, e0⟩
    step as ⟨j, ej⟩
    step with Mldsa.read_spec a j (by show _ < 256; omega) as ⟨y, ey⟩
    obtain ⟨b1, b2⟩ := ha j.val (by omega)
    rw [← ey] at b1
    rw [← b1, abs_le] at b2
    step as ⟨z, ez⟩
    rw [if_neg c, ez, b1, ej, e0]; exact ⟨rfl, by rw [← e0, ← ej, ← b1, abs_le]; omega⟩
theorem low32 (x : I64) (h : 0 ≤ x.val ∧ x.val < q) : u32 (IScalar.hcast .U32 x) = x.val := by
  rw [q_eq] at h
  rw [u32, IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
theorem mod_range (x : ℤ) : 0 ≤ x % q ∧ x % q < q := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

variable {T : steer.Table} {S : Steering.Key} {F : File} (W : ℕ → ℕ → ℤ)
theorem held_one (k : ℕ) : (held S).col 1 k = S.col 1 k := by unfold held; cases S.file <;> rfl
theorem held_zero (h : S.file = some F) (k : ℕ) : (held S).col 0 k = product (S.col 0 k) F.v0 := by simp only [held, h, if_true]
theorem col_one (h : TableIs T (held S)) {k} (hk : k < S.P.k) :
    ∀ j < 256, (((T.cols.val[1]!).val[k]!).val[j]!).val = S.col 1 k j ∧ |S.col 1 k j| ≤ 2 ^ 31 := fun j hj => by
  have := h.cols 1 (by decide) k hk j hj
  rw [held_one, q_eq] at this
  exact ⟨this.1, by rw [abs_le]; omega⟩
variable (S F) in
/-- W + A_0 y_b, and c1 of line 3. -/
def base (b k i : ℕ) : ℤ := (W k i + product (S.col 0 k) (centring S W F b) i) % q
variable (S F) in
def sec (b k i : ℕ) : ℤ := coarse (phase ((base S F W b k i + turn (S.col 1 k) b i) % q) + 2048)
theorem score_centred (h : S.file = some F) (b e : ℕ) : centredScore S W F (b, e) = total (held S) (sec S F W b) e := by
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  simp only [sec, base, first, held_zero h, Tab.cost, Int.emod_add_emod, add_right_comm (W k i) (turn _ _ _)]
  rfl

theorem rows_centred (h : TableIs T (held S)) (w : Slice Poly) (hw : Has u32 w.val S.P.k W) (hW : ∀ k i, W k i < q) (b : Usize)
    (hb : b.val < 8) (c : Vec (Std.Array U8 256#usize)) (hc : c.val.length = S.P.k) (m : Vec Poly)
    (hm : Has u32 m.val S.P.k fun k => product (S.col 0 k) (centring S W F b.val)) :
    steer.Table.best_centred_loop0_loop1 ⟨0#usize, w.len⟩ T w c b m ⦃ T' c' m' =>
      T' = T ∧ Has u8 c'.val S.P.k (sec S F W b.val) ∧ Has u32 m'.val S.P.k (base S F W b.val) ⦄ := by
  have hQ := Q_val
  have hn : w.len.val = S.P.k := by simpa using hw.1
  unfold steer.Table.best_centred_loop0_loop1
  refine index_loop _ (fun n (s : steer.Table × Vec (Std.Array U8 256#usize) × Vec Poly) => s.1 = T ∧
    Upto u8 S.P.k (sec S F W b.val) n s.2.1.val ∧ Has u32 s.2.2.val S.P.k fun k =>
      if k < n then base S F W b.val k else product (S.col 0 k) (centring S W F b.val)) _ _ _ _ (by simp) ⟨rfl, ⟨hc, nofun⟩, hm⟩ ?_ ?_
  · rintro k it it' ⟨T', c, m⟩ hk e ⟨eT, a1, a2⟩
    obtain rfl : T = T' := eT.symm
    dsimp only at a1 a2
    have hk : k.val < S.P.k := hn ▸ hk
    have lm : k.val < m.val.length := a2.1 ▸ hk
    simp only [steer.Table.best_centred_loop0_loop1.body, e, bind_tc_ok]
    step as ⟨a, back, ea, eb⟩
    step with slice_get w k (hw.1 ▸ hk) as ⟨x, ex⟩
    have av (i) (hi : i < 256) : u32 a.val[i]! = product (S.col 0 k.val) (centring S W F b.val) i := by
      have := a2.2 _ hk i hi
      dsimp only at this
      rwa [if_neg (lt_irrefl _), getElem!_pos m.val _ lm, ← ea] at this
    have xv (i) (hi : i < 256) : u32 x.val[i]! = W k.val i := by rw [ex]; exact hw.2 _ hk i hi
    step with Mldsa.add_assign_spec a x
      (fun i hi => by have := av i hi; have := times_range (S.col 0 k.val) (centring S W F b.val) i; simp only [u32] at *; omega)
      (fun i hi => by have := xv i hi; have := hW k.val i; simp only [u32] at *; omega) as ⟨y, y1, y2⟩
    have yv (i) (hi : i < 256) : u32 y.val[i]! = base S F W b.val k.val i := by
      have := congrArg (fun v : Rq => v[i]) y2
      simp only [rq, Vector.getElem_zipWith, Vector.getElem_ofFn] at this
      rw [base, ← av i hi, ← xv i hi, ← Int.emod_eq_of_lt (show 0 ≤ u32 y.val[i]! by positivity) (show u32 y.val[i]! < q from Int.ofNat_lt.2 (y1 i hi))]
      refine (ZMod.intCast_eq_intCast_iff' _ _ q).1 ?_
      push_cast
      rw [add_comm]; exact this
    have g (j : ℕ) : (back y).val[j]! = if j = k.val then y else m.val[j]! := by
      rw [eb, alloc.vec.Vec.set_val_eq, Ans.get_set _ _ _ _ lm]
    refine spec_bind (row_loop u8 (sec S F W b.val k.val) k.val c _ (fun u => (T, u)) (a1.1 ▸ hk) ?_ ?_) ?_
    · intro i it it' u hu hi e
      simp only [steer.Table.best_centred_loop0_loop1_loop0.body, e, bind_tc_ok, lift]
      step with vec_read (back y) k (by rw [eb]; simpa using lm) as ⟨r, er⟩
      rw [g, if_pos rfl] at er
      step with Mldsa.read_spec r i hi as ⟨z, ez⟩
      have zv : (UScalar.hcast IScalarTy.I64 z).val = base S F W b.val k.val i.val := by rw [widen32, ez, er]; exact yv _ hi
      have zr := mod_range (W k.val i.val + product (S.col 0 k.val) (centring S W F b.val) i.val)
      rw [← base, ← zv, q_eq] at zr
      step with Mldsa.read_spec T.cols 1#usize (by decide) as ⟨v, ev⟩
      step with vec_read v k (by rw [ev]; exact (h.lens.2.2.2 1 (by decide)).symm ▸ hk) as ⟨a1, e1⟩
      step with turned_spec a1 _ b i (by omega) hi (by rw [e1, ev]; exact col_one h hk) as ⟨t, t1, t2⟩
      rw [abs_le] at t2
      step as ⟨s, es⟩
      step with rem_euclid_spec s params.Q (by rw [hQ]; decide) as ⟨p, ep⟩
      rw [show params.Q.val = (q : ℤ) from hQ, es, zv, t1] at ep
      step with phase_spec p (ep ▸ (mod_range _).1) (ep ▸ (mod_range _).2) as ⟨ph, eph⟩
      step with coarse_word as ⟨o, eo⟩
      step as ⟨a2, back2, e2, eb2⟩
      step as ⟨a3, e3⟩
      refine ⟨_, o, rfl, by rw [eb2, e3, e2, alloc.vec.Vec.set_val_eq], ?_⟩
      rw [u8, eo, sec]
      refine coarse_congr ?_
      rw [add16, eph, ep]
      simp only [show ((2048#u16 : U16).val : ℤ) = 2048 from rfl]
      omega
    · intro it it' u e; simp only [steer.Table.best_centred_loop0_loop1_loop0.body, e, bind_tc_ok]; rfl
    · rintro _ ⟨u, rfl, b1, b2, b3⟩
      refine (spec_ok _).2 ⟨_, rfl, rfl, a1.next b1 b2 b3, by rw [eb]; simpa using a2.1, fun j hj i hi => ?_⟩
      dsimp only
      rw [g]
      split
      · rename_i d; rw [d, if_pos (Nat.lt_succ_self _)]; exact yv i hi
      · rw [a2.2 j hj i hi]; exact congrFun (if_congr (by omega) rfl rfl) i
  · rintro it it' ⟨T', c, m⟩ e ⟨eT, a1, a2⟩
    simp only [steer.Table.best_centred_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, eT, hn ▸ a1, a2.1, fun j hj i hi => (a2.2 j hj i hi).trans (congrFun (if_pos (hn ▸ hj)) i)⟩

theorem best_centred_spec (h : TableIs T (held S)) (hS : S.file = some F) {f} (hf : FileIs f F) (first : Slice Poly)
    (h1 : FirstIs first.val S.P.k (S.col 0)) (w : Slice Poly) (hw : Has u32 w.val S.P.k W) (hW : ∀ k i, W k i < q) :
    steer.Table.best_centred T f first w ⦃ b e v u =>
      (b.val, e.val) = (placed S W).1 ∧ Has i64 v.val S.P.k (placed S W).2.1 ∧ some (ip u) = (placed S W).2.2 ⦄ := by
  have hQ := Q_val
  have k6 : 6 ≤ S.P.k := h.k.1
  simp only [placed, hS]
  unfold steer.Table.best_centred
  step with costs_spec h as ⟨t, ht⟩
  step with alloc.slice.Slice.to_vec_spec _ w (fun x _ => clone_array core.clone.CloneU32 (fun _ => rfl) x) as ⟨b0, _⟩
  step with rows_spec core.clone.CloneU8 (fun _ => rfl) 0#u8 w.len as ⟨c, lc, _⟩
  have hn : w.len.val = S.P.k := by simpa using hw.1
  refine spec_bind (?_ : WP.spec _ fun s : steer.Table × Usize × Usize × Std.Array I32 256#usize × Vec Poly => s.1 = T ∧
    (s.2.1.val, s.2.2.1.val) = ((grid 8 512).argmin (centredScore S W F)).getD (0, 0) ∧
    (∀ p < 256, (s.2.2.2.1.val[p]!).val = centring S W F s.2.1.val p) ∧ Has u32 s.2.2.2.2.val S.P.k (base S F W s.2.1.val)) ?_
  · unfold steer.Table.best_centred_loop0
    refine index_loop _ (fun n (s : steer.Table × U64 × Usize × Usize × Std.Array I32 256#usize × Vec Poly × Vec (Std.Array U8 256#usize)) =>
      s.1 = T ∧ Best (centredScore S W F) (grid n 512) s.2.1.val (s.2.2.1.val, s.2.2.2.1.val) ∧ s.2.2.2.2.2.2.val.length = S.P.k ∧
      (n = 0 → s.2.1.val = 2 ^ 64 - 1) ∧ (0 < n → (∀ p < 256, (s.2.2.2.2.1.val[p]!).val = centring S W F s.2.2.1.val p) ∧
        Has u32 s.2.2.2.2.2.1.val S.P.k (base S F W s.2.2.1.val))) _ _ _ _ (by simp)
      ⟨rfl, ⟨rfl, rfl⟩, lc.trans hn, fun _ => rfl, fun z => (lt_irrefl _ z).elim⟩ ?_ ?_
    · rintro b it it' ⟨T', m, i, j, y, bs, c⟩ hb e ⟨eT, a1, a2, a3, a4⟩
      obtain rfl : T = T' := eT.symm
      dsimp only at a1 a2 a3 a4
      have hb : b.val < 8 := hb
      simp only [steer.Table.best_centred_loop0.body, e, bind_tc_ok]
      refine spec_bind (?_ : WP.spec _ fun s : steer.Table × Poly => s.1 = T ∧
        ∀ i < 256, u32 s.2.val[i]! = (W 0 i + turn (S.col 1 0) b.val i) % q) ?_
      · unfold steer.Table.best_centred_loop0_loop0
        refine index_loop _ (fun n (z : Poly) => ∀ i < n, u32 z.val[i]! = (W 0 i + turn (S.col 1 0) b.val i) % q) _ _ _ _ (by simp) nofun ?_ ?_
        · intro i it it' z hi e hz
          have hi : i.val < 256 := hi
          simp only [steer.Table.best_centred_loop0_loop0.body, e, bind_tc_ok, lift]
          step with slice_get w 0#usize (by rw [hw.1]; show 0 < _; omega) as ⟨r, er⟩
          step with Mldsa.read_spec r i hi as ⟨x, ex⟩
          have xv : (UScalar.hcast IScalarTy.I64 x).val = W 0 i.val := by rw [widen32, ex, er]; exact hw.2 0 (by omega) _ hi
          have xr : 0 ≤ (UScalar.hcast IScalarTy.I64 x).val ∧ (UScalar.hcast IScalarTy.I64 x).val < 2 ^ 32 := by
            rw [widen32]; scalar_tac
          step with Mldsa.read_spec T.cols 1#usize (by decide) as ⟨v, ev⟩
          step with vec_read v 0#usize (by rw [ev]; exact (h.lens.2.2.2 1 (by decide)).symm ▸ (show 0 < S.P.k by omega)) as ⟨a1, e1⟩
          step with turned_spec a1 _ b i (by omega) hi (by rw [e1, ev]; exact col_one h (k := 0) (by omega)) as ⟨t, t1, t2⟩
          rw [abs_le] at t2
          step as ⟨s, es⟩
          step with rem_euclid_spec s params.Q (by rw [hQ]; decide) as ⟨p, ep⟩
          rw [show params.Q.val = (q : ℤ) from hQ, es, xv, t1] at ep
          step as ⟨z', ez⟩
          refine ⟨_, rfl, fun k hk => ?_⟩
          rw [ez, Mldsa.set_get _ _ _ _ hi]
          split
          · rename_i d; rw [low32 p (ep ▸ mod_range _), ep, d]
          · exact hz k (by omega)
        · intro it it' z e hz
          simp only [steer.Table.best_centred_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, rfl, hz⟩
      rintro ⟨T', top⟩ ⟨eT, tv⟩
      obtain rfl : T = T' := eT.symm
      dsimp only at tv ⊢
      step with centre_spec hf top _ (fun i hi => ⟨tv i hi, (mod_range _).2⟩) as ⟨yb, ey⟩
      step with image_spec first _ _ h1 yb _ ey as ⟨mv, em⟩
      step with rows_centred W h w hw hW b hb c a2 mv em as ⟨T', c', m', eT, hc, hm⟩
      subst eT
      step with scan_spec _ h t ht c'.deref (by rw [deref_val]; exact hc) _ b.val (fun e _ => score_centred W hS b.val e) m _ a1
        as ⟨r, e', le, _, top, g⟩
      split <;> rename_i d
      · rw [if_pos (show r.val < m.val from d)] at g
        exact (spec_ok _).2 ⟨_, rfl, rfl, g, hc.1, nofun, fun _ => ⟨ey, hm⟩⟩
      · have d' : ¬ r.val < m.val := d
        rw [if_neg d', show r.val = m.val by omega] at g
        exact (spec_ok _).2 ⟨_, rfl, rfl, g, hc.1, nofun, fun _ => a4 (Nat.pos_of_ne_zero fun z => d' (top (a3 z)))⟩
    · rintro it it' ⟨T', m, i, j, y, bs, c⟩ e ⟨eT, a1, -, -, a4⟩
      simp only [steer.Table.best_centred_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, eT, a1.1, a4 (by decide)⟩
  rintro ⟨T', b, e, y, bs⟩ ⟨eT, eo, hy, hb⟩
  obtain rfl : T = T' := eT.symm
  dsimp only at eo hy hb ⊢
  have lt := least_lt (centredScore S W F)
  rw [← eo] at lt ⊢
  dsimp only at lt ⊢
  unfold steer.Table.best_centred_loop1
  refine spec_bind (fill_loop _ (fun i (v : I64) => v.val = F.v0 i ∧ |F.v0 i| ≤ 2 ^ 31) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' z _ hi e _ _
    simp only [steer.Table.best_centred_loop1.body, centred.File.impl.v0, e, bind_tc_ok, lift]
    step with Mldsa.read_spec f.v0 i hi as ⟨x, ex⟩
    step as ⟨z', ez⟩
    have : (IScalar.cast .I64 x).val = x.val ∧ |x.val| ≤ 2 ^ 31 := by rw [abs_le]; scalar_tac
    exact ⟨IScalar.cast .I64 x, by rw [← hf.v0 _ hi, ← ex]; exact this.1, by rw [← hf.v0 _ hi, ← ex]; exact this.2, by rw [ez]⟩
  · intro it it' z e; simp [steer.Table.best_centred_loop1.body, e]
  rintro v0 ⟨hv, -⟩
  unfold steer.Table.best_centred_loop2
  refine spec_bind (fill_loop _ (fun i (v : I64) =>
    v.val = modpm (centring S W F b.val i + sign e.val * turn F.v0 (e.val % 256) i) q) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' z _ hi e' _ _
    simp only [steer.Table.best_centred_loop2.body, e', bind_tc_ok, lift]
    refine spec_bind (?_ : WP.spec _ fun s : I64 => s.val = sign e.val * turn F.v0 (e.val % 256) i.val ∧ |s.val| ≤ 2 ^ 31) fun s hs => ?_
    · split <;> rename_i d
      · have d : e.val < 256 := d
        refine spec_mono (turned_spec v0 _ e i d hi fun j hj => hv j (Nat.zero_le _) hj) fun s hs => ?_
        rwa [sign, if_pos d, one_mul, Nat.mod_eq_of_lt d]
      · have d : ¬ e.val < 256 := d
        step as ⟨j, ej⟩
        step with turned_spec v0 _ j i (by omega) hi (fun j hj => hv j (Nat.zero_le _) hj) as ⟨s, s1, s2⟩
        have := abs_le.1 s2
        step as ⟨n, en⟩
        rw [sign, if_neg d, show e.val % 256 = j.val by omega, ← s1, en, abs_neg]; exact ⟨by ring, s2⟩
    step with Mldsa.read_spec y i hi as ⟨x, ex⟩
    have xc : (IScalar.cast .I64 x).val = centring S W F b.val i.val := by rw [← hy _ hi, ← ex]; scalar_tac
    have xr := centre_range F (fun i => (W 0 i + turn (S.col 1 0) b.val i) % q) i.val
    rw [← centring, ← xc] at xr
    have := abs_le.1 hs.2
    step as ⟨p, ep⟩
    step with Mldsa.reduce_signed_spec p (by omega) as ⟨r, er⟩
    step with Mldsa.centre_spec r (by have := mod_range p.val; omega) as ⟨o, eo⟩
    step as ⟨z', ez⟩
    refine ⟨IScalar.cast .I64 o, ?_, by rw [ez]⟩
    rw [show (IScalar.cast .I64 o).val = o.val by scalar_tac, eo, er, ep, xc, hs.1, modpm, modpm, Int.emod_emod_of_dvd _ dvd_rfl]
  · intro it it' z e; simp [steer.Table.best_centred_loop2.body, e]
  rintro u ⟨hu, -⟩
  step with shifted_spec h bs.deref _ (by rw [deref_val]; exact hb) b e lt.1 lt.2 as ⟨v, hv'⟩
  refine ⟨⟨hv'.1, fun k hk i hi => (hv'.2 k hk i hi).trans ?_⟩, congrArg some (Vector.ext fun i hi => ?_)⟩
  · have := times_shift (S.col 0 k) (centring S W F b.val) F.v0 (sign e.val) (e.val % 256) i (Nat.mod_lt _ (by decide)) hi
    simp only [moved, held_zero hS, held_one, base]
    rw [q_eq] at this ⊢
    omega
  · rw [ip_get _ _ hi, Vector.getElem_ofFn]; exact hu i (Nat.zero_le _) hi

end Refine.Glaze.Steer
