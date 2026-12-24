import Refine.Pingo.Proof.Steering.Base
/-! # Table::new -/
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
/-- The premise IsPublicKey of the statement. -/
def Pk (p : glaze.fips.Public) (k : Pub) : Prop := (∃ A, Mldsa.IsMatrix p.a A ∧ Fips204.toMat A = k.1.2) ∧
  p.t0.length = 6 ∧ ∀ i : Fin (6 * 256), ((p.t0.val[i.val / 256]!).val[i.val % 256]!).val = Common.low k.2 i
theorem neg16 (y : U16) : ∃ r, core.num.U16.wrapping_neg y = ok r ∧ (r.val : ℤ) = -(y.val : ℤ) % 2 ^ 16 := by
  refine ⟨_, rfl, ?_⟩
  have := y.hBounds
  show (((-y.bv).toNat : ℕ) : ℤ) = _
  rw [BitVec.toNat_neg]
  simp only [UScalarTy.numBits, UScalar.bv_toNat] at *
  omega
theorem low_small (t : Common.Vec 6 Fq) (r i) : |row (Common.low t) r i| ≤ 4096 := by
  unfold row; split
  · simp only [Common.low_form, Common.modpm]; split_ifs <;> (rw [abs_le]; omega)
  · decide
/-- Row r holds f at the places whose index modulo 256 is below i. -/
def Filled {ty : Type} [Inhabited ty] {N : Usize} (val : ty → ℤ) (v u : List (Std.Array ty N)) (r i : ℕ) (f : ℕ → ℤ) : Prop :=
  u.length = v.length ∧ (∀ n < N.val, n % 256 < i → val (u[r]!).val[n]! = f n) ∧ ∀ r' ≠ r, ∀ n : ℕ, (u[r']!).val[n]! = (v[r']!).val[n]!
abbrev u8 (x : U8) : ℤ := x.val
abbrev u16 (x : U16) : ℤ := x.val
abbrev i32 (x : I32) : ℤ := x.val

theorem fill_spec (p : glaze.fips.Public) (k : Pub) (hp : Pk p k) (r : Usize) (hr : r.val < 6) (cs : Std.Array (alloc.vec.Vec Poly) 2#usize)
    (hc : ∀ s < 2, r.val < (cs.val[s]!).val.length ∧ ∀ i < 256, u32 ((cs.val[s]!).val[r.val]!).val[i]! = col k s r.val i)
    (f s l) (hf : f.val.length = 6) (hs : s.val.length = 6) (hl : l.val.length = 6) :
    steer.Table.new_loop0_loop1 ⟨0#usize, 256#usize⟩ p f s l cs r ⦃ y => y.1 = p ∧
      Filled u8 f.val y.2.1.val r.val 256 (fun n => coarse (-ext (fun i => phase (col k 0 r.val i)) n)) ∧
      Filled u16 s.val y.2.2.1.val r.val 256 (fun n => ext (fun i => phase (col k 1 r.val i)) n % 2 ^ 16) ∧
      Filled i32 l.val y.2.2.2.val r.val 256 (ext (row (Common.low k.2) r.val)) ⦄ := by
  unfold steer.Table.new_loop0_loop1
  refine index_loop _ (fun i (y : alloc.vec.Vec _ × alloc.vec.Vec _ × alloc.vec.Vec _) =>
    Filled u8 f.val y.1.val r.val i (fun n => coarse (-ext (fun i => phase (col k 0 r.val i)) n)) ∧
    Filled u16 s.val y.2.1.val r.val i (fun n => ext (fun i => phase (col k 1 r.val i)) n % 2 ^ 16) ∧
    Filled i32 l.val y.2.2.val r.val i (ext (row (Common.low k.2) r.val))) _ _ _ _ (by simp)
    ⟨⟨rfl, nofun, fun _ _ _ => rfl⟩, ⟨rfl, nofun, fun _ _ _ => rfl⟩, rfl, nofun, fun _ _ _ => rfl⟩ ?_ ?_
  · rintro i it it' ⟨f', s', l'⟩ hi e ⟨a1, a2, a3⟩
    have hi : i.val < 256 := hi
    dsimp only at a1 a2 a3
    have t0 : ((p.t0.val[r.val]!).val[i.val]!).val = row (Common.low k.2) r.val i.val := by
      have := hp.2.2 ⟨r.val * 256 + i.val, by omega⟩
      rw [show (r.val * 256 + i.val) / 256 = r.val by omega, show (r.val * 256 + i.val) % 256 = i.val by omega] at this
      rw [this, row, dif_pos (by omega)]
    have ts := abs_le.1 (low_small k.2 r.val i.val)
    obtain ⟨j, ej, hj⟩ := plus 256#usize i (by simp; omega)
    obtain ⟨m, em, hm⟩ := plus 512#usize i (by simp; omega)
    have hj : j.val = 256 + i.val := hj
    have hm : m.val = 512 + i.val := hm
    simp only [steer.Table.new_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair, rd cs 0#usize (by simp), rd cs 1#usize (by simp), lift,
      rdv _ r (hc 0 (by omega)).1, rdv _ r (hc 1 (by omega)).1, rdv p.t0 r (by have := hp.2.1; simp at this; omega),
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl]
    rw [rd (N := 256#usize) _ i hi, bind_tc_ok]
    step with phase_spec as ⟨one, h1⟩
    rw [rd (N := 256#usize) _ i hi, bind_tc_ok]
    step with phase_spec as ⟨two, h2⟩
    rw [rd (N := 256#usize) _ i hi, bind_tc_ok]
    step with coarse_word as ⟨pl, h3⟩
    obtain ⟨n1, e1, h4⟩ := neg16 one
    obtain ⟨n2, e2, h5⟩ := neg16 two
    simp only [e1, bind_tc_ok]
    step with coarse_word as ⟨mi, h6⟩
    have ht : (IScalar.cast .I32 ((p.t0.val[r.val]!).val[i.val]!)).val = row (Common.low k.2) r.val i.val := by
      rw [IScalar.cast_val_eq, t0]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]; omega) (by simp [IScalarTy.numBits]; omega)
    generalize IScalar.cast .I32 _ = t at ht
    obtain ⟨nt, en, hn⟩ : ∃ y : I32, -. t = ok y ∧ y.val = -t.val := spec_imp_exists (by step*)
    rw [show (((cs.val[0]!).val[r.val]!).val[i.val]!).val = col k 0 r.val i.val from (hc 0 (by omega)).2 _ hi] at h1
    rw [show (((cs.val[1]!).val[r.val]!).val[i.val]!).val = col k 1 r.val i.val from (hc 1 (by omega)).2 _ hi] at h2
    obtain ⟨b1, x1, y1⟩ := poke_vec f' r (by rw [a1.1]; omega)
    obtain ⟨b2, x2, y2⟩ := poke_vec (b1 ((f'.val[r.val]!).set i pl)) r (by rw [y1, poked_length, a1.1]; omega)
    obtain ⟨b3, x3, y3⟩ := poke_vec (b2 (((b1 ((f'.val[r.val]!).set i pl)).val[r.val]!).set j mi)) r (by rw [y2, poked_length, y1, poked_length, a1.1]; omega)
    obtain ⟨c1, u1, v1⟩ := poke_vec s' r (by rw [a2.1]; omega)
    obtain ⟨c2, u2, v2⟩ := poke_vec (c1 ((s'.val[r.val]!).set i n2)) r (by rw [v1, poked_length, a2.1]; omega)
    obtain ⟨d1, w1, z1⟩ := poke_vec l' r (by rw [a3.1]; omega)
    obtain ⟨d2, w2, z2⟩ := poke_vec (d1 ((l'.val[r.val]!).set i nt)) r (by rw [z1, poked_length, a3.1]; omega)
    obtain ⟨d3, w3, z3⟩ := poke_vec (d2 (((d1 ((l'.val[r.val]!).set i nt)).val[r.val]!).set j t)) r (by rw [z2, poked_length, z1, poked_length, a3.1]; omega)
    have i7 : i.val < (768#usize).val := by simp; omega
    have j7 : j.val < (768#usize).val := by simp; omega
    have m7 : m.val < (768#usize).val := by simp; omega
    have i5 : i.val < (512#usize).val := by simp; omega
    have j5 : j.val < (512#usize).val := by simp; omega
    simp (disch := first | exact i7 | exact j7 | exact m7 | exact i5 | exact j5) only [x1, x2, x3, u1, u2, w1, w2, w3, en, ej, em, e2, bind_tc_ok, uncurry_apply_pair, spec_ok, upd]
    have pr := Glaze.Steer.Tab.phase_range (col k 1 r.val i.val)
    refine ⟨_, rfl, ⟨by rw [y3, poked_length, y2, poked_length, y1, poked_length, a1.1], fun n hn c => ?_, fun r' c n => ?_⟩,
      ⟨by rw [v2, poked_length, v1, poked_length, a2.1], fun n hn c => ?_, fun r' c n => ?_⟩,
      by rw [z3, poked_length, z2, poked_length, z1, poked_length, a3.1], fun n hn c => ?_, fun r' c n => ?_⟩
    · rw [y3, poked_get _ _ (by rw [y2, poked_length, y1, poked_length, a1.1]; omega) m7, y2, poked_get _ _ (by rw [y1, poked_length, a1.1]; omega) j7,
        y1, poked_get _ _ (by rw [a1.1]; omega) i7]
      have hn' : n < 768 := hn
      beta_reduce
      by_cases g1 : n = m.val
      · rw [if_pos ⟨rfl, g1⟩, u8, h3, h1, Ch.ext, if_neg (by omega), if_neg (by omega), neg_neg, show n - 512 = i.val by omega]
      by_cases g2 : n = j.val
      · rw [if_neg (fun h => g1 h.2), if_pos ⟨rfl, g2⟩, u8, h6, h4, h1, Ch.ext, if_neg (by omega), if_pos (by omega), show n - 256 = i.val by omega]
        exact Glaze.Steer.Tab.coarse_congr (Int.emod_emod_of_dvd _ (dvd_refl _))
      by_cases g3 : n = i.val
      · rw [if_neg (fun h => g1 h.2), if_neg (fun h => g2 h.2), if_pos ⟨rfl, g3⟩, u8, h3, h1, Ch.ext, if_pos (by omega), neg_neg, g3]
      · rw [if_neg (fun h => g1 h.2), if_neg (fun h => g2 h.2), if_neg (fun h => g3 h.2)]; exact a1.2.1 n hn (by omega)
    · rw [y3, poked_get _ _ (by rw [y2, poked_length, y1, poked_length, a1.1]; omega) m7, y2, poked_get _ _ (by rw [y1, poked_length, a1.1]; omega) j7,
        y1, poked_get _ _ (by rw [a1.1]; omega) i7]
      simp only [c, false_and, if_false]; exact a1.2.2 r' c n
    · rw [v2, poked_get _ _ (by rw [v1, poked_length, a2.1]; omega) j5, v1, poked_get _ _ (by rw [a2.1]; omega) i5]
      have hn : n < 512 := hn
      beta_reduce
      by_cases g1 : n = j.val
      · rw [if_pos ⟨rfl, g1⟩, u16, h2, Ch.ext, if_neg (by omega), if_pos (by omega), show n - 256 = i.val by omega]; omega
      by_cases g2 : n = i.val
      · rw [if_neg (fun h => g1 h.2), if_pos ⟨rfl, g2⟩, u16, h5, h2, Ch.ext, if_pos (by omega), g2]
      · rw [if_neg (fun h => g1 h.2), if_neg (fun h => g2 h.2)]; exact a2.2.1 n hn (by omega)
    · rw [v2, poked_get _ _ (by rw [v1, poked_length, a2.1]; omega) j5, v1, poked_get _ _ (by rw [a2.1]; omega) i5]
      simp only [c, false_and, if_false]; exact a2.2.2 r' c n
    · rw [z3, poked_get _ _ (by rw [z2, poked_length, z1, poked_length, a3.1]; omega) m7, z2, poked_get _ _ (by rw [z1, poked_length, a3.1]; omega) j7,
        z1, poked_get _ _ (by rw [a3.1]; omega) i7]
      have hn' : n < 768 := hn
      by_cases g1 : n = m.val
      · rw [if_pos ⟨rfl, g1⟩, i32, ‹nt.val = _›, ht, Ch.ext, if_neg (by omega), if_neg (by omega), show n - 512 = i.val by omega]
      by_cases g2 : n = j.val
      · rw [if_neg (fun h => g1 h.2), if_pos ⟨rfl, g2⟩, i32, ht, Ch.ext, if_neg (by omega), if_pos (by omega), show n - 256 = i.val by omega]
      by_cases g3 : n = i.val
      · rw [if_neg (fun h => g1 h.2), if_neg (fun h => g2 h.2), if_pos ⟨rfl, g3⟩, i32, ‹nt.val = _›, ht, Ch.ext, if_pos (by omega), g3]
      · rw [if_neg (fun h => g1 h.2), if_neg (fun h => g2 h.2), if_neg (fun h => g3 h.2)]; exact a3.2.1 n hn (by omega)
    · rw [z3, poked_get _ _ (by rw [z2, poked_length, z1, poked_length, a3.1]; omega) m7, z2, poked_get _ _ (by rw [z1, poked_length, a3.1]; omega) j7,
        z1, poked_get _ _ (by rw [a3.1]; omega) i7]
      simp only [c, false_and, if_false]; exact a3.2.2 r' c n
  · rintro it it' ⟨f', s', l'⟩ e a
    simp only [steer.Table.new_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, a⟩

theorem push_spec (p : glaze.fips.Public) (k : Pub) (hp : Pk p k) (r : Usize) (hr : r.val < 6) (cs : Std.Array (alloc.vec.Vec Poly) 2#usize)
    (hc : ∀ s < 2, Has u32 (cs.val[s]!).val r.val (col k s)) :
    steer.Table.new_loop0_loop0 ⟨0#usize, 2#usize⟩ p cs r ⦃ y => y.1 = p ∧ ∀ s < 2, Has u32 (y.2.val[s]!).val (r.val + 1) (col k s) ⦄ := by
  obtain ⟨⟨A, hA, eA⟩, -⟩ := hp
  unfold steer.Table.new_loop0_loop0
  refine index_loop _ (fun i (y : Std.Array (alloc.vec.Vec Poly) 2#usize) => ∀ s < 2, Has u32 (y.val[s]!).val (if s < i then r.val + 1 else r.val) (col k s))
    _ _ _ _ (by simp) (fun s h => by simpa using hc s h) ?_ ?_
  · intro s it it' y hs e a
    have hs : s.val < 2 := hs
    obtain ⟨g1, g2⟩ := hA.2.2.2.2 ⟨r.val, hr⟩
    dsimp only at g1 g2
    simp only [steer.Table.new_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, rd p.a.rows r (by simp; omega)]
    rw [rd _ s (by simp; omega), bind_tc_ok]
    step with Mldsa.intt_spec _ (g1.2 s.val (by omega)) as ⟨w, w1, w2⟩
    step as ⟨v, back, ev, eb⟩
    have h := a s.val hs
    rw [if_neg (lt_irrefl _), getElem!_pos _ _ (by simpa using hs), ← ev] at h
    step with alloc.vec.Vec.push_spec v w (by have := usize_big; rw [h.1]; omega) as ⟨v1, e1⟩
    refine ⟨_, rfl, fun s' hs' => ?_⟩
    rw [eb, set_get _ _ _ _ hs]
    split_ifs with c c1 c2
    · subst c
      refine ⟨by rw [e1, List.length_append, h.1]; rfl, fun r' hr' i hi => ?_⟩
      by_cases c : r' < r.val
      · rw [e1, getElem!_pos (v.val ++ [w]) r' (by simp [h.1]; omega), List.getElem_append_left (by rw [h.1]; exact c), ← h.2 r' c i hi, getElem!_pos v.val r' (by rw [h.1]; exact c)]
      · obtain rfl : r' = r.val := by omega
        rw [e1, getElem!_pos (v.val ++ [w]) _ (by simp [h.1]), List.getElem_append_right (by rw [h.1]), col, dif_pos ⟨hr, by omega, hi⟩, ← eA, Fips204.toMat]
        simp only [h.1, Nat.sub_self, List.getElem_cons_zero, Fin.getElem_fin]
        have g3 : A[r.val][s.val] = Mldsa.rq ((p.a.rows.val[r.val]!).val[s.val]!) := by
          have := congrArg (fun z : Vector _ 5 => z[s.val]) g2
          simpa only [Mldsa.vq, Vector.getElem_ofFn, Fin.getElem_fin] using this.symm
        have w4 : (Mldsa.rq w)[i] = ((w.val[i]!).val : Fq) := by simp only [Mldsa.rq, Vector.getElem_ofFn]
        rw [w2, ← g3] at w4
        exact congrArg Nat.cast (((congrArg ZMod.val w4).trans (ZMod.val_cast_of_lt (w1 i hi))).symm)
    · omega
    · have := a s' hs'; rwa [if_pos (by omega)] at this
    · have := a s' hs'; rwa [if_neg (by omega)] at this
  · intro it it' y e a
    simp only [steer.Table.new_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, fun s h => by simpa [show s < 2 from h] using a s h⟩

/-- The rows below r hold f. -/
def Rows {ty : Type} [Inhabited ty] {N : Usize} (val : ty → ℤ) (v : List (Std.Array ty N)) (r : ℕ) (f : ℕ → ℕ → ℤ) : Prop :=
  v.length = 6 ∧ ∀ r' < r, ∀ n < N.val, val (v[r']!).val[n]! = f r' n
theorem Rows.next {ty : Type} [Inhabited ty] {N : Usize} {val : ty → ℤ} {v u : List (Std.Array ty N)} {r f} (h : Rows val v r f)
    (g : Filled val v u r 256 (f r)) : Rows val u (r + 1) f := ⟨g.1.trans h.1, fun r' hr n hn => by
  by_cases c : r' = r
  · rw [c]; exact g.2.1 n hn (Nat.mod_lt _ (by norm_num))
  · rw [g.2.2 r' c]; exact h.2 r' (by omega) n hn⟩

theorem new_spec (p : glaze.fips.Public) (k : Pub) (dev : I64) (n : ℕ) (hd : dev.val = n) (h0 : 0 < n) (h1 : n ≤ 50000) (hp : Pk p k) :
    steer.Table.new p dev ⦃ T => TableIs T k n ⦄ := by
  have big := usize_big
  unfold steer.Table.new
  rw [show massert (0#i64 < dev) = ok () from if_pos (by show (0 : ℤ) < dev.val; omega),
    show massert (dev ≤ 50000#i64) = ok () from if_pos (by show dev.val ≤ (50000 : ℤ); omega)]
  simp only [K_eq, bind_tc_ok]
  step with alloc.vec.from_elem_spec _ _ 6#usize (Glaze.Steer.clone_array core.clone.CloneU8 (fun _ => rfl) _) as ⟨f, _, lf⟩
  step with alloc.vec.from_elem_spec _ _ 6#usize (Glaze.Steer.clone_array core.clone.CloneU16 (fun _ => rfl) _) as ⟨s, _, ls⟩
  step with alloc.vec.from_elem_spec _ _ 6#usize (Glaze.Steer.clone_array core.clone.CloneI32 (fun _ => rfl) _) as ⟨l, _, ll⟩
  have main : ∀ cs : Std.Array (alloc.vec.Vec Poly) 2#usize, (∀ s < 2, (cs.val[s]!).val = []) →
      steer.Table.new_loop0 ⟨0#usize, 6#usize⟩ p f s l cs ⦃ y =>
      Rows u8 y.1.val 6 (fun r n => coarse (-ext (fun i => phase (col k 0 r i)) n)) ∧
      Rows u16 y.2.1.val 6 (fun r n => ext (fun i => phase (col k 1 r i)) n % 2 ^ 16) ∧
      Rows i32 y.2.2.1.val 6 (fun r => ext (row (Common.low k.2) r)) ∧ ∀ s < 2, Has u32 (y.2.2.2.val[s]!).val 6 (col k s) ⦄ := by
    intro cs hcs
    unfold steer.Table.new_loop0
    refine index_loop _ (fun r (y : glaze.fips.Public × alloc.vec.Vec _ × alloc.vec.Vec _ × alloc.vec.Vec _ × Std.Array (alloc.vec.Vec Poly) 2#usize) => y.1 = p ∧
      Rows u8 y.2.1.val r (fun r n => coarse (-ext (fun i => phase (col k 0 r i)) n)) ∧
      Rows u16 y.2.2.1.val r (fun r n => ext (fun i => phase (col k 1 r i)) n % 2 ^ 16) ∧
      Rows i32 y.2.2.2.1.val r (fun r => ext (row (Common.low k.2) r)) ∧ ∀ s < 2, Has u32 (y.2.2.2.2.val[s]!).val r (col k s)) _ _ _ _ (by simp)
      ⟨rfl, ⟨lf, nofun⟩, ⟨ls, nofun⟩, ⟨ll, nofun⟩, fun s h => ⟨by rw [hcs s h]; rfl, nofun⟩⟩ ?_ ?_
    · rintro r it it' ⟨_, f', s', l', c'⟩ hr e ⟨rfl, a1, a2, a3, a4⟩
      simp only [steer.Table.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (push_spec _ k hp r hr c' a4) ?_
      rintro ⟨_, c2⟩ ⟨rfl, b⟩
      refine spec_bind (fill_spec _ k hp r hr c2 (fun s h => ⟨by rw [(b s h).1]; omega, (b s h).2 _ (by omega)⟩) f' s' l' a1.1 a2.1 a3.1) ?_
      rintro ⟨_, f2, s2, l2⟩ ⟨rfl, g1, g2, g3⟩
      exact (spec_ok _).2 ⟨_, rfl, rfl, a1.next g1, a2.next g2, a3.next g3, b⟩
    · rintro it it' ⟨_, f', s', l', c'⟩ e ⟨-, a⟩
      simp only [steer.Table.new_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a⟩
  refine spec_bind (main _ fun s h => by interval_cases s <;> rfl) ?_
  rintro ⟨f', s', l', c'⟩ ⟨a1, a2, a3, a4⟩
  have sq : (n : ℤ) * n ≤ 50000 * 50000 := by nlinarith
  have sq0 : (0 : ℤ) ≤ n * n := by positivity
  simp only [uncurry_apply_pair, show steer.Q = ok 8380417#u64 by simp [steer.Q, mldsa.ring.Q]; rfl, lift, bind_tc_ok]
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have e5 : i5.val = 2 ^ 26 := by rw [e5]; rw [Int.shiftLeft_eq]; exact Int.bmod_eq_of_le (by simp [I64.size, I64.numBits]) (by simp [I64.size, I64.numBits])
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  have e7 : i7.val = 274027861 := by rw [e7, e6, e5]; decide
  step as ⟨i8, e8⟩
  have e8 : i8.val = (n ^ 2 + 49 * 2 ^ 26 / 12 : ℕ) := by rw [e8, e4, e7, hd]; push_cast; ring
  have w : (n ^ 2 + 49 * 2 ^ 26 / 12).sqrt ≤ 52669 := by
    rw [← Nat.lt_succ_iff, Nat.sqrt_lt']; have : n ^ 2 ≤ 2500000000 := Nat.pow_le_pow_left h1 2
    rw [show 49 * 2 ^ 26 / 12 = 274027861 by norm_num, show Nat.succ 52669 ^ 2 = 2774128900 by norm_num]
    generalize n ^ 2 = u at this ⊢; omega
  obtain ⟨wd, ew, hw⟩ : ∃ y : I64, core.num.I64.isqrt i8 = ok y ∧ y.val = ((n ^ 2 + 49 * 2 ^ 26 / 12).sqrt : ℕ) := by
    refine ⟨_, if_neg (by omega), ?_⟩
    rw [e8, Int.toNat_natCast]
    generalize (n ^ 2 + 49 * 2 ^ 26 / 12).sqrt = z at w
    show (BitVec.ofNat 64 z).toInt = z
    rw [BitVec.toInt_ofNat']; exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [ew, bind_tc_ok]
  have rr : reach n = (n ^ 2 + 49 * 2 ^ 26 / 12).sqrt * 24 / 10 * 2 ^ 16 / 8380417 / 16 := rfl
  generalize (n ^ 2 + 49 * 2 ^ 26 / 12).sqrt = z at w hw rr
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  have e10 : i10.val = z * 24 / 10 := by rw [e10, e9, hw]; exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  step as ⟨i11, e11⟩
  have e11 : i11.val = i10.val * 2 ^ 16 := by
    rw [e11, Int.shiftLeft_eq]
    exact Int.bmod_eq_of_le (by simp [I64.size, I64.numBits]; omega) (by simp [I64.size, I64.numBits]; omega)
  have b : reach n ≤ 61 := by rw [rr]; clear * - w; omega
  have hq : (UScalar.hcast .I64 8380417#u64).val = 8380417 := by decide +kernel
  generalize UScalar.hcast .I64 8380417#u64 = Q at hq
  step as ⟨i14, e14⟩
  have e14 : i14.val = i11.val / 8380417 := by rw [e14, hq]; exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  step as ⟨i15, e15⟩
  have e15 : i15.val = i14.val / 16 := by rw [e15, Int.shiftRight_eq_div_pow]; rfl
  step as ⟨i16, e16⟩
  step as ⟨i17, e17⟩
  have e17 : i17.val = n * 24 / 10 := by rw [e17, e16, hd]; exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  refine ⟨⟨a1.1, a2.1⟩, a4, a1.2, a2.2, ⟨?_, b⟩, a3.1, ?_, a3.2⟩
  · show (IScalar.hcast .U8 i15).val = _
    have : i15.val = (reach n : ℕ) := by
      rw [e15, e14, e11, e10, rr]; simp only [Int.natCast_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [IScalar.hcast_val_eq, this]; simp only [UScalarTy.numBits]; clear * - b; omega
  · show (IScalar.cast .I32 i17).val = _
    rw [IScalar.cast_val_eq, e17]; clear * - h1; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]; omega) (by simp [IScalarTy.numBits]; omega)

end Refine.Pingo.St
