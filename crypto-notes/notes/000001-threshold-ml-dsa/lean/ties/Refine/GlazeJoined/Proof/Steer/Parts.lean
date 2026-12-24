import Refine.GlazeJoined.Proof.Steer.Score
import Refine.GlazeJoined.Proof.Steer.Sponges
/-! # High and low parts, the moves and the chosen point -/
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

variable {f : glaze.params.Format} {hi lo : ℕ → ℕ → ℤ} {L : List ℕ} {K : ℕ}
theorem parts_range (f : glaze.params.Format) (r : Fq) : (0 ≤ (decompose (par (setOf f)) r).1 ∧ (decompose (par (setOf f)) r).1 < 16) ∧
    |(decompose (par (setOf f)) r).2| ≤ 261888 := by
  have := Fips204.decompose_range (Mldsa.par_stock (setOf f)) r
  have g : (q - 1) / (2 * (par (setOf f)).gamma2) = 16 := by cases f <;> decide
  rw [g, Glaze.Steer.gamma_eq] at this
  generalize decompose (par (setOf f)) r = y at this ⊢
  obtain ⟨a, b⟩ := y
  dsimp only at this ⊢
  rw [abs_le]; omega
theorem parts_spec (v : Slice Poly) (V : ℕ → ℕ → ℤ) (hv : Has u32 v.val K V) (hV : ∀ k i, V k i < q) (k : Usize) (hk : k.val = K) (w : Vec Poly)
    (l : Vec (Std.Array I32 256#usize)) (s : Vec (Std.Array I16 256#usize)) (h : w.val.length = K ∧ l.val.length = K ∧ s.val.length = K) :
    steer.choose_loop0 ⟨0#usize, k⟩ v (setOf f) w l s ⦃ w' l' s' => Has u32 w'.val K (fun k i => (decompose (par (setOf f)) (V k i : Fq)).1) ∧
      Has (·.val) l'.val K (fun k i => (decompose (par (setOf f)) (V k i : Fq)).2) ∧
      Has (·.val) s'.val K fun k i => (decompose (par (setOf f)) (V k i : Fq)).2 / 64 ⦄ := by
  have hD : steer.DROP = 6#u32 := by unfold steer.DROP; rfl
  let P (k i : ℕ) (x : U32) : Prop := u32 x = (decompose (par (setOf f)) (V k i : Fq)).1
  let Q (k i : ℕ) (x : I32) : Prop := x.val = (decompose (par (setOf f)) (V k i : Fq)).2
  let Z (k i : ℕ) (x : I16) : Prop := x.val = (decompose (par (setOf f)) (V k i : Fq)).2 / 64
  let I (r i : ℕ) (s : Vec Poly × Vec (Std.Array I32 256#usize) × Vec (Std.Array I16 256#usize)) : Prop :=
    Stage (fun _ _ _ => True) P K r i s.1.val ∧ Stage (fun _ _ _ => True) Q K r i s.2.1.val ∧ Stage (fun _ _ _ => True) Z K r i s.2.2.val
  unfold steer.choose_loop0
  refine index_loop _ (I · 0) _ _ _ _ (by simp) ⟨.start h.1 fun _ _ _ _ => trivial, .start h.2.1 fun _ _ _ _ => trivial, .start h.2.2 fun _ _ _ _ => trivial⟩ ?_ ?_
  · rintro r it it' ⟨w, l, s⟩ hr e a
    rw [hk] at hr
    simp only [steer.choose_loop0.body, e, bind_tc_ok]
    unfold steer.choose_loop0_loop0
    refine spec_bind (index_loop _ (I r.val) (I r.val 256) _ _ _ (by simp) a ?_ ?_) fun ⟨w, l, s⟩ b => (spec_ok _).2 ⟨_, rfl, b.1.next, b.2.1.next, b.2.2.next⟩
    · rintro i it it' ⟨w, l, s⟩ hi e ⟨a, b, c⟩
      have hi : i.val < 256 := hi
      have lw : w.val.length = K := a.1
      have ll : l.val.length = K := b.1
      have ls : s.val.length = K := c.1
      simp only [steer.choose_loop0_loop0.body, e, bind_tc_ok, lift, hD]
      step with slice_read v r (hv.1 ▸ hr) as ⟨row, er⟩
      step with read_spec row i hi as ⟨x, ex⟩
      have gx : u32 x = V r.val i.val := by rw [ex, er]; exact hv.2 _ hr _ hi
      step with Mldsa.decompose_spec (setOf f) x (by have := hV r.val i.val; dsimp only [u32] at gx; omega) as ⟨y, z, ey⟩
      rw [show ((x.val : ℕ) : Fq) = (V r.val i.val : Fq) by rw [← gx, Int.cast_natCast]] at ey
      obtain ⟨y1, y2⟩ := Prod.ext_iff.1 ey
      dsimp only at y1 y2
      step as ⟨a1, back, ea, eb⟩
      step as ⟨a2, e2⟩
      step as ⟨a3, back1, ea1, eb1⟩
      step as ⟨a4, e4⟩
      have l1 : (back1 a4).val = l.val.set r.val (l.val[r.val].set i z) := by rw [eb1, e4, ea1, alloc.vec.Vec.set_val_eq]
      step with vec_read (back1 a4) r (by rw [l1, List.length_set]; omega) as ⟨a5, e5⟩
      step with read_spec a5 i hi as ⟨i4, e6⟩
      rw [e5, l1, get_set _ _ _ _ (by omega), if_pos rfl, set_get _ _ _ _ hi, if_pos rfl] at e6
      step as ⟨i5, e7⟩
      step as ⟨a6, back2, ea2, eb2⟩
      step as ⟨a7, e8⟩
      have pr := abs_le.1 (parts_range f (V r.val i.val)).2
      have : (IScalar.cast .I16 i5).val = z.val / 64 := by
        rw [IScalar.cast_val_eq, e7, e6, Scalar.shr_eq]
        exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]; omega) (by simp [IScalarTy.numBits]; omega)
      exact ⟨_, rfl, by dsimp only; rw [eb, e2, ea, alloc.vec.Vec.set_val_eq]; exact a.set _ hi y1, by dsimp only; rw [l1]; exact b.set _ hi y2,
        by dsimp only; rw [eb2, e8, ea2, alloc.vec.Vec.set_val_eq]; exact c.set _ hi (this.trans (by rw [y2]))⟩
    · rintro it it' ⟨w, l, s⟩ e a
      simp only [steer.choose_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a⟩
  · rintro it it' ⟨w, l, s⟩ e ⟨a, b, c⟩
    simp only [steer.choose_loop0.body, e, bind_tc_ok]
    rw [hk] at a b c
    exact (spec_ok _).2 ⟨_, rfl, a.done, b.done, c.done⟩

theorem near_get {near : Vec Usize} (hn : nats near.val = L) (hL : L.length = 10) (n : Usize) (h : n.val < 10) :
    alloc.vec.Vec.index_usize near n ⦃ p => p.val = L[n.val]! ⦄ := by
  have : near.val.length = 10 := by rw [← hL, ← hn]; simp [nats]
  step as ⟨p, ep⟩
  rw [ep, ← hn, getElem!_pos _ _ (by simp [nats]; omega)]; simp [nats]
variable (hK : K ≤ 8) (hh : ∀ k i, 0 ≤ hi k i ∧ hi k i < 16) (near : Vec Usize) (hn : nats near.val = L) (hL : L.length = 10 ∧ ∀ p ∈ L, p < 256 * K)
include hK hh hn hL
theorem flips_spec (w : Vec Poly) (hw : Has u32 w.val K hi) (l : Vec (Std.Array I32 256#usize)) (hl : Has (·.val) l.val K lo) :
    steer.choose_loop1 ⟨0#usize, near.len⟩ w l near (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ⦃ fl mv to' =>
      (fl.val.length = 10 ∧ ∀ n < 10, (fl.val[n]!).1.val = 64 + L[n]! / 2 ∧ (fl.val[n]!).2.val = change lo L hi n) ∧ MovesAre mv.val lo L ∧
      to'.val.length = 10 ∧ ∀ n < 10, (to'.val[n]!).val = target lo L hi n ⦄ := by
  have ln : near.len.val = 10 := by rw [← hL.1, ← hn]; simp [nats]
  have big := usize_big
  unfold steer.choose_loop1
  refine index_loop _ (fun m (s : Vec (Usize × U8) × Vec (Usize × I16) × Vec U32) =>
    Glaze.Steer.Tab.Each (fun n x => x.1.val = 64 + L[n]! / 2 ∧ x.2.val = change lo L hi n) m s.1.val ∧
    Glaze.Steer.Tab.Each (fun n x => x.1.val = L[n]! ∧ x.2.val = -8184 * if 0 ≤ lo (L[n]! / 256) (L[n]! % 256) then 1 else -1) m s.2.1.val ∧
    Glaze.Steer.Tab.Each (fun n x => x.val = target lo L hi n) m s.2.2.val) _ _ _ _ (by simp) ⟨⟨rfl, nofun⟩, ⟨rfl, nofun⟩, rfl, nofun⟩ ?_ ?_
  · rintro n it it' ⟨fl, mv, tg⟩ hm e ⟨a, b, c⟩
    rw [ln] at hm
    have la : fl.val.length = n.val := a.1
    have lb : mv.val.length = n.val := b.1
    have lc : tg.val.length = n.val := c.1
    have pl := hL.2 L[n.val]! (by rw [getElem!_pos L _ (by omega)]; exact List.getElem_mem _)
    simp only [steer.choose_loop1.body, e, bind_tc_ok, lift]
    step with near_get hn hL.1 n hm as ⟨p, ep⟩
    step with near_get hn hL.1 n hm as ⟨p1, ep1⟩
    step as ⟨i1, e1⟩
    step with vec_read l i1 (by rw [hl.1]; omega) as ⟨row, er⟩
    step with near_get hn hL.1 n hm as ⟨p2, ep2⟩
    step as ⟨i3, e3⟩
    step with read_spec row i3 (by omega : i3.val < 256) as ⟨i4, e4⟩
    have g4 : i4.val = lo (L[n.val]! / 256) (L[n.val]! % 256) := by rw [e4, er, e1, e3, ep1, ep2]; exact hl.2 _ (by omega) _ (by omega)
    step as ⟨i5, e5⟩
    step with vec_read w i5 (by rw [hw.1]; omega) as ⟨row1, er1⟩
    step as ⟨i6, e6⟩
    step with read_spec row1 i6 (by omega : i6.val < 256) as ⟨high, eh⟩
    have gh : (high.val : ℤ) = hi (L[n.val]! / 256) (L[n.val]! % 256) := by rw [eh, er1, e5, e6, ep]; exact hw.2 _ (by omega) _ (by omega)
    have rh := hh (L[n.val]! / 256) (L[n.val]! % 256)
    have fin (d : U32) (s : I16) (sg : ℤ) (hs : sg = if 0 ≤ lo (L[n.val]! / 256) (L[n.val]! % 256) then 1 else -1) (hd : d.val < 16 ∧ (d.val : ℤ) % 16 = sg % 16)
        (hs' : s.val = -2 * sg) :
        (do let i7 ← high + d
            let i8 ← i7 % 16#u32
            let to1 ← alloc.vec.Vec.push tg i8
            let i9 ← p / 2#usize
            let i10 ← 64#usize + i9
            let i11 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) to1 n
            let i13 ← p % 2#usize
            let i14 ← 4#usize * i13
            let i15 ← (high ^^^ i11) <<< i14
            let flips1 ← alloc.vec.Vec.push fl (i10, UScalar.cast .U8 i15)
            let i17 ← steer.EDGE
            let i18 ← s * i17
            let moves1 ← alloc.vec.Vec.push mv (p, i18)
            ok (cont (it', flips1, moves1, to1)) : Result (ControlFlow (Span × Vec (Usize × U8) × Vec (Usize × I16) × Vec U32)
              (Vec (Usize × U8) × Vec (Usize × I16) × Vec U32))) ⦃ r => ∃ s', r = cont (it', s') ∧
        Glaze.Steer.Tab.Each (fun n x => x.1.val = 64 + L[n]! / 2 ∧ x.2.val = change lo L hi n) (n.val + 1) s'.1.val ∧
        Glaze.Steer.Tab.Each (fun n x => x.1.val = L[n]! ∧ x.2.val = -8184 * if 0 ≤ lo (L[n]! / 256) (L[n]! % 256) then 1 else -1) (n.val + 1) s'.2.1.val ∧
        Glaze.Steer.Tab.Each (fun n x => x.val = target lo L hi n) (n.val + 1) s'.2.2.val ⦄ := by
      step as ⟨i7, e7⟩
      step as ⟨i8, e8⟩
      have g8 : i8.val = target lo L hi n.val := by rw [target, ← hs, ← gh]; omega
      step as ⟨to1, et⟩
      step as ⟨i9, e9⟩
      step as ⟨i10, e10⟩
      step with vec_read to1 n (by rw [et]; simp; omega) as ⟨i11, e11⟩
      rw [et, Glaze.Steer.Tab.snoc_get, if_pos lc.symm] at e11
      step as ⟨i13, e13⟩
      step as ⟨i14, e14⟩
      have x16 : high.val ^^^ i8.val < 2 ^ 4 := Nat.xor_lt_two_pow (by omega) (by omega)
      step as ⟨i15, e15⟩
      have g16 : (UScalar.cast .U8 i15).val = change lo L hi n.val := by
        rw [UScalar.cast_val_eq, e15, UScalar.val_xor, e11, change, ← g8, ← gh, Int.toNat_natCast, Nat.shiftLeft_eq, e14, e13, ep]
        simp only [U32.size, U32.numBits, UScalarTy.numBits]
        obtain z | z : L[n.val]! % 2 = 0 ∨ L[n.val]! % 2 = 1 := by omega
        all_goals rw [z]; omega
      step as ⟨fl1, ef⟩
      step with edge_spec as ⟨i17, e17⟩
      have : s.val * i17.val = -8184 * sg := by rw [hs', e17]; ring
      have : -8184 ≤ s.val * i17.val ∧ s.val * i17.val ≤ 8184 := by rw [this, hs]; split <;> decide
      step as ⟨i18, e18⟩
      step as ⟨mv1, em⟩
      exact ⟨_, rfl, ef ▸ a.push ⟨by dsimp only; omega, g16⟩, em ▸ b.push ⟨ep, by dsimp only; rw [← hs]; omega⟩, et ▸ c.push g8⟩
    split
    · rename_i d
      exact fin 1#u32 (-2)#i16 1 (if_pos (g4 ▸ d)).symm (by decide) (by decide)
    · rename_i d
      exact fin 15#u32 2#i16 (-1) (if_neg (g4 ▸ d)).symm (by decide) (by decide)
  · rintro it it' ⟨fl, mv, tg⟩ e a
    simp only [steer.choose_loop1.body, e, bind_tc_ok]
    rw [ln] at a
    exact (spec_ok _).2 ⟨_, rfl, a.1, a.2.1, a.2.2⟩
theorem point_spec (nd : L.Nodup) (w : Vec Poly) (hw : Has u32 w.val K hi) (tg : Vec U32) (ht : tg.val.length = 10 ∧ ∀ n < 10, (tg.val[n]!).val = target lo L hi n)
    (ch : Usize) : steer.choose_loop3 ⟨0#usize, near.len⟩ w near tg ch ⦃ u => Has u32 u.val K fun k i => (hi k i + moveTo lo L ch.val 10 k i) % 16 ⦄ := by
  have ln : near.len.val = 10 := by rw [← hL.1, ← hn]; simp [nats]
  unfold steer.choose_loop3
  refine index_loop _ (fun m (u : Vec Poly) => Has u32 u.val K fun k i => (hi k i + moveTo lo L ch.val m k i) % 16) _ _ _ _ (by simp)
    ⟨hw.1, fun k hk i hj => by have := hh k i; rw [hw.2 k hk i hj]; dsimp only; rw [moveTo, if_neg (by simp)]; omega⟩ ?_ ?_
  · intro n it it' u hm e a
    rw [ln] at hm
    have lu := a.1
    have pl := hL.2 L[n.val]! (by rw [getElem!_pos L _ (by omega)]; exact List.getElem_mem _)
    simp only [steer.choose_loop3.body, e, bind_tc_ok, lift, moveTo_succ]
    step with bit_spec ch n (by omega) as ⟨i, ei⟩
    split
    · rename_i c
      step with vec_read tg n (by omega) as ⟨i2, e2⟩
      step with near_get hn hL.1 n hm as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨x, back, ex, eb⟩
      step with near_get hn hL.1 n hm as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step as ⟨x1, e1⟩
      refine ⟨_, rfl, by rw [eb]; simpa using lu, fun k hk j hj => ?_⟩
      rw [eb, e1, ex, alloc.vec.Vec.set_val_eq, Glaze.Steer.row_set _ _ _ _ (by omega)]
      dsimp only
      by_cases d : k = i4.val ∧ j = i6.val
      · rw [if_pos d, if_pos ⟨ei.1 c, by rw [place, d.1, d.2, e4, e6, e3, e5]⟩, u32, e2, ht.2 _ hm, target, d.1, d.2, e4, e6, e3, e5]
        exact Int.toNat_of_nonneg (by omega)
      · rw [if_neg d, if_neg fun z => d (by have := z.2; simp only [place, Prod.mk.injEq] at this; omega)]; exact a.2 k hk j hj
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, a.1, fun k hk j hj => by dsimp only; rw [if_neg fun z => c (ei.2 z.1)]; exact a.2 k hk j hj⟩
  · intro it it' u e a
    simp only [steer.choose_loop3.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ln ▸ a⟩

end Refine.GlazeJoined.Steers
