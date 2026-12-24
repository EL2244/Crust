import Refine.Glaze.Proof.Steer.Choose
import Refine.Glaze.Proof.Steer.Best
import Refine.Glaze.Proof.Steer.Table
import Refine.Mldsa.Proof.Encode
/-! # Steering -/
noncomputable section
namespace Refine.Glaze.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow Finset Steering
open Common (Bytes Fq q)
open Fips204 (R Rq real toRq decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop centre1 Poly intProduct)
open Ans (q_eq get_set)
open Comb (vec_read format_set)

/-- The pick on V = W + A U, before U_0 is put in. -/
def chosen (S : Steering.Key) (mu : Bytes) (V : ℕ → ℕ → ℤ) (o : ℕ × ℕ) (first : Bool) : Option Pick :=
  let hi k i := (decompose S.P (V k i : Fq)).1
  let lo k i := (decompose S.P (V k i : Fq)).2
  (if first then (passing S hi lo mu 64).head? else (passing S hi lo mu 64).argmin fun ch =>
    hintScore S lo ch (pickAt S hi lo mu o ch).c).map (pickAt S hi lo mu o ·)
theorem steer_placed (S : Steering.Key) (mu x T) (h : x.length = S.P.k * 256) : Steering.steer S mu x T =
    let y := placed S (Steering.image S x T)
    (chosen S mu y.2.1 y.1 (x[0]! % 16 = 0)).map fun p => { p with first := y.2.2 } := by
  unfold Steering.steer
  rw [if_neg (not_not.2 h)]
  generalize placed S (Steering.image S x T) = y
  obtain ⟨o, V, U⟩ := y
  simp only [chosen, passing, pickAt, Option.map_map, decide_eq_true_eq, Function.comp_def]
theorem steer_eq (S : Steering.Key) (mu x T) (h : x.length = S.P.k * 256) (hf : S.file = none) (X : Fips204.Xof := real) :
    Steering.steer S mu x T X =
    let o := best S (Steering.image S x T)
    let hi k i := (decompose S.P (moved S (Steering.image S x T) o k i : Fq)).1
    let lo k i := (decompose S.P (moved S (Steering.image S x T) o k i : Fq)).2
    (if x[0]! % 16 = 0 then (passing S hi lo mu 64 X).head? else (passing S hi lo mu 64 X).argmin fun ch =>
      hintScore S lo ch (pickAt S hi lo mu o ch X).c).map (pickAt S hi lo mu o · X) := by
  simp only [Steering.steer, placed, hf, if_neg (not_not.2 h), passing, pickAt]
theorem chosen_held (S : Steering.Key) : chosen (held S) = chosen S := by
  have n (lo m) : near (held S) lo m = near S lo m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [near, near, ih]; rfl
  have m (lo) : move (held S) lo = move S lo := by unfold move; rw [n]
  have w (hi lo ch) : w1 (held S) hi lo ch = w1 S hi lo ch := by unfold w1; rw [m]; rfl
  have s (lo) : hintScore (held S) lo = hintScore S lo := by unfold hintScore; rw [m]; rfl
  funext mu V o first
  simp only [chosen, passing, s, w]
  unfold pickAt
  simp only [w]
  rfl
theorem placed_range (S W) : ((placed S W).1.1 < 8 ∧ (placed S W).1.2 < 512) ∧ (∀ k i, 0 ≤ (placed S W).2.1 k i ∧ (placed S W).2.1 k i < q) ∧
    ∀ u ∈ (placed S W).2.2, Small 23 u := by
  unfold placed
  cases S.file with
  | none => exact ⟨best_lt S W, fun k i => mod_range (W k i + _ + _), nofun⟩
  | some F =>
    refine ⟨least_lt (centredScore S W F), fun k i => mod_range (W k i + _ + _), fun u hu v hv => ?_⟩
    rw [← Option.some.inj hu] at hv
    obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem hv
    simp only [Vector.getElem_ofFn, Common.modpm, q_eq, abs_lt]
    omega
theorem chosen_mem {p : Prop} [Decidable p] {l : List ℕ} {f : ℕ → ℤ} {x} (e : (if p then l.head? else l.argmin f) = some x) : x ∈ l := by
  split at e
  · exact List.mem_of_mem_head? e
  · exact List.argmin_mem e
theorem pickAt_ok (S : Steering.Key) (ht : S.P.tau ≤ 64) (hi lo mu) (o : ℕ × ℕ) (lt : o.1 < 8 ∧ o.2 < 512) {ch}
    (ad : ch ∈ passing S hi lo mu 64) : let y := pickAt S hi lo mu o ch
    y.Ok S.P.k ∧ y.ct.take (S.P.lambda / 4) = real.h (mu ++ w1Encode S.P (.ofFn fun k => y.w1[k.val]!)) (S.P.lambda / 4) ∧
    (∀ c ∈ Fips204.sampleInBall S.P real used (y.ct.take (S.P.lambda / 4)), y.c = c) ∧ Admits S y.c := by
  refine ⟨⟨lt.2, lt.1.trans (by decide), Vector.length_toList, ball_small _ _ _ ht _, nofun⟩, ?_, fun a ha => ?_,
    of_decide_eq_true (List.mem_filter.1 ad).2⟩
  · have : (Vector.ofFn fun k : Fin S.P.k => (pickAt S hi lo mu o ch).w1[k.val]!) = w1 S hi lo ch := Vector.ext fun k hk => by
      rw [Vector.getElem_ofFn, pickAt, getElem!_pos _ _ (by simpa using hk), Vector.getElem_toList]
    rw [this, pickAt, commitment, List.take_left' (Fips204.h_length _ _)]
  · rw [Option.mem_def, Mldsa.sampleInBall_total] at ha
    split at ha
    · rw [← Option.some.inj ha, pickAt, challenge]
    · cases ha
theorem picks_ok (S : Steering.Key) (ht : S.P.tau ≤ 64) (mu x T) : ∀ y ∈ Steering.steer S mu x T,
    y.Ok S.P.k ∧ y.ct.take (S.P.lambda / 4) = real.h (mu ++ w1Encode S.P (.ofFn fun k => y.w1[k.val]!)) (S.P.lambda / 4) ∧
    (∀ c ∈ Fips204.sampleInBall S.P real used (y.ct.take (S.P.lambda / 4)), y.c = c) ∧ Admits S y.c := by
  intro y hy
  by_cases c : x.length = S.P.k * 256
  swap
  · rw [Steering.steer, if_pos c] at hy; cases hy
  rw [steer_placed _ _ _ _ c] at hy
  obtain ⟨_, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨ch, e, rfl⟩ := Option.map_eq_some_iff.1 hz
  have pr := placed_range S (Steering.image S x T)
  obtain ⟨⟨a, b, c, d, -⟩, g⟩ := pickAt_ok S ht _ _ mu _ pr.1 (chosen_mem e)
  exact ⟨⟨a, b, c, d, fun u hu => (pr.2.2 u hu).mono (by decide)⟩, g⟩
theorem parts_range (f : params.Format) (r : Fq) : (0 ≤ (decompose (par (setOf f)) r).1 ∧ (decompose (par (setOf f)) r).1 < 16) ∧
    |(decompose (par (setOf f)) r).2| < 2 ^ 30 := by
  have := Fips204.decompose_range (Mldsa.par_stock (setOf f)) r
  have g : (q - 1) / (2 * (par (setOf f)).gamma2) = 16 := by cases f <;> decide
  rw [g, gamma_eq] at this
  generalize decompose (par (setOf f)) r = y at this ⊢
  obtain ⟨a, b⟩ := y
  dsimp only at this ⊢
  rw [abs_lt]; omega

theorem choose_top {T S} (h : TableIs T S) (mu) (wd : Slice Ints) (V) (hd : Has i64 wd.val S.P.k V) (hV : ∀ k i, 0 ≤ V k i ∧ V k i < q)
    (first : Bool) (e b : Usize) :
    steer.choose T mu wd first e b ⦃ r => r.map pickOf = chosen S (bytes mu.val) V (b.val, e.val) first ⦄ := by
  have k6 := h.k.1
  unfold steer.choose
  step as ⟨n, en⟩
  rw [← h.format.1] at en
  step with rows_spec core.clone.CloneU32 (fun _ => rfl) 0#u32 n as ⟨hi, l1, _⟩
  step with rows_spec core.clone.CloneI64 (fun _ => rfl) 0#i64 n as ⟨lo, l2, _⟩
  step with parts_spec T.format wd hi lo n _ (en ▸ hd) hV l1 l2 as ⟨hi1, lo1, h1, h2⟩
  have pr := parts_range T.format
  rw [en, ← h.format.1] at h1 h2
  rw [← h.format.1] at pr
  refine spec_bind (?_ : WP.spec _ fun a : Std.Array (Usize × Usize) 6#usize => ∀ j < 6, place a.val[j]! =
    (near S (fun k i => (decompose S.P (V k i : Fq)).2) 6)[j]!) fun nr hn => ?_
  · unfold steer.nearest
    have ln : lo1.deref.len.val = S.P.k := by simpa using h2.1
    step with rows_spec core.clone.CloneBool (fun _ => rfl) false lo1.deref.len as ⟨tk, l3, z3⟩
    exact near_spec (by omega) lo1.deref (by rw [deref_val]; exact h2) (fun _ _ => (pr _).2) tk _ ln (ln ▸ l3) (ln ▸ z3) _
  exact spec_mono (choose_spec h mu n b e en hi1 lo1 _ _ h1 (fun _ _ => (pr _).1) h2 (fun _ _ => (pr _).2) nr hn _) fun r hr => hr

theorem with_image_spec {T S} (h : Serves T S) (mu) (x : Slice (Std.Array U16 256#usize)) (t : Usize) (ht : t.val < 2 ^ 16) :
    steer.steer_with_image T mu x t ⦃ r => r.map (pickOf ·.1) = Steering.steer S (bytes mu.val) (cellsOf x.val) t.val ∧
      ∀ y ∈ r, Has i64 y.2.val S.P.k (placed S (Steering.image S (cellsOf x.val) t.val)).2.1 ⦄ := by
  obtain ⟨h, hf⟩ := h
  have k6 : 6 ≤ S.P.k := h.k.1
  unfold steer.steer_with_image
  step as ⟨n, en⟩
  rw [← h.format.1] at en
  replace en : n.val = S.P.k := en
  split
  · rename_i c
    have c : x.val.length ≠ S.P.k := fun e => by simp [UScalar.eq_of_val_eq (show x.len.val = n.val by simp [e, en])] at c
    rw [Steering.steer, if_pos (by rw [cells_length]; omega)]
    exact (spec_ok _).2 ⟨rfl, nofun⟩
  rename_i c
  have c : x.val.length = S.P.k := by rw [← en]; simpa using c
  rw [steer_placed _ _ _ _ (by rw [cells_length, c])]
  step with summed_spec S T.cell h.cell x t ht as ⟨w, hw⟩
  rw [c] at hw
  have pr := placed_range S (Steering.image S (cellsOf x.val) t.val)
  refine spec_bind (?_ : WP.spec _ fun y : _ × Usize × Usize × Vec Ints × Option Ints => y.1 = T.centred ∧
    let z := placed S (Steering.image S (cellsOf x.val) t.val)
    (y.2.1.val, y.2.2.1.val) = z.1 ∧ Has i64 y.2.2.2.1.val S.P.k z.2.1 ∧ y.2.2.2.2.map ip = z.2.2) ?_
  · unfold Files at hf
    cases e : S.file with
    | none =>
      rw [e] at hf
      rw [held_none e] at h
      simp only [hf, placed, e]
      step with best_offset_spec h w.deref _ (by rw [deref_val]; exact hw) (fun k _ i _ => (image_range ..).2) as ⟨b, e, eb⟩
      have lt := best_lt S (Steering.image S (cellsOf x.val) t.val)
      rw [← eb] at lt ⊢
      step with shifted_spec h w.deref _ (by rw [deref_val]; exact hw) b e lt.1 lt.2 as ⟨wd, hd⟩
      exact ⟨hd, rfl⟩
    | some F =>
      rw [e] at hf
      obtain ⟨f, first, ec, f1, f2⟩ := hf
      simp only [ec]
      step with best_centred_spec _ h e f1 first.deref (by rw [deref_val]; exact f2) w.deref (by rw [deref_val]; exact hw)
        (fun k i => (image_range ..).2) as ⟨b, e, v, u, g1, g2, g3⟩
      exact ⟨g1, g2, g3⟩
  rintro ⟨_, b, e, wd, u⟩ ⟨rfl, g1, g2, g3⟩
  dsimp only at g1 g2 g3 ⊢
  step with slice_read x 0#usize (by show 0 < _; omega) as ⟨a3, e3⟩
  step with Mldsa.read_spec a3 0#usize (by decide) as ⟨i1, e1⟩
  simp only [lift, bind_tc_ok]
  step with choose_top h mu wd.deref _ (by rw [deref_val]; exact g2) pr.2.1 _ e b as ⟨r, hr⟩
  have c0 := cells_get x.val 0 0 (by omega) (by decide)
  have bit : (i1 &&& 15#u16) = 0#u16 ↔ (cellsOf x.val)[0]! % 16 = 0 := by
    rw [show (cellsOf x.val)[0]! = i1.val from c0.trans (by rw [e1, e3]), ← Nat.and_two_pow_sub_one_eq_mod i1.val 4, UScalar.eq_equiv]
    simp
  rw [chosen_held, decide_eq_decide.2 bit, g1] at hr
  rw [← hr, ← g3]
  cases r with
  | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  | some p =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, fun y hy => by cases hy; exact g2⟩
theorem steer_spec {T S} (h : Serves T S) : SteersAs T S := fun mu x t ht => by
  unfold steer.steer
  step with with_image_spec h mu x t ht as ⟨r, hr, _⟩
  rw [← hr]
  rcases r with _ | ⟨p, v⟩ <;> simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]

theorem pk_back (P : Fips204.Params) (rho : Bytes) (hr : rho.length = 32) (t : Vector R P.k)
    (ht : ∀ (k : Fin P.k) (i : Fin 256), 0 ≤ t[k][i] ∧ t[k][i] < 2 ^ 10) :
    Fips204.pkDecode P (Fips204.pkEncode P rho t) = (rho, t) ∧ (Fips204.pkEncode P rho t).length = 32 + 320 * P.k := by
  have hd : Fips204.bitlen (q - 1) - Fips204.d = 10 := by rw [Fips204.bitlens.1]; rfl
  have b2 : Fips204.bitlen (2 ^ 10 - 1) = 10 := by have := Fips204.bitlens.2.1; rwa [hd] at this
  have len (w : R) : (Fips204.simpleBitPack w (2 ^ 10 - 1)).length = 32 * 10 := by rw [Fips204.simpleBitPack_length, b2]
  simp only [Fips204.pkEncode, Fips204.pkDecode, hd, Prod.mk.injEq]
  refine ⟨⟨Fips204.part_append_left _ _ hr, Vector.ext fun i hi => ?_⟩, ?_⟩
  · rw [Vector.getElem_ofFn, Fips204.part_append_right _ _ _ _ hr, ← List.append_nil (List.flatMap _ t.toList),
      Fips204.part_flatMap _ _ _ len _ i (by simpa using hi), Vector.getElem_toList]
    refine Fips204.simpleBitUnpack_pack _ _ fun j => ?_
    have := ht ⟨i, hi⟩ j
    rw [b2]
    simp only [Fin.getElem_fin] at this ⊢
    omega
  · rw [List.length_append, hr, Fips204.length_flatMap_const _ _ _ len, Vector.length_toList]
end Refine.Glaze.Steer
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow Steer Steering
open Fips204 (R real)
open Mldsa (par vi used Poly)
open Comb (format_set)

theorem steers : Steers := fun p A dev cell h =>
  ⟨spec_mono (table_new_spec p A dev cell h) fun _ hT => steer_spec hT.2,
    fun f F hF => spec_mono (table_centred_spec p A dev cell h f F hF) fun _ hT => steer_spec hT.2⟩
theorem picks : Picks := fun f _ _ _ _ _ mu x T => picks_ok _ (tau_le f) mu x T
theorem admitted : Admitted := ⟨fun f c _ _ _ _ _ hc => admissible_spec f _ ⟨rfl, rfl⟩ c hc, admits_iff⟩
theorem signs : Signs := by
  intro _ g A hw hP P hA t0 dev cell file M x T pick y σ e ec v hv
  obtain ⟨h1, h2, -⟩ := picks _ A t0 dev cell file _ x T _ e.symm
  rw [Comb.w1_eq pick _ h1.2.2.1] at h2
  rw [Fips204.verify, if_neg (by simp)] at hv
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hv
  refine congrArg some (accepted g A hw hP hA pick y _ σ h1 h2 ec u ?_)
  rw [hP.tr, List.append_assoc]
  exact hu
theorem publics : Publics := by
  intro f rho t1 t0 P hk ht
  have k8 := (k_le f).2
  have len : P.pkLen = 32 + 320 * P.k := by cases f <;> decide
  have lt (r : ℕ) (hr : r < P.k) (i : ℕ) (hi : i < 256) : 0 ≤ ((t1.val[r]!).val[i]!).val ∧ ((t1.val[r]!).val[i]!).val < 2 ^ 10 := by
    have hr' : r < t1.val.length := hr.trans_le hk
    rw [← ip_get _ _ hi, getElem!_pos _ r hr']
    exact ht _ (List.getElem_mem _) _ (Vector.getElem_mem hi)
  unfold fips.Public.from_parts
  simp only [format_set, bind_tc_ok, lift]
  step as ⟨k, ek⟩
  step with Mldsa.expand_a_exact (setOf f) rho as ⟨a, ha, _⟩
  refine spec_bind (?_ : WP.spec _ fun v : Vec Poly => Has u32 v.val P.k fun r i => ((t1.val[r]!).val[i]!).val) fun high hh => ?_
  · unfold fips.Public.from_parts_loop0
    refine index_loop _ (fun n (v : Vec Poly) => Has u32 v.val n fun r i => ((t1.val[r]!).val[i]!).val) _ _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_
    · rintro r it it' v hr e ⟨h1, h2⟩
      have hr : r.val < P.k := ek ▸ hr
      simp only [fips.Public.from_parts_loop0.body, e, bind_tc_ok]
      unfold fips.Public.from_parts_loop0_loop0
      refine spec_bind (fill_loop _ (fun i (y : U32) => (y.val : ℤ) = ((t1.val[r.val]!).val[i]!).val) _ _ _ (by simp) (by simp) ?_ ?_) ?_
      · intro i it it' y _ hi e _ _
        have hi : i.val < 256 := hi
        simp only [fips.Public.from_parts_loop0_loop0.body, e, bind_tc_ok, lift]
        step with slice_read t1 r (hr.trans_le hk) as ⟨b, eb⟩
        step with Mldsa.read_spec b i hi as ⟨z, ez⟩
        have := lt _ hr _ hi
        rw [← eb, ← ez] at this ⊢
        step as ⟨y', ey⟩
        refine ⟨_, ?_, by rw [ey]⟩
        rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
      · intro it it' y e; simp [fips.Public.from_parts_loop0_loop0.body, e]
      · rintro p ⟨hp, -⟩
        step as ⟨v', ev⟩
        refine ⟨_, rfl, by rw [ev]; simp [h1], fun x hx i hi => ?_⟩
        rw [ev]
        by_cases c : x = r.val
        · rw [c, getElem!_pos (v.val ++ [p]) _ (by simp [h1]), List.getElem_append_right (by omega)]
          simp only [h1, Nat.sub_self, List.getElem_cons_zero]
          exact hp i (Nat.zero_le _) hi
        · rw [getElem!_pos (v.val ++ [p]) _ (by simp [h1]; omega), List.getElem_append_left (by omega), ← getElem!_pos v.val x (by omega)]
          exact h2 x (by omega) i hi
    · rintro it it' v e h
      simp only [fips.Public.from_parts_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ek ▸ h⟩
  have under (m : ℕ) (hm : 1024 ≤ m) : Mldsa.AllUnder m high.val P.k := ⟨hh.1.ge, fun r hr i hi => by
    have := hh.2 r hr i hi; have := lt r hr i hi; dsimp only [u32] at *; omega⟩
  have eV : vi high.val P.k = .ofFn fun r => ip t1.val[r.val]! := Vector.ext fun r hr => by
    rw [vi, Vector.getElem_ofFn, Vector.getElem_ofFn]
    exact Mldsa.ri_ext fun i hi => (hh.2 r hr i hi).trans (ip_get _ _ hi).symm
  obtain ⟨back, pl⟩ := pk_back P (bytes rho.val) (by simp) (.ofFn fun r => ip t1.val[r.val]!) fun r i => by
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, ip_get]; exact lt _ r.2 _ i.2
  step as ⟨n, en⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun pk ⟨_, lp⟩ => ?_
  simp only [alloc.vec.Vec.deref_mut]
  have lp' : pk.slice.val.length = P.pkLen := by rw [← en, ← lp]; rfl
  step with Mldsa.pk_encode_spec (setOf f) rho (alloc.vec.Vec.deref high) pk.slice (by rw [deref_val]; exact under _ le_rfl) lp'.ge as ⟨s5, w5⟩
  rw [deref_val, eV] at w5
  have e5 := w5.whole (by rw [pl, lp', len])
  step as ⟨tr, etr⟩
  step with alloc.slice.Slice.to_vec_spec _ t0 (fun x _ => clone_array core.clone.CloneI64 (fun _ => rfl) x) as ⟨v, ev⟩
  have tx : text (⟨s5⟩ : Vec U8) = Fips204.pkEncode P (bytes rho.val) (.ofFn fun r => ip t1.val[r.val]!) := e5
  refine ⟨congrArg Slice.val ev.symm, tx, by rw [tx, back], fun g eg ef hu => ?_⟩
  subst ef
  have pkv : (setting g).pk = Fips204.pkEncode P (bytes rho.val) (.ofFn fun r => ip t1.val[r.val]!) := by rw [← tx, setting, eg]; rfl
  refine ⟨by rw [eg], ?_, by rw [eg]; exact ha, ⟨by rw [eg]; exact under _ (by decide), by rw [pkv, back, eg]; exact eV⟩, ?_, hu,
    by rw [pkv, back, eg]⟩
  · rw [len, ← pl, ← pkv]; simp [setting]
  · rw [deref_val] at etr
    rw [pkv, ← tx, setting, eg]; exact etr

end Refine.Glaze
