import Refine.Yedoma.Proof.Import.Shares
import Refine.Yedoma.Proof.Key
import Refine.Mldsa.Proof.Parts
import Refine.SeedEngine.Proof.Wire
/-! # The owner's tests on a secret key -/
noncomputable section
namespace Refine.Yedoma.Import
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical ControlFlow
open Refine.SeedEngine (Matches Words64 Tape manyBelowQ manyBelowP pack digest oracle)
open Refine.Mldsa (Gives read)
open Common (Bytes q)
open Fips204 (Rq ml65 real skDecode power2Round modq matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed IsMatrix IsSecret used matrixOf)
open Refine.SeedEngine.Proof

theorem poly_ne (a b : Mldsa.Poly) (ha : Mldsa.Red a) (hb : Mldsa.Red b) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU32 a b ⦃ r => (r = true ↔ Mldsa.rq a ≠ Mldsa.rq b) ⦄ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 a.to_slice b.to_slice
    fun x y => by simp)
  have e' : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a b = ok r := by
    rw [← e]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  have same : a.to_slice = b.to_slice ↔ Mldsa.rq a = Mldsa.rq b := by
    rw [Slice.eq_iff, to_slice_val, to_slice_val]
    refine ⟨fun h => by rw [Aeneas.Std.Array.ext _ _ h], fun h => ?_⟩
    have la : a.val.length = 256 := a.property
    have lb : b.val.length = 256 := b.property
    refine List.ext_getElem (la.trans lb.symm) fun j h1 h2 => ?_
    have hj : j < 256 := la ▸ h1
    have := congrArg (fun v : Rq => (v[j]'hj).val) h
    simp only [Mldsa.rq, Vector.getElem_ofFn, ZMod.val_natCast, Nat.mod_eq_of_lt (ha j hj), Nat.mod_eq_of_lt (hb j hj)] at this
    rw [← getElem!_pos a.val j h1, ← getElem!_pos b.val j h2]
    exact UScalar.eq_of_val_eq this
  simp only [core.array.equality.PartialEqArray.ne, e', bind_tc_ok, spec_ok, decide_eq_true_eq, h, same]

theorem complete_spec (x : mldsa.encode.SecretParts) (t : Array Mldsa.Poly 6#usize) (ha : AllRed x.s2.val 6) (hz : AllRed x.t0.val 6)
    (ht : AllRed t.val 6) : yedoma.import.complete x t ⦃ d r => AllRed r.val 6 ∧ vq r.val 6 = Fips204.add (vq t.val 6) (vq x.s2.val 6) ∧
      (d = true ↔ vq x.t0.val 6 ≠ modq ((vq r.val 6).map (·.map fun x => (power2Round x).2))) ⦄ := by
  unfold yedoma.import.complete yedoma.import.complete_loop
  let sum (i : ℕ) : Rq := Vector.zipWith (· + ·) (Mldsa.rq t.val[i]!) (Mldsa.rq x.s2.val[i]!)
  refine index_loop _ (fun k (y : Array Mldsa.Poly 6#usize × Bool) => (∀ i < k, Mldsa.Red y.1.val[i]! ∧ Mldsa.rq y.1.val[i]! = sum i) ∧
    (∀ i, k ≤ i → y.1.val[i]! = t.val[i]!) ∧
    (y.2 = true ↔ ∃ i < k, Fips204.toRq ((sum i).map fun x => (power2Round x).2) ≠ Mldsa.rq x.t0.val[i]!)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨y, d⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < 6 := by simpa using hi
    dsimp only at h1 h2 h3
    simp only [yedoma.import.complete_loop.body, e, bind_tc_ok, ct.open_slice, lift]
    step as ⟨u, back, hu, hb⟩
    step with Mldsa.read_spec as ⟨v, hv⟩
    obtain rfl : u = t.val[i.val]! := by rw [← h2 _ le_rfl, hu, getElem!_pos]
    have := ht.2 _ hi
    have : Mldsa.Red v := hv ▸ ha.2 _ hi
    step as ⟨w, w1, w2⟩
    have g (j : ℕ) : (back w).val[j]! = if j = i.val then w else y.val[j]! := by rw [hb]; exact Mldsa.set_get y i w j hi
    step with Mldsa.read_spec as ⟨y1, hy1⟩
    step with Mldsa.read_spec as ⟨y2, hy2⟩
    step with Mldsa.read_spec as ⟨y3, hy3⟩
    obtain rfl : y3 = w := by rw [hy3, g, if_pos rfl]
    step with Mldsa.power2rounds_spec y3 w1 as ⟨hi1, lo, p1, p2, p3, p4⟩
    step with Mldsa.lifted_spec lo (p3.trans_lt (by decide)) as ⟨l, l1, l2⟩
    step with Mldsa.read_spec as ⟨y4, hy4⟩
    step with poly_ne l y4 l1 (hy4 ▸ hz.2 _ hi) as ⟨b, hb'⟩
    have ew : Mldsa.rq y3 = sum i.val := by rw [w2, hv]
    refine ⟨_, rfl, fun j hj => ?_, fun j hj => ?_, ?_⟩
    · dsimp only
      rw [g]
      split
      · rename_i c; exact ⟨w1, c ▸ ew⟩
      · exact h1 j (by omega)
    · dsimp only
      rw [g, if_neg (by omega)]; exact h2 j (by omega)
    · dsimp only
      rw [Bool.or_eq_true, h3, hb', l2, p4, ew, hy4]
      refine ⟨?_, fun ⟨j, hj, c⟩ => ?_⟩
      · rintro (⟨j, hj, c⟩ | c)
        exacts [⟨j, by omega, c⟩, ⟨_, by omega, c⟩]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c' | rfl
        exacts [.inl ⟨j, c', c⟩, .inr c]
  · rintro it it' ⟨y, d⟩ e ⟨h1, -, h3⟩
    dsimp only at h1 h3
    simp only [yedoma.import.complete_loop.body, e, bind_tc_ok]
    have ev : vq y.val 6 = Fips204.add (vq t.val 6) (vq x.s2.val 6) := Mldsa.vq_ext fun j hj => by
      rw [(h1 j hj).2, Fips204.add, Vector.getElem_zipWith, Mldsa.vq_getElem, Mldsa.vq_getElem]
    refine (spec_ok _).2 ⟨_, rfl, ⟨by simp, fun j hj => (h1 j hj).1⟩, ev, h3.trans ?_⟩
    have cell (j : ℕ) (hj : j < 6) : (modq ((vq y.val 6).map (·.map fun x => (power2Round x).2)))[j] =
        Fips204.toRq ((sum j).map fun x => (power2Round x).2) := by
      rw [modq, Vector.getElem_map, Vector.getElem_map, Mldsa.vq_getElem, (h1 j hj).2]
    refine ⟨fun ⟨j, hj, c⟩ E => c ?_, fun c => ?_⟩
    · rw [← cell j hj, ← E]; exact Mldsa.vq_getElem x.t0.val 6 j hj
    · by_contra n
      refine c (Mldsa.vq_ext fun j hj => ?_)
      rw [cell j hj]
      by_contra m
      exact n ⟨j, hj, fun E => m E.symm⟩

theorem listed_poly (a : Mldsa.Poly) (h : Mldsa.Red a) : (Mldsa.rq a).toList.map ZMod.val = nats a.val := by
  have la : a.val.length = 256 := a.property
  refine List.ext_getElem (by simp [la]) fun j h1 h2 => ?_
  have hj : j < 256 := by simpa using h1
  simp only [List.getElem_map, Vector.getElem_toList, Mldsa.rq, Vector.getElem_ofFn, ZMod.val_natCast, Nat.mod_eq_of_lt (h j hj), nats]
  rw [getElem!_pos a.val j (by omega)]
theorem listed_vq (v : List Mldsa.Poly) (n : ℕ) (h : AllRed v n) : listed (vq v n) = flat (v.take n) := by
  rw [listed, flat, List.flatMap_def, List.flatMap_def]
  congr 1
  have := h.1
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h1
  rw [List.getElem_map, List.getElem_map, Vector.getElem_toList, Mldsa.vq_getElem, listed_poly _ (h.2 i hi), List.getElem_take,
    getElem!_pos v i (by omega)]
theorem listed_residues {n : ℕ} (v : Vector Rq n) : Residues q (256 * n) (listed v) := by
  refine ⟨by simp [listed, List.length_flatMap, Nat.mul_comm], fun x hx => ?_⟩
  simp only [listed, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨_, -, y, -, rfl⟩ := hx
  exact ZMod.val_lt y
theorem flatten_get (L : List (List ℕ)) (h : ∀ l ∈ L, l.length = 256) (i : ℕ) : L.flatten[i]! = (L[i / 256]!)[i % 256]! := by
  induction L generalizing i with
  | nil => rfl
  | cons l L ih =>
    have hl := h l List.mem_cons_self
    rw [List.flatten_cons]
    by_cases c : i < 256
    · rw [List.getElem!_append_left _ _ _ (by omega), Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]; rfl
    · rw [List.getElem!_append_right _ _ _ (by omega), hl, ih (fun l m => h l (List.mem_cons_of_mem _ m)),
        show i / 256 = (i - 256) / 256 + 1 by omega, show i % 256 = (i - 256) % 256 by omega]
      rfl
theorem listed_get {n : ℕ} (v : Vector Rq n) {i : ℕ} (h : i < 256 * n) :
    (listed v)[i]! = ((v[i / 256]'(by omega))[i % 256]'(Nat.mod_lt _ (by decide))).val := by
  rw [listed, List.flatMap_def, flatten_get _ (by simp), getElem!_pos _ (i / 256) (by simp; omega),
    getElem!_pos _ (i % 256) (by simp; omega)]
  simp
theorem tag_bytes (a : Tag) : tagOf (bytes a.val) = a := Aeneas.Std.Array.ext _ _ (bytes_injective (by
  exact (bytes_arr 64#usize _).trans (ofFn_fix 64 _ (by simp))))
theorem tag_nil : tagOf [] = Array.repeat 64#usize 0#u8 := Aeneas.Std.Array.ext _ _ (bytes_injective ((bytes_arr 64#usize _).trans rfl))

theorem norm_small {n : ℕ} (v : Vector Rq n) : Fips204.norm (Fips204.centre v) < 2 ^ 31 := by
  refine (Fips204.norm_lt _ (by decide)).2 fun i j => ?_
  simp only [Fips204.centre, Fin.getElem_fin, Vector.getElem_map, Fips204.modpm, Common.modpm, q]
  split_ifs <;> omega
/-- All coefficients lie in [-4, 4]. -/
def Small (x : mldsa.encode.SecretParts) : Prop :=
  Fips204.norm (Fips204.centre (vq x.s1.val 5)) ≤ 4 ∧ Fips204.norm (Fips204.centre (vq x.s2.val 6)) ≤ 4

theorem checked_spec (W : Words64) (p : profile.Profile) (holders : Tag) (x : mldsa.encode.SecretParts) (sk : Bytes)
    (hx : IsSecret x (skDecode ml65 sk)) :
    yedoma.import.checked p holders x ⦃ r => Matches (fun g G => IsGroup g G ∧ Small x) r (checked (.of p) holders sk) ⦄ := by
  obtain ⟨er, -, et, r1, e1, r2, e2, r0, e0⟩ := hx
  have r1 : AllRed x.s1.val 5 := r1
  have r2 : AllRed x.s2.val 6 := r2
  have r0 : AllRed x.t0.val 6 := r0
  have e1 : vq x.s1.val 5 = modq (skDecode ml65 sk).s1 := e1
  have e2 : vq x.s2.val 6 = modq (skDecode ml65 sk).s2 := e2
  have e0 : vq x.t0.val 6 = modq (skDecode ml65 sk).t0 := e0
  unfold yedoma.import.checked checked
  simp only [lift, bind_tc_ok, ct.open, Array.to_slice_mut, uncurry_apply_pair]
  step with Mldsa.vector_norm_spec x.s1.to_slice 5#usize (by rw [to_slice_val]; exact r1) as ⟨n1, h1⟩
  step with Mldsa.vector_norm_spec x.s2.to_slice 6#usize (by rw [to_slice_val]; exact r2) as ⟨n2, h2⟩
  have h1 : n1.val = Fips204.norm (Fips204.centre (vq x.s1.val 5)) := by rw [h1, to_slice_val]; rfl
  have h2 : n2.val = Fips204.norm (Fips204.centre (vq x.s2.val 6)) := by rw [h2, to_slice_val]; rfl
  have b1 : n1.val < 2 ^ 31 := h1 ▸ norm_small _
  have b2 : n2.val < 2 ^ 31 := h2 ▸ norm_small _
  step with Mldsa.larger_spec n1 n2 b1 b2 as ⟨n, hn⟩
  step as ⟨top, htop⟩
  have ht : top.val = if 4 < n.val then 1 else 0 := by
    rw [htop]; exact Scalar.top_of_sub (k := 31) rfl (by simp) (by omega)
  rw [← e1, ← e2, ← e0, ← er, ← et, ← h1, ← h2]
  split
  · rw [if_neg]
    · exact (spec_ok _).2 rfl
    · rintro ⟨c1, c2, -⟩
      exact bne_iff_ne.1 ‹(top != 0#u32) = true› (UScalar.eq_of_val_eq (by rw [ht, if_neg (by omega)]; rfl))
  have small : n.val ≤ 4 := by
    by_contra c
    exact ‹¬ (top != 0#u32) = true› (bne_iff_ne.2 fun e => by rw [e, if_pos (by omega)] at ht; cases ht)
  step with Mldsa.expand_a_exact as ⟨m, hm, _⟩
  step as ⟨s5, hs5, ls5⟩
  have hs5 : s5.val = x.s1.val.take 5 := by rw [hs5]; simp [List.slice]
  have q5 : vq s5.val 5 = vq x.s1.val 5 := Mldsa.vq_ext fun j hj => by rw [Mldsa.vq_getElem, hs5]; simp_lists
  have a5 : AllRed s5.val 5 := ⟨by rw [hs5]; simp, fun j hj => by
    have : s5.val[j]! = x.s1.val[j]! := by rw [hs5]; simp_lists
    exact this ▸ r1.2 j hj⟩
  step with Mldsa.times_spec m _ s5 (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).to_slice hm a5
    (by rw [to_slice_val, Array.repeat_val, List.length_replicate]; exact le_rfl) as ⟨u, u1, u2, u3⟩
  have lu : u.val.length = 6 := by simpa using u3.1
  have fu := Array.from_slice_val (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)) u lu
  step with complete_spec x _ r2 r0 (by rw [fu]; exact u1) as ⟨d, t, t1, t2, t3⟩
  have eT : Fips204.add ((matrixVectorNTT (matrixOf ml65 real used (bytes x.rho.val)) ((vq x.s1.val 5).map ntt)).map intt)
      (vq x.s2.val 6) = vq t.val 6 := by
    rw [t2, fu, ← q5]
    exact congrArg (fun y : Vector Rq 6 => Fips204.add y (vq x.s2.val 6)) u2.symm
  have eL : listed (vq t.val 6) = flat t.val := by rw [listed_vq _ _ t1, List.take_of_length_le (by simp)]
  erw [eT]
  rw [eL, tag_nil]
  refine spec_bind ((Proof.onGroups W).1 p holders _ x.rho t (eL ▸ listed_residues _)) fun o ho => ?_
  generalize hG : (⟨.of p, holders, Array.repeat 64#usize 0#u8, bytes x.rho.val, flat t.val⟩ : Group) = G at ho ⊢
  by_cases ex : G.Expands
  swap
  · rw [if_neg ex] at ho
    cases ho
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]
    rw [if_neg fun c => ex c.2.2.1]; rfl
  rw [if_pos ex] at ho
  cases ho
  rename_i g hg
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, array_ne]
  have tr : g.tr = x.tr ↔ G.tr = bytes x.tr.val := by
    rw [← hg.2, ← hg.1.key.2, bytes_inj]
    exact ⟨fun e => by rw [e], fun e => Aeneas.Std.Array.ext _ _ e⟩
  split
  · rw [if_neg fun c => t3.1 ‹_› c.2.2.2.1.symm]; exact (spec_ok _).2 rfl
  split
  · rw [if_neg fun c => of_decide_eq_true ‹decide (g.tr ≠ x.tr) = true› (tr.2 c.2.2.2.2)]; exact (spec_ok _).2 rfl
  have same : g.tr = x.tr := by
    by_contra c; exact ‹¬ decide (g.tr ≠ x.tr) = true› (decide_eq_true c)
  rw [if_pos ⟨by omega, by omega, ex, by by_contra c; exact ‹¬ d = true› (t3.2 (Ne.symm c)), tr.1 same⟩]
  exact (spec_ok _).2 ⟨hg, by omega, by omega⟩

end Refine.Yedoma.Import
