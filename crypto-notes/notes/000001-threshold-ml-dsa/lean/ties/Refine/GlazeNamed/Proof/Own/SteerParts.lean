import Refine.GlazeNamed.Proof.Own.SteerOrder
import Refine.Glaze.Proof.Pins
import Refine.Glaze.Proof.Nonce.Near
import Fips204.Proof.Model
/-! # Offsets, phases and scores of steering -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Out Pad rot ringMul lowBits highBits low Mat modq)
open Common.KeyOnly (Public)
open Fips204 (R ml65)
open Mldsa (used intProduct)
open _root_.JointTest (Chal Rules offsetOf summed seedOf Fit polyMul conjugate largest bySize trim edges least column onColumn rowZero)
open Finset

/-- The function on ℕ that a ring element gives. -/
def lifted {S : Type} [Zero S] (a : Fin 256 → S) (i : ℕ) : S := if h : i < 256 then a ⟨i, h⟩ else 0
theorem twist_eq {S : Type} [CommRing S] (a : Fin 256 → S) (k e : Fin 256) : (if e ≤ k then a (k - e) else -a (k - e)) =
    if e.val ≤ k.val then lifted a (k - e) else -lifted a (k + 256 - e) := by
  have := k.isLt; have := e.isLt
  by_cases c : e ≤ k
  · have c' : e.val ≤ k.val := c
    rw [if_pos c, if_pos c', lifted, dif_pos (by omega)]
    exact congrArg a (Fin.ext (by rw [Fin.sub_val_of_le c]))
  · have c' : ¬ e.val ≤ k.val := c
    rw [if_neg c, if_neg c', lifted, dif_pos (by omega)]
    exact congrArg (fun x => -a x) (Fin.ext (by rw [Fin.coe_sub_iff_lt.2 (not_le.1 c)]; dsimp only; omega))
/-- The product of a with ± X^e. -/
theorem times_mono {S : Type} [CommRing S] (a v : Fin 256 → S) (g : ℕ) (hg : g < 512)
    (hv : ∀ e, v e = if g = e.val then 1 else if g = e.val + 256 then -1 else 0) (k : Fin 256) :
    ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) * v e =
      (Steering.sign g : ℤ) * if g % 256 ≤ k.val then lifted a (k - g % 256) else -lifted a (k + 256 - g % 256) := by
  rw [sum_eq_single ⟨g % 256, Nat.mod_lt _ (by norm_num)⟩ (fun e _ ne => ?_) (by simp), twist_eq, hv, Steering.sign, mul_comm]
  · dsimp only
    by_cases c : g < 256
    · rw [if_pos (by omega), if_pos c]; simp
    · rw [if_neg (by omega), if_pos (by omega), if_neg c]; simp
  · have : e.val ≠ g % 256 := fun c => ne (Fin.ext c)
    have := e.isLt
    rw [hv, if_neg (show ¬ g = e.val by omega), if_neg (show ¬ g = e.val + 256 by omega), mul_zero]
theorem rot_get {S : Type} [CommRing S] (g : ZMod 512) (v : Common.Vec 6 S) (x : Fin (6 * 256)) (f : ℕ → ℤ)
    (h : ∀ i : Fin 256, v (finProdFinEquiv (x.divNat, i)) = f i) :
    rot g v x = ((Steering.sign g.val * Steering.turn f (g.val % 256) (x.val % 256) : ℤ) : S) := by
  have hx : x.val % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hg : g.val % 256 < 256 := Nat.mod_lt _ (by norm_num)
  rw [rot, Common.scale, Fips204.ringMul_eq, Fips204.mul1_comm]
  refine (times_mono _ _ g.val (ZMod.val_lt g) (fun e => by split_ifs <;> simp) _).trans ?_
  simp only [Steering.turn, Fin.coe_modNat, lifted, Fips204.Ntt.elt, h]
  push_cast
  split
  · rw [dif_pos (by omega)]
  · rw [dif_pos (by omega)]

theorem turn_eq (g : ZMod 512) (u : Fin 256 → ℤ) (f : ℕ → ℤ) (h : ∀ i : Fin 256, f i = u i) (p : Fin 256) :
    JointTest.turn g u p = Steering.sign g.val * Steering.turn f (g.val % 256) p := by
  have l (i : ℕ) (hi : i < 256) : lifted u i = f i := by rw [lifted, dif_pos hi]; exact (h ⟨i, hi⟩).symm
  have hg : g.val % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have := p.isLt
  refine congrArg (_ * ·) ((twist_eq u p (Fin.ofNat _ g.val)).trans ?_)
  simp only [Fin.val_ofNat, Steering.turn]
  split
  · exact l _ (by omega)
  · rw [l _ (by omega)]

variable {k : Public} {col : ℕ → ℕ → ℕ → ℤ} {t0 : List R} {n dev : ℕ} {cell : ℤ} {F : Option Steering.File} {ten : Bool} {w : Pad 11}
/-- The key of steering at ML-DSA-65. -/
abbrev key65 (cell : ℤ) (dev : ℕ) (col : ℕ → ℕ → ℕ → ℤ) (t0 : List R) (F : Option Steering.File) : Steering.Key := ⟨ml65, 4476, cell, dev, col, t0, F⟩
def Cols (k : Public) (col : ℕ → ℕ → ℕ → ℤ) : Prop := ∀ (r : Fin 6) (s : Fin 5) (x : Fin 256), col s r x = (k.1.2 r s x).val
theorem cast_val (x : ℤ) : (((x : Fq).val : ℕ) : ℤ) = x % q := ZMod.val_intCast x
theorem image_eq (x : Fin (6 * 256)) :
    Steering.image (key65 (cellOf ten) dev col t0 F) (padList ten w) n (x.val / 256) (x.val % 256) = (summed ten n w x).val := by
  have e : x.val / 256 * 256 + x.val % 256 = x.val := by omega
  rw [Steering.image, ← cast_val, e, padList, getElem!_pos _ _ (by rw [List.length_ofFn]; exact x.isLt), List.getElem_ofFn, summed]
  cases ten
  · simp only [cellOf, trim, Bool.false_eq_true, if_false]
    rw [show (n : ℤ) * ((4092 : ℕ) : ℤ) / 2 = 2046 * n by omega]
    push_cast
    rw [mul_comm]
  · have := ZMod.val_lt (w x)
    simp only [cellOf, trim, if_true]
    rw [show (n : ℤ) * ((8184 : ℕ) : ℤ) / 2 = 4092 * n by omega, ZMod.val_cast_of_lt (show 2 * ((w x).val / 2) < 2 ^ 11 by omega)]
    generalize (w x).val / 2 = y
    push_cast
    rw [show (4092 : Fq) * (2 * y) = y * 8184 by ring]
theorem phase_eq (v : Common.Vec 6 Fq) (x) : JointTest.phase v x = (Steering.phase (v x).val : ℤ) := by
  rw [Steering.phase, show ((2 : ℤ) ^ 16) = (65536 : ℕ) from rfl, ZMod.intCast_mod, JointTest.phase]
  norm_cast
theorem coarse_eq (v : ℤ) : JointTest.coarse v = (Steering.coarse v : ℤ) := by
  have := ZMod.val_intCast (n := 65536) (v + 8)
  rw [JointTest.coarse, show (v : ZMod 65536) + 8 = ((v + 8 : ℤ) : ZMod 65536) by push_cast; rfl, ← Int.cast_natCast,
    ZMod.intCast_eq_intCast_iff', Steering.coarse]
  generalize ((v + 8 : ℤ) : ZMod 65536).val = y at this
  omega
/-- An index of the game, as the code names it. -/
def indexOf (o : ZMod 512 × Fin 8) : ℕ × ℕ := (o.2.val, o.1.val)
theorem edges_eq (first second : Common.Vec 6 (ZMod 65536)) (e : ZMod 512) (f s : ℕ → ℕ → ℤ)
    (hf : ∀ x : Fin (6 * 256), first x = f (x.val / 256) (x.val % 256))
    (hs : ∀ (x : Fin (6 * 256)) (i : Fin 256), second (finProdFinEquiv (x.divNat, i)) = s (x.val / 256) i) :
    (edges dev first second e : ℤ) = ∑ a ∈ range 6, ∑ i ∈ range 256,
      let u := (Steering.coarse (f a i + 2048) + Steering.coarse (Steering.sign e.val * Steering.turn (s a) (e.val % 256) i)) % 256
      max (Steering.reach (key65 cell dev col t0 F) - min u (256 - u)) 0 ^ 2 := by
  have r : Steering.reach (key65 cell dev col t0 F) = ((dev ^ 2 + 49 * 2 ^ 26 / 12).sqrt * 24 / 10 * 2 ^ 16 / q / 16 : ℕ) := by
    have e : ((dev : ℤ) ^ 2 + ((49 : ℕ) : ℤ) * 2 ^ 26 / 12).toNat = dev ^ 2 + 49 * 2 ^ 26 / 12 :=
      Int.toNat_natCast (dev ^ 2 + 49 * 2 ^ 26 / 12)
    rw [Steering.reach, show (key65 cell dev col t0 F).P.tau = 49 from rfl, e]
    norm_cast
  rw [sum_grid, edges, Nat.cast_sum, r]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [rot_get _ _ x _ (hs x), hf, show (2048 : ZMod 65536) = ((2048 : ℤ) : ZMod 65536) from rfl, ← Int.cast_add, coarse_eq, coarse_eq,
    ← Int.cast_add]
  generalize Steering.coarse _ + Steering.coarse _ = u
  have := ZMod.val_intCast (n := 256) u
  have := ZMod.val_lt (u : ZMod 256)
  generalize (u : ZMod 256).val = y at *
  generalize (dev ^ 2 + 49 * 2 ^ 26 / 12).sqrt * 24 / 10 * 2 ^ 16 / q / 16 = r
  push_cast
  congr 1
  omega
theorem least_eq (f : ZMod 512 × Fin 8 → ℕ) (s : ℕ × ℕ → ℤ) (h : ∀ o, (f o : ℤ) = s (indexOf o)) :
    ((Steering.grid 8 512).argmin s).getD (0, 0) = indexOf (least f) := by
  have g : Steering.grid 8 512 = ((List.finRange 8).flatMap fun b => (List.range 512).map fun e => ((e : ZMod 512), b)).map indexOf := by
    have cast (l : List ℕ) (hl : ∀ e ∈ l, e < 512) (b : Fin 8) :
        (List.map (fun e => (e, b)) (l : List (ZMod 512))).map indexOf = l.map (b.val, ·) := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        have := ih fun e he => hl e (List.mem_cons_of_mem _ he)
        simp only [List.bind_eq_flatMap, List.pure_def, List.flatMap_cons, List.singleton_append, List.map_cons, indexOf,
          ZMod.val_cast_of_lt (hl a List.mem_cons_self)] at this ⊢
        rw [this]
    rw [Steering.grid, List.map_flatMap, ← List.map_coe_finRange_eq_range (n := 8), List.flatMap_map]
    exact List.flatMap_congr fun b _ => (cast _ (fun _ => List.mem_range.1) b).symm
  rw [g, argmin_map indexOf f _ fun a b => by rw [← h, ← h, Int.ofNat_lt], least]
  exact Option.getD_map indexOf 0 _
/-- X^b times a vector, for b below 8. -/
theorem rot_low {S : Type} [CommRing S] (b : Fin 8) (v : Common.Vec 6 S) (x : Fin (6 * 256)) (f : ℕ → ℤ)
    (h : ∀ i : Fin 256, v (finProdFinEquiv (x.divNat, i)) = f i) : rot b.val v x = ((Steering.turn f b (x.val % 256) : ℤ) : S) := by
  have := b.isLt
  rw [rot_get _ _ x f h, ZMod.val_cast_of_lt (by omega), Nat.mod_eq_of_lt (show b.val < 256 by omega),
    show Steering.sign b.val = 1 from if_pos (by omega), one_mul]
section
variable (h : Cols k col)
include h
theorem column_get (s : Fin 5) (x : Fin (6 * 256)) (i : Fin 256) : column k.1.2 s (finProdFinEquiv (x.divNat, i)) = (col s (x.val / 256) i : ℤ) := by
  rw [column, Fips204.Ntt.divNat_pair, Fips204.Ntt.modNat_pair, show col s (x.val / 256) i = _ from h x.divNat s i]; simp
theorem twist_col (s : Fin 5) (x : Fin (6 * 256)) (g : ℕ) (hg : g < 256) : (if g ≤ x.modNat.val then lifted (k.1.2 x.divNat s) (x.modNat - g) else
    -lifted (k.1.2 x.divNat s) (x.modNat + 256 - g)) = (Steering.turn (col s (x.val / 256)) g (x.val % 256) : ℤ) := by
  have hx : x.val % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have e (i : ℕ) (hi : i < 256) : lifted (k.1.2 x.divNat s) i = (col s (x.val / 256) i : ℤ) := by
    rw [lifted, dif_pos hi, show col s (x.val / 256) i = _ from h x.divNat s ⟨i, hi⟩]; simp
  rw [Steering.turn, Fin.coe_modNat]
  split
  · rw [e _ (by omega)]
  · rw [e _ (by omega), Int.cast_neg]
/-- The product of column 0 with u. -/
theorem column_times (v : Common.Vec 5 Fq) (u : ℕ → ℤ) (hv : ∀ e : Fin 256, v (finProdFinEquiv ((0 : Fin 5), e)) = u e) (x : Fin (6 * 256)) :
    ringMul (k.1.2 x.divNat 0) v 0 x.modNat = (Steering.product (col 0 (x.val / 256)) u (x.val % 256) : ℤ) := by
  rw [Steering.product, ZMod.intCast_mod, ← Fin.sum_univ_eq_sum_range fun j => u j * Steering.turn (col 0 (x.val / 256)) j (x.val % 256),
    Int.cast_sum, ringMul]
  exact sum_congr rfl fun e _ => by rw [twist_eq, twist_col h 0 x e e.isLt, hv, Int.cast_mul, mul_comm]; rfl
theorem onColumn_get (u : Fin 256 → ℤ) (f : ℕ → ℤ) (hf : ∀ i : Fin 256, f i = u i) (x : Fin (6 * 256)) :
    onColumn k.1.2 u x = (Steering.product (col 0 (x.val / 256)) f (x.val % 256) : ℤ) := by
  rw [onColumn, Mat.app, Fin.sum_univ_five, column_times h _ f fun e => by
    simp only [modq, Fips204.Ntt.divNat_pair, Fips204.Ntt.modNat_pair, if_true, hf]]
  simp only [ringMul, modq, Fips204.Ntt.divNat_pair, Fin.reduceEq, if_false, Int.cast_zero, mul_zero, sum_const_zero, add_zero]
theorem offset_get (u : Fin 256 → ℤ) (f : ℕ → ℤ) (hf : ∀ i : Fin 256, f i = u i) (b : Fin 8) (x : Fin (6 * 256)) :
    k.1.2.app (modq (offsetOf u b)) x =
      (Steering.product (col 0 (x.val / 256)) f (x.val % 256) + Steering.turn (col 1 (x.val / 256)) b (x.val % 256) : ℤ) := by
  have ho := b.isLt
  have v (j : Fin 5) (e : Fin 256) : modq (offsetOf u b) (finProdFinEquiv (j, e)) =
      if j = 0 then (u e : Fq) else if j = 1 ∧ e.val = b.val then 1 else 0 := by
    simp only [modq, offsetOf, Fips204.Ntt.divNat_pair, Fips204.Ntt.modNat_pair]
    split_ifs <;> simp
  rw [Mat.app, Fin.sum_univ_five, column_times h _ f fun e => by rw [v, if_pos rfl, hf]]
  simp only [ringMul]
  rw [times_mono _ _ b.val (by omega) (fun e => by
      have := e.isLt
      rw [v, if_neg (by decide), if_neg (show ¬ b.val = e.val + 256 by omega)]; simp [eq_comm]),
    twist_col h _ _ _ (Nat.mod_lt _ (by norm_num)), Nat.mod_eq_of_lt (show b.val < 256 by omega),
    show Steering.sign b.val = 1 from if_pos (by omega)]
  simp [v]
omit h in
theorem plain_index : (Rules.plain ten n dev).index k w = least fun o => edges dev (JointTest.phase (summed ten n w) +
    rot o.2.val (JointTest.phase (column k.1.2 1))) (JointTest.phase (column k.1.2 0)) o.1 := by simp only [Rules.plain, Rules.ending]
omit h in
theorem plain_point (hw : trim ten w = w) : (Rules.plain ten n dev).point k w = summed ten n w + k.1.2.app (modq (offsetOf
    (JointTest.turn ((Rules.plain ten n dev).index k w).1 (Pi.single 0 1)) ((Rules.plain ten n dev).index k w).2)) := by
  simp only [Rules.point, Rules.offset, Rules.plain, Rules.ending, hw]
omit h in
theorem placed_none (S : Steering.Key) (hS : S.file = none) (W) : Steering.placed S W = (Steering.best S W, Steering.moved S W (Steering.best S W), none) := by
  simp only [Steering.placed, hS]
theorem best_eq : Steering.best (key65 (cellOf ten) dev col t0 none) (Steering.image (key65 (cellOf ten) dev col t0 none) (padList ten w) n) =
    indexOf ((Rules.plain ten n dev).index k w) := by
  have c (s : Fin 5) (x : Fin (6 * 256)) (i : Fin 256) : JointTest.phase (column k.1.2 s)
      (finProdFinEquiv (x.divNat, i)) = (Steering.phase (col s (x.val / 256) i) : ℤ) := by
    rw [phase_eq, column, Fips204.Ntt.divNat_pair, Fips204.Ntt.modNat_pair, ← h]; rfl
  rw [plain_index, Steering.best]
  refine least_eq _ _ fun o => ?_
  rw [Steering.offsetScore]
  exact edges_eq _ _ _ (fun a i => Steering.phase (Steering.image (key65 (cellOf ten) dev col t0 none) (padList ten w) n a i) +
      Steering.turn (fun j => Steering.phase (col 1 a j)) o.2 i) (fun a j => Steering.phase (col 0 a j))
    (fun x => by rw [Pi.add_apply, rot_low _ _ x (fun j => Steering.phase (col 1 (x.val / 256) j)) (c 1 x), phase_eq, ← image_eq, Int.cast_add]) (c 0)
theorem moved_eq (W : ℕ → ℕ → ℤ) (o) (x : Fin (6 * 256)) : (Steering.moved (key65 cell dev col t0 F) W (indexOf o) (x.val / 256) (x.val % 256) : Fq) =
    W (x.val / 256) (x.val % 256) + k.1.2.app (modq (offsetOf (JointTest.turn o.1 (Pi.single 0 1)) o.2)) x := by
  have hg : o.1.val % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have := ZMod.val_lt o.1
  rw [Steering.moved, offset_get h _ (fun i => if i = o.1.val % 256 then Steering.sign o.1.val else 0) fun i => by
    have := i.isLt
    rw [turn_eq _ _ (fun j => if j = 0 then 1 else 0) fun j => by
      rw [Pi.single_apply]; exact ite_congr (propext ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩) (fun _ => rfl) fun _ => rfl, Steering.turn]
    split_ifs <;> first | omega | simp, Steering.product, sum_eq_single (o.1.val % 256) (fun _ _ e => by simp [e]) (by simp [hg])]
  simp only [indexOf, if_true, Int.cast_add, ZMod.intCast_mod, add_assoc]
/-- Lines 3 and 4 of Steer. -/
theorem placed_plain (hw : trim ten w = w) : ∃ V, Steering.placed (key65 (cellOf ten) dev col t0 none)
      (Steering.image (key65 (cellOf ten) dev col t0 none) (padList ten w) n) = (indexOf ((Rules.plain ten n dev).index k w), V, none) ∧
    ∀ x : Fin (6 * 256), (V (x.val / 256) (x.val % 256) : Fq) = (Rules.plain ten n dev).point k w x :=
  ⟨_, by rw [placed_none _ rfl, best_eq h], fun x => by
    rw [moved_eq h, image_eq, Int.cast_natCast, ZMod.natCast_zmod_val, plain_point hw, Pi.add_apply]⟩
end

end Refine.Glaze.Play
