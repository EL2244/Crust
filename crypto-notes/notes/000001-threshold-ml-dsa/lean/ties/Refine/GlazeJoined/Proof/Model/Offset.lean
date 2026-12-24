import Refine.GlazeJoined.Proof.Model.Order
/-! # The file, the centre and the offset are the model's -/
noncomputable section
namespace Refine.GlazeJoined.Model.Rule
open Classical Finset
open Common (Bytes Fq q rot Pad Mat ringMul)
open Common.KeyOnly (Public)
open Fips204 (R ml65)
open _root_.JointTest (File column onColumn rowZero edges)
open _root_.Glaze.Game.Joined (summed offsetOf firstLeast Rules)
open Refine.Glaze

/-! ## The file -/
structure Same (Φ : Steering.File) (F : File) : Prop where
  (dual : Φ.dual = F.dual) (mu : Φ.mu = F.mu) (y : Φ.y = F.y) (v : ∀ p : Fin 256, Φ.v0 p = F.v₀ p)
theorem number_sum (x : Bytes) (n : ℕ) : Rust.number (x.take n) = ∑ j ∈ range n, (x.getD j 0).val * 256 ^ j := by
  induction n generalizing x with
  | zero => simp [Rust.number]
  | succ n ih =>
    cases x with
    | nil => simp [Rust.number]
    | cons a x =>
      have := ih x
      rw [Rust.number] at this
      rw [List.take_succ_cons, Rust.number, List.map_cons, Nat.ofDigits_cons, this, sum_range_succ', mul_sum]
      simp only [List.getD_cons_succ, List.getD_cons_zero, pow_succ, pow_zero]; rw [add_comm, mul_one]
      exact congrArg (· + _) (sum_congr rfl fun _ _ => by ring)
theorem signed_eq (b : Bytes) (i n : ℕ) :
    Centred.signed b i n = JointTest.sgn (8 * n) (∑ j ∈ range n, (b.getD (i + j) 0).val * 256 ^ j) := by
  rw [Centred.signed, number_sum]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]; push_cast; rfl
theorem same (b : Bytes) : Same (Centred.decode b) (.read b) where
  dual := funext₂ fun j p => by simp only [Centred.decode, File.read, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
  mu := funext₂ fun _ _ => signed_eq ..
  y := funext₂ fun _ _ => signed_eq ..
  v _ := signed_eq ..
theorem centre_eq {Φ F} (h : Same Φ F) (w : ℕ → ℤ) (w' : Fin 256 → Fq) (hw : ∀ p : Fin 256, w p = (w' p).val) (p : Fin 256) :
    Φ.centre w p = F.centre w' p := by
  have s : Φ.start w = F.start w' := funext fun j => by
    rw [Steering.File.start, File.start, sum_range, h.dual]
    refine congrArg (fun x => (x + 8) % 16 - 8) (sum_congr rfl fun p _ => congrArg _ ?_)
    rw [hw, Steering.phase, File.place]; norm_cast
  have pl : Φ.plane = F.plane := funext₂ fun g j => by rw [Steering.File.plane, File.plane, h.mu]; rfl
  rw [Steering.File.centre, File.centre, File.coordinates, s, pl, h.y]; rfl

/-! ## Products with columns -/
variable {k : Public} {col : ℕ → ℕ → ℕ → ℤ} {t0 : List R} {n dev : ℕ} {w : Pad 11} {Φ : Steering.File} {F : File}
/-- The key of steering at ML-DSA-65. -/
abbrev key65 (dev : ℕ) (col : ℕ → ℕ → ℕ → ℤ) (t0 : List R) : Steering.Key := ⟨ml65, 4476, 4092, dev, col, t0, none⟩
def Cols (k : Public) (col : ℕ → ℕ → ℕ → ℤ) : Prop := ∀ (r : Fin 6) (s : Fin 5) (x : Fin 256), col s r x = (k.1.2 r s x).val
def cellList (w : Pad 11) : List ℕ := List.ofFn fun i => (w i).val
theorem cast_val (x : ℤ) : (((x : Fq).val : ℕ) : ℤ) = x % q := ZMod.val_intCast x
theorem val_of {a : ℤ} {v : Fq} (h : (a : Fq) = v) : a % q = v.val := by rw [← h, cast_val]
theorem image_eq (x : Fin (6 * 256)) :
    Steering.image (key65 dev col t0) (cellList w) n (x.val / 256) (x.val % 256) = (summed n w x).val := by
  have e : x.val / 256 * 256 + x.val % 256 = x.val := by omega
  rw [Steering.image, ← cast_val, e, cellList, getElem!_pos _ _ (by rw [List.length_ofFn]; exact x.isLt), List.getElem_ofFn,
    show (n : ℤ) * 4092 / 2 = 2046 * n by omega, summed]
  push_cast
  rw [mul_comm]
theorem twist_cast {S : Type} [CommRing S] (a : Fin 256 → S) (f : ℕ → ℤ) (h : ∀ i : Fin 256, a i = f i) (i e : Fin 256) :
    (if e ≤ i then a (i - e) else -a (i - e)) = (Steering.turn f e i : ℤ) := by
  have := i.isLt; have := e.isLt
  rw [twist_eq, Steering.turn]
  split
  · rw [lifted, dif_pos (by omega), h]
  · rw [lifted, dif_pos (by omega), h, Int.cast_neg]
theorem col_cast (h : Cols k col) (s : Fin 5) (x : Fin (6 * 256)) (i : Fin 256) : k.1.2 x.divNat s i = (col s (x.val / 256) i : ℤ) := by
  rw [show col s (x.val / 256) i = _ from h x.divNat s i]; simp
theorem times_col (h : Cols k col) (u : Fin 256 → ℤ) (U : ℕ → ℤ) (hu : ∀ p : Fin 256, U p = u p) (x : Fin (6 * 256)) :
    ∑ e, (if e ≤ x.modNat then k.1.2 x.divNat 0 (x.modNat - e) else -k.1.2 x.divNat 0 (x.modNat - e)) * (u e : Fq) =
      (Steering.product (col 0 (x.val / 256)) U (x.val % 256) : ℤ) := by
  rw [Steering.product, ZMod.intCast_mod, sum_range, Int.cast_sum]
  exact sum_congr rfl fun e _ => by rw [twist_cast _ _ (col_cast h 0 x), hu, Int.cast_mul, mul_comm]; rfl
theorem onColumn_eq (h : Cols k col) (u : Fin 256 → ℤ) (U : ℕ → ℤ) (hu : ∀ p : Fin 256, U p = u p) (x : Fin (6 * 256)) :
    onColumn k.1.2 u x = (Steering.product (col 0 (x.val / 256)) U (x.val % 256) : ℤ) := by
  have v (j : Fin 5) (e : Fin 256) : Common.modq (fun i : Fin (5 * 256) => if i.divNat = 0 then u i.modNat else 0) (finProdFinEquiv (j, e)) =
      if j = 0 then (u e : Fq) else 0 := by
    simp only [Common.modq, Fips204.Ntt.divNat_pair, Fips204.Ntt.modNat_pair]
    split_ifs <;> simp
  rw [onColumn, Mat.app, Fin.sum_univ_five, ← times_col h u U hu]
  simp only [ringMul, v]
  simp
theorem rot_col (h : Cols k col) (b : ℕ) (hb : b < 256) (x : Fin (6 * 256)) :
    rot (b : ZMod 512) (column k.1.2 1) x = (Steering.turn (col 1 (x.val / 256)) b (x.val % 256) : ℤ) := by
  rw [rot_get _ _ x (col 1 (x.val / 256)) fun i => by
      rw [column, Fips204.Ntt.divNat_pair, Fips204.Ntt.modNat_pair]; exact col_cast h 1 x i,
    ZMod.val_cast_of_lt (by omega), Nat.mod_eq_of_lt hb, show Steering.sign b = 1 from if_pos hb, one_mul]
theorem app_offset (h : Cols k col) (u : Fin 256 → ℤ) (U : ℕ → ℤ) (hu : ∀ p : Fin 256, U p = u p) (b : Fin 32) (x : Fin (6 * 256)) :
    k.1.2.app (Common.modq (offsetOf u b)) x =
      (Steering.product (col 0 (x.val / 256)) U (x.val % 256) + Steering.turn (col 1 (x.val / 256)) b (x.val % 256) : ℤ) := by
  have hb := b.isLt
  have v (j : Fin 5) (e : Fin 256) : Common.modq (offsetOf u b) (finProdFinEquiv (j, e)) =
      if j = 0 then (u e : Fq) else if j = 1 ∧ e.val = b.val then 1 else 0 := by
    simp only [Common.modq, offsetOf, Fips204.Ntt.divNat_pair, Fips204.Ntt.modNat_pair]
    split_ifs <;> simp
  rw [Mat.app, Fin.sum_univ_five, Int.cast_add, ← times_col h u U hu,
    show (Steering.turn (col 1 (x.val / 256)) b (x.val % 256) : Fq) = _ from (twist_cast _ _ (col_cast h 1 x) x.modNat ⟨b, by omega⟩).symm]
  simp only [ringMul, v]
  rw [sum_eq_single (f := fun e : Fin 256 => (if e ≤ x.modNat then k.1.2 x.divNat 1 (x.modNat - e) else -k.1.2 x.divNat 1 (x.modNat - e)) *
    if (1 : Fin 5) = 0 then (u e : Fq) else if True ∧ e.val = b.val then 1 else 0) ⟨b, by omega⟩
    (fun e _ ne => by rw [if_neg (show ¬ (1 : Fin 5) = 0 by decide), if_neg (show ¬ (True ∧ e.val = b.val) from fun c => ne (Fin.ext c.2)), mul_zero]) (by simp)]
  simp

/-! ## The centre and the score of an offset -/
abbrev W (dev col t0 w n) := Steering.image (key65 dev col t0) (cellList w) n
theorem centring_eq (h : Cols k col) (hf : Same Φ F) (b : Fin 32) (p : Fin 256) :
    Steering.centring (key65 dev col t0) (W dev col t0 w n) Φ b p = Glaze.Game.Joined.centring F n k.1.2 (rowZero w) b p := by
  refine centre_eq hf _ _ (fun p => val_of ?_) p
  have hp := p.isLt
  have a := image_eq (dev := dev) (col := col) (t0 := t0) (n := n) (w := w) (p.castLE (by norm_num))
  have c := rot_col h b (by omega) (p.castLE (by norm_num))
  simp only [Fin.val_castLE, Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp] at a c
  rw [Int.cast_add, W, a, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact congrArg₂ (· + ·) rfl c.symm
/-- An offset of the model, as the text names it. -/
def indexOf (o : ZMod 512 × Fin 32) : ℕ × ℕ := (o.2.val, o.1.val)
def scoreAt (n dev : ℕ) (F : File) (k : Public) (w : Pad 11) (o : ZMod 512 × Fin 32) : ℕ := edges dev
  (JointTest.phase (summed n w + rot o.2.val (column k.1.2 1) + onColumn k.1.2 (Glaze.Game.Joined.centring F n k.1.2 (rowZero w) o.2)))
  (JointTest.phase (onColumn k.1.2 F.v₀)) o.1
theorem score_eq (h : Cols k col) (hf : Same Φ F) (o) :
    (scoreAt n dev F k w o : ℤ) = Steering.centredScore (key65 dev col t0) (W dev col t0 w n) Φ (indexOf o) := by
  have r : Steering.reach (key65 dev col t0) = ((dev ^ 2 + 49 * 2 ^ 26 / 12).sqrt * 24 / 10 * 2 ^ 16 / q / 16 : ℕ) := by
    have e : ((dev : ℤ) ^ 2 + ((49 : ℕ) : ℤ) * 2 ^ 26 / 12).toNat = dev ^ 2 + 49 * 2 ^ 26 / 12 :=
      Int.toNat_natCast (dev ^ 2 + 49 * 2 ^ 26 / 12)
    rw [Steering.reach, show (key65 dev col t0).P.tau = 49 from rfl, e]
    norm_cast
  have c (x : Fin (6 * 256)) (i : Fin 256) : JointTest.phase (onColumn k.1.2 F.v₀) (finProdFinEquiv (x.divNat, i)) =
      (Steering.phase (Steering.product (col 0 (x.val / 256)) Φ.v0 i) : ℤ) := by
    rw [phase_eq, onColumn_eq h _ _ hf.v, cast_val, show (finProdFinEquiv (x.divNat, i)).val / 256 = x.val / 256 from
      congrArg Fin.val (Fips204.Ntt.divNat_pair _ _), show (finProdFinEquiv (x.divNat, i)).val % 256 = i.val from
      congrArg Fin.val (Fips204.Ntt.modNat_pair _ _), Steering.product, Int.emod_emod_of_dvd _ dvd_rfl]
  rw [Steering.centredScore, show (key65 dev col t0).P.k = 6 from rfl, sum_grid, scoreAt, edges, Nat.cast_sum, r]
  refine sum_congr rfl fun x _ => ?_
  have ho := o.2.isLt
  dsimp only [indexOf]
  rw [rot_get _ _ x (fun j => Steering.phase (Steering.product (col 0 (x.val / 256)) Φ.v0 j)) (c x), phase_eq,
    ← val_of (a := W dev col t0 w n (x.val / 256) (x.val % 256) + Steering.turn (col 1 (x.val / 256)) o.2 (x.val % 256) +
      Steering.product (col 0 (x.val / 256)) (Steering.centring (key65 dev col t0) (W dev col t0 w n) Φ o.2) (x.val % 256)) (by
        rw [Pi.add_apply, Pi.add_apply, rot_col h _ (by omega), onColumn_eq h _ _ (centring_eq h hf o.2), W, image_eq]; simp),
    show (2048 : ZMod 65536) = ((2048 : ℤ) : ZMod 65536) from rfl, ← Int.cast_add, coarse_eq, coarse_eq, ← Int.cast_add]
  generalize Steering.coarse _ + Steering.coarse _ = u
  have := ZMod.val_intCast (n := 256) u
  have := ZMod.val_lt (u : ZMod 256)
  generalize (u : ZMod 256).val = y at *
  generalize (dev ^ 2 + 49 * 2 ^ 26 / 12).sqrt * 24 / 10 * 2 ^ 16 / q / 16 = r
  push_cast
  congr 1
  omega
theorem best_eq (h : Cols k col) (hf : Same Φ F) :
    ((Steering.grid 32 512).argmin (Steering.centredScore (key65 dev col t0) (W dev col t0 w n) Φ)).getD (0, 0) =
      indexOf (firstLeast (scoreAt n dev F k w)) := by
  have g : Steering.grid 32 512 = ((List.finRange 32).flatMap fun b => (List.range 512).map fun e => ((e : ZMod 512), b)).map indexOf := by
    have cast (l : List ℕ) (hl : ∀ e ∈ l, e < 512) (b : Fin 32) :
        (List.map (fun e => (e, b)) (l : List (ZMod 512))).map indexOf = l.map (b.val, ·) := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        have := ih fun e he => hl e (List.mem_cons_of_mem _ he)
        simp only [List.bind_eq_flatMap, List.pure_def, List.flatMap_cons, List.singleton_append, List.map_cons, indexOf,
          ZMod.val_cast_of_lt (hl a List.mem_cons_self)] at this ⊢
        rw [this]
    rw [Steering.grid, List.map_flatMap, ← List.map_coe_finRange_eq_range (n := 32), List.flatMap_map]
    exact List.flatMap_congr fun b _ => (cast _ (fun _ => List.mem_range.1) b).symm
  rw [g, argmin_map indexOf (scoreAt n dev F k w) _ fun a b => by rw [← score_eq h hf, ← score_eq h hf, Int.ofNat_lt], firstLeast]
  exact Option.getD_map indexOf 0 _
theorem modpm_eq (a : ℤ) : Common.modpm a q = (a : Fq).valMinAbs := by
  have := cast_val a
  rw [Common.modpm, ZMod.valMinAbs_def_pos, ← this]
  generalize (a : Fq).val = y
  simp only [q]
  split_ifs <;> omega
theorem shift_eq (h : Cols k col) (hf : Same Φ F) (o : ZMod 512 × Fin 32) (p : Fin 256) :
    Common.modpm (Steering.centring (key65 dev col t0) (W dev col t0 w n) Φ o.2 p + Steering.sign o.1.val * Steering.turn Φ.v0 (o.1.val % 256) p) q =
      ((Glaze.Game.Joined.centring F n k.1.2 (rowZero w) o.2 p + JointTest.turn o.1 F.v₀ p : ℤ) : Fq).valMinAbs := by
  have := twist_cast (S := ℤ) F.v₀ Φ.v0 (fun i => (hf.v i).symm) p (Fin.ofNat 256 o.1.val)
  rw [modpm_eq, centring_eq h hf, JointTest.turn, show Steering.turn Φ.v0 (o.1.val % 256) p = _ from this.symm]
  rfl

end Refine.GlazeJoined.Model.Rule
