import Refine.Glaze.Proof.Game.Order
import Refine.Glaze.Proof.Game.Cells
import Refine.Glaze.Proof.Game.May
import Refine.Glaze.Proof.Pins
import Refine.Glaze.Proof.Nonce.Near
/-! # The rules of the specification steer as the code does -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting
open _root_.JointTest (Rules offsetVec summed seedOf challenges Fit polyMul conjugate bestOffset largest bySize)
open Common (rot ringMul lowBits highBits low Mat)
open Fips204 (ml65 real)
open Mldsa (used intProduct)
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

variable {k : Public} {col : ℕ → ℕ → ℕ → ℤ} {t0 : List R} {n dev : ℕ} {w : Pad 10}
/-- The key of steering at ML-DSA-65. -/
abbrev key65 (dev : ℕ) (col : ℕ → ℕ → ℕ → ℤ) (t0 : List R) : Steering.Key := ⟨ml65, 4476, 8184, dev, col, t0, none⟩
def Cols (k : Public) (col : ℕ → ℕ → ℕ → ℤ) : Prop := ∀ (r : Fin 6) (s : Fin 5) (x : Fin 256), col s r x = (k.1.2 r s x).val
theorem cast_val (x : ℤ) : (((x : Fq).val : ℕ) : ℤ) = x % q := ZMod.val_intCast x
theorem image_eq (x : Fin (6 * 256)) :
    Steering.image (key65 dev col t0) (padList w) n (x.val / 256) (x.val % 256) = (summed n w x).val := by
  have e : x.val / 256 * 256 + x.val % 256 = x.val := by omega
  rw [Steering.image, ← cast_val, e, padList, getElem!_pos _ _ (by rw [List.length_ofFn]; exact x.isLt), List.getElem_ofFn,
    show (n : ℤ) * 8184 / 2 = 4092 * n by omega, summed]
  push_cast
  rw [mul_comm]
theorem phase_eq (v : Common.Vec 6 Fq) (x) : JointTest.phase v x = (Steering.phase (v x).val : ℤ) := by
  rw [Steering.phase, show ((2 : ℤ) ^ 16) = (65536 : ℕ) from rfl, ZMod.intCast_mod, JointTest.phase]
  norm_cast
theorem coarse_eq (v : ℤ) : JointTest.coarse v = (Steering.coarse v : ℤ) := by
  have := ZMod.val_intCast (n := 65536) (v + 8)
  rw [JointTest.coarse, show (v : ZMod 65536) + 8 = ((v + 8 : ℤ) : ZMod 65536) by push_cast; rfl, ← Int.cast_natCast,
    ZMod.intCast_eq_intCast_iff', Steering.coarse]
  generalize ((v + 8 : ℤ) : ZMod 65536).val = y at this
  omega
/-- An offset of the game, as the code names it. -/
def offsetOf (o : ZMod 512 × Fin 8) : ℕ × ℕ := (o.2.val, o.1.val)
theorem score_eq (h : Cols k col) (o) : (JointTest.offsetScore n dev k.1.2 w o : ℤ) =
    Steering.offsetScore (key65 dev col t0) (Steering.image (key65 dev col t0) (padList w) n) (offsetOf o) := by
  have r : Steering.reach (key65 dev col t0) = ((dev ^ 2 + 49 * 2 ^ 26 / 12).sqrt * 24 / 10 * 2 ^ 16 / q / 16 : ℕ) := by
    have e : ((dev : ℤ) ^ 2 + ((49 : ℕ) : ℤ) * 2 ^ 26 / 12).toNat = dev ^ 2 + 49 * 2 ^ 26 / 12 :=
      Int.toNat_natCast (dev ^ 2 + 49 * 2 ^ 26 / 12)
    rw [Steering.reach, show (key65 dev col t0).P.tau = 49 from rfl, e]
    norm_cast
  have c (s : Fin 5) (x : Fin (6 * 256)) (i : Fin 256) : JointTest.phase (JointTest.column k.1.2 s)
      (finProdFinEquiv (x.divNat, i)) = (Steering.phase (col s (x.val / 256) i) : ℤ) := by
    rw [phase_eq, JointTest.column, Fips204.Ntt.divNat_pair, Fips204.Ntt.modNat_pair, ← h]; rfl
  rw [Steering.offsetScore, show (key65 dev col t0).P.k = 6 from rfl, sum_grid, JointTest.offsetScore, Nat.cast_sum, r]
  refine sum_congr rfl fun x _ => ?_
  have ho := o.2.isLt
  have b : ((o.2.val : ℕ) : ZMod 512).val = o.2.val := ZMod.val_cast_of_lt (by omega)
  dsimp only [offsetOf]
  rw [rot_get _ _ x (fun j => Steering.phase (col 1 (x.val / 256) j)) (c 1 x),
    rot_get _ _ x (fun j => Steering.phase (col 0 (x.val / 256) j)) (c 0 x), phase_eq, ← image_eq (dev := dev) (col := col) (t0 := t0), b,
    Nat.mod_eq_of_lt (show o.2.val < 256 by omega), show Steering.sign o.2.val = 1 from if_pos (by omega), one_mul, ← Int.cast_add,
    show (2048 : ZMod 65536) = ((2048 : ℤ) : ZMod 65536) from rfl, ← Int.cast_add, coarse_eq, coarse_eq, ← Int.cast_add]
  generalize Steering.coarse _ + Steering.coarse _ = u
  have := ZMod.val_intCast (n := 256) u
  have := ZMod.val_lt (u : ZMod 256)
  generalize (u : ZMod 256).val = y at *
  generalize (dev ^ 2 + 49 * 2 ^ 26 / 12).sqrt * 24 / 10 * 2 ^ 16 / q / 16 = r
  push_cast
  congr 1
  omega
theorem best_eq (h : Cols k col) :
    Steering.best (key65 dev col t0) (Steering.image (key65 dev col t0) (padList w) n) = offsetOf (bestOffset n dev k.1.2 w) := by
  have g : Steering.grid 8 512 = ((List.finRange 8).flatMap fun b => (List.range 512).map fun e => ((e : ZMod 512), b)).map offsetOf := by
    have cast (l : List ℕ) (hl : ∀ e ∈ l, e < 512) (b : Fin 8) :
        (List.map (fun e => (e, b)) (l : List (ZMod 512))).map offsetOf = l.map (b.val, ·) := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        have := ih fun e he => hl e (List.mem_cons_of_mem _ he)
        simp only [List.bind_eq_flatMap, List.pure_def, List.flatMap_cons, List.singleton_append, List.map_cons, offsetOf,
          ZMod.val_cast_of_lt (hl a List.mem_cons_self)] at this ⊢
        rw [this]
    rw [Steering.grid, List.map_flatMap, ← List.map_coe_finRange_eq_range (n := 8), List.flatMap_map]
    exact List.flatMap_congr fun b _ => (cast _ (fun _ => List.mem_range.1) b).symm
  rw [Steering.best, g, argmin_map offsetOf (JointTest.offsetScore n dev k.1.2 w) _ fun a b => by
    rw [← score_eq h, ← score_eq h, Int.ofNat_lt], bestOffset]
  exact Option.getD_map offsetOf 0 _
theorem moved_eq (h : Cols k col) (W : ℕ → ℕ → ℤ) (o) (x : Fin (6 * 256)) :
    (Steering.moved (key65 dev col t0) W (offsetOf o) (x.val / 256) (x.val % 256) : Fq) =
      W (x.val / 256) (x.val % 256) + k.1.2.app (Common.modq (offsetVec o)) x := by
  have ho := o.2.isLt
  have hx : x.val % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have c (s : Fin 5) (g : ℕ) (hg : g < 256) : (if g ≤ x.modNat.val then lifted (k.1.2 x.divNat s) (x.modNat - g) else
      -lifted (k.1.2 x.divNat s) (x.modNat + 256 - g)) = (Steering.turn (col s (x.val / 256)) g (x.val % 256) : ℤ) := by
    have e (i : ℕ) (hi : i < 256) : lifted (k.1.2 x.divNat s) i = (col s (x.val / 256) i : ℤ) := by
      rw [lifted, dif_pos hi, show col s (x.val / 256) i = _ from h x.divNat s ⟨i, hi⟩]; simp
    rw [Steering.turn, Fin.coe_modNat]
    split
    · rw [e _ (by omega)]
    · rw [e _ (by omega), Int.cast_neg]
  have v (j : Fin 5) (e : Fin 256) : Common.modq (offsetVec o) (finProdFinEquiv (j, e)) = if j = 0 then (if o.1.val = e.val then 1
      else if o.1.val = e.val + 256 then -1 else 0) else if j = 1 ∧ e.val = o.2.val then 1 else 0 := by
    simp only [Common.modq, offsetVec, Fips204.Ntt.divNat_pair, Fips204.Ntt.modNat_pair]
    split_ifs <;> simp
  rw [Steering.moved, ZMod.intCast_mod, Mat.app, Fin.sum_univ_five]
  simp only [ringMul]
  rw [times_mono _ _ o.1.val (ZMod.val_lt _) (fun e => by rw [v, if_pos rfl]), times_mono _ _ o.2.val (by omega) (fun e => by
      have := e.isLt
      rw [v, if_neg (by decide), if_neg (show ¬ o.2.val = e.val + 256 by omega)]; simp [eq_comm]),
    c _ _ (Nat.mod_lt _ (by norm_num)), c _ _ (Nat.mod_lt _ (by norm_num)), Nat.mod_eq_of_lt (show o.2.val < 256 by omega),
    show Steering.sign o.2.val = 1 from if_pos (by omega)]
  simp [v, offsetOf, add_assoc]
theorem near_eq (v : Common.Vec 6 ℤ) (lo : ℕ → ℕ → ℤ) (h : ∀ x, lo (x.val / 256) (x.val % 256) = v x) (m : ℕ) (hm : m ≤ 6) :
    Steering.near (key65 dev col t0) lo m = ((bySize v).take m).map place := by
  have l : (bySize v).length = 6 * 256 := by rw [bySize, List.length_insertionSort, List.length_finRange]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Steering.near, ih (by omega), show (key65 dev col t0).P.k = 6 from rfl, grid_eq, List.filter_map, argmax_map,
      List.take_succ_eq_append_getElem (by omega), List.map_append,
      show ((fun p : ℕ × ℕ => |lo p.1 p.2|) ∘ place) = fun x => |v x| from funext fun x => congrArg _ (h x),
      List.filter_congr (q := (· ∉ (bySize v).take m)) fun x _ => by
        simp only [Function.comp, List.mem_map_of_injective fun _ _ => place_inj],
      argmax_sorted (fun x => |v x|) (bySize v) rfl m (by omega)]
    rfl
theorem w1_bytes (W : Vector R 6) (v : Common.Vec 6 (ZMod 16)) (h : ∀ x, Fips204.toVec W x = (v x).val) :
    Fips204.w1Encode ml65 W = Common.w1Encode v := by
  have f : (q - 1) / (2 * ml65.gamma2) - 1 = 15 := rfl
  have f4 : Fips204.bitlen 15 = 4 := Fips204.bitlens.2.2.2.2.2.2.2.2.2.1
  rw [Fips204.w1Encode, f, Common.w1Encode_form, ← Fips204.flatMap_bitPack 4 _ fun _ => ZMod.val_lt _,
    ← Vector.ofFn_getElem (xs := W), Vector.toList_ofFn, List.ofFn_eq_map, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  have g (j : Fin 256) : W[i.val][j].toNat = (v (finProdFinEquiv (i, j))).val := by
    have := h (finProdFinEquiv (i, j))
    simp only [Fips204.toVec, Fips204.Ntt.divNat_pair, Fips204.Ntt.modNat_pair, Fin.getElem_fin] at this ⊢
    rw [this, Int.toNat_natCast]
  rw [Fips204.simpleBitPack_eq _ _ fun j => by rw [g, f4]; exact ZMod.val_lt _, f4]
  exact congrArg _ (funext g)
theorem product_chal (a b : Chal) (t : Fin 256) : (intProduct (chal a) (chal b))[t] = polyMul a b t := by
  simp only [intProduct, chal, polyMul, Fin.getElem_fin, Vector.getElem_ofFn]
theorem admits_fit (c : Chal) (h1 : ∑ t, c t ^ 2 = 49) (h2 : ∀ t, |c t| ≤ 1) : Steering.Admits (key65 dev col t0) (chal c) ↔ Fit c := by
  have a : Steering.adjoint (chal c) = chal (conjugate c) := by
    refine congrArg Vector.ofFn (funext fun i => ?_)
    have := i.isLt
    unfold conjugate
    by_cases e : i = 0
    · subst e; simp [chal]
    · have e' : i.val ≠ 0 := fun c => e (Fin.ext c)
      rw [if_neg e', if_neg e, getElem!_pos _ _ (by omega), chal, Vector.getElem_ofFn]
      exact congrArg (fun x => -c x) (Fin.ext (by rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]))
  rw [Steering.Admits, Steer.sum_toList, a, Nonce.product_comm, Fit]
  simp only [product_chal, h1, h2, implies_true, true_and, and_true]
  rfl

theorem point_spec : (Rules.spec n dev).point k w = summed n w + k.1.2.app (Common.modq (offsetVec (bestOffset n dev k.1.2 w))) := by
  simp only [Rules.point, Rules.spec]
theorem near_spec : (Rules.spec n dev).near k w = largest (lowBits ((Rules.spec n dev).point k w)) := by
  simp only [Rules.point, Rules.spec]
/-- The move of a choice, from the six places and the point. -/
def moveAt (near : Fin 6 ↪ Fin (6 * 256)) (p : Common.Vec 6 Fq) (j : Fin 64) (i : Fin (6 * 256)) : ℤ :=
  if ∃ n, near n = i ∧ j.val.testBit n then (if 0 ≤ lowBits p i then 1 else -1) else 0
theorem move_eq (R : Rules) (j i) : R.move k w j i = moveAt (R.near k w) (R.point k w) j i := rfl
theorem largest_get (v : Common.Vec 6 ℤ) (m : Fin 6) (h) : largest v m = (bySize v)[m.val]'h := by
  unfold largest
  exact congrFun (Function.Embedding.coeFn_mk _ _) m
/-- The cost of a choice, from the point, the moves and c t0. -/
def costAt (dev : ℕ) (p : Common.Vec 6 Fq) (m t : Common.Vec 6 ℤ) : ℤ := ∑ i,
  let g := 261888 - |lowBits p i - 523776 * m i + t i|
  let r : ℤ := dev * 24 / 10
  if 0 ≤ g then max (r - |g|) 0 ^ 2 else 2 * r ^ 2 - max (r - |g|) 0 ^ 2
/-- The rules before their cost is set. -/
def uncosted (T dev : ℕ) : Rules :=
  let R : Rules := ⟨T, fun k => bestOffset T dev k.1.2, fun _ _ => largest 0, fun _ _ _ _ => 0⟩
  { R with near := fun k x => largest (lowBits (R.point k x)) }
theorem cost_spec (j c) : (Rules.spec n dev).cost k w j c =
    costAt dev ((Rules.spec n dev).point k w) ((Rules.spec n dev).move k w j) (Common.scale c (low k.2)) := by
  have e1 : (Rules.spec n dev).point k w = (uncosted n dev).point k w := by simp only [Rules.point, Rules.spec, uncosted]
  have e2 : (Rules.spec n dev).move k w j = (uncosted n dev).move k w j := funext fun i => by
    simp only [move_eq, Rules.point, Rules.spec, uncosted]
  rw [e1, e2]
  unfold costAt Rules.spec uncosted
  with_reducible rfl

/-- The challenge of the game's rule, on the hash X. -/
theorem steer_rule (X : Fips204.Xof) (Q : Rules) (k : Public) (A : Vector (Vector Fips204.Rq 5) 6) (t0 : List R) (n dev : ℕ) (mu : Bytes) (w : Pad 10)
    (hr : Q = .spec n dev) (hA : SameMatrix A k) (ht : ∀ x : Fin (6 * 256), (t0[x.val / 256]! : R)[x.val % 256]! = Common.low k.2 x)
    (ends : ∀ j, (Fips204.sampleInBall ml65 X used (X.h (mu ++ Common.w1Encode (Q.high k w j)) 48)).isSome) :
    let c (j : Fin 64) : Chal := Common.sampleInBall (X.out (X.h (mu ++ Common.w1Encode (Q.high k w j)) 48))
    ((Q.pick k w c).map c).map chal = (Steering.steer (Steering.keyOf .MlDsa65 A t0 dev 8184) mu (padList w) n X).map (·.c) := by
  intro c
  generalize hc : (fun s r i : ℕ => (((Fips204.intt (A[r]!)[s]!)[i]!).val : ℤ)) = col
  have h : Cols k col := fun r s x => by
    rw [← hc, ← hA r s x]
    simp only [Fin.getElem_fin]
    rw [getElem!_pos A r.val r.isLt, getElem!_pos _ s.val s.isLt, getElem!_pos _ x.val x.isLt]
  rw [show Steering.keyOf .MlDsa65 A t0 dev 8184 = key65 dev col t0 from hc ▸ rfl]
  let ct (j : Fin 64) := X.h (mu ++ Common.w1Encode (Q.high k w j)) 48
  have ball (j : Fin 64) : Fips204.sampleInBall ml65 X used (ct j) = some (chal (c j)) := by
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (ends j)
    rw [show c j = a.get from Fips204.ball_out le_rfl e]
    exact e.trans (congrArg some Vector.ofFn_getElem.symm)
  rw [Steer.steer_eq _ _ _ _ (by rw [padList, List.length_ofFn]) rfl X, best_eq h]
  dsimp only
  have pt (x : Fin (6 * 256)) : (Steering.moved (key65 dev col t0) (Steering.image (key65 dev col t0) (padList w) n)
      (offsetOf (bestOffset n dev k.1.2 w)) (x.val / 256) (x.val % 256) : Fq) = Q.point k w x := by
    rw [moved_eq h, image_eq, Int.cast_natCast, ZMod.natCast_zmod_val, show Q = .spec n dev from hr, point_spec, Pi.add_apply]
  generalize hh : (fun a b => (Fips204.decompose ml65 (Steering.moved (key65 dev col t0) (Steering.image (key65 dev col t0) (padList w) n)
    (offsetOf (bestOffset n dev k.1.2 w)) a b : Fq)).1) = hi
  generalize hl : (fun a b => (Fips204.decompose ml65 (Steering.moved (key65 dev col t0) (Steering.image (key65 dev col t0) (padList w) n)
    (offsetOf (bestOffset n dev k.1.2 w)) a b : Fq)).2) = lo
  have vh (x : Fin (6 * 256)) : (hi (x.val / 256) (x.val % 256) : ZMod 16) = highBits (Q.point k w) x := by
    rw [← hh]; dsimp only; rw [pt, Fips204.decompose_eq rfl]
    simp only [Common.highBits_form, Common.useHint_form, Bool.false_eq_true, if_false]
  have vl (x : Fin (6 * 256)) : lo (x.val / 256) (x.val % 256) = lowBits (Q.point k w) x := by
    rw [← hl]; dsimp only; rw [pt, Fips204.decompose_eq rfl, Common.lowBits_form]
  have nr (m : Fin 6) : (Steering.near (key65 dev col t0) lo 6)[m.val]! = place (Q.near k w m) := by
    have l : (bySize (lowBits (Q.point k w))).length = 6 * 256 := by rw [bySize, List.length_insertionSort, List.length_finRange]
    have := m.isLt
    have e : Q.near k w = largest (lowBits (Q.point k w)) := by rw [show Q = .spec n dev from hr]; exact near_spec
    rw [near_eq _ lo vl 6 le_rfl, getElem!_pos _ _ (by rw [List.length_map, List.length_take]; omega), List.getElem_map,
      List.getElem_take, e, largest_get]
  have mv (j : Fin 64) (x : Fin (6 * 256)) :
      Steering.move (key65 dev col t0) lo j (x.val / 256) (x.val % 256) = Q.move k w j x := by
    rw [Steering.move, Rules.move, vl]
    refine ite_congr (propext ⟨fun ⟨m, hm, a, b⟩ => ⟨⟨m, hm⟩, place_inj ((nr ⟨m, hm⟩).symm.trans b), a⟩,
      fun ⟨m, a, b⟩ => ⟨m, m.isLt, b, ?_⟩⟩) (fun _ => rfl) fun _ => rfl
    rw [nr, a]; rfl
  have ch (j : Fin 64) : Steering.challenge (key65 dev col t0) (Steering.commitment (key65 dev col t0) mu
      (Steering.w1 (key65 dev col t0) hi lo j) X) X = chal (c j) := by
    have b := ball j
    rw [Mldsa.sampleInBall_total] at b
    rw [Steering.challenge, Steering.commitment, List.take_left' (Fips204.h_length _ _), w1_bytes _ (Q.high k w j) fun x => by
      simp only [Fips204.toVec, Steering.w1, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
      rw [mv, Rules.high, ← vh, ← Int.cast_add, ZMod.val_intCast]; rfl, show (key65 dev col t0).P.lambda / 4 = 48 from (by decide : ml65.lambda / 4 = 48)]
    split at b
    · exact Option.some.inj b
    · cases b
  have ad (j : Fin 64) : Steering.Admits (key65 dev col t0) (chal (c j)) ↔ Fit (c j) := by
    have a := ball_weight (P := ml65) (by decide) (ball j)
    have b := (Fips204.sampleInBall_weight (p := ml65) (by decide) (ball j)).1
    rw [Steer.sum_toList] at a
    simp only [chal, Fin.getElem_fin, Vector.getElem_ofFn] at a b
    exact admits_fit _ a fun t => abs_le.2 (by have : (c j t).natAbs ≤ 1 := b t; omega)
  have cost (j : Fin 64) : Steering.hintScore (key65 dev col t0) lo j (chal (c j)) = Q.cost k w j (c j) := by
    have pr (x : Fin (6 * 256)) : ((intProduct (t0[x.val / 256]! : R) (chal (c j)))[x.val % 256]! : ℤ) = Common.scale (c j) (low k.2) x := by
      rw [Nonce.product_comm, getElem!_pos (intProduct _ _) _ (Nat.mod_lt _ (by norm_num)), intProduct, Vector.getElem_ofFn, Common.scale, ringMul]
      refine sum_congr rfl fun e _ => ?_
      have := ht (finProdFinEquiv (x.divNat, e))
      rw [show (finProdFinEquiv (x.divNat, e)).val / 256 = x.val / 256 from congrArg Fin.val (Fips204.Ntt.divNat_pair _ _),
        show (finProdFinEquiv (x.divNat, e)).val % 256 = e.val from congrArg Fin.val (Fips204.Ntt.modNat_pair _ _),
        getElem!_pos (t0[x.val / 256]! : R) _ e.isLt] at this
      simp only [chal, Fin.getElem_fin, Vector.getElem_ofFn, this, Int.cast_id]
      rfl
    rw [Steering.hintScore, show (key65 dev col t0).P.k = 6 from rfl, sum_grid]
    simp only [vl, mv, pr]
    rw [show Q = .spec n dev from hr, cost_spec, costAt]
    rfl
  have ps : Steer.passing (key65 dev col t0) hi lo mu 64 X = ((List.finRange 64).filter fun j => decide (Fit (c j))).map Fin.val := by
    rw [Steer.passing, ← List.map_coe_finRange_eq_range, List.filter_map]
    exact congrArg _ (List.filter_congr fun j _ => by simp only [Function.comp, ch, ad])
  have z : (padList w)[0]! = (w 0).val := by
    rw [padList, getElem!_pos _ _ (by rw [List.length_ofFn]; norm_num), List.getElem_ofFn]; rfl
  rw [ps, z, List.head?_map, argmin_map Fin.val (fun j => Q.cost k w j (c j)) _ fun a b => by simp only [Steer.pickAt, ch, cost],
    ← apply_ite (Option.map Fin.val), Option.map_map, Option.map_map, Option.map_map]
  exact congrArg (Option.map · _) (funext fun j => (ch j).symm)

theorem seed_out (X : Fips204.Xof) (y : Bytes) : List.ofFn (seedOf (X.out y)) = X.h y 48 := by
  refine .trans ?_ (Fips204.take_out _ (by norm_num))
  exact List.ext_getElem (by rw [List.length_ofFn, Common.take, List.length_take, List.length_ofFn]; rfl) fun i _ _ => by
    simp only [List.getElem_ofFn, Common.take, List.getElem_take, seedOf]; rfl
theorem sameSteer : SameSteer := by
  intro X O G _ T k A t0 n dev mu w hs hT hr hA _ ht hO ends
  have tab (x : Bytes) : T (.inl x) = X.out x := by
    have := hT (.inl x)
    rw [Reads, hs] at this
    exact List.ofFn_injective (this.trans (congrArg _ (funext fun j => congrArg _ (Nat.zero_add _))))
  let : Source := ⟨fun _ _ => False⟩
  let Q := G.rules
  let ct (j : Fin 64) := X.h (mu ++ Common.w1Encode (Q.high k w j)) 48
  let c (j : Fin 64) : Chal := Common.sampleInBall (X.out (ct j))
  refine ⟨(Q.pick k w c).map c, .bind (fun j => X.out (mu ++ Common.w1Encode (Q.high k w j))) (.each _ fun j => .call (tab _).symm)
    (.bind c (.each _ fun j => .map (X.out (ct j)) (.call ((tab _).trans (congrArg _ (seed_out ..))).symm) rfl) (.pure _)), ?_⟩
  rw [hO]
  exact steer_rule X Q k A t0 n dev mu w hr hA ht ends

end Refine.Glaze.Play
