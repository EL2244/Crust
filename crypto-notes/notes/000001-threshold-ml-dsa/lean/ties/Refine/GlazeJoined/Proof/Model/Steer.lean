import Refine.GlazeJoined.Proof.Model.Offset
import Refine.Glaze.Proof.Steer.Admit
import Refine.Glaze.Proof.Nonce.Near
/-! # The moves, the costs and the pick are the model's -/
noncomputable section
namespace Refine.GlazeJoined.Model.Rule
open Classical Finset
open Common (Bytes Fq q Pad rot ringMul lowBits highBits)
open Common.KeyOnly (Public)
open Fips204 (R ml65 real)
open Mldsa (intProduct)
open _root_.JointTest (File Chal Fit polyMul conjugate bySize rowZero edges phase column onColumn)
open _root_.Glaze.Game.Joined (summed offsetOf firstLeast largest Rules)
open Refine.Glaze

variable {k : Public} {col : ℕ → ℕ → ℕ → ℤ} {t0 : List R} {n dev : ℕ} {w : Pad 11} {Φ : Steering.File} {F : File}
theorem near_eq (v : Common.Vec 6 ℤ) (lo : ℕ → ℕ → ℤ) (h : ∀ x, lo (x.val / 256) (x.val % 256) = v x) (m : ℕ) (hm : m ≤ 10) :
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
theorem product_chal (a b : Chal) (t : Fin 256) : (intProduct (.ofFn a) (.ofFn b))[t] = polyMul a b t := by
  simp only [intProduct, polyMul, Fin.getElem_fin, Vector.getElem_ofFn]
theorem admits_fit (c : Chal) (h1 : ∑ t, c t ^ 2 = 49) (h2 : ∀ t, |c t| ≤ 1) : Steering.Admits (key65 dev col t0) (.ofFn c) ↔ Fit c := by
  have a : Steering.adjoint (.ofFn c) = .ofFn (conjugate c) := by
    refine congrArg Vector.ofFn (funext fun i => ?_)
    have := i.isLt
    unfold conjugate
    by_cases e : i = 0
    · subst e; simp
    · have e' : i.val ≠ 0 := fun c => e (Fin.ext c)
      rw [if_neg e', if_neg e, getElem!_pos _ _ (by omega), Vector.getElem_ofFn]
      exact congrArg (fun x => -c x) (Fin.ext (by rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]))
  rw [Steering.Admits, Steer.sum_toList, a, Nonce.product_comm, Fit]
  simp only [product_chal, h1, h2, implies_true, true_and, and_true]
  rfl

/-! ## The parts of the rule -/
theorem offset_spec : (Rules.joined n dev F).offset k w = let o := firstLeast (scoreAt n dev F k w)
    offsetOf (fun p => ((Glaze.Game.Joined.centring F n k.1.2 (rowZero w) o.2 p + JointTest.turn o.1 F.v₀ p : ℤ) : Fq).valMinAbs) o.2 := by
  unfold scoreAt
  simp only [Rules.offset, Rules.joined]
theorem point_spec : (Rules.joined n dev F).point k w = summed n w + k.1.2.app (Common.modq ((Rules.joined n dev F).offset k w)) := by
  simp only [Rules.point, Rules.joined]
theorem near_spec : (Rules.joined n dev F).near k w = largest (lowBits ((Rules.joined n dev F).point k w)) := by
  simp only [Rules.point, Rules.offset, Rules.joined]
theorem largest_get (v : Common.Vec 6 ℤ) (m : Fin 10) (h) : largest v m = (bySize v)[m.val]'h := by
  unfold largest
  exact congrFun (Function.Embedding.coeFn_mk _ _) m
/-- The cost of a choice, from the point, the moves and c t0. -/
def costAt (dev : ℕ) (p : Common.Vec 6 Fq) (m t : Common.Vec 6 ℤ) : ℤ := ∑ i,
  let g := 4092 - |lowBits p i / 64 - 8184 * m i + t i|
  let r : ℤ := dev * 24 / 10 / 64
  if 0 ≤ g then max (r - |g|) 0 ^ 2 else 2 * r ^ 2 - max (r - |g|) 0 ^ 2
/-- The move of a choice, from the ten places and the point. -/
def moveAt (near : Fin 10 ↪ Fin (6 * 256)) (p : Common.Vec 6 Fq) (j : Fin 1024) (i : Fin (6 * 256)) : ℤ :=
  if ∃ n, near n = i ∧ j.val.testBit n then (if 0 ≤ lowBits p i then 1 else -1) else 0
theorem move_eq (R : Rules) (j i) : R.move k w j i = moveAt (R.near k w) (R.point k w) j i := rfl
/-- The rule before its cost is set. -/
def uncosted (T dev : ℕ) (F : File) : Rules :=
  let R : Rules :=
    { signers := T, near _ _ := largest 0, cost _ _ _ _ := 0
      offsets k x o := offsetOf (fun p => ((Glaze.Game.Joined.centring F T k.1.2 x o.2 p + JointTest.turn o.1 F.v₀ p : ℤ) : Fq).valMinAbs) o.2
      index k x := firstLeast fun o => edges dev (phase (summed T x + rot o.2.val (column k.1.2 1) +
        onColumn k.1.2 (Glaze.Game.Joined.centring F T k.1.2 (rowZero x) o.2))) (phase (onColumn k.1.2 F.v₀)) o.1 }
  { R with near := fun k x => largest (lowBits (R.point k x)) }
theorem cost_spec (j c) : (Rules.joined n dev F).cost k w j c = costAt dev ((Rules.joined n dev F).point k w) ((Rules.joined n dev F).move k w j)
    (Common.scale c fun l => (Common.low k.2 l + 32) / 64) := by
  have e1 : (Rules.joined n dev F).point k w = (uncosted n dev F).point k w := by simp only [Rules.point, Rules.offset, Rules.joined, uncosted]
  have e2 : (Rules.joined n dev F).move k w j = (uncosted n dev F).move k w j := funext fun i => by
    simp only [move_eq, Rules.point, Rules.offset, Rules.joined, uncosted]
  rw [e1, e2]
  unfold costAt Rules.joined uncosted
  with_reducible rfl

/-- Lines 3 and 4 at a given index. -/
def placedWith (S : Steering.Key) (Φ : Steering.File) (W : ℕ → ℕ → ℤ) (o : ℕ × ℕ) : List R × (ℕ → ℕ → ℤ) :=
  let U (i : ℕ) := Common.modpm (Steering.centring S W Φ o.1 i + Steering.sign o.2 * Steering.turn Φ.v0 (o.2 % 256) i) q
  ((List.range S.P.l).map fun j => .ofFn fun i => if j = 0 then U i else if j = 1 ∧ i.val = o.1 then 1 else 0,
    fun k i => (W k i + Steering.product (S.col 0 k) U i + Steering.turn (S.col 1 k) o.1 i) % q)
theorem placed_with (S Φ W) : placedAt S Φ W = placedWith S Φ W (((Steering.grid 32 512).argmin (Steering.centredScore S W Φ)).getD (0, 0)) := rfl
theorem with_eq (h : Cols k col) (hf : Same Φ F) (o : ZMod 512 × Fin 32) : let p := placedWith (key65 dev col t0) Φ (W dev col t0 w n) (indexOf o)
    let U := offsetOf (fun p => ((Glaze.Game.Joined.centring F n k.1.2 (rowZero w) o.2 p + JointTest.turn o.1 F.v₀ p : ℤ) : Fq).valMinAbs) o.2
    p.1 = polys U ∧ ∀ i : Fin (6 * 256), (p.2 (i.val / 256) (i.val % 256) : Fq) = (summed n w + k.1.2.app (Common.modq U)) i := by
  unfold placedWith
  dsimp only [indexOf]
  refine ⟨?_, fun i => ?_⟩
  · show List.map _ (List.range 5) = _
    rw [polys, ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
    refine List.map_congr_left fun j _ => congrArg Vector.ofFn (funext fun t => ?_)
    simp only [offsetOf, Fips204.Ntt.divNat_pair, Fips204.Ntt.modNat_pair, shift_eq h hf, Fin.ext_iff]; rfl
  · rw [ZMod.intCast_mod, Pi.add_apply, app_offset h _ (fun i => Common.modpm (Steering.centring (key65 dev col t0) (W dev col t0 w n) Φ o.2 i +
      Steering.sign o.1.val * Steering.turn Φ.v0 (o.1.val % 256) i) q) (shift_eq h hf o), W, image_eq]
    push_cast
    rw [ZMod.natCast_zmod_val, add_assoc]
theorem placed_eq (h : Cols k col) (hf : Same Φ F) : (placedAt (key65 dev col t0) Φ (W dev col t0 w n)).1 = polys ((Rules.joined n dev F).offset k w) ∧
    ∀ i : Fin (6 * 256), ((placedAt (key65 dev col t0) Φ (W dev col t0 w n)).2 (i.val / 256) (i.val % 256) : Fq) = (Rules.joined n dev F).point k w i := by
  rw [placed_with, best_eq h hf, point_spec, offset_spec]
  exact with_eq h hf _
/-- Lines 5 to 8 of SteerJ, after the offset and the point p. -/
def picked (S : Steering.Key) (mu : Bytes) (x : List ℕ) (p : List R × (ℕ → ℕ → ℤ)) : Option Pick :=
  let lo (a b : ℕ) := Fips204.lowBits S.P (p.2 a b)
  let w1 (j : ℕ) : Vector R S.P.k := .ofFn fun a => .ofFn fun i => ((Fips204.decompose S.P (p.2 a i : Fq)).1 + move S lo j a i) % 16
  let ct (j : ℕ) := Steering.commitment S mu (w1 j)
  let l := (List.range 1024).filter fun j => Steering.Admits S (Steering.challenge S (ct j))
  (if x[0]! % 256 = 0 then l.head? else l.argmin fun j => hints S lo j (Steering.challenge S (ct j))).map fun j =>
    ⟨p.1, (w1 j).toList, ct j, Steering.challenge S (ct j), (hints S lo j (Steering.challenge S (ct j))).toNat⟩
theorem steer_eq (S : Steering.Key) (Φ mu x T) (h : x.length = S.P.k * 256) : steer S Φ mu x T = picked S mu x (placedAt S Φ (Steering.image S x T)) := by
  rw [steer, steering, if_neg (not_not.2 h), picked]
  simp only [Fips204.lowBits_form]
  exact Option.map_map ..
theorem picked_eq (Q : Rules) (mu : Bytes) (p : List R × (ℕ → ℕ → ℤ)) (po : p.1 = polys (Q.offset k w))
    (pt : ∀ i : Fin (6 * 256), (p.2 (i.val / 256) (i.val % 256) : Fq) = Q.point k w i) (hn : Q.near k w = largest (lowBits (Q.point k w)))
    (hc : ∀ j y, Q.cost k w j y = costAt dev (Q.point k w) (Q.move k w j) (Common.scale y fun l => (Common.low k.2 l + 32) / 64))
    (ht : ∀ i : Fin (6 * 256), (t0[i.val / 256]!)[i.val % 256]! = Common.low k.2 i) :
    let S := key65 dev col t0; let lo (a b : ℕ) := Fips204.lowBits S.P (p.2 a b); let cells := List.ofFn fun i => (w i).val
    let ct (j : Fin 1024) := real.h (mu ++ Common.w1Encode (Q.high k w j)) 48; let c (j : Fin 1024) : Chal := Common.sampleInBall (real.out (ct j))
    (∀ (j : Fin 1024) (i : Fin (6 * 256)), move S lo j (i.val / 256) (i.val % 256) = Q.move k w j i) ∧
    (∀ (j : Fin 1024) (y : Chal), hints S lo j (.ofFn y) = Q.cost k w j y) ∧ (∀ j, Steering.challenge S (ct j ++ zeros 16) = .ofFn (c j)) ∧
    ((∀ j, ∑ t, c j t ^ 2 = 49) → picked S mu cells p = (Q.pick k w c).map fun j =>
      ⟨polys (Q.offset k w), polys fun i => (Q.high k w j i).val, ct j ++ zeros 16, .ofFn (c j), (Q.cost k w j (c j)).toNat⟩) := by
  intro S lo cells ct c
  have vh (x : Fin (6 * 256)) : ((Fips204.decompose ml65 (p.2 (x.val / 256) (x.val % 256) : Fq)).1 : ZMod 16) = highBits (Q.point k w) x := by
    rw [pt, Fips204.decompose_eq rfl]
    simp only [Common.highBits_form, Common.useHint_form, Bool.false_eq_true, if_false]
  have vl (x : Fin (6 * 256)) : lo (x.val / 256) (x.val % 256) = lowBits (Q.point k w) x := by
    show Fips204.lowBits ml65 _ = _
    rw [Fips204.lowBits_form, pt, Fips204.decompose_eq rfl, Common.lowBits_form]
  have nr (m : Fin 10) : (Steering.near S lo 10)[m.val]! = place (Q.near k w m) := by
    have l : (bySize (lowBits (Q.point k w))).length = 6 * 256 := by rw [bySize, List.length_insertionSort, List.length_finRange]
    have := m.isLt
    rw [near_eq _ lo vl 10 le_rfl, getElem!_pos _ _ (by rw [List.length_map, List.length_take]; omega), List.getElem_map,
      List.getElem_take, hn, largest_get]
  have mv (j : Fin 1024) (x : Fin (6 * 256)) : move S lo j (x.val / 256) (x.val % 256) = Q.move k w j x := by
    rw [move, Rules.move, vl]
    refine ite_congr (propext ⟨fun ⟨m, hm, a, b⟩ => ⟨⟨m, hm⟩, place_inj ((nr ⟨m, hm⟩).symm.trans b), a⟩,
      fun ⟨m, a, b⟩ => ⟨m, m.isLt, b, ?_⟩⟩) (fun _ => rfl) fun _ => rfl
    rw [nr, a]; rfl
  have cost (j : Fin 1024) (y : Chal) : hints S lo j (.ofFn y) = Q.cost k w j y := by
    have pr (x : Fin (6 * 256)) : ((intProduct ((t0[x.val / 256]! : R).map fun t => (t + 32) / 64) (.ofFn y))[x.val % 256]! : ℤ) =
        Common.scale y (fun l => (Common.low k.2 l + 32) / 64) x := by
      rw [Nonce.product_comm, getElem!_pos (intProduct _ _) _ (Nat.mod_lt _ (by norm_num)), intProduct, Vector.getElem_ofFn, Common.scale, ringMul]
      refine sum_congr rfl fun e _ => ?_
      have := ht (finProdFinEquiv (x.divNat, e))
      rw [show (finProdFinEquiv (x.divNat, e)).val / 256 = x.val / 256 from congrArg Fin.val (Fips204.Ntt.divNat_pair _ _),
        show (finProdFinEquiv (x.divNat, e)).val % 256 = e.val from congrArg Fin.val (Fips204.Ntt.modNat_pair _ _),
        getElem!_pos (t0[x.val / 256]! : R) _ e.isLt] at this
      simp only [Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map, this, Int.cast_id]
      rfl
    rw [hints, show S.P.k = 6 from rfl, sum_grid]
    simp only [vl, mv, show S.t0 = t0 from rfl, pr]
    rw [hc, costAt]
  have ch (j : Fin 1024) : Steering.challenge S (ct j ++ zeros 16) = .ofFn (c j) := by
    rw [Steering.challenge, show S.P.lambda / 4 = 48 from (by decide : ml65.lambda / 4 = 48), List.take_left' (Fips204.h_length _ _)]
    exact ball_out real (ct j)
  refine ⟨mv, cost, ch, fun ends => ?_⟩
  let w1 (j : ℕ) : Vector R 6 := .ofFn fun a => .ofFn fun i => ((Fips204.decompose ml65 (p.2 a i : Fq)).1 + move S lo j a i) % 16
  have hw (j : Fin 1024) (x : Fin (6 * 256)) : Fips204.toVec (w1 j) x = (Q.high k w j x).val := by
    simp only [Fips204.toVec, w1, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
    rw [mv, Rules.high, ← vh, ← Int.cast_add, ZMod.val_intCast]; rfl
  have hct (j : Fin 1024) : Steering.commitment S mu (w1 j) = ct j ++ zeros 16 := by
    rw [Steering.commitment, show S.P.lambda / 4 = 48 from (by decide : ml65.lambda / 4 = 48)]
    exact congrArg (fun y => real.h (mu ++ y) 48 ++ _) (w1_bytes _ _ (hw j))
  have hl (j : Fin 1024) : (w1 j).toList = polys fun i => (Q.high k w j i).val := by
    rw [polys, ← Vector.ofFn_getElem (xs := w1 j), Vector.toList_ofFn]
    refine congrArg List.ofFn (funext fun a => Vector.ext fun t ht => ?_)
    have := hw j (finProdFinEquiv (a, ⟨t, ht⟩))
    simp only [Fips204.toVec, Fips204.Ntt.divNat_pair, Fips204.Ntt.modNat_pair, Fin.getElem_fin] at this
    rw [this, Vector.getElem_ofFn]
  have z : cells[0]! = (w 0).val := by
    rw [getElem!_pos _ _ (by rw [List.length_ofFn]; norm_num), List.getElem_ofFn]; rfl
  have ps : ((List.range 1024).filter fun j => Steering.Admits S (Steering.challenge S (Steering.commitment S mu (w1 j)))) =
      ((List.finRange 1024).filter fun j => decide (Fit (c j))).map Fin.val := by
    rw [← List.map_coe_finRange_eq_range, List.filter_map]
    exact congrArg _ (List.filter_congr fun j _ => by simp only [Function.comp, hct, ch, admits_fit _ (ends j) (ball_small real _), S])
  unfold picked
  show Option.map (fun j => (⟨p.1, (w1 j).toList, Steering.commitment S mu (w1 j), Steering.challenge S (Steering.commitment S mu (w1 j)),
    (hints S lo j (Steering.challenge S (Steering.commitment S mu (w1 j)))).toNat⟩ : Pick)) (ite _ (List.head? (List.filter (fun j =>
      Steering.Admits S (Steering.challenge S (Steering.commitment S mu (w1 j)))) _)) (List.argmin (fun j => hints S lo j (Steering.challenge S
      (Steering.commitment S mu (w1 j)))) (List.filter (fun j => Steering.Admits S (Steering.challenge S (Steering.commitment S mu (w1 j)))) _))) = _
  rw [ps, z, List.head?_map, argmin_map Fin.val (fun j => Q.cost k w j (c j)) _ fun a b => by simp only [hct, ch, cost],
    ← apply_ite (Option.map Fin.val), Option.map_map, Rules.pick]
  refine congrFun (congrArg Option.map (funext fun j => ?_)) _
  rw [Function.comp, hct, ch, cost, hl, po]

theorem steers' : Steers := by
  intro k A t0 n dev file mu w hA ht
  generalize hc : (fun s r i : ℕ => (((Fips204.intt (A[r]!)[s]!)[i]!).val : ℤ)) = col
  have h : Cols k col := fun r s x => by
    rw [← hc, ← hA r s x]
    simp only [Fin.getElem_fin]
    rw [getElem!_pos A r.val r.isLt, getElem!_pos _ s.val s.isLt, getElem!_pos _ x.val x.isLt]
  rw [show Steering.keyOf .MlDsa65 A t0 dev 4092 = key65 dev col t0 from hc ▸ rfl]
  intro S Φ Q cells p lo ct c
  obtain ⟨po, pt⟩ := placed_eq (dev := dev) (t0 := t0) (n := n) (w := w) h (same file)
  obtain ⟨a, b, d, e⟩ := picked_eq (col := col) Q mu p po pt near_spec cost_spec ht
  exact ⟨po, pt, a, b, d, fun ends => (steer_eq S Φ mu cells n (by rw [List.length_ofFn])).trans (e ends)⟩

end Refine.GlazeJoined.Model.Rule
