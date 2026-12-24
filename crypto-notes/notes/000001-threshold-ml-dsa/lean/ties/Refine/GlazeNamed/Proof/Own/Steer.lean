import Refine.GlazeNamed.Proof.Own.SteerCentre
/-! # The rules of the game steer as the code does -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Out Pad rot ringMul lowBits highBits low Mat modq)
open Common.KeyOnly (Public)
open Fips204 (R ml65)
open Mldsa (used intProduct)
open _root_.JointTest (Chal Rules offsetOf summed seedOf Fit polyMul conjugate largest bySize trim edges least column onColumn rowZero)
open Finset
open _root_.Glaze.Game (Row rows)

variable {k : Public} {col : ℕ → ℕ → ℕ → ℤ} {t0 : List R} {n dev : ℕ} {cell : ℤ} {F : Option Steering.File} {w : Pad 11}
theorem near_eq (v : Common.Vec 6 ℤ) (lo : ℕ → ℕ → ℤ) (h : ∀ x, lo (x.val / 256) (x.val % 256) = v x) (m : ℕ) (hm : m ≤ 6) :
    Steering.near (key65 cell dev col t0 F) lo m = ((bySize v).take m).map place := by
  have l : (bySize v).length = 6 * 256 := by rw [bySize, List.length_insertionSort, List.length_finRange]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Steering.near, ih (by omega), show (key65 cell dev col t0 F).P.k = 6 from rfl, grid_eq, List.filter_map, argmax_map,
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
theorem admits_fit (c : Chal) (h1 : ∑ t, c t ^ 2 = 49) (h2 : ∀ t, |c t| ≤ 1) : Steering.Admits (key65 cell dev col t0 F) (chal c) ↔ Fit c := by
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

/-- The move of a choice, from the six places and the point. -/
def moveAt (near : Fin 6 ↪ Fin (6 * 256)) (p : Common.Vec 6 Fq) (j : Fin 64) (i : Fin (6 * 256)) : ℤ :=
  if ∃ n, near n = i ∧ j.val.testBit n then (if 0 ≤ lowBits p i then 1 else -1) else 0
theorem move_eq (Q : Rules) (j i) : Q.move k w j i = moveAt (Q.near k (trim Q.ten w)) (Q.point k w) j i := rfl
theorem largest_get (v : Common.Vec 6 ℤ) (m : Fin 6) (h) : largest v m = (bySize v)[m.val]'h := by
  unfold largest
  exact congrFun (Function.Embedding.coeFn_mk _ _) m
/-- The cost of a choice, from the point, the moves and c t0. -/
def costAt (dev : ℕ) (p : Common.Vec 6 Fq) (m t : Common.Vec 6 ℤ) : ℤ := ∑ i,
  let g := 261888 - |lowBits p i - 523776 * m i + t i|
  let r : ℤ := dev * 24 / 10
  if 0 ≤ g then max (r - |g|) 0 ^ 2 else 2 * r ^ 2 - max (r - |g|) 0 ^ 2
/-- The rules end as both rules of the specifications do. -/
def Ends (Q : Rules) (dev : ℕ) : Prop := ∀ k w, Q.near k w = largest (lowBits (Q.point k w)) ∧
  ∀ j c, Q.cost k w j c = costAt dev (Q.point k w) (Q.move k w j) (Common.scale c (low k.2))
/-- The rules before their cost is set. -/
def uncosted (Q : Rules) : Rules := { Q with near := fun k x => largest (lowBits (Q.point k x)) }
theorem ends_ending (Q : Rules) (dev : ℕ) : Ends (Q.ending dev) dev := fun k w => by
  have e1 : (Q.ending dev).point k w = (uncosted Q).point k w := by simp only [Rules.point, Rules.offset, Rules.ending, uncosted]
  have e2 (j) : (Q.ending dev).move k w j = (uncosted Q).move k w j := funext fun i => by
    simp only [move_eq, Rules.point, Rules.offset, Rules.ending, uncosted]
  refine ⟨by simp only [Rules.point, Rules.offset, Rules.ending], fun j c => ?_⟩
  rw [e1, e2]
  unfold costAt Rules.ending uncosted
  with_reducible rfl
theorem ending_ten (Q : Rules) (dev : ℕ) : (Q.ending dev).ten = Q.ten := by simp only [Rules.ending]
/-- The high part of a pick, as the code lists it. -/
def highList (v : Common.Vec 6 (ZMod 16)) : List R := (Fips204.ofVec fun x => ((v x).val : ℤ)).toList

/-- The pick of rules that end so, on the hash X, once offset and point agree. -/
theorem steer_ending (X : Fips204.Xof) (Q : Rules) (hQ : Ends Q dev) (mu : Bytes) (hw : trim Q.ten w = w) {o V U}
    (pl : Steering.placed (key65 cell dev col t0 F) (Steering.image (key65 cell dev col t0 F) (padList Q.ten w) n) = (o, V, U))
    (pt : ∀ x : Fin (6 * 256), (V (x.val / 256) (x.val % 256) : Fq) = Q.point k w x)
    (ht : ∀ x : Fin (6 * 256), (t0[x.val / 256]! : R)[x.val % 256]! = Common.low k.2 x)
    (ends : ∀ j, (Fips204.sampleInBall ml65 X used (X.h (mu ++ Common.w1Encode (Q.high k w j)) 48)).isSome) :
    let ct (j : Fin 64) := X.h (mu ++ Common.w1Encode (Q.high k w j)) 48
    let c (j : Fin 64) : Chal := Common.sampleInBall (X.out (ct j))
    Steering.steer (key65 cell dev col t0 F) mu (padList Q.ten w) n X =
      (Q.pick k w c).map fun j => ⟨(o.2, o.1), highList (Q.high k w j), ct j ++ .replicate 16 0, chal (c j), U⟩ := by
  intro ct c
  have ball (j : Fin 64) : Fips204.sampleInBall ml65 X used (ct j) = some (chal (c j)) := by
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (ends j)
    rw [show c j = a.get from Fips204.ball_out le_rfl e]
    exact e.trans (congrArg some Vector.ofFn_getElem.symm)
  rw [Steering.steer, if_neg (not_not.2 (by rw [padList, List.length_ofFn])), pl]
  dsimp only
  generalize hh : (fun a b => (Fips204.decompose ml65 (V a b : Fq)).1) = hi
  generalize hl : (fun a b => (Fips204.decompose ml65 (V a b : Fq)).2) = lo
  have vh (x : Fin (6 * 256)) : (hi (x.val / 256) (x.val % 256) : ZMod 16) = highBits (Q.point k w) x := by
    rw [← hh]; dsimp only; rw [pt, Fips204.decompose_eq rfl]
    simp only [Common.highBits_form, Common.useHint_form, Bool.false_eq_true, if_false]
  have vl (x : Fin (6 * 256)) : lo (x.val / 256) (x.val % 256) = lowBits (Q.point k w) x := by
    rw [← hl]; dsimp only; rw [pt, Fips204.decompose_eq rfl, Common.lowBits_form]
  have nr (m : Fin 6) : (Steering.near (key65 cell dev col t0 F) lo 6)[m.val]! = place (Q.near k w m) := by
    have l : (bySize (lowBits (Q.point k w))).length = 6 * 256 := by rw [bySize, List.length_insertionSort, List.length_finRange]
    have := m.isLt
    rw [near_eq _ lo vl 6 le_rfl, getElem!_pos _ _ (by rw [List.length_map, List.length_take]; omega), List.getElem_map,
      List.getElem_take, (hQ k w).1, largest_get]
  have mv (j : Fin 64) (x : Fin (6 * 256)) : Steering.move (key65 cell dev col t0 F) lo j (x.val / 256) (x.val % 256) = Q.move k w j x := by
    rw [Steering.move, Rules.move, vl, hw]
    refine ite_congr (propext ⟨fun ⟨m, hm, a, b⟩ => ⟨⟨m, hm⟩, place_inj ((nr ⟨m, hm⟩).symm.trans b), a⟩,
      fun ⟨m, a, b⟩ => ⟨m, m.isLt, b, ?_⟩⟩) (fun _ => rfl) fun _ => rfl
    rw [nr, a]; rfl
  have wv (j : Fin 64) (x) : Fips204.toVec (Steering.w1 (key65 cell dev col t0 F) hi lo j) x = (Q.high k w j x).val := by
    simp only [Fips204.toVec, Steering.w1, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
    rw [mv, Rules.high, ← vh, ← Int.cast_add, ZMod.val_intCast]; rfl
  have wl (j : Fin 64) : (Steering.w1 (key65 cell dev col t0 F) hi lo j).toList = highList (Q.high k w j) := by
    refine congrArg Vector.toList (Vector.ext fun a ha => Vector.ext fun i hi' => ?_)
    have := wv j (finProdFinEquiv (⟨a, ha⟩, ⟨i, hi'⟩))
    simp only [Fips204.toVec, Fips204.Ntt.divNat_pair, Fips204.Ntt.modNat_pair, Fin.getElem_fin] at this
    simp only [Fips204.ofVec, Vector.getElem_ofFn]
    exact this
  have l48 : (key65 cell dev col t0 F).P.lambda / 4 = 48 := (by decide : ml65.lambda / 4 = 48)
  have cm (j : Fin 64) : Steering.commitment (key65 cell dev col t0 F) mu (Steering.w1 (key65 cell dev col t0 F) hi lo j) X = ct j ++ .replicate 16 0 := by
    rw [Steering.commitment, w1_bytes _ (Q.high k w j) (wv j), l48]
  have ch (j : Fin 64) : Steering.challenge (key65 cell dev col t0 F) (ct j ++ .replicate 16 0) X = chal (c j) := by
    have b := ball j
    rw [Mldsa.sampleInBall_total] at b
    rw [Steering.challenge, l48, List.take_left' (Fips204.h_length _ _)]
    split at b
    · exact Option.some.inj b
    · cases b
  have ad (j : Fin 64) : Steering.Admits (key65 cell dev col t0 F) (chal (c j)) ↔ Fit (c j) := by
    have a := ball_weight (P := ml65) (by decide) (ball j)
    have b := (Fips204.sampleInBall_weight (p := ml65) (by decide) (ball j)).1
    rw [Steer.sum_toList] at a
    simp only [chal, Fin.getElem_fin, Vector.getElem_ofFn] at a b
    exact admits_fit _ a fun t => abs_le.2 (by have : (c j t).natAbs ≤ 1 := b t; omega)
  have cost (j : Fin 64) : Steering.hintScore (key65 cell dev col t0 F) lo j (chal (c j)) = Q.cost k w j (c j) := by
    have pr (x : Fin (6 * 256)) : ((intProduct (t0[x.val / 256]! : R) (chal (c j)))[x.val % 256]! : ℤ) = Common.scale (c j) (low k.2) x := by
      rw [Nonce.product_comm, getElem!_pos (intProduct _ _) _ (Nat.mod_lt _ (by norm_num)), intProduct, Vector.getElem_ofFn, Common.scale, ringMul]
      refine sum_congr rfl fun e _ => ?_
      have := ht (finProdFinEquiv (x.divNat, e))
      rw [show (finProdFinEquiv (x.divNat, e)).val / 256 = x.val / 256 from congrArg Fin.val (Fips204.Ntt.divNat_pair _ _),
        show (finProdFinEquiv (x.divNat, e)).val % 256 = e.val from congrArg Fin.val (Fips204.Ntt.modNat_pair _ _),
        getElem!_pos (t0[x.val / 256]! : R) _ e.isLt] at this
      simp only [chal, Fin.getElem_fin, Vector.getElem_ofFn, this, Int.cast_id]
      rfl
    rw [Steering.hintScore, show (key65 cell dev col t0 F).P.k = 6 from rfl, sum_grid]
    simp only [vl, mv, pr]
    rw [(hQ k w).2, costAt]
    rfl
  have z : (padList Q.ten w)[0]! = if Q.ten then (w 0).val / 2 else (w 0).val := by
    rw [padList, getElem!_pos _ _ (by rw [List.length_ofFn]; norm_num), List.getElem_ofFn]; rfl
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.filter_congr (q := fun j => decide (Fit (c j))) fun j _ => by
      simp only [Function.comp, cm, ch, ad], z, List.head?_map,
    argmin_map Fin.val (fun j => Q.cost k w j (c j)) _ fun a b => by simp only [cm, ch, cost], ← apply_ite (Option.map Fin.val), Option.map_map,
    Rules.pick, hw]
  exact congrArg (Option.map · _) (funext fun j => by simp only [Function.comp, cm, ch, wl])

theorem seed_out (X : Fips204.Xof) (y : Bytes) : List.ofFn (seedOf (X.out y)) = X.h y 48 := by
  refine .trans ?_ (Fips204.take_out _ (by norm_num))
  exact List.ext_getElem (by rw [List.length_ofFn, Common.take, List.length_take, List.length_ofFn]; rfl) fun i _ _ => by
    simp only [List.getElem_ofFn, Common.take, List.getElem_take, seedOf]; rfl
/-- **The pick of the code is the pick of the game's rules**, with its index, high part, commitment hash, challenge and first offset. -/
theorem steer_rules {ρ : Row} (Δ : Glaze.Game.Dealer ρ) (X : Fips204.Xof) (r : ℕ) (file : Bytes) (k : Public) (A : Vector (Vector Fips204.Rq 5) 6)
    (t0 : List R) (mu : Bytes) (w : Pad 11) (row : Δ.row r ∈ rows) (hA : SameMatrix A k) (hw : w = trim (Δ.row r).ten w)
    (ht : ∀ x : Fin (6 * 256), (t0[x.val / 256]! : R)[x.val % 256]! = Common.low k.2 x)
    (ends : ∀ j, (Fips204.sampleInBall ml65 X used (X.h (mu ++ Common.w1Encode ((Δ.steering r file).high k w j)) 48)).isSome) :
    let σ := Δ.row r; let Q := Δ.steering r file
    let ct (j : Fin 64) := X.h (mu ++ Common.w1Encode (Q.high k w j)) 48
    let c (j : Fin 64) : Chal := Common.sampleInBall (X.out (ct j))
    Steering.steer (Steering.keyOf .MlDsa65 A t0 σ.dev₂ σ.cell (if σ.Centred then some (Centred.decode file) else none)) mu (padList σ.ten w) σ.T' X =
      (Q.pick k w c).map fun j => ⟨((Q.index k w).1.val, (Q.index k w).2.val), highList (Q.high k w j), ct j ++ .replicate 16 0, chal (c j),
        if σ.Centred then some (.ofFn fun i => Q.offset k w (i.castLE (by norm_num))) else none⟩ := by
  intro σ Q ct c
  generalize hc : (fun s r i : ℕ => (((Fips204.intt (A[r]!)[s]!)[i]!).val : ℤ)) = col
  have h : Cols k col := fun r s x => by
    rw [← hc, ← hA r s x]
    simp only [Fin.getElem_fin]
    rw [getElem!_pos A r.val r.isLt, getElem!_pos _ s.val s.isLt, getElem!_pos _ x.val x.isLt]
  rw [show ∀ F, Steering.keyOf .MlDsa65 A t0 σ.dev₂ σ.cell F = key65 (cellOf σ.ten) σ.dev₂ col t0 F from fun _ => hc ▸ rfl]
  by_cases cen : σ.Centred
  · have eleven : ∀ σ ∈ rows, σ.dev₀ ≠ 0 → σ.ten = false := by decide +kernel
    have ten := eleven σ row cen
    have e : Q = .centred σ.T' σ.dev₂ (.read file) := if_pos cen
    obtain ⟨V, pl, pt⟩ := placed_centred (dev := σ.dev₂) (t0 := t0) (sameFile file) h (image_eq (ten := false) (n := σ.T') (w := w)
      (dev := σ.dev₂) (col := col) (t0 := t0) (F := some (Centred.decode file)))
    rw [← e] at pl pt
    have qt : Q.ten = false := by rw [e, Rules.centred, ending_ten]
    have := steer_ending (cell := cellOf false) X Q (by rw [e, Rules.centred]; exact ends_ending _ _) mu (by rw [qt, trim, if_neg nofun])
      (by rw [qt]; exact pl) pt ht ends
    rw [qt] at this
    simp only [if_pos cen, ten]
    exact this
  · have e : Q = .plain σ.ten σ.T' σ.dev₂ := if_neg cen
    obtain ⟨V, pl, pt⟩ := placed_plain (n := σ.T') (dev := σ.dev₂) (t0 := t0) h hw.symm
    rw [← e] at pl pt
    have qt : Q.ten = σ.ten := by rw [e, Rules.plain, ending_ten]
    have := steer_ending X Q (by rw [e, Rules.plain]; exact ends_ending _ _) mu (by rw [qt]; exact hw.symm) (by rw [qt]; exact pl) pt ht ends
    rw [qt] at this
    simp only [if_neg cen]
    exact this
theorem low_get (k : Public) (x : Fin (6 * 256)) : ((Fips204.ofVec (low k.2)).toList[x.val / 256]! : R)[x.val % 256]! = low k.2 x := by
  have := x.isLt
  rw [getElem!_pos (Fips204.ofVec (low k.2)).toList _ (by rw [Vector.length_toList]; omega), getElem!_pos (_ : R) _ (Nat.mod_lt _ (by norm_num))]
  simp only [Fips204.ofVec, Vector.getElem_toList, Vector.getElem_ofFn]
  exact congrArg _ (Fin.ext (by simp only [finProdFinEquiv_apply_val]; omega))
theorem sameSteer : SameSteer := by
  intro Y g X r file k A t0 mu w σ Q row hA ht hg hw ct ends c
  have tab (x : Bytes) : hashed g x = X.out x :=
    List.ofFn_injective ((hg x).trans (by rw [Fips204.Xof.h]; exact congrArg _ (funext fun _ => rfl)))
  rw [steer_rules Y.Δ X r file k A t0 mu w row hA hw ht ends, Option.map_map]
  simp only [c, tab]
  exact congrArg (Option.map · _) (funext fun j => Prod.ext rfl (List.take_left' (by simp [Fips204.Xof.h])))

end Refine.Glaze.Play
