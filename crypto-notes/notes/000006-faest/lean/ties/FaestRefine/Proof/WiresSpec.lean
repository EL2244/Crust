import FaestRefine.Proof.WiresByte
import Faest.Proof.CSKey
/-! The constraints of the Spec for a 128-bit key, with states as functions of the place of a byte. -/
namespace FaestRefine.Wires
open Faest Faest.Enc
variable (Δ : K)

section tab
variable {X Y V : Type} {n a b : Nat} {f : Nat → X}
theorem slice_tab (h : a + b ≤ n) : ((tab n f).drop a).take b = tab b fun i => f (a + i) :=
  List.ext_getElem (by simp; omega) fun i _ _ => by simp [tab]
theorem take_tab (h : b ≤ n) : (tab n f).take b = tab b f :=
  List.ext_getElem (by simp; omega) fun i _ _ => by simp [tab]
theorem drop_tab : (tab n f).drop a = tab (n - a) fun i => f (a + i) :=
  List.ext_getElem (by simp) fun i _ _ => by simp [tab]
theorem zipWith_tab (g : Nat → Y) (h : X → Y → V) : List.zipWith h (tab n f) (tab n g) = tab n fun i => h (f i) (g i) :=
  List.ext_getElem (by simp) fun i _ _ => by simp [tab]
theorem tab_add : tab (n + a) f = tab n f ++ tab a fun i => f (n + i) := by simp [tab, List.range_add]
theorem roundKey_tab (h : 16 * a + 16 ≤ n) : roundKey 4 (tab n f) a = tab 16 fun i => f (16 * a + i) := slice_tab h
theorem word_tab (h : 4 * a + 4 ≤ n) : word (tab n f) a = tab 4 fun i => f (4 * a + i) := slice_tab h
end tab

/-- The constraints on a pair of rounds, from the first state, the round key and the state in the middle. -/
def pairCons (s k m : Nat → B) : List Z :=
  let z := vz Δ
  List.zipWith z.A.add (tab 16 fun i => z.inverseSBoxEval (m (13 * i % 16)))
    (z.addRoundKeyBytes (z.mixColumnsBytes 4 (tab 16 fun i => z.sBoxEval (s (5 * i % 16)))) (tab 16 k))

theorem pairCons_val {s k m : Nat → B} {c y : Nat → Nat → K} {r : Nat → K}
    (hs : ∀ i < 16, (vz Δ).conjugates (s i) = U (c i)) (hk : ∀ i < 16, (vz Δ).byteCombine (k i) = (r i, 1))
    (hm : ∀ i < 16, (vz Δ).conjugates ((vz Δ).inverseAffine (m (13 * i % 16))) = U (y i)) :
    (pairCons Δ s k m).map (·.1) = tab 16 fun i => y i 1 * (y i 2 * y i 3) * (y i 4 * y i 5 * (y i 6 * y i 7)) +
      mixElem (fun t => linear (c (5 * t % 16)) (zeta Δ) + zeta Δ 8 * Δ ^ 7) i + r i * Δ ^ 6 := by
  rw [pairCons, tab_congr fun i hi => sBoxEval_eq (hs _ (Nat.mod_lt _ (by decide))), mixColumnsBytes_tab,
    ZK.addRoundKeyBytes, zipWith_tab, zipWith_tab, map_tab]
  exact tab_congr fun i hi => by rw [inverseSBoxEval_eq (hm i hi), hk i hi, add_71, add_same, GF.add_assoc]

def mix (s : Nat → B) (i : Nat) : B := mixByte Δ (s i) (s (below i 1)) (s (below i 2)) (s (below i 3))

section enc
variable (inp out w k : Nat → B)
def mid (r i : Nat) : B := if r < 4 then w (16 * r + i) else (vz Δ).addByte (out i) (k (16 * 10 + i))
/-- The state at the start of pair `r`, before the round key. -/
def entry : Nat → Nat → B
  | 0 => inp
  | r + 1 => mix Δ (mid Δ out w k r)
def state (r i : Nat) : B := (vz Δ).addByte (entry Δ inp out w k r i) (k (16 * (2 * r) + i))
def encCons : List Z :=
  (tab 5 fun r => pairCons Δ (state Δ inp out w k r) (fun i => k (16 * (2 * r + 1) + i)) (mid Δ out w k r)).flatten

theorem encCstrnts_tab (em : Bool) :
    (vz Δ).encCstrnts ⟨128, em⟩ (tab 16 inp) (tab 16 out) (tab 64 w) (tab 176 k) = encCons Δ inp out w k := by
  have hN : OWF.Nst ⟨128, em⟩ = 4 := by cases em <;> rfl
  have hR : OWF.R ⟨128, em⟩ = 10 := by cases em <;> rfl
  have hm : ∀ r < 5, (vz Δ).encMid ⟨128, em⟩ (tab 16 out) (tab 64 w) (tab 176 k) r = tab 16 (mid Δ out w k r) := fun r hr => by
    unfold mid
    simp only [ZK.encMid, hN, hR]
    split
    · rw [roundKey_tab (by omega), ZK.addBits, zipWith_tab]; simp [*]
    · rw [roundKey_tab (by omega)]; simp [show r < 4 by omega]
  have hs : ∀ r < 5, (vz Δ).encState ⟨128, em⟩ (tab 16 inp) (tab 16 out) (tab 64 w) (tab 176 k) r =
      tab 16 (state Δ inp out w k r) := fun r hr => by
    cases r with
    | zero => rw [ZK.encState, hN, roundKey_tab (by omega), ZK.addBits, zipWith_tab]; rfl
    | succ r =>
      rw [ZK.encState, hN, roundKey_tab (by omega), hm r (by omega),
        show ∀ s, (vz Δ).bitwiseMixColumns 4 (tab 16 s) = tab 16 (mix Δ s) from fun _ => rfl, ZK.addBits, zipWith_tab]
      rfl
  simp only [ZK.encCstrnts, hN, hR]
  refine congrArg _ (tab_congr fun r hr => ?_)
  rw [hm r hr, hs r hr, roundKey_tab (by omega)]
  rfl
end enc

/-- Byte `t` of the secret round keys. -/
def keyByte (w : Nat → B) (t : Nat) : B :=
  if t < 16 then w t else if t % 16 < 4 then w (16 + 4 * (t / 16 - 1) + t % 16)
  else (vz Δ).addByte (keyByte w (t - 16)) (keyByte w (t - 4))

theorem keyExpFwd_tab (w : Nat → B) : (vz Δ).keyExpFwd ⟨128, false⟩ (tab 56 w) = tab 176 (keyByte Δ w) := by
  have (m : Nat) (hm : m ≤ 40) : (List.range' 4 m).foldl (init := ((tab 56 w).take (4 * 4), 4)) (fun (y, iwd) j =>
      if j % 4 = 0 ∨ (4 > 6 ∧ j % 4 = 4) then (y ++ word (tab 56 w) iwd, iwd + 1)
      else (y ++ (vz Δ).addBits (word y (j - 4)) (word y (j - 1)), iwd)) =
      (tab (16 + 4 * m) (keyByte Δ w), 4 + (m + 3) / 4) := by
    induction m with
    | zero => exact congrArg (·, 4) ((take_tab (by omega)).trans (tab_congr fun i hi => by rw [keyByte, if_pos hi]))
    | succ m ih =>
      rw [List.range'_concat, List.foldl_concat, ih (by omega), Nat.mul_succ, ← Nat.add_assoc, tab_add (n := 16 + 4 * m)]
      dsimp only
      split
      · rw [word_tab (by omega)]
        refine congr (congrArg _ (congrArg _ (tab_congr fun i hi => ?_))) (by omega)
        rw [keyByte, if_neg (by omega), if_pos (by omega)]; congr 1; omega
      · rw [word_tab (by omega), word_tab (by omega), ZK.addBits, zipWith_tab]
        refine congr (congrArg _ (congrArg _ (tab_congr fun i hi => ?_))) (by omega)
        rw [keyByte.eq_1 Δ w (16 + _ + _), if_neg (by omega), if_neg (by omega)]; congr 2 <;> omega
  exact congrArg Prod.fst (this 40 le_rfl)

/-- The constraints on the inversion `i` of round `j` of the key schedule. -/
def keyCons (w : Nat → B) (j i : Nat) : List Z :=
  let z := vz Δ
  let t := z.addByte (w (16 + (4 * j + i))) (keyByte Δ w (16 * j + i))
  invCons Δ (keyByte Δ w (16 * j + (12 + (i + 1) % 4))) (z.inverseAffine
    (if i = 0 then Faest.Byte.zipWith z.A.addc t (.ofFn fun b => .ofBool ((rcon j).val.getLsbD b)) else t))

theorem keyExpCstrnts_tab (w : Nat → B) : (vz Δ).keyExpCstrnts ⟨128, false⟩ (tab 56 w) =
    ((tab 10 fun j => (tab 4 (keyCons Δ w j)).flatten).flatten, tab 176 (keyByte Δ w)) := by
  simp only [ZK.keyExpCstrnts, keyExpFwd_tab, ZK.keyExpBkwd, drop_tab]
  refine congrArg (·, _) (congrArg _ (tab_congr fun j (hj : j < 10) => congrArg _ (tab_congr fun i hi => ?_)))
  have e (f : Nat → B) : (rotWord (tab 4 f)).getD i (vz Δ).z8 = f ((i + 1) % 4) := by
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals rfl
  simp only [OWF.Nk, OWF.step, OWF.Ske, Nat.reduceEqDiff, false_and, if_false, Bool.false_eq_true, Nat.reduceDiv,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub]
  rw [word_tab (by omega), e, getD_tab _ _ _ (by omega), getD_tab _ _ _ (by omega), getD_tab _ _ _ (by omega),
    show (4 * j + i) / 4 = j by omega, show (4 * j + i) % 4 = i by omega,
    show 4 * (3 + 4 * j) + (i + 1) % 4 = 16 * j + (12 + (i + 1) % 4) by omega, ← Nat.mul_assoc]
  rfl

section owf
variable (em : Bool) (w : Nat → B) (x y : List B8)
def const (x : List B8) (i : Nat) : B := (vz Δ).cbyte (x.getD i 0)
def keys : Nat → B := if em then const Δ (keyExpansion 4 4 10 x) else keyByte Δ w
def input : Nat → B := if em then w else const Δ x
def output (i : Nat) : B := if em then (vz Δ).addByte (w i) (const Δ y i) else const Δ y i
/-- The values of the constraints on the key schedule up to round `n`. -/
def keyVals (n : Nat) : List K := (tab n fun j => (tab 4 fun i => (keyCons Δ w j i).map (lifted Δ)).flatten).flatten

theorem map_cbyte {x : List B8} {n : Nat} (h : x.length = n) : x.map (vz Δ).cbyte = tab n (const Δ x) :=
  List.ext_getElem (by simp [h]) fun i hi _ => by simp [tab, const, show i < x.length by simpa using hi]

theorem length_expansion (h : x.length = 16) : (keyExpansion 4 4 10 x).length = 176 :=
  OWF.expand_length ⟨128, false⟩ (.inl rfl) x h

theorem owfConstraints_tab (hx : x.length = 16) (hy : y.length = 16) (n : Nat) (hn : n = if em then 16 else 56) :
    ((vz Δ).owfConstraints ⟨128, em⟩ (tab (n + 64) w) x y).map (·.1) =
      (w 0).b0.1 * (w 0).b1.1 * Δ ^ 5 :: (if em then [] else keyVals Δ w 10) ++
        (encCons Δ (input Δ em w x) (output Δ em w y) (fun i => w (n + i)) (keys Δ em w x)).map (·.1) := by
  subst hn
  cases em
  · simp only [ZK.owfConstraints, map_cbyte Δ hx, map_cbyte Δ hy, OWF.beta, OWF.Nk, OWF.Nst, OWF.R, OWF.lke, OWF.lenc,
      OWF.nx, OWF.Ske]
    simp only [Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.max_self, Bool.false_eq_true, if_false]
    rw [take_tab (by omega), keyExpCstrnts_tab, show ∀ g : Nat → List Z, (tab 1 g).flatten = g 0 from fun _ => List.append_nil _]
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceEqDiff, if_false]
    rw [slice_tab (by omega), show roundKey 4 (tab 16 (const Δ y)) 0 = tab 16 (const Δ y) from rfl, encCstrnts_tab]
    simp only [List.map_append, List.map_cons, List.map_map, map_flatten_tab, keyVals]
    rfl
  · simp only [ZK.owfConstraints, map_cbyte Δ hy, OWF.expand, OWF.Nk, OWF.Nst, OWF.R, OWF.lke, OWF.lenc, OWF.nx, OWF.Ske]
    simp only [if_true, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.max_self]
    rw [map_cbyte Δ (length_expansion x hx), slice_tab (by omega), take_tab (by omega), ZK.addBits, zipWith_tab, encCstrnts_tab]
    rfl
end owf

end FaestRefine.Wires
