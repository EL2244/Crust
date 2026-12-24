import Gyre.Circuit.Proof.Base
import Common.Tools.Encoding
import Common.Ladder.Proof.Convolve
import Gyre.Online.Proof.Plan
/-! # The last three openings are the view of the online game -/
noncomputable section
namespace Gyre.Circuit
open Common Classical Finset
variable {α : Type}

/-- Digits below the base come back from their packed values. -/
theorem unpack_pack {n m base len : ℕ} (hm : 0 < m) (hb : 0 < base) (hq : base ^ m ≤ q) (v : Fin n → ℕ) (hv : ∀ i, v i < base)
    (i : Fin n) (hi : i / m < len) (g : ℕ → Fq × Fq × Fq) :
    unpack m base (seen 0 g len (pack m base fun k => (v k : Fq))) i = v i := by
  have hn (j : ℕ) : nth v j < base := by unfold nth; split_ifs; exacts [hv _, hb]
  have hc (j : ℕ) : nth (fun k => (v k : Fq)) j = (nth v j : ℕ) := by unfold nth; split_ifs <;> simp
  have e : pack m base (fun k => (v k : Fq)) (i / m) = ((∑ j ∈ range m, base ^ j * nth v (m * (i / m) + j) : ℕ) : Fq) := by
    simp only [pack, hc, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  have s := seen_plain (n := 0) (g := g) (v := pack m base fun k => (v k : Fq)) hi
  rw [zero_add] at s
  rw [unpack, s, e, ZMod.val_natCast_of_lt (lt_of_lt_of_le (Digits.sum_lt (fun j => hn _) m) hq),
    Digits.digit_sum (v := fun j => nth v (m * (i / m) + j)) (fun j => hn _) (Nat.mod_lt _ hm), Nat.div_add_mod, nth_val]

/-- What an attempt of the online game shows and gives on the draw δ. -/
def outcome (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (δ : Draw) : Online.Shown × Option Sig :=
  let x := Online.scaled A δ.1 (Online.maskSample A δ.masks) δ.2.2.2
  let w1 := Online.rounded d x δ.2.2.2
  let ct := take 48 (H (mu ++ w1Encode w1))
  let c := sampleInBall (H ct)
  let v : Online.View := (w1, δ.1 + 8 • scale c (modq s.1), x - 16 • scale c (modq s.2))
  if Online.Passes (image A s) c v then ((v, some δ.masks.1), some (Online.signature A (image A s) ct c v δ.masks.1))
  else ((v, none), none)

theorem run_ite {c : Prop} [Decidable c] (a b : Circ Fq α) : (ite c a b).run = ite c a.run b.run := by split_ifs <;> rfl
theorem shown_zero (g : ℕ → Fq × Fq × Fq) (k : ℕ) (v : ℕ → Fq) : shown 0 g k v = (List.range k).map v := by simp [shown]
theorem shown_two {a b : ℕ} (g : ℕ → Fq × Fq × Fq) (u : Fin a → Fq) (v : Fin b → Fq) :
    shown 0 g (a + b) (fun i => if i < a then nth u i else nth v (i - a)) = List.ofFn u ++ List.ofFn v := by
  rw [shown_zero]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_append, List.length_ofFn, List.getElem_ofFn]
  simp only [List.length_map, List.length_range] at h1
  split_ifs with h
  · exact nth_lt u h
  · exact nth_lt v (by omega)

attribute [local irreducible] Online.Passes Online.signature sampleInBall take w1Encode scale Mat.app shown seen in
theorem finish_run (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (δ : Draw) :
    (finish H A (image A s) (modq s.1) (δ.ready A d) mu).run =
      (openings d (outcome H A s d mu δ).1, (outcome H A s d mu δ).2) := by
  set x := Online.scaled A δ.1 (Online.maskSample A δ.masks) δ.2.2.2 with hx
  set w1 := Online.rounded d x δ.2.2.2 with hw
  have he : (δ.ready A d).e - 1 = fun k => (((w1 k + (d k).val - 1).val : ℕ) : Fq) := by
    funext k; simp only [Draw.ready, Pi.sub_apply, Pi.one_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← hx, ← hw]
  have h1 : (fun k : Fin (6 * 256) => ((unpack 5 16 (seen 0 0 308 (pack 5 16 ((δ.ready A d).e - 1))) k : ℕ) : ZMod 16) + 1
      - ((δ.ready A d).d k).val) = w1 := by
    funext k
    rw [he, unpack_pack (by norm_num) (by norm_num) (by norm_num [q]) _ (fun k => ZMod.val_lt _) k (by omega),
      ZMod.natCast_zmod_val]
    show _ + 1 - ((d k).val : ZMod 16) = _
    ring
  have hs2 : ((fun k => image A s k • (1 : Fq)) - matAct A (modq s.1)) = modq s.2 := by
    funext k; simp [Common.image, matAct_eq]
  have hm : (δ.ready A d).m + const 288 = fun i => (((δ.2.1 i).val : ℕ) : Fq) := by
    funext i
    show ((-288 + (δ.2.1 i).val : ℤ) : Fq) + (288 : ℤ) • (1 : Fq) = _
    simp
  have h3 : (fun i : Fin (5 * 256) => ((unpack 2 1024 (seen 0 0 640 (pack 2 1024 ((δ.ready A d).m + const 288))) i : ℕ) : ℤ)
      - 288) = δ.masks.1 := by
    funext i
    rw [hm, unpack_pack (by norm_num) (by norm_num) (by norm_num [q]) _ (fun k => by have := (δ.2.1 k).2; omega) i (by omega)]
    show _ = -288 + ((δ.2.1 i).val : ℤ)
    ring
  unfold finish
  rw [run_opens]
  simp only [h1, hs2, scaleAct_eq]
  rw [run_opens, run_ite, run_opens, h3]
  set c := sampleInBall (H (take 48 (H (mu ++ w1Encode w1)))) with hc
  set psi := (δ.ready A d).xi + 8 • scale c (modq s.1) with hp
  set psi' := (δ.ready A d).x - 16 • scale c (modq s.2) with hp'
  have h2 : (fun i : Fin (5 * 256) => seen 0 0 2816 (fun i => if i < 1280 then nth psi i else nth psi' (i - 1280)) i) = psi := by
    funext i
    have := seen_plain (n := 0) (k := 2816) (i := i) (g := 0) (v := fun i => if i < 1280 then nth psi i else nth psi' (i - 1280))
      (by omega)
    rw [zero_add] at this
    rw [this, if_pos i.2, nth_val]
  have h2' : (fun i : Fin (6 * 256) => seen 0 0 2816 (fun i => if i < 1280 then nth psi i else nth psi' (i - 1280)) (1280 + i))
      = psi' := by
    funext i
    have := seen_plain (n := 0) (k := 2816) (i := 1280 + i) (g := 0)
      (v := fun i => if i < 1280 then nth psi i else nth psi' (i - 1280)) (by omega)
    rw [zero_add] at this
    rw [this, if_neg (by omega), Nat.add_sub_cancel_left, nth_val]
  have ht := shown_two (a := 5 * 256) (b := 6 * 256) 0 psi psi'
  rw [h2, h2', he, show shown 0 0 2816 (fun i => if i < 1280 then nth psi i else nth psi' (i - 1280)) = _ from ht,
    shown_zero, shown_zero]
  unfold outcome openings
  simp only [← hx, ← hw, ← hc]
  by_cases hpass : Online.Passes (image A s) c (w1, psi, psi')
  · rw [if_pos hpass, if_pos (show Online.Passes (image A s) c (w1, δ.1 + _, x - _) from hpass)]; rfl
  · rw [if_neg hpass, if_neg (show ¬ Online.Passes (image A s) c (w1, δ.1 + _, x - _) from hpass)]; rfl

/-- A uniform draw is uniform masks, a uniform ξ and a uniform u. -/
theorem unif_draw (f : Draw → PMF α) : (unif Draw).bind f = (unif (Vec 5 (Fin 576))).bind fun a =>
    (unif (Vec 6 (Fin 18))).bind fun b => (unif (Vec 5 Fq)).bind fun xi => (unif (Vec 6 (ZMod 16))).bind fun u =>
      f (xi, a, b, u) := by
  rw [Ladder.unif_prod, Ladder.unif_prod, Ladder.unif_prod]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun a => ?_)
  rw [PMF.bind_comm]
attribute [local irreducible] Online.Passes Online.signature sampleInBall take w1Encode scale Mat.app in
theorem attempt_law (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) :
    LowerBounds.Exact.law (Online.attempt (LowerBounds.Exact.fixedHash H) A s d mu) = (unif Draw).map (outcome H A s d mu) := by
  rw [PMF.map, unif_draw]
  simp only [Online.attempt, Online.view, Online.law_bind, Online.law_sample, Online.challengeOf_fixed, Online.law_pure,
    Online.masks, boxInt, Ladder.pmf_bind, Ladder.pmf_pure, Ladder.pmf_map, PMF.bind_bind, PMF.bind_map, PMF.pure_bind,
    Function.comp_def]
  rfl
theorem finishes : Finishes := fun H A s d mu => by
  have h := Online.law_map (fun x : Online.Shown × Option Sig => (openings d x.1, x.2))
    (Online.attempt (LowerBounds.Exact.fixedHash H) A s d mu)
  rw [attempt_law, PMF.map_comp] at h
  refine Eq.trans ?_ h.symm
  exact congrArg (PMF.map · (unif Draw)) (funext fun δ => finish_run H A s d mu δ)
end Gyre.Circuit
