import Selection.Proof.Threshold.Algebra
/-!
The tag has few roots under a nonzero shift, and weights that read only the corrupt shares leave `ξ` uniform.
Such a weight stands for conditioning on the adversary's view.
-/
namespace Selection.Thr.Key
open Faest
open Faest.Prog hiding pure bind
open Faest.GF (sumOver)
open Faest.UPoly
open Faest.Thr (samples_random)
open Faest.Thr.Shamir hiding weight_eq point_inj point_ne_zero sumOver_weight sumL_weight Local avg_shareOf exists_shift
  interpolate_shareOf
open Protocol

theorem le_of_eq' {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl

/-! ## Roots -/

section
variable {m : Nat}

theorem deg_shift (e : GF m) (n : Nat) : Deg (n + 1) fun x => (x + e) ^ n := by
  induction n with
  | zero => exact Deg.const 1
  | succ n ih => exact (ih.mulLin e 1).congr fun x => by rw [GF.pow_succ, GF.mul_one, GF.mul_comm, GF.add_comm]

theorem binomial (e : GF m) (n : Nat) : ∃ g, Deg n g ∧
    ∀ x, (x + e) ^ (n + 1) = x ^ (n + 1) + ((if n % 2 = 0 then e else 0) * x ^ n + g x) := by
  induction n with
  | zero => exact ⟨_, Deg.zero, fun x => by simp only [GF.pow_succ, GF.pow_zero, ite_true]; grind⟩
  | succ n ih =>
    obtain ⟨g, hg, h⟩ := ih
    refine ⟨_, ((Deg.pow n).smul ((if n % 2 = 0 then e else 0) * e)).add (hg.mulLin e 1), fun x => ?_⟩
    have c : (if (n + 1) % 2 = 0 then e else 0) = (if n % 2 = 0 then e else 0) + e := by
      by_cases p : n % 2 = 0
      · rw [ite_eq_left p, ite_eq_right (by omega), GF.add_self]
      · rw [ite_eq_right p, ite_eq_left (by omega), GF.zero_add]
    rw [GF.pow_succ (x + e) (n + 1), h, c, GF.pow_succ x (n + 1), GF.pow_succ x n]
    generalize (if n % 2 = 0 then e else 0) = c, x ^ n = u, g x = v
    grind

theorem evalLow_monomial (c x : GF m) (n : Nat) : evalLow (List.replicate n 0 ++ [c]) x = c * x ^ n := by
  induction n with
  | zero => simp only [List.replicate, List.nil_append, evalLow_cons, evalLow_nil, GF.pow_zero]; grind
  | succ n ih => rw [List.replicate_succ, List.cons_append, evalLow_cons, ih, GF.pow_succ]; grind

variable [GF.IsField m]

theorem avg_roots {p : List (GF m)} (hp : ∃ a ∈ p, a ≠ 0) {n : Nat} (hn : p.length ≤ n + 1) :
    (avg fun x => ind (evalLow p x = 0)) ≤ (n : Rat) / 2 ^ m := by
  have hl := GF.roots_lt hp (Enum.nodup.filter fun x => evalLow p x = 0) fun x hx => of_decide_eq_true (List.mem_filter.1 hx).2
  refine Rat.le_trans (avg_ind_le_length (Enum.elems.filter fun x => evalLow p x = 0) fun x h =>
    List.mem_filter.2 ⟨Enum.complete _, decide_eq_true h⟩) ?_
  rw [card_gf, Rat.natCast_pow]
  exact div_le_div_right' (Rat.le_of_lt (Rat.pow_pos (by decide))) (Rat.natCast_le_natCast.2 (by omega))

theorem avg_roots_lead {n : Nat} {g : GF m → GF m} (hg : Deg n g) {c : GF m} (hc : c ≠ 0) :
    (avg fun x => ind (c * x ^ n + g x = 0)) ≤ (n : Rat) / 2 ^ m := by
  obtain ⟨p, hp, e⟩ := hg
  have len : (addCoeffs (List.replicate n 0 ++ [c]) p).length = n + 1 := by rw [length_addCoeffs]; simp; omega
  have top : (addCoeffs (List.replicate n 0 ++ [c]) p).getD n 0 = c := by
    rw [getD_addCoeffs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none hp]
    simp [GF.add_zero]
  have := avg_roots (p := addCoeffs (List.replicate n 0 ++ [c]) p) (n := n)
    ⟨_, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _, top.symm ▸ hc⟩ (by omega)
  simpa only [evalLow_addCoeffs, evalLow_monomial, ← e] using this
end

variable {G : Protocol} (B : Box) {α β : Type}

def tagged (w : G.S.Key) (ξ : G.K) : G.Tagged := w ++ #v[ξ, G.tag B w ξ]
def check (x : G.Tagged) : G.K := x[G.S.r + 1] + G.tag B (G.keyOf x) x[G.S.r]

theorem keyOf_tagged (w : G.S.Key) (ξ) : G.keyOf (tagged B w ξ) = w := vext fun j => by simp [keyOf, tagged]
theorem tagged_xi (w : G.S.Key) (ξ) : (tagged B w ξ)[G.S.r] = ξ := by simp [tagged]
theorem tagged_tag (w : G.S.Key) (ξ) : (tagged B w ξ)[G.S.r + 1] = G.tag B w ξ := by simp [tagged]
theorem keyOf_plus (x y : G.Tagged) : G.keyOf (plus x y) = plus (G.keyOf x) (G.keyOf y) :=
  vext fun j => by rw [plus_get]; simp only [keyOf, get_ofFn, plus_nat]
theorem check_tagged (w : G.S.Key) (ξ) : check B (tagged B w ξ) = 0 := by
  rw [check, keyOf_tagged, tagged_xi, tagged_tag, GF.add_self]

/-- A nonzero shift passes for at most `B.degree - 1` values of `ξ`. -/
theorem check_roots [GF.IsField G.S.lam] (hB : B.Fits G) (w : G.S.Key) {e : G.Tagged} (he : e ≠ zeros) :
    (avg fun ξ => ind (check B (plus (tagged B w ξ) e) = 0)) ≤ ((B.degree - 1 : Nat) : Rat) / 2 ^ G.S.lam := by
  obtain ⟨odd, big⟩ := hB
  obtain ⟨n, hn⟩ : ∃ n, B.degree = n + 1 := ⟨B.degree - 1, by omega⟩
  simp only [check, keyOf_plus, keyOf_tagged, plus_nat, tagged_xi, tagged_tag, tag, hn, Nat.add_sub_cancel]
  by_cases h : e[G.S.r] = 0
  · have nz : ∃ a ∈ e[G.S.r + 1] :: (G.keyOf e).toList, a ≠ 0 := Classical.byContradiction fun no => he (Vector.ext fun i hi => by
      have z (a) (ha : a ∈ e[G.S.r + 1] :: (G.keyOf e).toList) : a = 0 := Classical.byContradiction fun q => no ⟨a, ha, q⟩
      rw [zeros_nat]
      by_cases p : i < G.S.r
      · refine z _ (List.mem_cons_of_mem _ ?_)
        rw [show e[i] = (G.keyOf e)[i] by simp [keyOf]]
        exact Vector.mem_toList_iff.2 (Vector.getElem_mem _)
      · obtain rfl | rfl : i = G.S.r ∨ i = G.S.r + 1 := by omega
        · exact h
        · exact z _ List.mem_cons_self)
    refine Rat.le_trans (le_of_eq' (avg_congr fun ξ => congrArg (fun y => ind (y = 0)) ?_)) (avg_roots nz (by simp; omega))
    rw [evalLow_cons, evalLow_eq_sum ξ G.S.r _ (by simp), h, GF.add_zero]
    simp only [plus_get, GF.add_mul, sumOver_add]
    rw [sumOver_congr (f := fun d : Fin G.S.r => (G.keyOf e).toList.getD d 0 * _)
      (g := fun d => (G.keyOf e)[d] * ξ ^ (d.val + 1)) fun d => by simp]
    exact (by intros; grind : ∀ a b c d : G.K, a + b + c + (a + (b + d)) = c + d) _ _ _ _
  · obtain ⟨g, hg, eq⟩ := binomial e[G.S.r] n
    rw [ite_eq_left (by omega)] at eq
    have low : Deg n fun ξ => g ξ + ((sumOver fun j : Fin G.S.r => w[j] * ξ ^ (j.val + 1)) + e[G.S.r + 1] +
        sumOver fun j : Fin G.S.r => (plus w (G.keyOf e))[j] * (ξ + e[G.S.r]) ^ (j.val + 1)) :=
      hg.add (((Deg.sum _ fun j : Fin G.S.r => ((Deg.pow _).smul _).mono (by omega)).add ((Deg.const _).mono (by omega))).add
        (Deg.sum _ fun j : Fin G.S.r => ((deg_shift _ _).smul _).mono (by omega)))
    refine Rat.le_trans (le_of_eq' (avg_congr fun ξ => congrArg (fun y => ind (y = 0)) ?_)) (avg_roots_lead low h)
    rw [eq]
    exact (by intros; grind : ∀ a b c d u v : G.K, a + b + c + (a + (u + v) + d) = u + (v + (b + c + d))) _ _ _ _ _ _

/-! ## Weights -/

abbrev Shares (G : Protocol) := G.Party → G.Tagged

/-- `f` reads only the shares of the corrupt holders. -/
def Local (f : Shares G → β) : Prop := ∀ a b, (∀ i ∈ G.corrupt, a i = b i) → f a = f b

noncomputable def dealt (w : G.S.Key) (f : Shares G → Rat) : Rat := avg fun ξ => avg fun co => f (G.shareOf (tagged B w ξ) co)
noncomputable def zeroed (f : Shares G → Rat) : Rat := avg fun co => f (G.shareOf zeros co)

/-- Given the corrupt shares, `U` on a sharing of `w` is on average at most `V` on a sharing of zero, plus `ε`. -/
def Below (w : G.S.Key) (ε : Rat) (U V : Shares G → Rat) : Prop :=
  ∀ c : Shares G → Rat, (∀ a, 0 ≤ c a) → Local c → dealt B w (fun a => c a * U a) ≤ zeroed fun a => c a * (V a + ε)

variable {B} {w : G.S.Key} {ε : Rat}

theorem Below.mono {ε' U V} (h : Below B w ε' U V) (he : ε' ≤ ε) : Below B w ε U V := fun c h0 hc =>
  Rat.le_trans (h c h0 hc) (avg_mono fun _ => Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 he) (h0 _))

theorem Below.congr {U V U' V'} (h : Below B w ε U V) (hU : ∀ a, U' a = U a) (hV : ∀ a, V' a = V a) :
    Below B w ε U' V' := by rw [funext hU, funext hV]; exact h

theorem dealt_avg [Enum β] (f : β → Shares G → Rat) : dealt B w (fun a => avg (f · a)) = avg fun i => dealt B w (f i) := by
  unfold dealt
  rw [avg_comm (fun i ξ => avg fun co => f i (G.shareOf (tagged B w ξ) co))]
  exact avg_congr fun ξ => avg_comm _
theorem zeroed_avg [Enum β] (f : β → Shares G → Rat) : zeroed (fun a => avg (f · a)) = avg fun i => zeroed (f i) := avg_comm _

theorem below_avg [Enum β] [Nonempty β] {U V : β → Shares G → Rat} (h : ∀ i, Below B w ε (U i) (V i)) :
    Below B w ε (fun a => avg (U · a)) fun a => avg (V · a) := fun c h0 hc => by
  have := avg_mono fun i => h i c h0 hc
  rw [← dealt_avg, ← zeroed_avg] at this
  simpa only [avg_mul_left, avg_add, avg_const] using this

theorem below_ex {O : Sig} {H} {p : Prog O β} {U V : β → Shares G → Rat} (h : All (fun r => Below B w ε (U r) (V r)) p) :
    Below B w ε (fun a => ex H p (U · a)) fun a => ex H p (V · a) := by
  induction p with
  | pure r => exact h
  | unif n c ih => simp only [ex_unif]; exact below_avg fun i => ih i (h i)
  | query q c ih => exact ih (H q) (h _)

theorem lsum_pick [Enum β] (v : β) (f : β → Rat) : lsum Enum.elems (fun e => ind (e = v) * f e) = f v := by
  rw [lsum_congr (g := fun e => ind (e = v) * f v), lsum_mul_right, lsum_ind_eq_of_nodup Enum.nodup,
    ind_true (Enum.complete v), Rat.one_mul]
  intro e _
  by_cases h : e = v
  · rw [h]
  · rw [ind_false h, Rat.zero_mul, Rat.zero_mul]

/-- Condition on a value that the corrupt shares determine. -/
theorem below_split [Enum β] {g : Shares G → β} (hg : Local g) {U V : β → Shares G → Rat}
    (h : ∀ e, Below B w ε (U e) (V e)) : Below B w ε (fun a => U (g a) a) fun a => V (g a) a := fun c h0 hc => by
  have := lsum_mono (l := Enum.elems) fun e _ => h e (fun a => ind (e = g a) * c a)
    (fun a => Rat.mul_nonneg (ind_nonneg _) (h0 a)) fun a b hab => by simp only [hg a b hab, hc a b hab]
  simp only [dealt, zeroed, ← avg_lsum] at this
  simpa only [dealt, zeroed, Rat.mul_assoc, lsum_pick] using this

/-- The shift that the corrupt inputs cause depends only on the corrupt shares. -/
theorem local_shift (first given) : Local fun a : Shares G => plus (G.interpolate first a) (G.input a first given) :=
  fun a b h => vext fun c => by
    simp only [input, plus_get, interpolate_get, ← sumL_add]
    refine sumL_congr fun i _ => ?_
    by_cases hi : i ∈ G.corrupt
    · simp only [h i hi, hi, ite_true]
    · simp only [hi, ite_false, GF.add_self]

theorem le_add_one {o a : Rat} (ho : o ≤ 1) (ha : 0 ≤ a) : o ≤ a + 1 := by grind

/-- Unless the tested value is zero, the opened value is uniform. -/
theorem opened_le [GF.IsField G.S.lam] (φ : G.K) {R : G.K → Rat} {o : Rat} (hB : ∀ v, 0 ≤ R v) (ho : o ≤ 1) :
    (avg fun ω : G.K => if ω * φ ≠ 0 then R (ω * φ) else o) ≤ avg R + (ind (φ = 0) + 1 / 2 ^ G.S.lam) := by
  by_cases h : φ = 0
  · have h1 := avg_nonneg hB
    have h2 := unit_nonneg G.S.lam
    rw [ind_true h]
    refine avg_le fun ω => ?_
    rw [h, GF.mul_zero, ite_eq_right (by simp)]
    rw [← Rat.add_assoc]
    exact Rat.le_trans (le_add_one ho h1) (le_add_nonneg h2)
  · rw [ind_false h, Rat.zero_add,
      avg_inj (· * φ) (fun _ _ => GF.mul_right_cancel h) fun v => if v ≠ 0 then R v else o]
    refine Rat.le_trans (avg_mono (g := fun v => R v + ind (v = 0)) fun v => ?_) ?_
    · have := hB v
      by_cases hv : v = 0
      · rw [ite_eq_right (by simp [hv]), ind_true hv]; exact le_add_one ho this
      · rw [ite_eq_left hv, ind_false hv]; exact le_add_nonneg Rat.le_refl
    · rw [avg_add, avg_ind_eq, card_gf, Rat.natCast_pow]; exact Rat.le_refl

variable (hG : G.Valid) (hc : G.corrupt.length < G.t)
include hG hc

theorem avg_weight {c : Shares G → Rat} (hl : Local c) (x) : (avg fun co => c (G.shareOf x co)) = zeroed c := by
  obtain ⟨z, hz⟩ := exists_van hG hc
  rw [← avg_inj (bump z x) (fun _ _ => bump_inj) fun co => c (G.shareOf x co)]
  refine avg_congr fun co => hl _ _ fun i hi => ?_
  have := shareOf_bump hz zeros x co i
  rwa [zeros_plus, hz.zero i hi, addMul_zero] at this

theorem below_const (k : Rat) : Below B w 0 (fun _ => k) fun _ => k := fun c _ hl => by
  simp only [dealt, avg_mul_right, avg_weight hG hc hl, Rat.add_zero, avg_const]
  simp only [zeroed, avg_mul_right]
  exact Rat.le_refl

/-- Pay for an event that depends only on `ξ`. -/
theorem below_pay {U U' V} (h : Below B w ε U' V) (b : G.K → Rat) {δ : Rat} (hb : avg b ≤ δ)
    (hU : ∀ ξ co, U (G.shareOf (tagged B w ξ) co) ≤ U' (G.shareOf (tagged B w ξ) co) + b ξ) :
    Below B w (ε + δ) U V := fun c h0 hl => by
  have h1 : dealt B w (fun a => c a * U a) ≤ dealt B w (fun a => c a * U' a) + zeroed c * avg b := by
    have := avg_mono fun ξ => avg_mono fun co =>
      Rat.mul_le_mul_of_nonneg_left (hU ξ co) (h0 (G.shareOf (tagged B w ξ) co))
    simpa only [dealt, Rat.mul_add, avg_add, avg_mul_right, avg_weight hG hc hl, avg_mul_left] using this
  have h2 : zeroed (fun a => c a * (V a + (ε + δ))) = zeroed (fun a => c a * (V a + ε)) + zeroed c * δ := by
    simp only [zeroed, Rat.mul_add, avg_add, avg_mul_right, Rat.add_assoc]
  have h3 : zeroed c * avg b ≤ zeroed c * δ := Rat.mul_le_mul_of_nonneg_left hb (avg_nonneg fun _ => h0 _)
  rw [h2]
  exact Rat.le_trans h1 (Rat.le_trans (Rat.add_le_add_right.2 (h c h0 hl)) (Rat.add_le_add_left.2 h3))

/-- One check. `I` interpolates the true shares, and `J` the ones that were input. -/
theorem below_check (hB : B.Fits G) (I J : Shares G → G.Tagged) (hI : ∀ x co, I (G.shareOf x co) = x)
    (hJ : Local fun a => plus (I a) (J a)) (R R' : G.K → Shares G → Rat) (O : G.S.Key → Shares G → Rat) (O' : Shares G → Rat)
    (hR0 : ∀ v a, 0 ≤ R v a) (hO1 : ∀ v a, O v a ≤ 1) (hR : ∀ v, Below B w ε (R v) (R' v)) (hO : Below B w ε (O w) O') :
    Below B w (ε + (B.degree : Rat) / 2 ^ G.S.lam)
      (fun a => avg fun ω : G.K => if ω * check B (J a) ≠ 0 then R (ω * check B (J a)) a else O (G.keyOf (J a)) a)
      fun a => if J a = I a then O' a else avg (R' · a) := by
  have := hG.isField
  refine (below_split hJ
    (U := fun e a => avg fun ω : G.K =>
      if ω * check B (plus (I a) e) ≠ 0 then R (ω * check B (plus (I a) e)) a else O (G.keyOf (plus (I a) e)) a)
    (V := fun e a => if plus (I a) e = I a then O' a else avg (R' · a)) fun e => ?_).congr
    (fun a => by simp only [plus_cancel]) fun a => by simp only [plus_cancel]
  by_cases he : e = zeros
  · simp only [he, plus_zeros, ite_true]
    refine below_pay hG hc hO (fun _ => 0) ?_ fun ξ co => avg_le fun ω => ?_
    · rw [avg_const]; exact div_nonneg _ _
    · rw [hI, check_tagged, GF.mul_zero, ite_eq_right (by simp), keyOf_tagged, Rat.add_zero]; exact Rat.le_refl
  · have ne (x : G.Tagged) : plus x e ≠ x := fun h => he (by rw [← plus_cancel x e, h, ← plus_cancel x zeros, plus_zeros])
    simp only [ite_eq_right (ne _)]
    refine below_pay hG hc (below_avg hR) (fun ξ => ind (check B (plus (tagged B w ξ) e) = 0) + 1 / 2 ^ G.S.lam)
      ?_ fun ξ co => ?_
    · rw [avg_add, avg_const]
      refine Rat.le_trans (Rat.add_le_add_right.2 (check_roots B hB w he)) (le_of_eq' ?_)
      obtain ⟨n, hn⟩ : ∃ n, B.degree = n + 1 := ⟨B.degree - 1, by have := hB.2; omega⟩
      rw [hn, Nat.add_sub_cancel, Rat.natCast_add]; grind
    · simp only [hI]
      exact opened_le _ (R := (R · _)) (fun v => hR0 v _) (hO1 _ _)

end Selection.Thr.Key
