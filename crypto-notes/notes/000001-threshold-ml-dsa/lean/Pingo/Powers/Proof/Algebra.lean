import Pingo.Powers.Proof.Defs
import Pingo.Seeds.Proof.Sharing
import Mathlib.Algebra.MvPolynomial.CommRing
/-! Lemma H5, the set `U*`, and the points at a first pass. -/
noncomputable section
namespace Pingo.Powers.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
open MvPolynomial
variable {G : Setting} {L : G.Lay} {ε ε' : ℕ → G.Msg} {ϑ : G.Ser → Fin 29 → G.F} {v : G.Seen} {I : G.Inputs} {a : G.Ser}

theorem wire_degree (ε : ℕ → G.Msg) (a : G.Ser) : ∀ u, (wire ε a u).totalDegree ≤ u + 1
  | 0 => (totalDegree_X _).le
  | u + 1 => (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by
      rw [totalDegree_X]; exact Nat.add_le_add_right (wire_degree ε a u) 1)) (by rw [totalDegree_C]; omega))

/-- The factor of the weight `ϑ_{k+2}`. -/
def factor (ε : ℕ → G.Msg) (a : G.Ser) (k : Fin 29) : MvPolynomial G.Place G.F :=
  wire ε a 1 * wire ε a (k + 1) - X none * wire ε a (k + 2)

theorem check_degree (L : G.Lay) (ε : ℕ → G.Msg) (ϑ : G.Ser → Fin 29 → G.F) : (check L ε ϑ).totalDegree ≤ 32 := by
  refine (totalDegree_add _ _).trans (max_le (totalDegree_finsetSum_le fun a _ => totalDegree_finsetSum_le fun k _ => ?_)
    (by rw [totalDegree_C]; omega))
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have k0 := k.2
  have h1 := wire_degree ε a 1
  have h2 := wire_degree ε a (k + 1)
  have h3 := wire_degree ε a (k + 2)
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by omega)) ((totalDegree_mul _ _).trans ?_))
  rw [totalDegree_X]; omega

theorem truth_some (ha : a ∈ L.series) {u : ℕ} (hu : u < 30) :
    truth L (u + 1) v I (some a) = mu v I a u * I.secret (some a) - I.mask (u + 1) (some a) := by
  have : Uses L (u + 1) (some a) := ⟨ha, by omega, by omega⟩
  simp only [truth, term, keep, if_pos this, form, one_mul, Nat.add_sub_cancel]

theorem truth_none : truth L 31 v I none = form L 31 v I none - I.mask 31 none := by
  have : Uses L 31 none := rfl
  simp only [truth, term, keep, if_pos this, one_mul]

theorem eval_wire (ha : a ∈ L.series) : ∀ u ≤ 30, eval I.secret (wire (errors L v I) a u) = mu v I a u
  | 0, _ => eval_X _
  | u + 1, h => by
    rw [wire, map_add, map_mul, eval_wire ha u (by omega), eval_X, eval_C, errors, Pi.sub_apply, truth_some ha (by omega), mu]
    ring

theorem delta_eq (L : G.Lay) (v : G.Seen) (I : G.Inputs) : delta v I = eval I.secret (check L (errors L v I) (weight v)) := by
  have : eval I.secret (∑ a ∈ L.series, ∑ k : Fin 29, C (weight v a k) * (wire (errors L v I) a 1 * wire (errors L v I) a (k + 1) -
      X none * wire (errors L v I) a (k + 2))) = form L 31 v I none := by
    simp only [map_sum, form]
    refine sum_congr rfl fun a ha => sum_congr rfl fun k _ => ?_
    have := k.2
    rw [map_mul, map_sub, map_mul, map_mul, eval_C, eval_X, eval_wire ha 1 (by omega), eval_wire ha _ (by omega),
      eval_wire ha _ (by omega)]
  rw [check, map_add, this, eval_C, errors, Pi.sub_apply, truth_none, delta]
  ring

theorem wire_exact : ∀ u, (∀ r, 1 ≤ r → r ≤ u → ε r (some a) = 0) → wire ε a u = X none * X (some a) ^ u
  | 0, _ => by simp [wire]
  | u + 1, h => by
    rw [wire, wire_exact u fun r h1 h2 => h r h1 (by omega), h (u + 1) (by omega) le_rfl, map_zero, add_zero, pow_succ, mul_assoc]

theorem check_exact (h : ¬ EarlyError L ε) (ϑ) : check L ε ϑ = C (ε 31 none) := by
  rw [check, sum_eq_zero, zero_add]
  refine fun a ha => sum_eq_zero fun k _ => ?_
  have z : ∀ r, 1 ≤ r → r ≤ 30 → ε r (some a) = 0 := fun r h1 h2 => by_contra fun n => h ⟨a, ha, r, h1, h2, n⟩
  have := k.2
  rw [wire_exact 1 fun r h1 h2 => z r h1 (by omega), wire_exact (k + 1) fun r h1 h2 => z r h1 (by omega),
    wire_exact (k + 2) fun r h1 h2 => z r h1 (by omega)]
  ring

theorem coeff_check {m : G.Place →₀ ℕ} (hm : m ≠ 0) (ϑ : G.Ser → Fin 29 → G.F) :
    (check L ε ϑ).coeff m = ∑ a ∈ L.series, ∑ k, (factor ε a k).coeff m * ϑ a k := by
  rw [check, MvPolynomial.coeff_add, coeff_C, if_neg hm.symm, add_zero, coeff_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [coeff_sum]
  exact sum_congr rfl fun k _ => by rw [coeff_C_mul, mul_comm]; rfl

theorem exists_factor (h : EarlyError L ε) : ∃ m ≠ 0, ∃ a ∈ L.series, ∃ k, (factor ε a k).coeff m ≠ 0 := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
  have z : ∀ r, 1 ≤ r → r < Nat.find h → ε r (some a) = 0 := fun r k1 k2 =>
    by_contra fun n => Nat.find_min h k2 ⟨k1, by omega, n⟩
  generalize Nat.find h = u at h1 h2 h3 z
  rcases h1.eq_or_lt with rfl | lt
  · have ne : (Finsupp.single none 1 : G.Place →₀ ℕ) ≠ Finsupp.single none 1 + Finsupp.single (some a) 1 := fun e => by
      simpa using DFunLike.congr_fun e (some a)
    have ne' : (Finsupp.single none 1 + Finsupp.single (some a) 1 : G.Place →₀ ℕ) ≠ 0 := fun e => by
      simpa using DFunLike.congr_fun e none
    refine ⟨_, ne', a, ha, 0, ?_⟩
    have : factor ε a 0 = C (ε 1 (some a)) * (X none * X (some a)) + C (ε 1 (some a) ^ 2) - C (ε 2 (some a)) * X none := by
      simp only [factor, zero_add, wire, map_pow]; ring
    rw [this, coeff_sub, MvPolynomial.coeff_add, coeff_C_mul, coeff_C_mul, coeff_C, if_neg ne'.symm, coeff_X, if_neg ne, X, X, monomial_mul,
      coeff_monomial, if_pos rfl]
    simpa using h3
  · obtain ⟨k, rfl⟩ : ∃ k : Fin 29, u = k + 2 := ⟨⟨u - 2, by omega⟩, by simp only; omega⟩
    refine ⟨Finsupp.single none 1, by simp, a, ha, k, ?_⟩
    have : factor ε a k = C (-ε (k + 2) (some a)) * X none := by
      rw [factor, show wire ε a (k + 2) = wire ε a (k + 1) * X (some a) + C (ε (k + 2) (some a)) from rfl,
        wire_exact 1 fun r h1 h2 => z r h1 (by omega), wire_exact (k + 1) fun r h1 h2 => z r h1 (by omega), map_neg]
      ring
    rw [this, coeff_C_mul, coeff_X]
    simpa using h3

theorem true_errors (h : IsTrue L v I) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ v.length) : errors L v I r = 0 := by
  rw [errors, h r h1 h2, sub_self]

theorem true_mu (len : 30 ≤ v.length) (h : IsTrue L v I) (ha : a ∈ L.series) {u : ℕ} (hu : u ≤ 30) :
    mu v I a u = I.secret none * I.secret (some a) ^ u := by
  rw [← eval_wire ha u hu, wire_exact u fun r h1 h2 => by rw [true_errors h h1 (by omega)]; rfl]
  simp

theorem true_delta (len : v.length = 31) (h : IsTrue L v I) : delta v I = 0 := by
  rw [delta_eq L, check_exact, true_errors h (by omega) len.ge]
  · simp
  · rintro ⟨a, -, u, h1, h2, n⟩
    exact n (by rw [true_errors h h1 (by omega)]; rfl)

theorem errorsClaim : Errors := fun G L => by
  refine ⟨check_degree L, delta_eq L, fun v I len h => ⟨fun a ha u hu => true_mu (by omega) h ha hu, true_delta len h⟩,
    fun ε h => ?_⟩
  obtain ⟨m, hm, k⟩ := exists_factor h
  exact ⟨m, fun a k => (factor ε a k).coeff m, hm, k, coeff_check hm⟩

theorem wire_congr : ∀ u, (∀ r, 1 ≤ r → r ≤ u → ε r (some a) = ε' r (some a)) → wire ε a u = wire ε' a u
  | 0, _ => rfl
  | u + 1, h => by rw [wire, wire, wire_congr u fun r h1 h2 => h r h1 (by omega), h (u + 1) (by omega) le_rfl]

theorem factor_congr (h : ∀ r, 1 ≤ r → r ≤ 30 → ε r (some a) = ε' r (some a)) (k : Fin 29) : factor ε a k = factor ε' a k := by
  have := k.2
  rw [factor, factor, wire_congr 1 fun r h1 h2 => h r h1 (by omega), wire_congr (k + 1) fun r h1 h2 => h r h1 (by omega),
    wire_congr (k + 2) fun r h1 h2 => h r h1 (by omega)]

theorem check_congr (h : ∀ r p, Uses L r p → ε r p = ε' r p) : check L ε ϑ = check L ε' ϑ := by
  rw [check, check, h 31 none rfl]
  exact congrArg (· + _) (sum_congr rfl fun a ha => sum_congr rfl fun k _ =>
    congrArg _ (factor_congr (fun r h1 h2 => h r _ ⟨ha, h1, h2⟩) k))

theorem check_ne (hc : Caught L v I) (len : v.length = 31) (k : Kept L v) (f : ¬ IsTrue L v I) :
    check L (errors L v I) (weight v) ≠ 0 := by
  by_cases e : EarlyError L (errors L v I)
  · obtain ⟨m, -, hm⟩ := hc (by omega) e
    exact fun z => hm (by rw [z, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
  · rw [check_exact e, Ne, C_eq_zero]
    refine fun z => f fun r h1 h2 => funext fun p => ?_
    by_cases u : Uses L r p
    · refine sub_eq_zero.1 ?_
      cases p with
      | none => obtain rfl : r = 31 := u; exact z
      | some a => exact by_contra fun n => e ⟨a, u.1, r, u.2.1, u.2.2, n⟩
    · rw [← k r h1 h2]
      simp only [truth, term, keep, if_neg u]

/-! ## The set `U*` -/

theorem card_first {β : Type} [LinearOrder β] (H : Finset β) {n : ℕ} (hn : n ≤ #H) :
    #{j ∈ H | #{l ∈ H | l < j} < n} = n := by
  let rk : β → ℕ := fun j => #{l ∈ H | l < j}
  have mono : ∀ j ∈ H, ∀ j', j < j' → rk j < rk j' := fun j hj j' lt =>
    card_lt_card ⟨fun l hl => mem_filter.2 ⟨(mem_filter.1 hl).1, (mem_filter.1 hl).2.trans lt⟩,
      fun k => lt_irrefl j (mem_filter.1 (k (mem_filter.2 ⟨hj, lt⟩))).2⟩
  have inj : Set.InjOn rk H := fun j hj j' hj' e => by
    rcases lt_trichotomy j j' with k | k | k
    · exact absurd e (mono j hj j' k).ne
    · exact k
    · exact absurd e (mono j' hj' j k).ne'
  have im : H.image rk = range #H := eq_of_subset_of_card_le (fun x hx => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    exact mem_range.2 (card_lt_card ⟨filter_subset _ _, fun k => lt_irrefl j (mem_filter.1 (k hj)).2⟩))
    (by rw [card_range, card_image_of_injOn inj])
  rw [← card_image_of_injOn (inj.mono (coe_subset.2 (filter_subset _ _))), ← filter_image (p := (· < n)), im]
  rw [show (range #H).filter (· < n) = range n by ext x; simp only [mem_filter, mem_range]; omega, card_range]

theorem few_corrupt (ok : G.Ok) (L : G.Lay) : #{j | ¬ Honest L j} ≤ G.f := by
  refine le_trans (card_le_card_of_injOn L.S (fun j hj => ?_) L.S.injective.injOn) ok.few
  simpa [Honest] using hj

theorem card_star (ok : G.Ok) (L : G.Lay) : #(star L) = G.f := by
  have h1 := few_corrupt ok L
  have h2 := ok.majority
  have h3 : #(univ.filter (Honest L)) + #{j | ¬ Honest L j} = G.T := by
    have := card_filter_add_card_filter_not (s := univ) (Honest L)
    rw [card_univ, Fintype.card_fin] at this
    convert this
  have h4 := card_first (univ.filter (Honest L)) (n := G.f - #{j | ¬ Honest L j}) (by omega)
  have e : star L = univ.filter (fun j => ¬ Honest L j) ∪
      {j ∈ univ.filter (Honest L) | #{l ∈ univ.filter (Honest L) | l < j} < G.f - #{j | ¬ Honest L j}} := by
    ext j
    simp only [Setting.star, mem_filter, mem_univ, true_and, mem_union, filter_filter]
    by_cases k : Honest L j
    · simp only [k, not_true, false_or, true_and]; omega
    · simp [k]
  rw [e, card_union_of_disjoint, h4]
  · omega
  · exact disjoint_left.2 fun j a b => (mem_filter.1 a).2 (mem_filter.1 (mem_filter.1 b).1).2

/-- `U*` as a set of `f` places. -/
def ustar (ok : G.Ok) (L : G.Lay) : Sets G.T G.f := ⟨star L, card_star ok L⟩

theorem group_ustar (ok : G.Ok) (L : G.Lay) : group L (ustar ok L) = starGroup L := rfl

theorem secret_star (L : G.Lay) : G.Secret (starGroup L) := by
  refine disjoint_left.2 fun i hi k => ?_
  obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
  exact (mem_sdiff.1 hj).2 (mem_filter.2 ⟨mem_univ _, .inl fun h => h k⟩)

theorem nodes_inj (s : Finset (Option (Fin G.T))) : Set.InjOn (fun o : Option (Fin G.T) => o.elim 0 G.place.x) s := by
  rintro (_ | j) - (_ | l) - e
  · rfl
  · exact absurd e.symm (G.place.ne l)
  · exact absurd e (G.place.ne j)
  · exact congrArg some (G.place.inj e)

theorem through_eq (ok : G.Ok) {y₀ : G.F} {y y' : Fin G.T → G.F} (h : G.place.Shares univ G.f y y₀)
    (e : ∀ j ∈ star L, y' j = y j) (j : Fin G.T) : through L y₀ y' j = y j := by
  obtain ⟨g, a, b, c⟩ := h
  rw [through, ← Lagrange.eq_interpolate_of_eval_eq _ (nodes_inj _) (f := g), c j (mem_univ _)]
  · rw [card_insertNone, card_star ok]
    exact a.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  · rintro (_ | l) hl
    · exact b
    · exact (c l (mem_univ _)).trans (e l (by simpa using hl)).symm

theorem starClaim : Star := fun G ok L => by
  refine ⟨card_star ok L, secret_star L, fun y₀ y => ⟨⟨_, ?_, ?_, fun j _ => rfl⟩, fun j hj => ?_⟩⟩
  · have := Lagrange.degree_interpolate_lt (fun o : Option (Fin G.T) => o.elim y₀ y) (nodes_inj (insertNone (star L)))
    rw [card_insertNone, card_star ok] at this
    exact Order.le_of_lt_succ (by exact_mod_cast this)
  · exact Lagrange.eval_interpolate_at_node _ (nodes_inj _) (i := none) (by simp)
  · exact Lagrange.eval_interpolate_at_node _ (nodes_inj _) (i := some j) (by simpa using hj)

theorem shares_power (L : G.Lay) (v : G.Seen) (t : G.Table) (pid : G.Dg) (a : G.Ser) :
    ∀ u, G.place.Shares univ G.f (fun j => mu v (points L j t pid) a u) (mu v (values L t pid) a u)
  | 0 => Seeds.Proof.shares_point _ _
  | _ + 1 => Seeds.Proof.shares_add (Seeds.Proof.shares_const _ _ _) (Seeds.Proof.shares_point _ _)

theorem pts_eq (ok : G.Ok) {v : G.View} {t : G.Table} (len : v.len = 31) (h : IsTrue L v.seen (values L t v.pid)) :
    truePts L v t = namedPts L v t := by
  funext j a u
  simp only [truePts, namedPts, powers, issued]
  split_ifs with ha
  · have sh := shares_power L v.seen t v.pid a (u + 1)
    rw [true_mu (by simp only [View.seen, List.length_map]; exact len.ge.trans' (by omega)) h ha (by omega)] at sh
    exact (through_eq ok sh (fun l hl => by simp only [named, if_pos hl, powers, if_pos ha]) j).symm
  · rfl

end Pingo.Powers.Proof
