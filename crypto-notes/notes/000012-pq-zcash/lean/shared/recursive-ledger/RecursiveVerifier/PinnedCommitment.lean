import RecursiveVerifier.FoldGadget
/-! The commitment with two levels, the last one pinned. Symbol 0 of table 0 is the mask G, symbols 1.. are the rows. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP TowerProofs.HiddenFolds SeededPinCounts
/-- the pinned level: 3 2^kk rows over F of dimension 2^mm H, r + 1 seeds, agreement As; mh, mq, li = variables of h, of the last rounds, of the rows -/
structure Pn (F K Q Msg Cell S : Type) [Field F] [Field K] [Algebra F K] where
  (n t kk mm H r As mh mq li : ℕ)
  pt : ℕ → F
  χ : K
  d1 : S → ℕ → F
  dE : Msg → ℕ → K
  dF : Msg → ℕ → F
  ch : Cell → Option K
  seed : Cell → Option (Fin (r + 1) → F × F)
  qc : Cell → Option (Q × K)
  ps : Q → Fin t → Fin n
  good : K → Prop
  crd : K → Fin 3 → K →ₗ[F] F
variable {F K Q Q' Msg Cell S α : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [CharP F 2] [CharP K 2] [Fintype Q] [Fintype Q']
local notation "ι" => algebraMap F K
theorem xw_map {E L : Type} [Field E] [Field L] [CharP E 2] [CharP L 2] (φ : E →+* L) (x i) : xw (φ x) i = φ (xw x i) := by rw [xw, ← XP_map φ, eval_map_apply]; rfl
theorem cmb_map {E L : Type} [Field E] [Field L] [CharP E 2] [CharP L 2] (φ : E →+* L) (n t x) : ((cmb XP n t).map φ).eval x = ∑ i ∈ range n, φ (t i) * xw x i := by
  simp only [cmb, Polynomial.map_sum, Polynomial.map_mul, map_C, XP_map, eval_finset_sum, eval_C_mul, xw]
theorem folds_map {E L : Type} [Field E] [Field L] (φ : E →+* L) : ∀ (l : List E) (t : ℕ → E) a, folds (l.map φ) (fun i => φ (t i)) a = φ (folds l t a)
  | [], _, _ => rfl
  | r :: l, t, a => by rw [List.map_cons, folds_cons, folds_cons, ← folds_map φ l]; congr 1; funext i; simp [TowerProofs.fold]
theorem sum_trunc {E : Type} [Field E] {n m} (l : n ≤ m) (f g : ℕ → E) : ∑ i ∈ range m, trunc n f i * g i = ∑ i ∈ range n, f i * g i := by
  rw [← sum_subset (range_mono l) fun i _ m => by simp [trunc, mt mem_range.mpr m]]; exact sum_congr rfl fun i m => by rw [trunc, if_pos (mem_range.mp m)]
theorem cmb_folds (n) (l : List K) (t : ℕ → K) : cmb XP n (folds l t) = ∑ j ∈ range (2 ^ l.length), eqT l j • cmb XP n fun a => t (j + 2 ^ l.length * a) := by
  simp only [cmb, folds_eq, smul_eq_C_mul, mul_sum, map_sum, sum_mul, C_mul, mul_assoc]; exact sum_comm
theorem cmb_split (n m) (t : ℕ → K) : cmb XP (2 ^ n * m) t = ∑ j ∈ range (2 ^ n), (cmb XP m fun a => t (j + 2 ^ n * a)).comp (XP (2 ^ n)) * XP j := by
  have y := XP_split (F := K) n 1 0 (by positivity)
  rw [zero_add, mul_one, XP_eq 1, show (XP (1 / 2) : K[X]) = 1 by rw [XP]; rfl, one_comp, mul_one, mul_one, show 1 % 2 = 1 from rfl, pow_one, X_comp] at y
  simp only [cmb, sum_split, Polynomial.sum_comp, mul_comp, C_comp, sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun j l => sum_congr rfl fun a _ => by rw [XP_split n a j (mem_range.1 l), y, mul_assoc]
namespace Pn
variable (P : Pn F K Q Msg Cell S)
abbrev k : ℕ := 2 ^ P.mm * P.H
abbrev k2 : ℕ := 2 ^ P.mm * (P.H + 3) - 1
abbrev w : ℕ := 3 * 2 ^ P.kk
def row (c : S) (ρ : ℕ) : K := ∑ i ∈ range 3, P.χ ^ i * ι (P.d1 c (3 * ρ + i))
noncomputable def es (rs : List K) (ζ : K) (x : F) (c : S) : F := ∑ a, P.crd ζ a (mle (rs.take P.kk) (P.row c) * uv (rs.drop P.kk) (ι x)) * xw x (2 ^ P.mm) ^ (a : ℕ)
def gK (g g2 : Msg) (y : ℕ) : K := trunc (P.k + P.r) (fun i => ι (P.dF g i)) y + P.χ * trunc P.k2 (fun i => ι (P.dF g2 i)) y
def cj (s : Fin (P.r + 1) → F × F) (ri : List K) (y : ℕ) : K := if h : y < P.r + 1 then ι (s ⟨y, h⟩).1 * mle ri (ι (s ⟨y, h⟩).2 ^ ·) else 0
/-- from the queries to table l on -/
noncomputable def fin (l : ℕ) (s : Fin (P.r + 1) → F × F) (g g2 h : Msg) (rs : List K) (ζ : K) (A : ℕ → K) (c : K) : IOP Msg Cell S Unit := ask P.qc P.ps l fun w cs =>
  ((sr P.dE P.ch P.li (c + ∑ j : Fin P.t, w.2 ^ (j.1 + 1) * (P.χ * ι (P.es rs ζ (P.pt (P.ps w.1 j)) (cs j)))) []).bind fun i => (sr P.dE P.ch P.mq i.2.1 []).bind fun a => .ret (i.1, a)).andThen fun o =>
  if o.2.2.1 = o.1.prod * mle o.2.1 (trunc P.H (P.dE h)) * mle o.2.1 (trunc (2 ^ P.mh) A) + ∑ j : Fin P.t, let x := ι (P.pt (P.ps w.1 j))
    w.2 ^ (j.1 + 1) * mle o.2.1 (fun a => ∑ b ∈ range (2 ^ P.mm), (o.1.prod * P.gK g g2 (b + 2 ^ P.mm * a) + mle o.1 (trunc P.w fun i => ι (P.d1 (cs j) i)) * P.cj s o.1 (b + 2 ^ P.mm * a)) * xw x b) *
      mle o.2.1 fun a => xw x (2 ^ P.mm * a) then .ret () else .rej
/-- after the queries to the table before: folds, h, zeta, g2 -/
noncomputable def gad (l : ℕ) (s : Fin (P.r + 1) → F × F) (g : Msg) (A : ℕ → K) (c : K) : IOP Msg Cell S Unit :=
  ((sr P.dE P.ch (P.kk + P.mm) c []).bind fun o => check (((o.1.drop P.kk).map (1 + ·)).prod ≠ 0) <| send (3 * P.H) fun h => chal P.ch fun ζ => check (P.good ζ) <| send (P.k2 + 1) fun g2 =>
    check ((∑ a ∈ range (P.H + 2), xw ζ a * ι (P.dF g2 (2 ^ P.mm * a + 2 ^ P.mm - 1))) * ((o.1.drop P.kk).map (1 + ·)).prod = ∑ a ∈ range P.H, xw ζ a * P.dE h a) (.ret (o, h, ζ, g2))).andThen fun z =>
  P.fin l s g z.2.2.2 z.2.1 z.1.1 z.2.2.1 (folds z.1.1 A) z.1.2.1
def Ag (s : Fin (P.r + 1) → F × F) (g : Msg) (x : Fin P.n) (c : S) : Prop := (cmb XP (P.k + P.r) (P.dF g)).eval (P.pt x) = ∑ i : Fin P.w, zv XP id s i (P.pt x) * P.d1 c i
/-- unique decoding: g has As points, and the rows of f miss at most r of them -/
def Fit (u : Tab S) (s : Fin (P.r + 1) → F × F) (g : Msg) (f : ℕ → K) : Prop := P.As ≤ #{x : Fin P.n | ∃ c, u x = some c ∧ P.Ag s g x c} ∧
  #{x : Fin P.n | ∃ c, u x = some c ∧ P.Ag s g x c ∧ ∃ ρ < 2 ^ P.kk, (cmb XP P.k fun i => f (ρ + 2 ^ P.kk * i)).eval (ι (P.pt x)) ≠ P.row c ρ} ≤ P.r
variable [Fintype Cell]
structure OK (ε : ℝ) : Prop where
  e0 : 0 ≤ ε
  pt : Function.Injective fun x : Fin P.n => P.pt x
  ind : ∀ a b : F, ι a + P.χ * ι b = 0 → a = 0 ∧ b = 0
  crd : ∀ ζ, P.good ζ → ∀ y, ∑ a, ι (P.crd ζ a y) * ζ ^ (a : ℕ) = y
  As : P.k + 3 * P.r + 1 ≤ P.As
  sz : P.H ≤ 2 ^ P.mh ∧ P.mh ≤ P.mq ∧ P.w ≤ 2 ^ P.li ∧ P.k + P.r + 1 ≤ 2 ^ P.mm * 2 ^ P.mq ∧ P.k2 ≤ 2 ^ P.mm * 2 ^ P.mq
  ch : Draw ε ((P.r + P.H + 2 : ℕ) / Fintype.card K) P.ch
  seed : Draw ε ((P.w / Fintype.card F) ^ (P.r + 1) * P.n.choose (P.k + 2 * P.r + 1) / (P.As - (P.r + 1)).choose (P.k + P.r)) P.seed
  q : QOk P.qc P.ps ε (max P.As (P.k2 + P.r))
variable {P} {ε : ℝ} (h : P.OK ε)
include h
theorem OK.two : Draw ε (2 / Fintype.card K) P.ch := h.ch.le (by gcongr; exact_mod_cast Nat.le_add_left _ _)
theorem fin_safe {T l} {u : Tab S} (hu : T[l]? = some u) {s g g2 m rs ζ A c} (b : c ≠ ∑ a ∈ range P.H, P.dE m a * A a ∨ #{x : Fin P.n | ∃ c, u x = some c ∧ P.Ag s g x c ∧
    (cmb XP P.k2 (P.dF g2)).eval (P.pt x) = P.es rs ζ (P.pt x) c} < max P.As (P.k2 + P.r)) : (P.fin l s g g2 m rs ζ A c).Safe ε (fun _ _ => False) T := by
  obtain ⟨z1, z2, z3, z4, z5⟩ := h.sz
  refine ask_safe h.q hu (c - ∑ a ∈ range P.H, P.dE m a * A a) (fun x c => ι ((cmb XP (P.k + P.r) (P.dF g)).eval (P.pt x) + ∑ i : Fin P.w, zv XP id s i (P.pt x) * P.d1 c i) +
    P.χ * ι ((cmb XP P.k2 (P.dF g2)).eval (P.pt x) + P.es rs ζ (P.pt x) c)) (b.imp sub_ne_zero.2 (lt_of_le_of_lt (card_le_card fun x y => ?_))) fun w cs n => ?_
  · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 y).2.imp fun c a => ⟨a.1, CharTwo.add_eq_zero.1 (h.ind _ _ a.2).1, CharTwo.add_eq_zero.1 (h.ind _ _ a.2).2⟩⟩
  let G := fun j : Fin P.t => ι ((cmb XP (P.k + P.r) (P.dF g)).eval (P.pt (P.ps w.1 j))) + P.χ * ι ((cmb XP P.k2 (P.dF g2)).eval (P.pt (P.ps w.1 j)))
  refine (safe_andThen _ _).2 ((sr_safe P.dE h.two univ 0 0 P.li (fun j => trunc P.w fun i => ι (P.d1 (cs j) i)) (fun j i => w.2 ^ (j.1 + 1) * ι (zv XP id s i (P.pt (P.ps w.1 j))))
    (∑ a ∈ range P.H, P.dE m a * A a + ∑ j, w.2 ^ (j.1 + 1) * G j) _ _ fun e => n ?_).bind fun i x => ?_)
  · simp only [pdot_nil, zero_add, ip, sum_trunc z3, G, mul_add, sum_add_distrib, sum_range (n := P.w), map_add, map_sum, map_mul, mul_sum, mul_left_comm (ι (P.d1 _ _)), mul_comm (ι (P.d1 _ _))] at e ⊢
    linear_combination e + (∑ j : Fin P.t, w.2 ^ (j.1 + 1) * ι ((cmb XP (P.k + P.r) (P.dF g)).eval (P.pt (P.ps w.1 j))) + ∑ j : Fin P.t, w.2 ^ (j.1 + 1) * (P.χ * ι ((cmb XP P.k2 (P.dF g2)).eval (P.pt (P.ps w.1 j)))) +
      ∑ j : Fin P.t, ∑ i : Fin P.w, w.2 ^ (j.1 + 1) * (ι (zv XP id s i (P.pt (P.ps w.1 j))) * ι (P.d1 (cs j) i))) * two0 (K := K)
  refine (sr_safe P.dE h.two (univ : Finset (Option (Fin P.t))) 0 0 P.mq (·.elim (fun a => i.1.prod * trunc P.H (P.dE m) a) fun j a => w.2 ^ (j.1 + 1) * ∑ b ∈ range (2 ^ P.mm),
    (i.1.prod * P.gK g g2 (b + 2 ^ P.mm * a) + mle i.1 (trunc P.w fun i => ι (P.d1 (cs j) i)) * P.cj s i.1 (b + 2 ^ P.mm * a)) * xw (ι (P.pt (P.ps w.1 j))) b)
    (·.elim (trunc (2 ^ P.mh) A) fun j a => xw (ι (P.pt (P.ps w.1 j))) (2 ^ P.mm * a)) 0 _ _ fun e => x.2 (e.trans ?_)).bind fun a y => ?_
  · have p := Nat.pow_le_pow_right two_pos z2
    simp only [pdot_zero, zero_add, Fintype.sum_option, Option.elim, ip, mul_assoc, ← mul_sum, sum_trunc (z1.trans p), mul_add, add_assoc, pow_zero, sum_range_one]
    refine congrArg₂ _ (congrArg _ (sum_congr rfl fun a m => by rw [trunc, if_pos ((mem_range.1 m).trans_le z1)])) ?_
    rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_
    simp only [sum_mul, mul_assoc]
    rw [sum_congr rfl fun a _ => sum_congr rfl fun b m => by rw [← xw_split _ (mem_range.1 m)], ← sum_split _ _ fun y => (i.1.prod * P.gK g g2 y + mle i.1 (trunc P.w fun i => ι (P.d1 (cs j) i)) * P.cj s i.1 y) * xw (ι (P.pt (P.ps w.1 j))) y]
    have c1 : ∑ y ∈ range (2 ^ P.mm * 2 ^ P.mq), P.cj s i.1 y * xw (ι (P.pt (P.ps w.1 j))) y = mle i.1 fun i => ι (zv XP id s i (P.pt (P.ps w.1 j))) := by
      rw [← sum_subset (range_mono (show P.r + 1 ≤ _ by omega)) fun y _ m => by rw [cj, dif_neg (mt mem_range.2 m), zero_mul], sum_range]
      simp only [zv, map_sum, map_mul, map_pow, id, mul_right_comm _ (_ ^ _), mle, folds_sum, cj, Fin.is_lt, dif_pos, xw_map]
      exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
    simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, gK, sum_trunc z5, sum_trunc (show P.k + P.r ≤ _ from (Nat.le_succ _).trans z4), c1, G, ← eval_map_apply, cmb_map, ← mle.eq_1, mle_cmul]
    ring
  · show IOP.Safe _ _ (if _ then _ else _) _
    rw [if_neg]; trivial
    simpa only [pdot_zero, zero_add, mul_zero, Fintype.sum_option, Option.elim, ip, pow_zero, sum_range_one, ← mle.eq_1, mle_cmul] using y.2
/-- the gadget: if D g2 is the descent of u Py, then N h and the fold of D' Py agree at zeta -/
theorem gadget {D D' N : F[X]} (eN : D * D' = N.comp (XP (2 ^ P.mm))) {Py U : K[X]} {rb : List K} (lb : rb.length = P.mm) (hU : ∀ (L : Type) [Field L] (φ : K →+* L) x, (U.map φ).eval x = uv (rb.map φ) x)
    (pr : (rb.map (1 + ·)).prod ≠ 0) {m t} (et : D'.map ι * Py = cmb XP (2 ^ P.mm * m) t) {ζ g} (gd : P.good ζ) (e : D * cmb XP P.k2 g = ∑ a, desc (P.crd ζ a) (Py * U) * XP (2 ^ P.mm) ^ (a : ℕ)) :
    (cmb XP m (folds rb t)).eval ζ = (N.map ι).eval ζ * ((∑ a ∈ range (P.H + 2), xw ζ a * ι (g (2 ^ P.mm * a + 2 ^ P.mm - 1))) * (rb.map (1 + ·)).prod) := by
  let E := AlgebraicClosure K; let φ := algebraMap K E
  have : CharP E 2 := charP_of_injective_algebraMap φ.injective 2
  choose ρ hρ using fun u : E => IsAlgClosed.exists_root (X ^ 2 + X - C u) (by rw [show (X ^ 2 + X - C u : E[X]).degree = 2 by compute_degree!]; decide)
  replace hρ : ∀ u, σ (ρ u) = u := fun u => by have := hρ u; simp only [IsRoot, eval_sub, eval_add, eval_pow, eval_X, eval_C] at this; rw [σ]; linear_combination this
  have a := Lam_up hρ m (φ ζ) (rb.map φ) fun i => φ (t i)
  have b := Lam_up hρ (P.H + 3) (φ ζ) (List.replicate P.mm 1) (trunc P.k2 fun i => φ (ι (g i)))
  have p : ((rb.map φ).map (1 + ·)).prod = φ (rb.map (1 + ·)).prod := by rw [map_list_prod, List.map_map, List.map_map]; congr 2; funext; simp
  simp only [List.length_map, lb, List.length_replicate, folds_map, (ones _ _ (0 : E) _).2, (ones 0 _ _ 0).1, one_mul, sum_trunc (Nat.sub_le _ 1)] at a b
  rw [Lam_mul hρ (φ ((N.map ι).eval ζ * (rb.map (1 + ·)).prod)) _ _ _ _ fun x y => ?_, b, sum_range_succ, trunc, if_neg (by simp only [k2, mul_add]; omega), zero_mul, add_zero] at a
  · apply φ.injective
    rw [← eval_map_apply, cmb_map, ← a, map_mul, map_mul, map_mul, mul_assoc, mul_comm (φ _) (∑ _ ∈ _, _), map_sum]
    refine congrArg (_ * ·) (congrArg (· * _) (sum_congr rfl fun j l => ?_))
    have := Nat.mul_le_mul_left (2 ^ P.mm) (mem_range.1 l); have := Nat.two_pow_pos P.mm
    rw [trunc, if_pos (by simp only [k2, mul_add, Nat.succ_eq_add_one] at *; omega), map_mul, xw_map, mul_comm]
  have q : Py * U = ∑ a, (desc (P.crd ζ a) (Py * U)).map ι * C ζ ^ (a : ℕ) := by
    ext n; simp only [finsetSum_coeff, ← C_pow, coeff_mul_C, coeff_map, desc_coeff, h.crd ζ gd]
  have e1 := congrArg (fun p => (p.map (φ.comp ι)).eval x) e; have e2 := congrArg (fun p => (p.map φ).eval x) q; have e3 := congrArg (fun p => (p.map (φ.comp ι)).eval x) eN; have e4 := congrArg (fun p => (p.map φ).eval x) et
  simp only [Polynomial.map_mul, eval_mul, Polynomial.map_sum, eval_finset_sum, Polynomial.map_pow, eval_pow, XP_map, ← xw.eq_1, xw_pow, y, map_C, eval_C, Polynomial.map_map, map_comp, eval_comp, cmb_map, hU, RingHom.comp_apply] at e1 e2 e3 e4
  rw [← e4, ← up_uv _ _ (p ▸ (map_ne_zero φ).2 pr), p, map_mul, ← eval_map_apply, Polynomial.map_map, ← e3]
  linear_combination (φ (rb.map (1 + ·)).prod * (D'.map (φ.comp ι)).eval x) * (e2 - e1)
/-- The pin: off the bad seeds each g leaves one candidate f; a claim that is false for f is refused -/
theorem pin {T l} {u : Tab S} (hu : T[l]? = some u) {Φ} {k : _ → IP Msg Cell α} (hk : ∀ s, (∀ g, ∃ f, Sup (2 ^ P.kk * P.k) f ∧ ∀ A c, (P.Fit u s g f → c ≠ ip (P.mh + (P.kk + P.mm)) A f) → (P.gad l s g A c).Safe ε (fun _ _ => False) T) → (k s).Safe ε Φ) :
    (chal P.seed k).Safe ε Φ := by
  have As := h.As; have w0 : 0 < P.w := by unfold w; positivity
  let U : Fin P.w → Fin P.n → F := fun i x => ((u x).map (P.d1 · i)).getD 0
  have cnt := (Nat.cast_le (α := ℝ)).mpr (pin_basis (K := F) (AlgebraicClosure F) XP_mon h.pt U 0 P.k P.r P.As (by omega) (by omega) Function.injective_id)
  rw [Nat.cast_mul, card_pr] at cnt
  refine safe_chal h.seed _ ((le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).mpr (le_of_mul_le_mul_right
    ((mul_right_comm _ _ _).le.trans (cnt.trans (le_of_eq ?_))) (Nat.cast_pos.mpr Fintype.card_pos))) fun s n => hk s fun g => ?_
  · have : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
    rw [← one_add_mul, show 1 + (P.w - 1) = P.w by omega]; simp [div_pow, mul_pow]; field_simp
  let I : Finset (Fin P.n) := {x | ∃ c, u x = some c ∧ P.Ag s g x c}
  by_cases hS : P.As ≤ #I; swap
  · exact ⟨0, fun _ _ => rfl, fun _ _ _ => (safe_true h.e0 _ fun _ => trivial).andThen fun _ _ => fin_safe h hu (.inr (lt_of_le_of_lt (card_le_card (t := I) fun x m =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp m).2.imp fun _ a => ⟨a.1, a.2.1⟩⟩) (by omega)))⟩
  obtain ⟨D, hD⟩ : ∃ D : F[X], ∀ i, ∃ p, Sol (fun x : Fin P.n => P.pt x) P.k P.r I (U i) D p := by
    by_contra z
    exact n ⟨_, cmb_deg XP_mon _ (P.dF g), I, hS, fun x m => by obtain ⟨c, e, a⟩ := (mem_filter.mp m).2; simpa [U, e, Ag] using a, z⟩
  choose p hp using hD
  have D0 := (hp ⟨0, w0⟩).1; have dD := (hp ⟨0, w0⟩).2.1
  obtain ⟨N, D', N0, dN, eN⟩ := conorm D0 (XP (2 ^ P.mm))
  have dd : D'.natDegree + P.r ≤ 2 ^ P.mm * P.r := by
    obtain ⟨μ, e⟩ : ∃ μ, 2 ^ P.mm = μ + 1 := ⟨_, (Nat.succ_pred (by positivity)).symm⟩
    by_cases z : D' = 0; rw [z, e]; simp; nlinarith
    have := congrArg natDegree eN; rw [natDegree_mul D0 z, natDegree_comp, (XP_mon _).2, e] at this; rw [e]; nlinarith
  let R := fun ρ => ∑ i ∈ range 3, C (P.χ ^ i) * (p (.ofNat _ (3 * ρ + i))).map ι
  have ds : ∀ {κ : Type} (J : Finset κ) (c : κ → K) (q : κ → K[X]), (∀ i, (q i).degree < (P.k + P.r : ℕ)) → (∑ i ∈ J, C (c i) * q i).degree < (P.k + P.r : ℕ) := fun J c q d =>
    (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i _ => deg_mul_lt (natDegree_C _).le (d i) le_rfl)
  have dR : ∀ ρ, (R ρ).degree < (P.k + P.r : ℕ) := fun ρ => ds _ _ _ fun i => by rw [degree_map]; exact (hp _).2.2.1
  choose t ht using fun ρ => cmb_ex XP_mon (2 ^ P.mm * (P.r + P.H)) (D'.map ι * R ρ) (deg_mul_lt natDegree_map_le (dR ρ) (by rw [mul_add]; unfold Pn.k; omega))
  let τ := fun i => t (i % 2 ^ P.kk) (i / 2 ^ P.kk)
  have rr : ∀ {x : Fin P.n} {c}, u x = some c → P.Ag s g x c → ∀ ρ < 2 ^ P.kk, (R ρ).eval (ι (P.pt x)) = ι (D.eval (P.pt x)) * P.row c ρ := fun {x c} e a ρ m => by
    have on := fun i => (hp i).2.2.2 x (mem_filter.mpr ⟨mem_univ _, c, e, a⟩)
    simp only [R, eval_finset_sum, eval_mul, eval_C, eval_map_apply, ← on, row, mul_sum]; refine sum_congr rfl fun i m' => ?_
    have := mem_range.1 m'
    simp only [U, e, Option.map_some, Option.getD_some, Fin.val_ofNat, Nat.mod_eq_of_lt (show 3 * ρ + i < P.w by unfold w; omega), map_mul]; ring
  suffices ∃ f, Sup (2 ^ P.kk * P.k) f ∧ ∀ A c, (P.Fit u s g f → c ≠ ip (P.mh + (P.kk + P.mm)) A f) → Safe ε (fun o => o.1.length = P.kk + P.mm ∧ ∀ m, o.2.1 = ∑ a ∈ range P.H, m a * folds o.1 A a →
      N.map ι * cmb XP P.H m ≠ cmb XP (P.r + P.H) (folds o.1 τ)) (sr P.dE P.ch (P.kk + P.mm) c []) by
    refine this.imp fun f z => ⟨z.1, fun A c y => (safe_andThen _ _).2 ((z.2 A c y).bind fun o x => safe_check fun pr m => ?_)⟩
    by_cases y : o.2.1 = ∑ a ∈ range P.H, P.dE m a * folds o.1 A a; swap
    · exact safe_chal0 h.e0 fun ζ => safe_check fun _ g2 => safe_check fun _ => fin_safe h hu (.inl y)
    refine safe_chal h.ch _ (poly_pr (natDegree_le_of_degree_le (deg_sub_lt (deg_mul_lt natDegree_map_le (cmb_deg XP_mon _ _) (by omega)) ((cmb_deg XP_mon _ _).trans_le (by exact_mod_cast Nat.le_add_right _ _))).le)
      (sub_ne_zero.2 (x.2 _ y))) fun ζ b => safe_check fun gd g2 => safe_check fun c2 => fin_safe h hu (.inr (lt_of_lt_of_le (not_le.1 fun z => b ?_) (le_max_right _ _)))
    obtain ⟨V, dV, hV⟩ := uv_poly (o.1.drop P.kk)
    have l1 : (o.1.take P.kk).length = P.kk := by simp [x.1]
    have l2 : (o.1.drop P.kk).length = P.mm := by simp [x.1]
    rw [eval_sub, eval_mul, cmb_ev, ← c2, ← List.take_append_drop P.kk o.1, folds_append, List.take_append_drop, sub_eq_zero]
    refine (gadget h eN (Py := ∑ ρ ∈ range (2 ^ P.kk), C (eqT (o.1.take P.kk) ρ) * R ρ) l2 hV pr ?_ gd (rts h.pt (deg_mul_lt dD (cmb_deg XP_mon _ _) le_rfl)
      ((degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun j _ => ?_)) z fun x m => ?_)).symm
    · rw [cmb_folds, l1, mul_sum]; refine sum_congr rfl fun ρ m => ?_
      rw [mul_left_comm, ht, smul_eq_C_mul]; simp only [τ, dm (mem_range.1 m)]
    · rw [mul_comm, mul_comm _ V]; rw [l2] at dV
      exact deg_mul_lt (d := 2 * 2 ^ P.mm) (natDegree_pow_le.trans (Nat.mul_le_mul (by omega) (XP_mon _).2.le)) ((desc_deg _ _).trans_lt (deg_mul_lt le_rfl (ds _ _ _ dR) le_rfl)) (by unfold k2 Pn.k; rw [mul_add]; omega)
    · obtain ⟨c, e, a1, a2⟩ := (mem_filter.mp m).2
      have v := hV K (.id _); simp only [Polynomial.map_id, RingHom.coe_id, List.map_id] at v
      simp only [eval_mul, a2, es, eval_finset_sum, desc_eval, eval_pow, eval_C, mul_sum (univ : Finset (Fin 3)), v, xw, mle_eq, ip, l1]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← smul_eq_mul (D.eval _), ← map_smul, Algebra.smul_def, ← mul_assoc, mul_sum]; congr 3
      exact sum_congr rfl fun ρ m => by rw [rr e a1 ρ (mem_range.1 m), mul_left_comm]
  by_cases W : ∀ j < 2 ^ (P.kk + P.mm), ∃ q : K[X], q.degree < P.H ∧ (cmb XP (P.r + P.H) fun a => τ (j + 2 ^ (P.kk + P.mm) * a)) = N.map ι * q
  · choose! q dq eq using W
    choose! y ey using fun j l => cmb_ex XP_mon _ _ (dq j l)
    have fit : #{x : Fin P.n | ∃ c, u x = some c ∧ P.Ag s g x c ∧ ∃ ρ < 2 ^ P.kk, (cmb XP P.k fun i => trunc P.H (y ((ρ + 2 ^ P.kk * i) % 2 ^ (P.kk + P.mm))) ((ρ + 2 ^ P.kk * i) / 2 ^ (P.kk + P.mm))).eval (ι (P.pt x)) ≠ P.row c ρ} ≤ P.r := by
      refine not_lt.1 fun z => D0 (rts h.pt ((natDegree_lt_iff_degree_lt D0).1 (Nat.lt_succ_of_le dD)) (WithBot.bot_lt_coe _) z fun x m => by_contra fun n => ?_)
      obtain ⟨c, e, a, ρ, l, b⟩ := (mem_filter.1 m).2
      refine b (mul_left_cancel₀ ((map_ne_zero ι).2 (by simpa using n)) (Eq.trans ?_ (rr e a ρ l)))
      have D1 : D'.map ι ≠ 0 := Polynomial.map_ne_zero fun z => by
        rw [z, mul_zero, eq_comm, comp_eq_zero_iff] at eN; exact eN.elim N0 fun e => by have := congrArg natDegree e.2; rw [(XP_mon _).2, natDegree_C] at this; exact (Nat.two_pow_pos _).ne' this
      rw [← eval_map_apply, ← eval_mul]; refine congrArg _ (mul_left_cancel₀ D1 ?_)
      rw [ht, ← mul_assoc, mul_comm (D'.map ι), ← Polynomial.map_mul, eN, map_comp, XP_map, Pn.k, cmb_split, cmb_split, mul_sum]; refine sum_congr rfl fun j v => ?_
      have v := mem_range.1 v; have o : ρ + 2 ^ P.kk * j < 2 ^ (P.kk + P.mm) := by rw [pow_add]; nlinarith
      have := eq _ o; simp only [τ, pow_add, mul_assoc, add_assoc, ← mul_add, dm l] at this
      rw [this, ey _ o, mul_comp, mul_assoc]; congr 3
      exact sum_congr rfl fun a w => by beta_reduce; rw [mul_add, ← add_assoc, ← mul_assoc, ← pow_add, (dm o a).1, (dm o a).2, trunc, if_pos (mem_range.1 w)]
    refine ⟨fun i => trunc P.H (y (i % 2 ^ (P.kk + P.mm))) (i / 2 ^ (P.kk + P.mm)), fun i l => if_neg (not_lt.2 ((Nat.le_div_iff_mul_le (by positivity)).2 (by rwa [pow_add, mul_comm, mul_assoc]))), fun A c z =>
      (sr_safe P.dE h.two {()} 0 P.mh _ (fun _ => A) (fun _ => _) 0 c [] (by simpa [pdot_nil] using z ⟨hS, fit⟩)).mono fun o x => ⟨x.1, fun m e1 e2 => x.2 ?_⟩⟩
    have : ∀ a, folds o.1 (fun i => trunc P.H (y (i % 2 ^ (P.kk + P.mm))) (i / 2 ^ (P.kk + P.mm))) a = trunc P.H m a := fun a => by
      by_cases c : a < P.H; swap
      · rw [folds_eq, x.1, trunc, if_neg c]; exact sum_eq_zero fun j l => by rw [(dm (mem_range.1 l) a).2, trunc, if_neg c, mul_zero]
      rw [trunc, if_pos c]; refine cmb_eq (mul_left_cancel₀ (Polynomial.map_ne_zero (f := ι) N0) (Eq.trans ?_ e2.symm)) a c
      rw [cmb_folds, cmb_folds, x.1, mul_sum]; refine sum_congr rfl fun j l => ?_
      rw [eq j (mem_range.1 l), ey j (mem_range.1 l), mul_smul_comm]; congr 2
      exact sum_congr rfl fun a v => by simp only [dm (mem_range.1 l), trunc, mem_range.1 v, if_true]
    simp only [pdot_zero, mul_zero, zero_add, sum_singleton, ip, this, mul_comm (folds _ _ _), sum_trunc h.sz.1, e1]
  · push Not at W; obtain ⟨j, l, W⟩ := W
    obtain ⟨φ, p1, p2⟩ := dual _ _ _ W
    refine ⟨0, fun _ _ => rfl, fun A c _ => (sr_nz P.dE h.two 1 _ (fun j => φ (cmb XP (P.r + P.H) fun a => τ (j + 2 ^ (P.kk + P.mm) * a))) c [] ⟨j, by simpa using l, p1⟩).mono fun o ⟨x, i, z, y⟩ => ⟨x, fun m _ e => y ?_⟩⟩
    rw [← p2 _ (cmb_deg XP_mon P.H m), e, cmb_folds, folds_eq, Nat.lt_one_iff.1 z, x]; simp
end Pn
end RecursiveVerifier
