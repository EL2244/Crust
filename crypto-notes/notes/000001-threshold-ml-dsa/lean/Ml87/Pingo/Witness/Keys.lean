import Ml87.Pingo.Main
import Ml87.Glaze.Steps.Witness.KeyCheck
import Ml87.Glaze.Pingo.Scores.Proof.Twist.Join
/-! # The premises on dealt keys can be met, and controls

With a constant `κ`, deals near zero pass the key check. So `R` is finite and has no figure here: the bound exceeds one from `R = 2⁵⁰⁹` on, and no witness in this file has an `R` below this with a hidden key.
The one win in the game is under the key zero (`Witness/Core`), no control shows that the test or the rule on steered messages is needed, and pairs with a triangle have no witness here. -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Ml87.Pingo.Witness
open Finset Common _root_.Pingo Coin _root_.Glaze.Witness _root_.Glaze.Proof Ml87.Pingo.Proof Pingo.Ramp Game.Ramp
open JointTest hiding Ends
open Function (update update_self update_of_ne)
open scoped ENNReal

theorem varpi_mem : 6050000 < varpi ∧ varpi < 6052000 := by
  obtain ⟨a, b⟩ := Scores.Proof.delta_mem
  rw [varpi, lt_div_iff₀ Scores.Proof.delta_pos, div_lt_iff₀ Scores.Proof.delta_pos]
  constructor <;> linarith
/-- The constant `κ = 6000` at the scale `ϖ`. -/
def flat (_ : Fin 15 → Fin 256 → ℝ) (t : Fin 128) : ℤ := if t.val = 0 then 6000 else 0
/-- The key with `a` as its first coefficient and zero elsewhere. -/
def lone (a : ℤ) : Pair := (fun c => if c.val = 0 then a else 0, 0)

variable {r : Row} {b : ℕ}
theorem small_passes (hr : (r, b) ∈ rows) {x : Part} {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (rest : x.rest = fun p => const (if p = 0 then t else 0)) (kappa : x.kappa = flat 0) : JointTest.Passes (checked r b x) 60 54.9 := by
  obtain ⟨v0, v1⟩ := varpi_mem
  obtain ⟨a1, a2⟩ := variances_ge hr
  have vp : 0 < varpi := by linarith
  have hκ : (checked r b x).kappa = const (6000 / varpi) := funext fun m => by
    simp only [checked, kappa, flat, Relation.whole, const]
    by_cases h : m = 0
    · subst h; simp
    · have : m.val ≠ 0 := fun e => h (Fin.ext e)
      have : 256 - m.val ≠ 0 := by omega
      rw [if_neg h]
      split_ifs <;> simp_all
  have hk : (checked r b x).kappaSq = fun _ => (6000 / varpi) ^ 2 := funext fun j => by
    simp only [Glaze.Checked.kappaSq, hκ, value_const, Complex.ofReal_re]
  have lo : 0.00099 ≤ 6000 / varpi := by rw [le_div_iff₀ vp]; linarith
  refine ⟨hκ ▸ selfAdjoint_const _, fun j => ?_, fun j => ?_, ?_⟩
  · rw [hκ, value_const, Complex.ofReal_re]; exact le_trans (by norm_num) lo
  · have hl : (checked r b x).load j = t ^ 2 / (variances r b).1 := by
      simp only [Glaze.Checked.load, dev_sq]
      simp only [checked, rest, value_const, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [sum_eq_single 0 (fun p _ hp => by simp [hp]) (by simp)]
      simp
    have w : (checked r b x).reserve ≤ 0.6 :=
      max_le (max_le (by rw [div_le_iff₀ (by linarith)]; linarith) (by rw [div_le_iff₀ (by linarith)]; linarith)) (by norm_num)
    have l : t ^ 2 / (variances r b).1 ≤ 1 / (2 * (32 * 941 ^ 2)) := div_le_div₀ zero_le_one (by nlinarith) (by norm_num) a1
    rw [hk, hl, div_le_iff₀ (by linarith)]
    have := pow_le_pow_left₀ (by norm_num) lo 2
    nlinarith
  · have : (47000 : ℝ) ≤ r.Bt := by exact_mod_cast (show ∀ x ∈ rows, 47000 ≤ x.1.Bt by decide) _ hr
    rw [hk, avg_const, sd_const, mul_zero, add_zero]
    show _ ≤ (r.Bt / varpi) ^ 2
    rw [div_pow, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

theorem lone_mem {a : ℤ} (a0 : 0 ≤ a) (a1 : a ≤ 1) : lone a ∈ Stock.key.support := by
  have m {n : ℕ} {v : Vec n ℤ} (h : ∀ i, 0 ≤ v i ∧ v i ≤ 1) : v ∈ (boxInt n (-2) 4).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨fun i => ⟨(v i + 2).toNat, by have := h i; omega⟩, PMF.mem_support_uniformOfFintype _,
      funext fun i => by have := h i; simp only; omega⟩
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨(lone a).1, m fun i => by simp only [lone]; split_ifs <;> omega,
    (PMF.mem_support_bind_iff _ _ _).2 ⟨0, m fun i => by simp, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
theorem coeff_lone (a : ℤ) (p : Fin 15) (k : Fin 256) : Pieces.coeff (lone a) p k = if p = 0 ∧ k = 0 then a else 0 := by
  simp only [Pieces.coeff, lone, Fin.ext_iff, Fin.val_zero, Pi.zero_apply]
  split_ifs <;> first | rfl | omega

theorem rate {α : Type} {p : PMF α} {E : α → Prop} (h : ∃ d ∈ p.support, E d) : ∃ R, (p.toOuterMeasure {d | E d}).toReal * R = 1 :=
  ⟨_, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨event_ne_zero_iff.2 (h.imp fun _ h => h.symm), event_ne_top _ _⟩)⟩
theorem zero_passes {r : Row} {b : ℕ} (hr : (r, b) ∈ rows) {x : Part} (rest : x.rest = 0) (kappa : x.kappa = flat 0) :
    JointTest.Passes (checked r b x) 60 54.9 :=
  small_passes hr le_rfl zero_le_one (rest.trans (funext₂ fun p k => by simp [Glaze.Witness.const])) kappa

/-- The premises of `Ends` on the dealer: some set is listed, the deals whose listed parts pass have a chance `1/R`, and two of them have the same handed values and different keys. -/
def Met {Γ : Family} (h : Handed Γ) (listed : Team Γ → Prop) (deal : PMF (Dealt Γ × Pair)) : Prop :=
  (∃ A, listed A) ∧ (∃ R, (deal.toOuterMeasure {d | ListedPass listed d}).toReal * R = 1) ∧
  ∃ d ∈ deal.support, ∃ d' ∈ deal.support, ListedPass listed d ∧ ListedPass listed d' ∧ h.seen d.1 = h.seen d'.1 ∧ d.2 ≠ d'.2

open Classical in
theorem met_of [Nonempty Scores.KeptWords] (hr : (r, b) ∈ rows) {ι : Type} [Fintype ι] (holders : ι → Finset (Fin r.N)) {C : Finset (Fin r.N)} {u : ι}
    (apart : Disjoint (holders u) C) (listed : Team (design r b Unit) → Prop) (some : ∃ A, listed A) (meet : ∀ A, listed A → ∀ u, (A.1 ∩ holders u).Nonempty) :
    Met (ownParts (design r b Unit) C) listed (Pieces.deal ⟨ι, holders, flat⟩) := by
  let K : Pieces r.N := ⟨ι, holders, flat⟩
  let pass : Dealt (design r b Unit) × Pair → Prop := ListedPass listed
  let s (a : ℤ) : ι → Pair := update 0 u (lone a)
  have mem {a : ℤ} (a0 : 0 ≤ a) (a1 : a ≤ 1) : (((), K.part (s a)), ∑ v, s a v) ∈ K.deal.support := by
    refine (PMF.mem_support_map_iff _ _ _).2 ⟨s a, ?_, rfl⟩
    rw [PMF.mem_support_iff, indep_apply]
    refine prod_ne_zero_iff.2 fun v _ => ?_
    by_cases e : v = u
    · subst e; simp only [s, update_self]; exact lone_mem a0 a1
    · have z : lone 0 = s a v := (Prod.ext (funext fun _ => ite_self _) rfl : lone 0 = 0).trans (update_of_ne (f := (0 : ι → Pair)) e (lone a)).symm
      exact z ▸ lone_mem le_rfl zero_le_one
  have one {a : ℤ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (A : Finset (Fin r.N)) (i : Fin r.N) (hA : (A ∩ holders u).Nonempty) :
      JointTest.Passes (checked r b (K.part (s a) i A)) 60 54.9 := by
    have n : (1 : ℝ) ≤ #(A ∩ holders u) := by exact_mod_cast hA.card_pos
    have a0' : (0 : ℝ) ≤ a := by exact_mod_cast a0
    have a1' : (a : ℝ) ≤ 1 := by exact_mod_cast a1
    refine small_passes hr (t := if i ∈ holders u then a / #(A ∩ holders u) else 0) (by split_ifs <;> positivity)
      (by split_ifs; exacts [(div_le_one (by linarith)).2 (a1'.trans n), zero_le_one]) (funext₂ fun p k => ?_) rfl
    show ∑ v with i ∈ holders v, (Pieces.coeff (s a v) p k : ℝ) / #(A ∩ holders v) = _
    rw [sum_filter, sum_eq_single u (fun v _ e => by simp [s, update_of_ne e, Pieces.coeff]) (by simp)]
    simp only [s, update_self, coeff_lone, const]
    by_cases h1 : i ∈ holders u <;> by_cases h2 : p = 0 <;> by_cases h3 : k = 0 <;> simp [h1, h2, h3]
  have good {a : ℤ} (a0 : 0 ≤ a) (a1 : a ≤ 1) : pass (((), K.part (s a)), ∑ v, s a v) := fun A hA i _ => one a0 a1 A.1 i (meet A hA u)
  have total (a : ℤ) : ∑ v, s a v = lone a := by simp [s, sum_update_of_mem]
  refine ⟨some, rate ⟨_, mem le_rfl zero_le_one, good le_rfl zero_le_one⟩, _, mem le_rfl zero_le_one, _, mem zero_le_one le_rfl,
    good le_rfl zero_le_one, good zero_le_one le_rfl, funext fun i : Fin r.N => ?_, fun e => ?_⟩
  · by_cases hi : i ∈ C
    · exact (if_pos hi).trans (((Game.part_update K 0 (disjoint_right.1 apart hi) _).trans
        (Game.part_update K 0 (disjoint_right.1 apart hi) _).symm).trans (if_pos hi).symm)
    · exact (if_neg hi).trans (if_neg hi).symm
  · have := congrFun (congrArg Prod.fst ((total 0).symm.trans (e.trans (total 1)))) ⟨0, by norm_num⟩
    simp [lone] at this

/-- **On each of the 28 rows, for each set of `f` corrupt parties**, a dealer with one piece for the complement of each set of `f` parties meets the premises of `OnPieces`, with all sets of `T'` parties listed.
The printed strings exist and are void with chance at most `2⁻¹⁸⁰`. -/
theorem piecesMet : Nonempty Scores.KeptWords ∧ Scores.VoidIsRare ∧ ∀ [Nonempty Scores.KeptWords], ∀ x ∈ rows, ∀ C : Finset (Fin x.1.N), #C = x.1.f →
    let K : Pieces x.1.N := ⟨Sets x.1.N x.1.f, fun U => U.1ᶜ, flat⟩
    (∀ u (A : Team (design x.1 x.2 Unit)), (A.1 ∩ K.holders u).Nonempty) ∧ (∃ u, Disjoint (K.holders u) C) ∧ Met (ownParts (design x.1 x.2 Unit) C) (fun _ => True) K.deal := by
  refine ⟨printed.1, Scores.Twist.rareVoid, fun x hr C hC => ?_⟩
  intro K
  have s := sized (r := x.1) (b := x.2) hr
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin x.1.N))) (n := x.1.active)
    (by rw [card_univ, Fintype.card_fin]; exact s.active.2.trans s.corrupt.2.2.1)
  have meet (u : K.ι) (A : Team (design x.1 x.2 Unit)) : (A.1 ∩ K.holders u).Nonempty := by
    obtain ⟨i, hi, hu⟩ := exists_mem_notMem_of_card_lt_card (s := u.1) (t := A.1) (u.2.trans_lt (lt_of_lt_of_eq s.active.1 A.2.symm))
    exact ⟨i, mem_inter.2 ⟨hi, mem_compl.2 hu⟩⟩
  exact ⟨meet, ⟨⟨C, hC⟩, disjoint_compl_left⟩, met_of hr K.holders (u := ⟨C, hC⟩) disjoint_compl_left _ ⟨⟨A, hA⟩, trivial⟩ fun A _ u => meet u A⟩

/-- Nine teams among 25 parties. -/
def nine (u : Fin 9) : Finset (Fin 25) := {i | i.val % 9 = u}
/-- **On nine teams among 25**, a list passes the test of (V1) at `g = 9`, and its dealer meets the premises of `OnTeams` for each set of at most eight corrupt parties. -/
theorem teamsMet [Nonempty Scores.KeptWords] : Lists.TeamsPass (f := 8) 9 nine ∧ ∀ C : Finset (Fin 25), #C ≤ 8 →
    Met (ownParts (design rows[9].1 rows[9].2 Unit) C) (fun A => ∀ u ∈ univ.image nine, (A.1 ∩ u).Nonempty) (Pieces.deal ⟨univ.image nine, (·.1), flat⟩) := by
  have ok : Lists.TeamsPass (f := 8) 9 nine := ⟨fun u v ne => disjoint_left.2 fun i hu hv => ne (Fin.ext ((mem_filter.1 hu).2.symm.trans (mem_filter.1 hv).2)),
    by decide +kernel, fun i => ⟨⟨i.val % 9, Nat.mod_lt _ (by norm_num)⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩⟩
  refine ⟨ok, fun C hC => ?_⟩
  obtain ⟨u, hu, apart⟩ := (teams _ _ _ _ ok).1 C hC
  exact met_of (r := rows[9].1) (b := rows[9].2) (List.getElem_mem _) (fun v : univ.image nine => v.1) (u := ⟨u, hu⟩) apart _
    ⟨⟨({i : Fin 25 | i.val < 9} : Finset (Fin 25)), show #({i | i.val < 9} : Finset (Fin 25)) = 9 by decide⟩,
      fun u hu => by
        obtain ⟨v, -, rfl⟩ := mem_image.1 hu
        exact ⟨(⟨v, by omega⟩ : Fin 25), mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, v.2⟩, mem_filter.2 ⟨mem_univ _, Nat.mod_eq_of_lt v.2⟩⟩⟩⟩ fun A hA v => hA v.1 v.2

section Planes
open Rime.Turns.Covers
/-- **On four sets**, the dealer meets the premises of `OnPlanes` for each set of at most two corrupt parties. -/
theorem fourMet [Nonempty Scores.KeptWords] (C : Finset (Fin 5)) (hC : #C ≤ 2) :
    Met (ownParts (design rows[0].1 rows[0].2 Unit) C) (fun A => ∀ u ∈ four.image compl, (A.1 ∩ u).Nonempty) (Pieces.deal ⟨four.image compl, (·.1), flat⟩) := by
  obtain ⟨⟨u, apart⟩, -⟩ := onPlanes.1 flat C hC
  exact met_of (r := rows[0].1) (b := rows[0].2) (List.getElem_mem _) (fun v : four.image compl => v.1) (u := u) apart _
    ⟨⟨({0, 2, 3} : Finset (Fin 5)), show #({0, 2, 3} : Finset (Fin 5)) = 3 by decide⟩, show ∀ u ∈ four.image compl, (({0, 2, 3} : Finset (Fin 5)) ∩ u).Nonempty by decide⟩ fun A hA v => hA v.1 v.2
/-- **On the Fano plane**, the same. -/
theorem fanoMet [Nonempty Scores.KeptWords] (C : Finset (Fin 7)) (hC : #C ≤ 2) :
    Met (ownParts (design rows[1].1 rows[1].2 Unit) C) (fun A => ∀ u ∈ fano.image compl, (A.1 ∩ u).Nonempty) (Pieces.deal ⟨fano.image compl, (·.1), flat⟩) := by
  obtain ⟨⟨u, apart⟩, -⟩ := onPlanes.2.1 flat C hC
  exact met_of (r := rows[1].1) (b := rows[1].2) (List.getElem_mem _) (fun v : fano.image compl => v.1) (u := u) apart _
    ⟨⟨({0, 1, 2} : Finset (Fin 7)), show #({0, 1, 2} : Finset (Fin 7)) = 3 by decide⟩, show ∀ u ∈ fano.image compl, (({0, 1, 2} : Finset (Fin 7)) ∩ u).Nonempty by decide +kernel⟩ fun A hA v => hA v.1 v.2
/-- **On the affine plane**, the same. -/
theorem affineMet [Nonempty Scores.KeptWords] (C : Finset (Fin 9)) (hC : #C ≤ 2) :
    Met (ownParts (design rows[2].1 rows[2].2 Unit) C) (fun A => ∀ u ∈ affine.image compl, (A.1 ∩ u).Nonempty) (Pieces.deal ⟨affine.image compl, (·.1), flat⟩) := by
  obtain ⟨⟨u, apart⟩, -⟩ := onPlanes.2.2 flat C hC
  exact met_of (r := rows[2].1) (b := rows[2].2) (List.getElem_mem _) (fun v : affine.image compl => v.1) (u := u) apart _
    ⟨⟨({0, 1, 2} : Finset (Fin 9)), show #({0, 1, 2} : Finset (Fin 9)) = 3 by decide⟩, show ∀ u ∈ affine.image compl, (({0, 1, 2} : Finset (Fin 9)) ∩ u).Nonempty by decide +kernel⟩ fun A hA v => hA v.1 v.2
end Planes

/-- **On the lists of masks**, with any permutations, the deal of zeros passes. No hidden key is shown. -/
theorem coverMet [Nonempty Scores.KeptWords] : ∀ r ∈ rows, ∀ turn, let K : Cover r.1.N := ⟨Fin (masks r.1.N).length, fun u => {i | (masks r.1.N)[u].testBit i}, turn, flat⟩
    ∃ R, (K.deal.toOuterMeasure {d | ListedPass (Γ := design r.1 r.2 Unit) (fun _ => True) d}).toReal * R = 1 := by
  intro r row turn K
  refine rate ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨0, ?_, rfl⟩, fun A _ i hi => zero_passes row ?_ ?_⟩
  · rw [PMF.mem_support_iff, Cover.draw, indep_apply]
    refine prod_ne_zero_iff.2 fun _ _ => ?_
    rw [each_apply]
    exact prod_ne_zero_iff.2 fun _ _ => (PMF.mem_support_map_iff _ _ _).2 ⟨2, PMF.mem_support_uniformOfFintype _, rfl⟩
  · exact (congrArg Part.rest (if_pos hi)).trans (funext₂ fun p k => by simp)
  · exact congrArg Part.kappa (if_pos hi)

open Classical in
/-- **On the seventeen rows on a ramp**, for each set `U` of `f` parties, the dealer meets the premises of `OnRamp` and `OnLift`. -/
theorem rampMet [Nonempty Scores.KeptWords] : ∀ x ∈ rampRows, ∀ C U : Finset (Fin x.1.1.N), #U = x.1.1.f →
    Met (handed x.1.2 (rampAt x.1.1 x.2) flat U C) (fun _ => True) ((rampAt x.1.1 x.2).deal x.1.1 flat) := by
  rintro ⟨⟨ρ, b⟩, ϱ⟩ hx (C U : Finset (Fin ρ.N)) (hU : #U = ρ.f)
  obtain ⟨row, -, shaped, -, -, ⟨v1, v2, w1, w2⟩, -⟩ := ramp_checks _ hx
  have ft : ρ.f + 1 ≤ ρ.active := shaped.1
  have an : ρ.active ≤ ρ.N := shaped.2.1
  set K := rampAt ρ ϱ
  obtain ⟨V, sub, -, hV⟩ := exists_subsuperset_card_eq (subset_univ U) (n := ρ.active - 1) (by omega) (by simp; omega)
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.N))) (n := ρ.active) (by simpa using an)
  have full {x : ℕ × ℕ} (h1 : 0 < x.1) (h2 : 0 < x.2) (y : Pair) : Ramp.wide x y ≠ 0 := by
    rw [Ramp.wide, Gauss.gauss₂_apply]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (by positivity) ..).ne')
      (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (by positivity) ..).ne')
  let d (a : ℤ) : K.Draw ρ := ⟨update 0 ⟨V, hV⟩ ((1024 : ℤ) • lone a), 0⟩
  have mem (a : ℤ) : ((frac (d a).total, (d a).store flat), int (d a).total) ∈ (K.deal ρ flat).support := by
    refine (PMF.mem_support_map_iff _ _ _).2 ⟨d a, (PMF.mem_support_bind_iff _ _ _).2 ⟨(d a).piece, ?_,
      (PMF.mem_support_bind_iff _ _ _).2 ⟨0, ?_, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩, rfl⟩ <;> rw [PMF.mem_support_iff, indep_apply]
    · exact prod_ne_zero_iff.2 fun _ _ => full v1 v2 _
    · exact prod_ne_zero_iff.2 fun _ _ => by rw [map_add_apply]; exact full w1 w2 _
  have total (a : ℤ) : (d a).total = 0 + (1024 : ℤ) • lone a := by simp [d, Draw.total, sum_update_of_mem]
  have one {a : ℤ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (A : Finset (Fin ρ.N)) (hA : #A = ρ.active) (i : Fin ρ.N) :
      JointTest.Passes (checked ρ b ((d a).part flat i A)) 60 54.9 := by
    have n : (1 : ℝ) ≤ #(A \ V) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (left_pos hA (by omega) ⟨V, hV⟩)
    have a0' : (0 : ℝ) ≤ a := by exact_mod_cast a0
    have a1' : (a : ℝ) ≤ 1 := by exact_mod_cast a1
    refine small_passes row (t := if i ∈ V then 0 else a / #(A \ V)) (by split_ifs <;> positivity)
      (by split_ifs; exacts [zero_le_one, (div_le_one (by linarith)).2 (a1'.trans n)])
      (funext₂ fun p k => ?_) rfl
    have c : Pieces.coeff ((1024 : ℤ) • lone a) p k = 1024 * Pieces.coeff (lone a) p k := by unfold Pieces.coeff; split_ifs <;> rfl
    simp only [Draw.part, d, Pi.zero_apply, smul_zero, sum_const_zero, coeff_zero]
    rw [sum_filter, sum_eq_single ⟨V, hV⟩ (fun W _ e => by simp [update_of_ne e, coeff_zero]) (by simp)]
    simp only [update_self, c, coeff_lone, const]
    by_cases h1 : i ∈ V <;> by_cases h2 : p = 0 <;> by_cases h3 : k = 0 <;> simp [h1, h2, h3] <;> field_simp
  have good {a : ℤ} (a0 : 0 ≤ a) (a1 : a ≤ 1) : ListedPass (Γ := design ρ b Pair) (fun _ => True) ((frac (d a).total, (d a).store flat), int (d a).total) :=
    fun A _ i hi => by
      have := one a0 a1 A.1 A.2 i
      rwa [← show (d a).store flat i A.1 = (d a).part flat i A.1 from if_pos hi] at this
  refine ⟨⟨⟨A, hA⟩, trivial⟩, rate ⟨_, mem 0, good le_rfl zero_le_one⟩, _, mem 0, _, mem 1, good le_rfl zero_le_one, good zero_le_one le_rfl, ?_, fun e => ?_⟩
  · refine (seen_ramp hx (d 0) _).trans (Eq.trans ?_ (seen_ramp hx (d 1) _).symm)
    rw [total, total, frac_add, frac_add]
    refine congrArg (·, _) (congrArg₂ Draw.mk (funext fun W => ?_) rfl)
    split_ifs with h
    · rfl
    · have : W ≠ ⟨V, hV⟩ := fun e => h (e ▸ sub)
      simp only [d, update_of_ne this]
  · simp only [total, int_add] at e
    have := congrFun (congrArg Prod.fst (add_right_cancel e)) ⟨0, by norm_num⟩
    simp [lone] at this

/-- **Control.** On each row on a ramp, errors of 1.001 times the widths of the key have no room. -/
theorem widerFails : ∀ x ∈ rampRows, ¬ (rampAt x.1.1 x.2).Roomy x.1.1 (1.001 * x.2.1, 1.001 * x.2.2) := fun x hx k => by
  obtain ⟨-, -, -, -, -, -, ⟨-, -, -, u, -⟩, -⟩ := ramp_checks x hx
  have h1 := (Rat.cast_lt (K := ℝ)).2 u
  rw [← spread_cast] at h1
  push_cast at h1
  have := k.2.2.2.1
  simp only [Ramp.room] at this
  have h2 : ((rampAt x.1.1 x.2).onRow x.1.1 spread).1 < _ := h1
  linarith

/-- **Arithmetic at the orders `2¹⁵` and 7.7**, for the right side of `OnLift` on the 61-bit key. At `2⁷²` attempts, `2⁶⁴` releases, `2¹²⁸` calls of the hash, `2⁸⁰` calls of the game and `R ≤ 2`, it is at most `2^(-94.8) + 2⁻¹⁸⁶` if the three terms under the power
sum to at most `2⁻²⁴⁹`, which is the figure for one call of the hash and not for `2¹²⁸`. That `R ≤ 2` is a premise here. The slack under the first term is larger than the last term, so this shows a small
right side and not the loss, which `Ml87.Pingo.Rate.InBits` reads alone. -/
theorem liftSmall : ∀ r ∈ rows, ∀ R y : ℝ, 0 ≤ R → R ≤ 2 → 0 ≤ y → y ≤ 2 ^ (-249 : ℝ) → bound r.1 (2 ^ 72) (2 ^ 64) (2 ^ 128) (2 ^ 80) R (2 ^ 15)
    (Real.exp (2⁻¹ ^ 300) * (Lift.K (2.7, 2.03) 7.7).toReal ^ (1 / 7.7 : ℝ) * y ^ (1 - 1 / 7.7 : ℝ)) ≤ 2 ^ (-94.8 : ℝ) + 2 ^ (-186 : ℝ) := by
  intro r hr R y R0 R2 y0 y1
  have k : (Lift.K (2.7, 2.03) 7.7).toReal ^ (1 / 7.7 : ℝ) * y ^ (1 - 1 / 7.7 : ℝ) ≤ 2 ^ (61.3 - 249 : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow y0 y1 (by norm_num)) (by positivity)).trans liftKeys.1.2
  have e : Real.exp (2⁻¹ ^ 300 : ℝ) ≤ 1.01 := (Real.exp_bound' (n := 1) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) one_pos).trans (by
    have : (2⁻¹ : ℝ) ^ 300 ≤ 2⁻¹ ^ 10 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    generalize (2⁻¹ : ℝ) ^ 300 = u at this ⊢
    norm_num at this ⊢; linarith)
  have p : (2 : ℝ) ^ (61.3 - 249 : ℝ) ≤ 1.232 / 2 ^ 188 := rpow_le_of_pow 10 (by norm_num) (-1877) (by positivity) (by norm_num) (by norm_num)
  rw [mul_assoc]
  refine (inNumbers r hr _ _ _ _ R _ (2.49 / 2 ^ 188) le_rfl le_rfl (by norm_num) le_rfl R0 (by positivity) (by norm_num) ?_).trans (add_le_add_right ?_ _)
  · refine (mul_le_mul R2 (add_le_add_left (mul_le_mul e (k.trans p) (by positivity) (by norm_num)) _) (by positivity) (by norm_num)).trans ?_
    norm_num
  · have : (2 : ℝ) ^ (0.43 : ℝ) ≤ 1.42 := (Real.rpow_le_rpow_of_exponent_le one_le_two (show (0.43 : ℝ) ≤ 0.5 by norm_num)).trans
      (rpow_le_of_pow 2 (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num))
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
    rw [show (-186 : ℝ) = ((-186 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num

end Ml87.Pingo.Witness
