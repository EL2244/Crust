import ExactSeeds.Robust.MainProgress
import ExactSeeds.Proof.RunsClaimsZero
import RobustTools.Main
/-! # Controls for progress, on values and on single reports

Nothing is played here. The first part copies the rule by which the coordinator names holders in an account, for one ring and with the number `k` of
values that must fit left free. The second part reads `Report.Fair` on written reports. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Engine Polynomial
open SeedEngine (Points)
open LowerBounds.Exact (fixedHash)

section Values
variable {H K : Type} [Fintype H] [CommRing K] (π : Points H K) (f : ℕ)
/-- The polynomial has degree at most `f`, and `k` of the values that were read lie on it. -/
def FitsAt (k : ℕ) (value : H → Option K) (g : K[X]) : Prop := g.natDegree ≤ f ∧ k ≤ #{i | value i = some (g.eval (π.x i))}
/-- The holders whose value is off a polynomial on which `k` values lie. At `k = 2f + 1` this is the rule of `account` in one ring. -/
def namedAt (k : ℕ) (value : H → Option K) : Finset H :=
  {i | ∃ y ∈ value i, (∃ g, FitsAt π f k value g) ∧ y ≠ (epsilon (FitsAt π f k value)).eval (π.x i)}
/-- The polynomial with zeros on `S` and the value `v` at the point of `j`. -/
def shift (S : Finset H) (j : H) (v : K) : K[X] := C v * ∏ l ∈ S, C (Ring.inverse (π.x j - π.x l)) * (X - C (π.x l))

variable {π f}
omit [Fintype H] in
theorem shift_degree (S : Finset H) (j : H) (v : K) : (shift π S j v).natDegree ≤ #S :=
  (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun _ _ =>
    (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)).trans (by simp)))
omit [Fintype H] in
theorem shift_eval (S : Finset H) (j : H) (v : K) (i : H) :
    (shift π S j v).eval (π.x i) = v * ∏ l ∈ S, Ring.inverse (π.x j - π.x l) * (π.x i - π.x l) := by
  simp [shift, eval_prod]
omit [Fintype H] in
theorem shift_zero {S : Finset H} (j : H) (v : K) {i : H} (h : i ∈ S) : (shift π S j v).eval (π.x i) = 0 := by
  rw [shift_eval, prod_eq_zero h (by simp), mul_zero]
omit [Fintype H] in
theorem shift_self {S : Finset H} {j : H} (v : K) (h : j ∉ S) : (shift π S j v).eval (π.x j) = v := by
  rw [shift_eval, prod_eq_one fun l hl => Ring.inverse_mul_cancel _ (π.apart j l fun e => h (e ▸ hl)), mul_one]
omit [Fintype H] in
theorem shift_off {S : Finset H} {j i : H} {v : K} (hv : v ≠ 0) (hj : j ∉ S) (hi : i ∉ S) : (shift π S j v).eval (π.x i) ≠ 0 := by
  rw [shift_eval]
  refine fun e => hv ((IsUnit.mul_left_eq_zero (IsUnit.prod_iff.2 fun l hl => ?_)).1 e)
  exact (π.apart j l fun e => hj (e ▸ hl)).ringInverse.mul (π.apart i l fun e => hi (e ▸ hl))

theorem fits_eq {k : ℕ} {value : H → Option K} {D : Finset H} {g g' : K[X]} (out : ∀ i ∉ D, value i = none) (hD : #D + f < 2 * k)
    (a : FitsAt π f k value g) (b : FitsAt π f k value g') : g = g' := by
  have sub (p : K[X]) : ({i | value i = some (p.eval (π.x i))} : Finset H) ⊆ D := fun i hi => by_contra fun n => by
    have := (mem_filter.1 hi).2
    rw [out i n] at this
    cases this
  have h1 := card_union_add_card_inter ({i | value i = some (g.eval (π.x i))} : Finset H)
    ({i | value i = some (g'.eval (π.x i))} : Finset H)
  have h2 := card_le_card (union_subset (sub g) (sub g'))
  have h3 : f < #(({i | value i = some (g.eval (π.x i))} : Finset H) ∩ ({i | value i = some (g'.eval (π.x i))} : Finset H)) := by
    have := a.2; have := b.2; omega
  refine SeedEngine.Interp.ext π.x _ (π.apart_on _) g g' (a.1.trans_lt h3) (b.1.trans_lt h3) fun l hl => ?_
  exact Option.some.inj ((mem_filter.1 (mem_inter.1 hl).1).2.symm.trans (mem_filter.1 (mem_inter.1 hl).2).2)

/-- The values of the holders in `D` are read. Those outside `F` lie on `g₀`, and those in `F` lie on `g₀` less a polynomial with zeros on `S`. -/
def bent (π : Points H K) (F S D : Finset H) (g₀ : K[X]) (j : H) (v : K) (i : H) : Option K :=
  if i ∈ D then some (if i ∈ F then (g₀ - shift π S j v).eval (π.x i) else g₀.eval (π.x i)) else none
theorem bent_fits {F S D : Finset H} {g₀ : K[X]} (j : H) (v : K) (h₀ : g₀.natDegree ≤ f) (hS : #S ≤ f) (dis : Disjoint F S) (sub : F ∪ S ⊆ D) :
    FitsAt π f (#F + #S) (bent π F S D g₀ j v) (g₀ - shift π S j v) := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le h₀ ((shift_degree S j v).trans hS)), ?_⟩
  rw [← card_union_of_disjoint dis]
  refine card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [bent, if_pos (sub hi)]
  split_ifs with c
  · rfl
  · rw [eval_sub, shift_zero j v ((mem_union.1 hi).resolve_left c), sub_zero]
theorem bent_named {F S D : Finset H} {g₀ : K[X]} {j : H} {v : K} (hv : v ≠ 0) (hj : j ∉ S) (h₀ : g₀.natDegree ≤ f) (hS : #S ≤ f)
    (dis : Disjoint F S) (sub : F ∪ S ⊆ D) (hD : #D + f < 2 * (#F + #S)) : namedAt π f (#F + #S) (bent π F S D g₀ j v) = D \ (F ∪ S) := by
  have fit := bent_fits (π := π) j v h₀ hS dis sub
  have e := fits_eq (D := D) (fun i hi => if_neg hi) hD (epsilon_spec ⟨_, fit⟩) fit
  ext i
  rw [namedAt, e, mem_filter, mem_sdiff, mem_union, bent]
  constructor
  · rintro ⟨-, y, hy, -, ne⟩
    by_cases d : i ∈ D
    · rw [if_pos d] at hy
      obtain rfl := Option.some.inj hy
      refine ⟨d, fun c => ne ?_⟩
      split_ifs with c'
      · rfl
      · rw [eval_sub, shift_zero j v (c.resolve_left c'), sub_zero]
    · rw [if_neg d] at hy
      cases hy
  · rintro ⟨d, n⟩
    refine ⟨mem_univ _, g₀.eval (π.x i), by rw [if_pos d, if_neg fun c => n (.inl c)]; rfl, ⟨_, fit⟩, fun c => ?_⟩
    rw [eval_sub] at c
    exact shift_off hv hj (fun c' => n (.inr c')) (by linear_combination c)

/-- Contrast: under the rule of `2f + 1`, with at most `f` faulty holders and honest values on `g₀` or not read, only faulty holders are named. If there
are `3f + 1` holders and all honest values are read, each holder whose value is off `g₀` is named. -/
theorem named_by_rule (π : Points H K) (f : ℕ) (F : Finset H) (g₀ : K[X]) (value : H → Option K) (hF : #F ≤ f) (h₀ : g₀.natDegree ≤ f)
    (true : ∀ i ∉ F, ∀ y ∈ value i, y = g₀.eval (π.x i)) : namedAt π f (2 * f + 1) value ⊆ F ∧
    (Fintype.card H = 3 * f + 1 → (∀ i ∉ F, value i ≠ none) → ∀ j, ∀ y ∈ value j, y ≠ g₀.eval (π.x j) → j ∈ namedAt π f (2 * f + 1) value) := by
  have v (a : K) := RobustTools.verdict H K π f F a (g₀.eval a) (fun l => g₀.eval (π.x l)) (fun l => (value l).getD (g₀.eval (π.x l))) hF
    ⟨g₀, h₀, rfl, fun _ _ => rfl⟩ fun l hl => by
      cases e : value l with
      | none => rfl
      | some y => exact true l hl y e
  have w (a : K) (g) (fit : FitsAt π f (2 * f + 1) value g) := (v a).1 _ g fit.2 fit.1 fun l hl => by rw [(mem_filter.1 hl).2]; rfl
  refine ⟨fun i hi => ?_, fun hN all j y hy ne => ?_⟩
  · obtain ⟨-, y, hy, ex, ne⟩ := mem_filter.1 hi
    refine (w 0 _ (epsilon_spec ex)).2 i ?_
    rw [show value i = some y from hy]
    exact ne.symm
  · have fit : FitsAt π f (2 * f + 1) value g₀ := ⟨h₀, ((v 0).2 hN).1.trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, by
      obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 (all i (mem_compl.1 hi))
      rw [e, true i (mem_compl.1 hi) y e]⟩)⟩
    exact mem_filter.2 ⟨mem_univ _, y, hy, ⟨_, fit⟩, by rw [(w _ _ (epsilon_spec ⟨_, fit⟩)).1]; exact ne⟩

theorem honest_set {F : Finset H} {n : ℕ} (h : #F + n ≤ Fintype.card H) : ∃ S : Finset H, Disjoint F S ∧ #S = n := by
  obtain ⟨S, sub, e⟩ := exists_subset_card_eq (s := Fᶜ) (n := n) (by rw [card_compl]; omega)
  exact ⟨S, disjoint_left.2 fun i hi hs => mem_compl.1 (sub hs) hi, e⟩

/-- Control: a fit among `2f` values does not decide. Among `3f + 1` holders let `f` be faulty, and let the
account of a faulty `j` be false, so that `g₀` is not zero at its point. All values are read, the honest ones lie
on `g₀`, and that of `j` is zero. For some values of the faulty holders, `2f` values lie on a polynomial that is
zero at `j` and off at `f + 1` honest holders. A rule that takes any such polynomial may take this one. -/
theorem short_fit (π : Points H K) (f : ℕ) (F : Finset H) (g₀ : K[X]) (j : H) (hN : Fintype.card H = 3 * f + 1) (hF : #F = f) (hj : j ∈ F)
    (h₀ : g₀.natDegree ≤ f) (false : g₀.eval (π.x j) ≠ 0) : ∃ (z : H → K) (g : K[X]), (∀ i ∉ F, z i = g₀.eval (π.x i)) ∧ z j = 0 ∧
      FitsAt π f (2 * f) (fun i => some (z i)) g ∧ g.eval (π.x j) = 0 ∧ #{i ∈ Fᶜ | g.eval (π.x i) ≠ z i} = f + 1 := by
  obtain ⟨S, dis, hS⟩ := honest_set (F := F) (n := f) (by omega)
  have js : j ∉ S := disjoint_left.1 dis hj
  have fit := bent_fits (π := π) (D := univ) j (g₀.eval (π.x j)) h₀ hS.le dis (subset_univ _)
  have z0 : (g₀ - shift π S j (g₀.eval (π.x j))).eval (π.x j) = 0 := by rw [eval_sub, shift_self _ js, sub_self]
  refine ⟨fun i => if i ∈ F then (g₀ - shift π S j (g₀.eval (π.x j))).eval (π.x i) else g₀.eval (π.x i), _, fun i hi => if_neg hi,
    (if_pos hj).trans z0, ?_, z0, ?_⟩
  · rw [hF, hS, ← two_mul] at fit
    exact ⟨fit.1, fit.2.trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, (if_pos (mem_univ i)).symm.trans (mem_filter.1 hi).2⟩)⟩
  · rw [show f + 1 = #(F ∪ S)ᶜ by rw [card_compl, card_union_of_disjoint dis]; omega]
    congr 1
    ext i
    rw [mem_filter, mem_compl, mem_compl, mem_union, not_or]
    refine and_congr_right fun n => ?_
    beta_reduce
    rw [if_neg n, eval_sub, ne_eq, sub_eq_self]
    exact ⟨fun a b => a (shift_zero _ _ b), shift_off false js⟩

/-- Control: the rule with `2f` in place of `2f + 1` names an honest holder and clears a false account. Let `f ≥ 2` holders be
faulty among more than `2f`, and
let `g₀` not be zero at a faulty `j`. For some values, of which `2f + 1` are read, with the honest ones on `g₀` and zero for `j`, this rule names one
honest holder and no other. On the same values the rule of `2f + 1` names no honest holder. That it names `j` is shown in `named_by_rule` only if all
honest values among `3f + 1` holders are read, where here `2f + 1` values are read in all. -/
theorem short_rule_names (π : Points H K) (f : ℕ) (F : Finset H) (g₀ : K[X]) (j : H) (two : 2 ≤ f) (hN : 2 * f + 1 ≤ Fintype.card H) (hF : #F = f)
    (hj : j ∈ F) (h₀ : g₀.natDegree ≤ f) (false : g₀.eval (π.x j) ≠ 0) : ∃ (value : H → Option K) (i : H),
      (∀ l ∉ F, ∀ y ∈ value l, y = g₀.eval (π.x l)) ∧ value j = some 0 ∧ #{l | value l ≠ none} = 2 * f + 1 ∧ i ∉ F ∧
      namedAt π f (2 * f) value = {i} ∧ namedAt π f (2 * f + 1) value ⊆ F := by
  obtain ⟨S, dis, hS⟩ := honest_set (F := F) (n := f) (by omega)
  have c := card_union_of_disjoint dis
  obtain ⟨i, -, ni⟩ := exists_mem_notMem_of_card_lt_card (s := F ∪ S) (t := univ) (by rw [card_univ]; omega)
  have js : j ∉ S := disjoint_left.1 dis hj
  have d := card_insert_of_notMem ni
  have e := bent_named (π := π) (D := insert i (F ∪ S)) false js h₀ hS.le dis (subset_insert _ _) (by omega)
  have true : ∀ l ∉ F, ∀ y ∈ bent π F S (insert i (F ∪ S)) g₀ j (g₀.eval (π.x j)) l, y = g₀.eval (π.x l) := fun l hl y hy => by
    rw [bent, if_neg hl] at hy
    split_ifs at hy
    exacts [(Option.some.inj hy).symm, by cases hy]
  rw [hF, hS, ← two_mul, insert_sdiff_of_notMem _ ni, sdiff_self] at e
  refine ⟨_, i, true, ?_, ?_, fun a => ni (mem_union_left _ a), e, (named_by_rule π f F g₀ _ hF.le h₀ true).1⟩
  · rw [bent, if_pos (mem_insert_of_mem (mem_union_left _ hj)), if_pos hj, eval_sub, shift_self _ js, sub_self]
  · rw [show 2 * f + 1 = #(insert i (F ∪ S)) by omega]
    refine congrArg card (Finset.ext fun l => ?_)
    rw [mem_filter, bent]
    split_ifs with a <;> simp [a]

/-- Control: with `f + 1` faulty holders among `3f + 1`, the rule of `2f + 1` clears a false account
and names honest holders. Let `g₀` not be zero at a faulty `j`. For some values, all read, with the
honest ones on `g₀` and zero for `j`, the rule names `f` honest holders and no faulty one. -/
theorem many_faulty_names (π : Points H K) (f : ℕ) (F : Finset H) (g₀ : K[X]) (j : H) (hN : Fintype.card H = 3 * f + 1) (hF : #F = f + 1)
    (hj : j ∈ F) (h₀ : g₀.natDegree ≤ f) (false : g₀.eval (π.x j) ≠ 0) : ∃ z : H → K, (∀ i ∉ F, z i = g₀.eval (π.x i)) ∧ z j = 0 ∧
      Disjoint F (namedAt π f (2 * f + 1) fun i => some (z i)) ∧ #(namedAt π f (2 * f + 1) fun i => some (z i)) = f := by
  obtain ⟨S, dis, hS⟩ := honest_set (F := F) (n := f) (by omega)
  have js : j ∉ S := disjoint_left.1 dis hj
  have e := bent_named (π := π) (D := univ) false js h₀ hS.le dis (subset_univ _) (by rw [card_univ]; omega)
  rw [hF, hS, show f + 1 + f = 2 * f + 1 by omega] at e
  refine ⟨fun i => if i ∈ F then (g₀ - shift π S j (g₀.eval (π.x j))).eval (π.x i) else g₀.eval (π.x i), fun i hi => if_neg hi,
    (if_pos hj).trans (by rw [eval_sub, shift_self _ js, sub_self]), ?_⟩
  rw [show (fun i => some (if i ∈ F then (g₀ - shift π S j (g₀.eval (π.x j))).eval (π.x i) else g₀.eval (π.x i))) =
    bent π F S univ g₀ j (g₀.eval (π.x j)) from funext fun i => (if_pos (mem_univ i)).symm, e]
  refine ⟨disjoint_left.2 fun i hi n => (mem_sdiff.1 n).2 (mem_union_left _ hi), ?_⟩
  rw [card_sdiff_of_subset (subset_univ _), card_univ, card_union_of_disjoint dis]
  omega

/-- Seven points modulo 7. -/
def sevenPoints : Points (Fin 7) (ZMod 7) :=
  ⟨fun i => i.val, fun j l ne => ⟨⟨_, ((j.val : ZMod 7) - l.val) ^ 5, by revert j l; decide, by revert j l; decide⟩, rfl⟩⟩
/-- Witness: the premises of the controls on values can be met. Among seven holders modulo 7 at `f = 2`,
honest holders give 1 and the faulty prover 0 counts with zero. With two faulty holders the rule with 4
values names one honest holder, and with three the rule with 5 values names two honest holders. -/
theorem values_met : (∃ (value : Fin 7 → Option (ZMod 7)) (i : Fin 7), (∀ l ∉ ({0, 1} : Finset (Fin 7)), ∀ y ∈ value l, y = 1) ∧ value 0 = some 0 ∧
      i ∉ ({0, 1} : Finset (Fin 7)) ∧ namedAt sevenPoints 2 4 value = {i} ∧ namedAt sevenPoints 2 5 value ⊆ {0, 1}) ∧
    ∃ z : Fin 7 → ZMod 7, (∀ l ∉ ({0, 1, 2} : Finset (Fin 7)), z l = 1) ∧ z 0 = 0 ∧
      Disjoint {0, 1, 2} (namedAt sevenPoints 2 5 fun i => some (z i)) ∧ #(namedAt sevenPoints 2 5 fun i => some (z i)) = 2 := by
  have one : (1 : (ZMod 7)[X]).eval (sevenPoints.x 0) ≠ 0 := by rw [eval_one]; decide
  obtain ⟨value, i, a, b, -, c, d, e⟩ := short_rule_names sevenPoints 2 {0, 1} 1 0 le_rfl (by decide) (by decide) (by decide) (by simp) one
  obtain ⟨z, a', r⟩ := many_faulty_names sevenPoints 2 {0, 1, 2} 1 0 (by decide) (by decide) (by decide) (by simp) one
  simp only [eval_one] at a a'
  exact ⟨⟨value, i, a, b, c, d, e⟩, z, a', r⟩
end Values

section Reports
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (given : List (Bytes × Sig)) (h : Held ρ)
/-- The stock pass on the nonce of the first attempt of the request. -/
def stockOf (r : Request Γ) : Prog Empty (fun _ => Unit) (Option Sig) :=
  digest (fixedHash H) (.of a (image a.2 s)) r.msg >>= fun mu => pass (fixedHash H) a.2 s mu (h.nonce (r.name 0))

/-- Control and contrast: with no faulty party online, no blame and a key whose second half is short, a signed report is fair exactly if its
signature is the stock output and is given. So each other signature is unfair, even one that Verify accepts. -/
theorem signed_fair_iff (r : Request Γ) (σ : Sig) (calm : Disjoint r.O G.corrupt) (short : size s.2 ≤ 4) :
    (⟨r, .signed σ, ⟨∅, ∅⟩⟩ : G.Report).Fair H a s given h ↔ stockOf H a s h r = pure (some σ) ∧ (r.msg, σ) ∈ given := by
  constructor
  · rintro ⟨-, -, σ', e, g, -, q⟩
    obtain rfl := q calm
    exact ⟨e, g⟩
  · rintro ⟨e, g⟩
    refine ⟨by simp, ExactSeeds.Proof.pass_accepted H a short r.msg (y := h.nonce (r.name 0)) ?_, σ, e, g, rfl, fun _ => rfl⟩
    rw [stockOf, ExactSeeds.Proof.digest_fixedHash] at e
    exact e
/-- Control: with no faulty party online, a report that is signed or mended with another signature than the stock output is
unfair, whatever it blames. -/
theorem other_signature_unfair (r : Request Γ) (σ : Sig) (b : G.Blame) (calm : Disjoint r.O G.corrupt) (other : stockOf H a s h r ≠ pure (some σ)) :
    ¬ (⟨r, .signed σ, b⟩ : G.Report).Fair H a s given h ∧ ¬ (⟨r, .mended σ, b⟩ : G.Report).Fair H a s given h := by
  constructor
  · rintro ⟨-, -, σ', e, -, -, q⟩
    exact other (q calm ▸ e)
  · rintro ⟨-, ⟨-, σ', e, -, -, q⟩, -⟩
    exact other (q calm ▸ e)
/-- Control: a report that names an honest holder or counts it as late is unfair. -/
theorem honest_blame_unfair (y : G.Report) (j : G.H) (blamed : j ∈ y.blame.named ∪ y.blame.late) (honest : j ∉ G.corrupt) :
    ¬ y.Fair H a s given h := fun f => honest (f.1 blamed)
/-- Control and contrast: a failed report is unfair, a mended report with no blame is unfair, and a lost report is fair exactly if it blames
faulty holders only, one of them online. So a lost report with no blame is unfair. -/
theorem events_need_blame (r : Request Γ) (σ : Sig) (b : G.Blame) :
    ¬ (⟨r, .failed, b⟩ : G.Report).Fair H a s given h ∧ ¬ (⟨r, .mended σ, ⟨∅, ∅⟩⟩ : G.Report).Fair H a s given h ∧
    ¬ (⟨r, .lost, ⟨∅, ∅⟩⟩ : G.Report).Fair H a s given h ∧
    ((⟨r, .lost, b⟩ : G.Report).Fair H a s given h ↔ b.named ∪ b.late ⊆ G.corrupt ∧ ∃ j ∈ b.named ∪ b.late, j ∈ r.O) :=
  ⟨fun f => f.2, fun f => f.2.2 (by simp), fun f => f.2 (by simp), and_congr_right fun _ => not_disjoint_iff⟩
/-- Control and contrast: a refusal is unfair if the stock pass signs on its nonce and no part overflows, and a refusal with no blame is fair if the
stock pass refuses. -/
theorem refusal_follows (r : Request Γ) (b : G.Blame) :
    (∀ σ, stockOf H a s h r = pure (some σ) → ¬ Γ.σ.Over (leakW (a.2.app (modq (h.nonce (r.name 0)))) 0) (leakY (h.nonce (r.name 0)) 0) →
      ¬ (⟨r, .refused, b⟩ : G.Report).Fair H a s given h) ∧
    (stockOf H a s h r = pure none → (⟨r, .refused, ⟨∅, ∅⟩⟩ : G.Report).Fair H a s given h) := by
  refine ⟨fun σ e n f => f.2.elim (fun e' => ?_) n, fun e => ⟨by simp, .inl e⟩⟩
  cases Prog.ret.inj (e.symm.trans e')
end Reports
end ExactSeeds.Robust.Witness
