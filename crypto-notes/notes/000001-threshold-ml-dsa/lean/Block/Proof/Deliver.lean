import Block.Proof.Sharing
import Common.Tools.Mean
/-! # What the parties get on true values, from what they get on zero values

The share of `i₀` moves by the totals, and each dealt point by `vanish` times the dealt values. The pad on the share of `s₁` of
each other honest party `j` moves by `-mv j`, which keeps the distribution of the pads, and the pad of `i₀` by the sum of these. -/
noncomputable section
namespace Block
open Common Common.Threshold Moulin MoulinUnaided Finset Classical
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable (bad : ℕ → Prop) (t : Task) (mv : ℕ → Vec 5 Fq)

/-- The honest parties of `S` other than `i₀`. -/
def Task.rest : Finset ℕ := (t.S.erase (t.lead bad)).filter (¬ bad ·)
def Task.place (j : ℕ) : Fin 129 := .ofNat _ (rank t.S j)
/-- The move of the pad at place `r`. -/
def Task.moveAt (r : Fin 129) : Vec 5 Fq := ∑ i ∈ (t.rest bad).filter (t.place · = r), mv i
def Extra.shift (u : Extra) : Extra := (u.1 - (0, 0, fun r => (0, t.moveAt bad mv r)), u.2)
/-- The move of the dealt points of party `j`. -/
def Totals.dealt (x : Totals) (j : ℕ) : Dealt := t.receivers.elim 0 fun c =>
  (vanish Fp c bad j • x.keying.1, vanish Fq c bad j • (modq x.wide.1, fun l => (x.wide.2 l : Fq)))
/-- What party `j` gets on the totals `x`, from what it gets on zero totals. -/
def Fetched.raise (x : Totals) (j : ℕ) (f : Fetched) : Fetched :=
  if j = t.lead bad then
    ⟨f.keying + x.keying, f.batch + x.batch, f.wide + x.wide, (f.pads.1, f.pads.2 + ∑ i ∈ t.rest bad, mv i), x.dithers,
      f.dealt + x.dealt bad t j, f.pub⟩
  else { f with pads := (f.pads.1, f.pads.2 - t.moveAt bad mv (t.place j)), dealt := f.dealt + x.dealt bad t j }

variable {bad t mv}
theorem Task.moveAt_place (h : #t.S ≤ 128) {j : ℕ} (hj : j ∈ t.rest bad) : t.moveAt bad mv (t.place j) = mv j := by
  have sub {i} (hi : i ∈ t.rest bad) : i ∈ t.S := mem_of_mem_erase (mem_filter.1 hi).1
  refine sum_eq_single_of_mem j (mem_filter.2 ⟨hj, rfl⟩) fun i hi n => ?_
  exact absurd (place_injOn h (sub (mem_filter.1 hi).1) (sub hj) (mem_filter.1 hi).2) n
@[simp] theorem Task.moveAt_zero (r : Fin 129) : t.moveAt bad 0 r = 0 := sum_const_zero
theorem Extra.shift_zero (u : Extra) : u.shift bad t 0 = u := by
  simp only [Extra.shift, Task.moveAt_zero]; exact Prod.ext (sub_zero _) rfl
theorem Extra.law_shift : Extra.law.map (Extra.shift bad t mv) = Extra.law := by
  let c : (Fin 127 → Auth) × (Fin 127 → Wide Fq) × (Fin 129 → Pads) := (0, 0, fun r => (0, t.moveAt bad mv r))
  have e := unif_map_equiv (Equiv.subRight c)
  simp only [Extra.law, bind, pure, PMF.map_bind, PMF.pure_map]
  conv_rhs => rw [← e, PMF.bind_map]
  rfl

theorem deliver_raise (h : #t.S ≤ 128) (N : Named) (x : Totals) (u : Extra) (j : ℕ) :
    deliver bad t N x (u.shift bad t mv) j = (deliver bad t N ⟨0, 0, 0, 0⟩ u j).raise bad t mv x j := by
  have dealt : (t.receivers.elim 0 fun c => N.dealt j + (sharing Fp c bad x.keying.1 (u.shift bad t mv).1.1 j,
      sharing Fq c bad (modq x.wide.1, fun l => (x.wide.2 l : Fq)) (u.shift bad t mv).1.2.1 j) : Dealt) =
      (t.receivers.elim 0 fun c => N.dealt j + (sharing Fp c bad (0 : KeyingShare).1 u.1.1 j,
      sharing Fq c bad (modq (0 : Wide ℤ).1, fun l => ((0 : Wide ℤ).2 l : Fq)) u.1.2.1 j) : Dealt) + x.dealt bad t j := by
    have z : ((modq (0 : Wide ℤ).1, fun l => ((0 : Wide ℤ).2 l : Fq)) : Wide Fq) = 0 :=
      Prod.ext (funext fun _ => Int.cast_zero) (funext fun _ => Int.cast_zero)
    rw [z, Totals.dealt]
    cases t.receivers with
    | none => exact (add_zero _).symm
    | some c =>
      simp only [Option.elim, Extra.shift, Prod.fst_sub, Prod.snd_sub, sub_zero, add_assoc, Prod.mk_add_mk, Prod.fst_zero,
        ← sharing_eq]
  unfold deliver Fetched.raise
  by_cases e : j = t.lead bad
  · simp only [if_pos e, dealt, Fetched.mk.injEq, zero_add, and_true, true_and]
    refine ⟨by abel, by abel, ?_⟩
    have : (∑ i ∈ t.S.erase (t.lead bad), if bad i then N.pads i else (u.shift bad t mv).1.2.2 (.ofNat _ (rank t.S i))) =
        (∑ i ∈ t.S.erase (t.lead bad), if bad i then N.pads i else u.1.2.2 (.ofNat _ (rank t.S i))) -
          (0, ∑ i ∈ t.rest bad, mv i) := by
      have s : ((0, ∑ i ∈ t.rest bad, mv i) : Pads) = ∑ i ∈ t.rest bad, (0, mv i) :=
        Prod.ext (by simp only [Prod.fst_sum, sum_const_zero]) (by simp only [Prod.snd_sum])
      rw [s, Task.rest, sum_filter, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      by_cases b : bad i
      · simp only [if_pos b, if_neg (not_not.2 b), sub_zero]
      · rw [if_neg b, if_neg b, if_pos b, ← Task.moveAt_place (mv := mv) h (mem_filter.2 ⟨hi, b⟩)]; rfl
    rw [this]
    exact Prod.ext (by simp only [Prod.fst_sub, sub_zero]) (by simp only [Prod.snd_sub]; abel)
  · simp only [if_neg e, dealt, Fetched.mk.injEq, and_true, true_and]
    exact ⟨Prod.ext (sub_zero _) rfl, rfl⟩
/-- The draw of a session on totals `x`, as a draw on zero totals that is raised. -/
theorem draw_raise (h : #t.S ≤ 128) (N : Named) (x : Totals) :
    Extra.law.map (deliver bad t N x) =
      Extra.law.map fun u j => (deliver bad t N ⟨0, 0, 0, 0⟩ u j).raise bad t mv x j := by
  conv_lhs => rw [← Extra.law_shift (bad := bad) (t := t) (mv := mv), PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun u => funext (deliver_raise h N x u))

/-! ## The fields of a raised part -/
section Fields
variable (x : Totals) (j : ℕ) (f : Fetched)
@[simp] theorem raise_dealt : (f.raise bad t mv x j).dealt = f.dealt + x.dealt bad t j := by unfold Fetched.raise; split_ifs <;> rfl
@[simp] theorem raise_pub : (f.raise bad t mv x j).pub = f.pub := by unfold Fetched.raise; split_ifs <;> rfl
@[simp] theorem raise_noncePads : (f.raise bad t mv x j).pads.1 = f.pads.1 := by unfold Fetched.raise; split_ifs <;> rfl
theorem raise_keying : (f.raise bad t mv x j).keying = f.keying + if j = t.lead bad then x.keying else 0 := by
  unfold Fetched.raise; split_ifs; exacts [rfl, (add_zero _).symm]
theorem raise_batch : (f.raise bad t mv x j).batch = f.batch + if j = t.lead bad then x.batch else 0 := by
  unfold Fetched.raise; split_ifs; exacts [rfl, (add_zero _).symm]
theorem raise_wide : (f.raise bad t mv x j).wide = f.wide + if j = t.lead bad then x.wide else 0 := by
  unfold Fetched.raise; split_ifs; exacts [rfl, (add_zero _).symm]
theorem raise_dithers : (f.raise bad t mv x j).dithers = if j = t.lead bad then x.dithers else f.dithers := by
  unfold Fetched.raise; split_ifs <;> rfl
variable {j}
/-- The share of `s₁` of another honest party is the same on both sides, if its stored share moved by `v` with `mv j = L v`. -/
theorem ks_rest (h : #t.S ≤ 128) (hj : j ∈ t.rest bad) (L : Fq) (sq v : Vec 5 Fq) (e : mv j = L • v) :
    L • (sq + v) + (f.raise bad t mv x j).pads.2 = L • sq + f.pads.2 := by
  rw [Fetched.raise, if_neg (ne_of_mem_erase (mem_filter.1 hj).1), Task.moveAt_place h hj, e, smul_add]
  exact add_add_sub_cancel ..
/-- The share of `s₁` of `i₀` moves by the sum of all moves. -/
theorem ks_lead (hon : ∃ j ∈ t.S, ¬ bad j) (L : Fq) (sq v : Vec 5 Fq) (e : mv (t.lead bad) = L • v) :
    L • (sq + v) + (f.raise bad t mv x (t.lead bad)).pads.2 = L • sq + f.pads.2 + ∑ i ∈ t.S.filter (¬ bad ·), mv i := by
  have m : t.lead bad ∈ t.S.filter (¬ bad ·) := mem_filter.2 (Task.lead_mem hon)
  rw [Fetched.raise, if_pos rfl, ← add_sum_erase _ _ m, ← filter_erase, e, smul_add, Task.rest]; abel
/-- With the moves `L_j vanish(j) w`, it moves by `w`. -/
theorem ks_lead_vanish {c : Committee τ} (h : #c.parties ≤ 128) (few : #(c.parties.filter bad) < c.T) (hS : t.S ⊆ c.parties)
    (hT : c.T ≤ #t.S) (w sq : Vec 5 Fq) :
    let i := t.lead bad; let L := lagrange Fq c.parties t.S
    L i • (sq + vanish Fq c bad i • w) + (f.raise bad t (fun j => L j • vanish Fq c bad j • w) x i).pads.2 =
      L i • sq + f.pads.2 + w := by
  intro i L
  rw [ks_lead x f (exists_honest few hS hT) _ _ _ rfl, sum_lagrange_vanish_smul apart_Fq h few hS hT]
end Fields
/-- A sum over the honest parties of terms that move at `i₀` alone. -/
theorem sum_lead {V : Type} [AddCommMonoid V] (hon : ∃ j ∈ t.S, ¬ bad j) (v : V) :
    (∑ j ∈ t.S.filter (¬ bad ·), if j = t.lead bad then v else 0) = v := by
  rw [sum_ite_eq', if_pos (mem_filter.2 (Task.lead_mem hon))]
end Block
