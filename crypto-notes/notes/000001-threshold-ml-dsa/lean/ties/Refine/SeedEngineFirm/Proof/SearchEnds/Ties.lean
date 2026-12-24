import Refine.SeedEngineFirm.Proof.SearchEnds.Desk
import Refine.SeedEngineFirm.Proof.SearchEnds.Start
import Refine.SeedEngineFirm.Proof.HonestSearch.Pads
import Refine.SeedEngineFirm.Proof.Dispute.Ties
/-! # Step 5 -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Ends
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A n : ℕ} {log : ℕ → ℕ → Bytes} {W : Walk R}
variable {y : List Bytes}

theorem pads_cancel {U : ℕ} {π : ℕ → ℕ → R} (same : ∀ a ∈ members U, ∀ b ∈ members U, a < b → π a b = π b a) (own : ∀ a, π a a = 0) :
    ∑ a ∈ members U, ∑ b ∈ members U, (if a < b then 1 else -1) * π a b = 0 := by
  rw [sum_congr rfl fun a ha => sum_congr rfl (g := fun b => (if a < b then π a b else 0) - if b < a then π b a else 0) fun b hb => by
    rcases lt_trichotomy a b with c | rfl | c
    · simp [c, c.not_gt]
    · simp [own]
    · simp [c, c.not_gt, same b hb a ha c]]
  simp only [sum_sub_distrib]
  rw [sum_comm (f := fun a b => if b < a then π b a else 0), sub_self]
theorem sum_holders {U m : ℕ} (hU : U < 2 ^ m) (f : ℕ → R) (hm : m ≤ 32) : ∑ a ∈ range m, (if U.testBit a then f a else 0) = ∑ a ∈ members U, f a := by
  rw [← sum_filter]
  exact sum_congr (Subset.antisymm (fun a m => mem_members.2 ⟨by have := mem_range.1 (mem_filter.1 m).1; omega, (mem_filter.1 m).2⟩)
    fun a m => mem_filter.2 ⟨mem_range.2 (lt_of_member hU m), (mem_members.1 m).2⟩) fun _ _ => rfl
/-- The messages at a sum place give its reply, and the weighted points of μ give its value. -/
theorem sum_sent (h : Setting C I v len log A) (hF : C.whole = .F) {a : Summed × ℕ} (m : a.1 ∈ summed v.P) {μ : List R} (fit : Fits C v μ) :
    ∑ j ∈ members (step v.P a.1.place.val).senders.val, (((carrier v.P a.1.place.val).bind fun u => vectorOf log v.P a.1.place.val u j).elim 0 (weigh C v a) +
      C.weight v.P.terms (step v.P a.1.place.val).senders.val j 0 * fn v.P μ j) = valueAt C v μ 0 + weigh C v a (Check.shownAt v.P v.x a.1.place.val) := by
  obtain ⟨E⟩ := h.tame
  obtain ⟨-, lt, kind, -, mu, -⟩ := h.facts.sums.2 _ m
  have st := h.framed.steps _ lt
  have pad {i} (hi : i < (step v.P a.1.place.val).count.val) : Padded v.P a.1.place.val i := ⟨lt, hi, .inr (.inr kind)⟩
  obtain ⟨c, hc⟩ := carrier_there h.facts (pad st.2.1)
  have ring : (step v.P a.1.place.val).ring = .Residue := by have := st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; simp only [kind] at this; exact this.1
  have cls : classOf (step v.P a.1.place.val).ring = C.cls := by rw [ring, Dead.cls, hF]; rfl
  have pk : (step v.P a.1.place.val).packed = none := Option.eq_none_iff_forall_not_mem.2 fun u e => by
    simpa [kind] using (st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u e).2.2.2.2.2
  rw [sum_add_distrib, add_comm, interp h.alg h.staffed (fun j => Honest.Round.sender_mem h.framed lt) (fits_on h.alg h.staffed fit 0) (h.ordered.sums _ m),
    sum_congr rfl fun j hj => by rw [hc, Option.bind_some, message_eq h (pad st.2.1) hc hj, Option.elim_some]]
  simp only [weigh]
  rw [sum_comm]
  refine congrArg _ (sum_congr rfl fun i hi => ?_)
  have := (desk_plain h (pad (mu.2.2 ▸ mem_range.1 hi)) hc E cls pk).1
  rw [E.shift _ (h.ring (h.facts.rings _ lt) cls).symm, ring] at this
  simp only [one_mul] at this
  rw [this, mul_sum]

theorem good_ties (h : Setting C I v len log A) (inv : Inv C v n W) {gap} (hw : W.wait = .ties gap) :
    Good C v n (onTiesOf C v W log gap y) := by
  simp only [Inv, hw] at inv
  obtain ⟨rfl, -, g, lg, no⟩ := inv
  unfold onTiesOf
  extract_lets all names' parts k sums weigh constants others said c pads
  refine good_names fun ok => ?_
  have rc : ByRank v.P c := by simp [ByRank, c, said, all, listed_length]
  have n32 := h.framed.n_le
  have oth (a b) : a ∈ all ∧ b ∈ others a ↔ C.whole = .F ∧ a ∈ all ∧ b ∈ all ∧ b ≠ a ∧ shared v.P (2 ^ a + 2 ^ b) ≠ [] := by
    rw [show others a = _ from others_eq v.P a]; exact others_mem
  split
  · next a e =>
    refine good_tie h g (List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some e)) ((List.length_map _).trans (byRank_column rc _)) fun fit => ?_
    have := fits_map h.alg h.staffed ((List.length_map _).trans (byRank_column rc _)) fit 1 (-if a.2 < parts.length then constants.getD a.2 0 else 0)
    simp only [List.map_map, Function.comp_def, one_mul, add_neg_cancel_right, List.map_id'] at this
    simpa [this] using List.find?_some e
  next e =>
  have fit {i} (hi : i < k) : Fits C v (column c i) := by
    simpa using List.find?_eq_none.1 e (names'[i], i) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))
  split
  · next a e =>
    obtain ⟨lt, ne⟩ : a.1 < a.2 ∧ pads a.1 a.2 ≠ pads a.2 a.1 := by simpa using List.find?_some e
    have both : (a.1 ∈ all ∧ a.2 ∈ others a.1) ∧ a.2 ∈ all ∧ a.1 ∈ others a.2 := by
      by_contra c
      rw [oth, oth, add_comm (2 ^ a.2)] at c
      refine ne ?_
      simp only [pads, oth, add_comm (2 ^ a.2)]
      rw [if_neg (by tauto), if_neg (by tauto)]
    obtain ⟨hF, m1, m2, -, sh⟩ := (oth ..).1 both.1
    have l1 := lt_of_member h.all_lt (mem_iff.1 m1)
    have l2 := lt_of_member h.all_lt (mem_iff.1 m2)
    simp only [pads, if_pos both.1, if_pos both.2] at ne ⊢
    refine good_put (by positivity) ?_ (by omega) (inv_pair rfl rfl ⟨hF, rfl, ?_, fun e => ne (congrArg some e), List.length_pos_iff.2 sh, le_rfl, 5, ?_, by omega⟩)
    · rw [← or_two_pow_pair lt.ne]
      exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right one_lt_two l1) (Nat.pow_lt_pow_right one_lt_two l2)
    · show (SeedEngine.members (2 ^ a.1 + 2 ^ a.2)).card = 2
      rw [← or_two_pow_pair lt.ne, pair_members (by omega) (by omega), card_pair lt.ne]
    · show (shared v.P (2 ^ a.1 + 2 ^ a.2)).length - 0 ≤ _
      rw [shared_length, Nat.sub_zero]
      exact (sum_lanes h.facts (sharedPlaces_eq .. ▸ List.filter_sublist)).le.trans (by rw [cap_eq]; norm_num)
  next e =>
  refine good_names fun own => (no ?_).elim
  have claim (j) (hj : j ∈ members (preparers v.P)) (s) (hs : s < v.P.terms.slots.val) : fn v.P (gap.getD s []) j =
      ((parts.zipIdx.filter (·.1.2 = s)).map fun a => fn v.P (column c a.2) j + constants.getD a.2 0).sum - if s = 0 then
        (sums.map fun a => fn v.P (column c (parts.length + a.2)) j + constants.getD (parts.length + a.2) 0).sum else 0 := by
    obtain ⟨x, ex, e⟩ := not_not.1 (ok _ (rank_lt hj))
    have lt : rank v.P j < said.length := by simpa [said] using (rank_facts hj).1
    rw [getElem!_pos said _ lt] at ex
    simp only [fn_column, cell, show c.getD (rank v.P j) [] = x by simp [c, List.getD_eq_getElem?_getD, lt, show _ = some x from ex]]
    exact e s (lg ▸ hs)
  have len : k = parts.length + sums.length := by simp only [k, names', tieSums, sums, parts]; split <;> simp
  have mem {a} (m : a ∈ sums) : C.whole = .F ∧ a.1 ∈ summed v.P ∧ a.2 < sums.length ∧ constants.getD (parts.length + a.2) 0 =
      weigh a (Check.shownAt v.P v.x a.1.place.val) := by
    by_cases hF : C.whole = .F
    swap; · simp [sums, hF] at m
    have es : sums = (summed v.P).zipIdx := if_pos hF
    obtain ⟨lt, ea⟩ := List.mem_zipIdx' (es ▸ m)
    refine ⟨hF, List.fst_mem_of_mem_zipIdx (es ▸ m), by simpa [es] using lt, ?_⟩
    simp only [constants]
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_map, Nat.add_sub_cancel_left, es, List.getD_eq_getElem _ _ (by simpa using lt)]
    simp [← ea]
  have part {a} (m : a ∈ parts.zipIdx) : a.2 < k ∧ a.1.1 < v.P.terms.n.val ∧ a.1.2 < v.P.terms.slots.val :=
    ⟨by have := (List.mem_zipIdx' m).1; omega, gaps_within (List.fst_mem_of_mem_zipIdx m)⟩
  refine ⟨fun s => ((parts.zipIdx.filter (·.1.2 = s)).map fun a => valueAt C v (column c a.2) a.1.2 + constants.getD a.2 0).sum - if s = 0 then
    (sums.map fun a => valueAt C v (column c (parts.length + a.2)) 0 + constants.getD (parts.length + a.2) 0).sum else 0, fun s hs => ?_, ?_⟩
  · refine Batch.OnCurve.congr (.sub (.list_sum _ fun a m => ?_) ?_) (fun j hj => (claim j hj s hs).symm) rfl
    · obtain ⟨m, e⟩ := List.mem_filter.1 m
      exact of_decide_eq_true e ▸ (fits_on h.alg h.staffed (fit (part m).1) _).add (.const ..)
    · split
      · subst s
        exact .list_sum _ fun a m => (fits_on h.alg h.staffed (fit (by have := (mem m).2.2.1; omega)) _).add (.const ..)
      · exact .zero ..
  rw [← listed_length, listed_full (by omega), List.length_range] at own
  have total := sum_eq_zero fun a (ha : a ∈ range v.P.terms.n.val) => not_not.1 (own a (mem_range.1 ha))
  rw [sum_add_distrib, sum_sub_distrib, sum_slots _ (fun a : (ℕ × ℕ) × ℕ => a.1.1) _ fun a m => (part m).2.1] at total
  rw [sum_sub_distrib, sum_slots _ (fun a : (ℕ × ℕ) × ℕ => a.1.2) _ fun a m => (part m).2.2, sum_ite_eq', if_pos (mem_range.2 (by
    have := h.staffed.2.2.1; omega))]
  have none (a) (c : ¬ (preparers v.P).testBit a) (b) : pads a b = none := if_neg fun k => c (mem_listed.1 k.1).2
  have zero : ∑ a ∈ range v.P.terms.n.val, (all.map fun b => (if a < b then 1 else -1) * (pads a b).getD 0).sum = 0 := by
    rw [sum_congr rfl (g := fun a => if (preparers v.P).testBit a then ∑ b ∈ members (preparers v.P), (if a < b then 1 else -1) * (pads a b).getD 0 else 0)
      fun a _ => by split; exacts [Wide.sum_listed .., by simp [none a ‹_›]], sum_holders h.all_lt _ (by omega)]
    refine pads_cancel (fun a ha b hb lt => ?_) fun a => by simp [pads, oth]
    have := List.find?_eq_none.1 e (a, b) (List.mem_product.2 ⟨mem_iff.2 ha, mem_iff.2 hb⟩)
    simp only [lt, true_and, decide_eq_true_eq, not_not] at this
    rw [this]
  rw [zero, add_zero] at total
  refine (congrArg _ ?_).trans total
  conv_rhs => simp only [sum_filter_ite]
  rw [sum_list]
  refine congrArg _ (List.map_congr_left fun a m => ?_)
  obtain ⟨hF, ms, lt, ec⟩ := mem m
  have lp := (h.facts.sums.2 _ ms).2.1
  rw [ec]
  refine (sum_sent h hF ms (fit (i := parts.length + a.2) (by omega))).symm.trans ?_
  rw [← sum_holders (Honest.Round.senders_lt h.framed lp) _ (by omega)]
  refine sum_congr rfl fun j hj => ?_
  simp only [fn_column, decide_eq_true_eq]
  exact if_congr ⟨fun c => ⟨mem_listed.2 ⟨by have := mem_range.1 hj; omega, h.framed.sender_prepares lp c⟩, c⟩, (·.2)⟩ rfl rfl

end Refine.SeedEngineFirm.Dispute.Ends
