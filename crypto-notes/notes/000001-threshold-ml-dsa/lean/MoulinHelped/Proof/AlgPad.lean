import MoulinMajority.Proof.AlgVals
import MoulinHelped.Model.Steps
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset
open Moulin.Engine (nth)
variable {G : Setup}

def toArc (x : Vals) : Fin (2 ^ 21) → Twin := fun g => x g
theorem nth_toArc (x : Vals) (n : ℕ) : nth (toArc x) n = cut (2 ^ 21, 2 ^ 21) x n := by
  unfold nth toArc cut; split_ifs <;> ext <;> simp_all
theorem nth_add' {n : ℕ} (f g : Fin n → Twin) (i : ℕ) : nth (f + g) i = nth f i + nth g i := by
  unfold nth; split_ifs <;> simp
theorem nth_neg' {n : ℕ} (f : Fin n → Twin) (i : ℕ) : nth (-f) i = -nth f i := by
  unfold nth; split_ifs <;> simp
theorem nth_zero' {n : ℕ} (i : ℕ) : nth (0 : Fin n → Twin) i = 0 := by
  unfold nth; split_ifs <;> simp
theorem holds_add (S : SessionView G) (T D : Table G) (j k : Party G) : (S.holds (T + D) j).streams k = (S.holds T j).streams k +
    if (S.own j).1.named k = none ∧ k ∉ G.corrupt then (D j k, D k j) else 0 := by
  unfold SessionView.holds
  dsimp only
  rcases hn : (S.own j).1.named k with _ | y
  · by_cases hk : k ∈ G.corrupt <;> simp [hk]
  · simp

theorem toArc_add (x y : Vals) : toArc (x + y) = toArc x + toArc y := rfl
theorem toArc_smul (c : Twin) (x : Vals) : toArc (c • x) = c • toArc x := rfl
def moveArc (s : Finset (Party G)) (u : Use) (h : Party G) (v : Party G → Vals) (a b : Party G) : PairStreams := fun u' =>
  if u' = u then (if b = h ∧ a ∈ (s \ G.corrupt).erase h ∧ a < h then toArc (v a)
    else if a = h ∧ b ∈ (s \ G.corrupt).erase h ∧ h < b then -toArc (v b) else 0) else 0
def movePads (s : Finset (Party G)) (u : Use) (h : Party G) : (Party G → Vals) →ₗ[Twin] Table G where
  toFun v := moveArc s u h v
  map_add' v v' := by
    funext a b u'; simp only [moveArc, Pi.add_apply]
    split_ifs <;> simp [toArc_add, add_comm]
  map_smul' c v := by
    funext a b u'; simp only [moveArc, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [toArc_smul]
theorem movePads_apply (s : Finset (Party G)) (u : Use) (h : Party G) (v : Party G → Vals) (a b : Party G) :
    movePads s u h v a b = moveArc s u h v a b := rfl
theorem nth_add_fun {n : ℕ} (f g : Fin n → Twin) : nth (f + g) = nth f + nth g := funext (nth_add' f g)
theorem nth_neg_fun {n : ℕ} (f : Fin n → Twin) : nth (-f) = -nth f := funext (nth_neg' f)
theorem nth_zero_fun {n : ℕ} : nth (0 : Fin n → Twin) = 0 := funext nth_zero'
theorem nth_toArc_fun (x : Vals) : nth (toArc x) = cut (2 ^ 21, 2 ^ 21) x := funext (nth_toArc x)
section Move
variable {s : Finset (Party G)} {u : Use} {h : Party G} (v : Party G → Vals)
theorem moveArc_self (a b : Party G) : moveArc s u h v a b u = if b = h ∧ a ∈ (s \ G.corrupt).erase h ∧ a < h then toArc (v a)
    else if a = h ∧ b ∈ (s \ G.corrupt).erase h ∧ h < b then -toArc (v b) else 0 := if_pos rfl
theorem term_move (hh : h ∈ s \ G.corrupt) (S : SessionView G) (hS : S.Keyed s s) (T : Table G) {j : Party G} (hj : j ∈ s \ G.corrupt) {k : Party G} (hk : k ∈ s.erase j) :
    (if j < k then nth (((S.holds (T + movePads s u h v) j).streams k).1 u)
      else -nth (((S.holds (T + movePads s u h v) j).streams k).2 u)) =
    (if j < k then nth (((S.holds T j).streams k).1 u) else -nth (((S.holds T j).streams k).2 u)) +
      (if j < k then nth (moveArc s u h v j k u) else -nth (moveArc s u h v k j u)) := by
  obtain ⟨hkj, hks⟩ := mem_erase.1 hk
  rw [holds_add]
  by_cases hkC : k ∈ G.corrupt
  · have hhC := (mem_sdiff.1 hh).2
    have e1 : moveArc s u h v j k u = 0 := by
      rw [moveArc_self]
      split_ifs with a b
      · exact absurd (a.1 ▸ hkC) hhC
      · exact absurd hkC (mem_sdiff.1 (mem_of_mem_erase b.2.1)).2
      · rfl
    have e2 : moveArc s u h v k j u = 0 := by
      rw [moveArc_self]
      split_ifs with a b
      · exact absurd hkC (mem_sdiff.1 (mem_of_mem_erase a.2.1)).2
      · exact absurd (b.1 ▸ hkC) hhC
      · rfl
    simp [hkC, e1, e2, nth_zero_fun]
  · have hn := (hS j hj k (mem_sdiff.2 ⟨hks, hkC⟩) (Ne.symm hkj)).1
    simp only [hn, hkC, not_false_eq_true, and_self, if_true, Prod.fst_add, Prod.snd_add, Pi.add_apply, movePads_apply,
      nth_add_fun]
    split_ifs <;> abel
end Move
theorem movePads_out {s : Finset (Party G)} {u : Use} {h : Party G} (hh : h ∈ s \ G.corrupt) (v : Party G → Vals) {a : Party G} (ha : a ∉ s)
    (b : Party G) : movePads s u h v a b = 0 := by
  funext u'
  simp only [movePads_apply, moveArc]
  split_ifs with _ x y
  exacts [absurd (mem_sdiff.1 (mem_of_mem_erase x.2.1)).1 ha, absurd (y.1 ▸ (mem_sdiff.1 hh).1) ha, rfl, rfl]
theorem movePads_pad {s : Finset (Party G)} {u : Use} {h : Party G} (hh : h ∈ s \ G.corrupt) (S : SessionView G) (hS : S.Keyed s s) (T : Table G)
    (v : Party G → Vals) (j : Party G) (hj : j ∈ s \ G.corrupt) : padOver j s (S.holds (T + movePads s u h v) j).streams u =
      padOver j s (S.holds T j).streams u + cut (2 ^ 21, 2 ^ 21) (if j = h then -∑ i ∈ (s \ G.corrupt).erase h, v i else v j) := by
  have hjs := (mem_sdiff.1 hj).1
  simp only [padOver, if_pos hjs]
  rw [sum_congr rfl fun k hk => term_move v hh S hS T hj hk, sum_add_distrib]
  congr 1
  by_cases hjh : j = h
  · obtain rfl := hjh
    rw [if_pos rfl, ← cutL_apply, map_neg, map_sum]
    rw [show (s \ G.corrupt).erase j = (s.erase j).filter (· ∉ G.corrupt) from by ext; simp; tauto, sum_filter, ← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨hkj, hks⟩ := mem_erase.1 hk
    rw [moveArc_self, moveArc_self]
    rcases lt_or_gt_of_ne hkj with hlt | hlt
    · by_cases hkC : k ∈ G.corrupt <;>
        simp [hkj, hks, hkC, hlt, not_lt.2 hlt.le, nth_toArc_fun, nth_neg_fun, nth_zero_fun, cutL_apply]
    · by_cases hkC : k ∈ G.corrupt <;>
        simp [hkj, hks, hkC, hlt, not_lt.2 hlt.le, nth_toArc_fun, nth_neg_fun, nth_zero_fun, cutL_apply]
  · rw [if_neg hjh, sum_eq_single h]
    · rw [moveArc_self, moveArc_self]
      have hjm : j ∈ (s \ G.corrupt).erase h := mem_erase.2 ⟨hjh, hj⟩
      rcases lt_or_gt_of_ne hjh with hlt | hlt
      · simp [hjm, hlt, nth_toArc_fun]
      · simp [hjm, hlt, hjh, not_lt.2 hlt.le, nth_toArc_fun, nth_neg_fun]
    · intro k _ hkh
      rw [moveArc_self, moveArc_self]
      simp [hjh, hkh, nth_zero_fun]
    · intro hn; exact absurd (mem_erase.2 ⟨fun e => hjh e.symm, (mem_sdiff.1 hh).1⟩) hn
theorem padsMove : PadsMove := fun G s u h hh => ⟨movePads s u h, fun v i j u' hu => by
  simp only [movePads_apply, moveArc, if_neg hu], movePads_pad hh⟩
end MoulinHelped
