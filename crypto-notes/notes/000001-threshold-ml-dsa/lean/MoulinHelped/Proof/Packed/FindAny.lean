import MoulinHelped.Proof.Findings.Plan
import MoulinHelped.Proof.Packed.FindPlan
open MoulinMajority MoulinMajority.Check MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Find
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} (t : Task G)

def dealSent (j : Party G) : Outgoing G (PartyState G) := if t.slots = 0 then { body := fun o => { deal := fun b => t.plan.entry t j o b } }
  else { body := fun o => { deal := fun b => entry t j o b, toCoordinator := toldCovers t j o } }
def totalsOf (o : Party G → PartyState G) : Dealt := if t.slots = 0 then totals t o else values t (pointsOf t o)
def BadOf (d : Dealt) : Prop := if t.slots = 0 then Bad t d else Unlucky t d
def Few : Prop := t.Ok → t.slots ≤ 63 → t.slots * roots t ≤ 2125260
def Blind (D : Table G) : Prop := ∀ S : SessionView G, S.Keyed t.parties t.parties → ∀ T, ∀ j ∈ t.parties \ G.corrupt,
  (dealSent t j).body (S.holds (T + D) j) = (dealSent t j).body (S.holds T j)
def SameDeal (o o' : PartyState G) : Prop := o'.streams = o.streams ∧ t.receives 1 0 o'.received = t.receives 1 0 o.received
variable {t}

theorem member_first (t : Task G) (i : Party G) : ∃ K, t.plan.party t i = .send {} K ∧ ∀ r l, ∃ K', K r l = .send (dealSent t i) K' := by
  refine ⟨_, rfl, fun r l => ?_⟩
  unfold dealSent
  by_cases h : t.slots = 0
  · simp only [h, ne_eq, not_true, if_false, if_true]; exact ⟨_, rfl⟩
  · simp only [h, ne_eq, not_false_eq_true, if_false, if_true]; exact ⟨_, rfl⟩

theorem place_two (t : Task G) (b : Bool) : place t b 2 = 0 ∧ place t b 3 = (count t b).1 := by
  cases b <;> simp [place, gives, Finset.sum_range_succ]
theorem hands_one (h : t.slots ≠ 0) (old new : Bool → Party G → Vals) (b : Bool) (j : Party G) {x : ℕ} (hx : x < (count t b).1) :
    t.receives 1 old new b j x = new b j x := by
  simp [Task.receives, h, (place_two t b).1, (place_two t b).2, hx]
theorem hands_hands (old new : Bool → Party G → Vals) : t.receives 1 0 (t.receives 1 old new) = t.receives 1 0 new := by
  by_cases h : t.slots = 0
  · simp [Task.hands_plain h]
  · funext b j x
    simp only [Task.receives, h, if_false, (place_two t b).1, Nat.reduceAdd, Nat.zero_le, true_and, Nat.sub_zero]
    split_ifs <;> rfl
theorem hands_later {n : ℕ} (hn : 2 ≤ n) (old new : Bool → Party G → Vals) : t.receives 1 0 (t.receives n old new) = t.receives 1 0 old := by
  by_cases h : t.slots = 0
  · simp [Task.hands_plain h, show n ≠ 1 by omega]
  · funext b j x
    have le : place t b 3 ≤ place t b (n + 1) := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    simp only [Task.receives, h, if_false, (place_two t b).1, Nat.reduceAdd, Nat.zero_le, true_and, Nat.sub_zero]
    split_ifs with a c
    · omega
    · rfl
    · rfl

theorem SameDeal.points (h : t.slots ≠ 0) {o o' : PartyState G} (e : SameDeal t o o') (j : Party G) (b : Bool) {x : ℕ}
    (hx : x < (count t b).1) : Packed.points t j o' b x = Packed.points t j o b x := by
  have e2 : o'.received b j x = o.received b j x := by
    have := congrFun (congrFun (congrFun e.2 b) j) x
    rwa [hands_one h _ _ b j hx, hands_one h _ _ b j hx] at this
  have poly : Packed.poly t j o' b = Packed.poly t j o b := by funext y; unfold Packed.poly; rw [e.1]
  unfold Packed.points
  split_ifs
  · simp only [cut, Pi.add_apply, e2, poly, e.1]
  · rfl

theorem core_mem {b : Bool} {j : Party G} (hj : j ∈ core t b) : j ∈ dealtTo t b ∧ j ∈ t.parties \ G.corrupt := by
  have := List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))
  refine ⟨this.1, mem_sdiff.2 ⟨?_, by simpa using this.2⟩⟩
  have m := (Finset.mem_sort _).1 this.1
  cases b
  · exact m
  · exact t.holders_subset m
theorem core_plain (hn : t.receivers = ∅) {b : Bool} {j : Party G} (hj : j ∈ t.core b) : j ∈ t.dealtTo b ∧ j ∈ t.parties \ G.corrupt := by
  have := List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))
  refine ⟨this.1, mem_sdiff.2 ⟨?_, by simpa using this.2⟩⟩
  have m := this.1
  cases b
  · simp only [Task.dealtTo, Bool.false_eq_true, if_false, Task.dealers] at m
    split at m
    · exact (Finset.mem_sort _).1 m
    · exact t.holders_subset ((Finset.mem_sort _).1 (List.mem_of_mem_take m))
  · simpa [Task.dealtTo, hn] using m

theorem start_le (t : Task G) : roots t ≤ start t 11 := by
  have : zeroed t 3 ≤ start t 11 := Finset.single_le_sum (f := zeroed t) (fun _ _ => Nat.zero_le _) (by simp)
  simpa [zeroed] using this
theorem values_congr (h : t.slots ≠ 0) {o o' : Party G → PartyState G} (e : ∀ j ∈ t.parties \ G.corrupt, SameDeal t (o j) (o' j)) (b : Bool) {n : ℕ}
    (hn : (if b then n else n / t.slots) < (count t b).1) :
    values t (pointsOf t o') b n = values t (pointsOf t o) b n := by
  cases b
  all_goals
    simp only [values, MoulinMajority.through, Bool.false_eq_true, if_false, if_true, Finset.sum_apply, Pi.smul_apply, pointsOf] at hn ⊢
    exact congrArg Prod.fst (Finset.sum_congr rfl fun j hj => by rw [(e j (core_mem hj).2).points h j _ hn])
theorem badOf_congr (hn : t.receivers = ∅) {o o' : Party G → PartyState G} (e : ∀ j ∈ t.parties \ G.corrupt, SameDeal t (o j) (o' j))
    (hb : BadOf t (totalsOf t o)) : BadOf t (totalsOf t o') := by
  by_cases h : t.slots = 0
  · have : totals t o' = totals t o := by
      funext b n
      simp only [totals, MoulinMajority.through, Finset.sum_apply, Pi.smul_apply]
      refine congrArg Prod.fst (Finset.sum_congr rfl fun j hj => ?_)
      have e' := e j (core_plain hn hj).2
      have e2 := e'.2
      simp only [Task.hands_plain h, if_true] at e2
      simp only [Plan.points, PartyState.curve, e'.1, e2]
    simpa only [BadOf, totalsOf, h, if_true, this] using hb
  · simp only [BadOf, totalsOf, h, if_false] at hb ⊢
    have ch (n : ℕ) (lt : n ≤ 24) : Packed.ch t (values t (pointsOf t o')) true n = Packed.ch t (values t (pointsOf t o)) true n :=
      congrArg (fun f : Fin 8 → Moulin.Fp => ofCoords f) (funext fun c : Fin 8 => values_congr h e true
        (n := top t true + n + c) (by have := c.2; simp only [count, top, if_true]; omega))
    rcases hb with ⟨g, hg, s, hs, z⟩ | hb | ⟨x, hx, hb⟩
    · refine .inl ⟨g, hg, s, hs, (values_congr h e false ?_).trans z⟩
      have := start_le t
      simp only [Bool.false_eq_true, if_false, count]
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs]; omega
    · exact .inr (.inl ((ch 8 (by omega)).trans hb))
    · exact .inr (.inr ⟨x, hx, (ch 24 le_rfl).trans hb⟩)

theorem few_of {S : Finset (Party G)} {key : KeyInfo} {K w most : ℕ} {T : Finset ℕ} (hm : 2 ≤ most) :
    Few (.batch S key ⟨K, ceilDiv 256 (ceilDiv 256 most), w, T⟩ : Task G) := by
  intro ht hk
  have hK : K ≤ 32 := ht.2.2.2.2.1
  have table : ∀ c < 129, ceilDiv 256 c ≤ 63 →
      ceilDiv 256 c * (22 * (11 * ceilDiv 256 (ceilDiv 256 c) * 32) + 764 * ceilDiv 32 (ceilDiv 256 c)) ≤ 2125260 := by decide +kernel
  have hc : ceilDiv 256 most < 129 := by
    unfold ceilDiv; rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  refine le_trans (Nat.mul_le_mul_left _ ?_) (table _ hc hk)
  show 22 * (11 * ceilDiv 256 (ceilDiv 256 (ceilDiv 256 most)) * K) + 764 * ceilDiv K (ceilDiv 256 (ceilDiv 256 most)) ≤ _
  have : ceilDiv K (ceilDiv 256 (ceilDiv 256 most)) ≤ ceilDiv 32 (ceilDiv 256 (ceilDiv 256 most)) := Nat.div_le_div_right (by omega)
  gcongr
theorem few_plain (h : t.slots = 0) : Few t := fun _ _ => by simp [h]
end MoulinHelped.Find
