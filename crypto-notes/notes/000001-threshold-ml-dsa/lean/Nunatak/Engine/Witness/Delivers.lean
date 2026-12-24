import Nunatak.Engine.Proof.Delivers.Top
import Nunatak.Engine.Witness.Check
import Mathlib.FieldTheory.Finite.GaloisField
/-! # Witnesses for delivery and its control

A field of `2^256` elements with its nodes exists (`field_exists`). The largest plan is well formed (`largest_ok`). A second batch
that names a nonce of the first as its only nonce is delivered (`second_names_old`). One flipped bit is a difference on the plan
(`flip_onPlan`). The degrees in the bound of the check sum to 108 for one nonce and one attempt, and to 260 for 64 of each
(`degrees`). Over a field of `2^256` elements, with one corrupt dealer and one schedule, `E₂` takes `E₁`'s first body with
probability 1 if the dealer flips no bit, and with probability below `2^-247` if it flips one (`control`). -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-- A field for the checks with `2^256` elements. -/
theorem field_exists : ∃ F : Field₂, Fintype.card F.E = 2 ^ 256 := by
  letI : Fintype (GaloisField 2 256) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField 2 256) = 2 ^ 256 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 256 (by norm_num)
  have hle : Fintype.card (Option (Fin (2 ^ 16))) ≤ Fintype.card (GaloisField 2 256) := by
    rw [Fintype.card_option, Fintype.card_fin, hc]; norm_num
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
  exact ⟨⟨GaloisField 2 256, fun i => f (some i), fun i j e => Option.some.inj (f.injective e),
    ⟨f none, fun i e => Option.some_ne_none i (f.injective e).symm⟩⟩, hc⟩

/-- The plan with 64 fresh nonces and one attempt on each is well formed. -/
theorem largest_ok (roles : Roles) : (⟨roles, 64, [], List.range 64⟩ : Plan).Ok := by
  simp [Plan.Ok, Plan.nonces]

/-- A first plan with one fresh nonce, and later plans that name the first batch's nonce alone. -/
def again (roles : Roles) : List (Request × Sid) → Plan
  | [] => ⟨roles, 1, [], [0]⟩
  | b :: _ => if 0 < b.1.plan.fresh then ⟨b.1.plan.roles, 0, [(b.2, 0)], [0]⟩ else ⟨roles, 1, [], [0]⟩
theorem again_follows (roles : Roles) : Follows (again roles) := by
  rintro (_ | ⟨b, l⟩)
  · simp [again, Plan.Ok, Plan.nonces]
  · by_cases h : 0 < b.1.plan.fresh
    · simp only [again, if_pos h]
      refine ⟨by simp [Plan.Ok, Plan.nonces], fun x hx => ?_⟩
      obtain rfl := List.mem_singleton.1 hx
      exact ⟨b, List.mem_cons_self, rfl, rfl, h⟩
    · simp [again, if_neg h, Plan.Ok, Plan.nonces]
/-- Two batches in turn, the second with no fresh nonce and one attempt on the first batch's nonce: if their names differ,
both join signing, which then holds two attempts with true records. -/
theorem second_names_old [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (Fpr : PairKey → Sid → Seed F M)
    (key : Party → PairKey) (p : Party) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (roles : Roles) :
    Leaves (fun r => (r.1.1.map (·.2)).Nodup → ∃ rq₀ sd₀ rq₁ sd₁, r.1 = ([(rq₀, sd₀), (rq₁, sd₁)], true) ∧
        rq₀.plan = ⟨roles, 1, [], [0]⟩ ∧ rq₁.plan = ⟨roles, 0, [(sd₀, 0)], [0]⟩ ∧ r.2.1.settled = [sd₀, sd₁] ∧
        r.2.2.attempts.length = 2 ∧ TrueRecords a.2 piece r.2.2)
      (play W ⟨p, false⟩ a s piece Fpr key (inTurn (again roles) 2 []) (RState.init F M) ⟨[], [], [], []⟩) := by
  refine leaves_mono (deliversInTurn_holds W F M Fpr key p a s piece (again roles) 2 (again_follows roles)) ?_
  rintro ⟨⟨l, ok⟩, z, st⟩ h hn
  obtain ⟨rfl, h2, h3, h4, h5, h6⟩ := h hn
  obtain ⟨⟨rq₀, sd₀⟩, ⟨rq₁, sd₁⟩, rfl⟩ := List.length_eq_two.1 h2
  have e0 : rq₀.plan = ⟨roles, 1, [], [0]⟩ := h3 0 (by simp)
  have e1 : rq₁.plan = again roles [(rq₀, sd₀)] := h3 1 (by simp)
  simp only [again, e0, zero_lt_one, if_true] at e1
  exact ⟨rq₀, sd₀, rq₁, sd₁, rfl, e0, e1, h4, by simpa [e0, e1] using h5, h6⟩

/-- The difference that flips the dealt bit at slot `l` of coordinate `i` of item `k` of a side. -/
def flip (side : Side) (k : Fin cap) (i : Fin side.coords) (l : Nunatak.Adder.Slot side.n) :
    (s : Side) → Halves s := Pi.single side (Pi.single k (Pi.single i (Pi.single l 1)))
/-- One flipped bit, at a dealt slot of an item of the plan, is a difference on the plan other than zero. -/
theorem flip_onPlan (plan : Plan) (side : Side) (k : Fin cap) (i : Fin side.coords) (l : Nunatak.Adder.Slot side.n)
    (hk : k.val < plan.items side) (hl : Nunatak.Adder.Dealt side.shape l) :
    OnPlan plan (flip side k i l) ∧ flip side k i l ≠ 0 := by
  refine ⟨fun s k' i' l' h => ?_, fun h => ?_⟩
  · unfold flip at h
    by_cases e1 : s = side
    swap
    · rw [Pi.single_eq_of_ne e1] at h; exact absurd rfl h
    subst e1
    rw [Pi.single_eq_same] at h
    by_cases e2 : k' = k
    swap
    · rw [Pi.single_eq_of_ne e2] at h; exact absurd rfl h
    subst e2
    rw [Pi.single_eq_same] at h
    by_cases e3 : i' = i
    swap
    · rw [Pi.single_eq_of_ne e3] at h; exact absurd rfl h
    subst e3
    rw [Pi.single_eq_same] at h
    by_cases e4 : l' = l
    swap
    · rw [Pi.single_eq_of_ne e4] at h; exact absurd rfl h
    subst e4
    exact ⟨hk, hl⟩
  · have := congrFun (congrFun (congrFun (congrFun h side) k) i) l
    simp [flip] at this

/-- A lane of the dealer's proof has 11,744 slots for one nonce and one attempt, and 751,616 for 64 of each. The degrees of its
levels sum to 108 and to 260. -/
theorem degrees (rq : Request) :
    (rq.plan.fresh = 1 → rq.plan.attempts.length = 1 → ∑ k ∈ range 5, Check.deg (planShape rq).sum k = 108) ∧
    (rq.plan.fresh = 64 → rq.plan.attempts.length = 64 → ∑ k ∈ range 5, Check.deg (planShape rq).sum k = 260) := by
  rw [show planShape rq = _ from Facts.lanes.1 rq _ _ (Facts.sizes.1 (fun _ _ _ => ⟨fun _ => 0, fun _ => 0, 0⟩) 0 0 0 0).1,
    Facts.laneShape_sum, Facts.dealerShape_sums.1, Facts.dealerShape_sums.2]
  have least (e m L : ℕ) (h : 1 ≤ L ∧ m ≤ L ^ (e + 1) ∧ (L - 1) ^ (e + 1) < m) := Check.least_eq e m L h.1 h.2.1 (.inr h.2.2)
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩ <;> rw [h1, h2]
  · exact Check.deg_sum _ _ _ _ _ (Check.plan_of 11744 11744 1068 98 10 11 11 10 10 rfl (least _ _ _ (by norm_num)) rfl
      (least _ _ _ (by norm_num)) rfl (least _ _ _ (by norm_num)) rfl (least _ _ _ (by norm_num)))
  · exact Check.deg_sum _ _ _ _ _ (Check.plan_of 751616 751616 25054 836 29 30 30 29 29 rfl (least _ _ _ (by norm_num)) rfl
      (least _ _ _ (by norm_num)) rfl (least _ _ _ (by norm_num)) rfl (least _ _ _ (by norm_num)))

/-- For each well-formed plan, over `2^256` elements, the bound of the check on the dealer's proof is below `2^-247`. -/
theorem bound_plan {F : Field₂} (hF : Fintype.card F.E = 2 ^ 256) {rq : Request} (ok : rq.plan.Ok) :
    Check.soundBound F.E (planShape rq).sum < 2⁻¹ ^ 247 := by
  have h1 : (planShape rq).sum ≤ Facts.maxSlots := by
    rw [show planShape rq = _ from Facts.lanes.1 rq _ _ (Facts.sizes.1 (fun _ _ _ => ⟨fun _ => 0, fun _ => 0, 0⟩) 0 0 0 0).1]
    exact (Facts.sizes.2.1 _ _ ok.1 ok.2.2.1).1
  have h2 := (Facts.sizes.2.2.1 _ h1).1
  have w1 := h2 1 (by decide)
  have w2 := h2 2 (by decide)
  have w3 := h2 3 (by decide)
  have w4 := h2 4 (by decide)
  refine Check.bound_lt hF _ ?_
  simp only [sum_range_succ, sum_range_zero, Check.deg]
  norm_num
  omega

/-- **The control.** Take a field of `2^256` elements, a first batch on a well-formed plan, and a corrupt dealer that follows
Algorithm 6 on its dealt bits. The event is that `E₂` does not fail at `E₁`'s first body. It has probability 1 if the dealer
flips no bit, and probability below `2^-247` if it flips the carry `k₁` of the first coordinate of the first attempt. -/
theorem control [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (hF : Fintype.card F.E = 2 ^ 256) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (plan : Plan) (ok : plan.Ok) (old : plan.old = []) :
    let W : World := .plain H expandA
    let chance (δ : (side : Side) → Halves side) := W.Pr ((fun r => ¬ ∃ r₀ r₁ : Run F M, r.2.1.runs = [r₀, r₁] ∧
        r₁.st.failed = true ∧ r₁.st.theirs = [] ∧ r.2.1.settled = [] ∧ r.2.2 = ⟨[], [], [], []⟩) <$>
      play W ⟨plan.roles 0, true⟩ a s piece Fpr key (schedule (ownDealer (dealerAdding δ a.2 piece Fpr key)) plan 0)
        (RState.init F M) ⟨[], [], [], []⟩)
    chance 0 = 1 ∧ chance (flip .commit 0 ⟨0, by decide⟩ (.carry ⟨1, by decide⟩)) < 2⁻¹ ^ 247 := by
  intro W chance
  constructor
  · refine pr_of_leaves W.env (leaves_mono (zeroDelivers_holds.2 W F M Fpr key a s piece plan (RState.init F M)
      ⟨[], [], [], []⟩ ok (by simp [old])) ?_)
    rintro r ⟨rq, sd, b, -, -, h⟩ ⟨r₀, r₁, -, -, -, h4, -⟩
    have := (h (unused_init sd)).2.settled
    rw [h4] at this
    exact absurd this (by simp)
  · obtain ⟨h1, h2⟩ := flip_onPlan plan .commit 0 ⟨0, by decide⟩ (.carry ⟨1, by decide⟩)
      (List.length_pos_iff.2 ok.2.2.2.1) (show 0 < 1 from zero_lt_one)
    refine (falseBitRefused_holds H expandA F M Fpr key a s piece plan _ ok old h1 h2).trans_lt ?_
    have := (ENNReal.toReal_lt_toReal (bound_plan hF (rq := ⟨plan, 0, 0⟩) ok).ne_top (by simp)).2
      (bound_plan hF (rq := ⟨plan, 0, 0⟩) ok)
    simpa using this
end Nunatak.Engine.Delivery
