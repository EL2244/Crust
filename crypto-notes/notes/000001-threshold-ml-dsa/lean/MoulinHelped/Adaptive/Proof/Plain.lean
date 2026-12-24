import MoulinHelped.Adaptive.Proof.PatchTail
import MoulinHelped.Adaptive.Proof.PlainShape
import MoulinHelped.Adaptive.Proof.PlainSum
/-! # The patch of a key generation or of a plain batch -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {D : Finset (Party G)} {j h : Party G} {X : Scene G} {δ : Bool → Vals} (H : Due D j X) (hk : X.d.task.slots = 0)

include hk in
theorem mid_plain (T : Table G) : mid D j X.crew X.d X.κ h δ T = T + shift D j X.d δ := if_pos hk
include hk in
theorem side_plain (n : ℕ) : side X.d.task n = X.d.task.dealers.toFinset := if_pos (.inl hk)
include H in
theorem speech_says (T e i n) : speech D X.crew X.d T e i n = X.says i n (holds D X.crew X.d T e i) := by
  rw [Scene.says, H.plan.1]; rfl
theorem points_same {T T' : Table G} (s : ∀ b, SameAt (.point b) T T' ∧ SameAt (.deal b) T T') (e e' i) :
    X.P.points X.d.task i (holds D X.crew X.d T' e' i) = X.P.points X.d.task i (holds D X.crew X.d T e i) :=
  let := Bad.of D; funext fun b => (s b).1.points (s b).2 X.crew X.P X.d.task i
theorem vals_same {o o' : PartyState G} {i} (e : X.P.points X.d.task i o' = X.P.points X.d.task i o) :
    X.P.vals X.d.task i o' = X.P.vals X.d.task i o := by funext b n; simp only [Plan.vals, e]
theorem pad_mid (T e i s) (n : Fin 32) : padOver i s (holds D X.crew X.d (T + shift D j X.d δ) e i).streams (.opening n) =
    padOver i s (holds D X.crew X.d T e i).streams (.opening n) := letI := Bad.of D
  ((SameAt.refl _ T).add fun a b => shift_off X.d δ a b (by simp) (by simp)).pad X.crew i s
/-- The pads cancel in the gap between two sums. -/
theorem gap_eq {n len m : ℕ} {y : Course} (say : ∀ T e i, (speech D X.crew X.d T e i n).sum = let o := holds D X.crew X.d T e i
    o.padded X.d.task i n len (y.term X.P m (X.P.vals X.d.task i o))) (T e i) :
    gap D X.crew X.d T (T + shift D j X.d δ) e n i = cut (len, 0) (weightIn X.d.task.dealers.toFinset i • ofP
      (y.term X.P m (X.P.vals X.d.task i (view D X.crew T i)) - y.term X.P m (X.P.vals X.d.task i (view D X.crew (T + shift D j X.d δ) i)))) := by
  simp only [gap, say, PartyState.padded, pad_mid]
  funext k
  simp only [cut, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ofP, smul_eq_mul, Nat.not_lt_zero, if_false]
  refine Prod.ext ?_ (by simp)
  split_ifs
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_mul, mul_sub, add_sub_add_right_eq_sub]; rfl
  · simp
include H hk in
theorem base_plain : Base D j h δ X := by
  let := Bad.of D
  refine ⟨⟨cut (X.P.count X.d.task true) (δ true), fun T e i hi => ?_⟩, fun T T' e s n i _ => ?_⟩
  · have m := mem_sdiff.1 hi
    rw [Plan.cx_plain hk, Plan.cx_plain hk, mid_plain hk, ← H.plan.1]
    exact (shift_moves H hk T δ true m.2).2 ((dealer_mem_seats H.ok (List.mem_toFinset.1 (rounders_subset H.okD H.ok m.1)) true).2 (.inr H.plan.2))
  · obtain ⟨len, m, y, ψ, A, -, -, -, say⟩ := Scene.forms H.okD (H.plain hk) H.plan.2 n
    have g := gap_eq (D := D) (j := j) (δ := δ) (n := n) (len := len) (m := m) (y := y) fun T e i => by rw [speech_says H, say]
    rw [mid_plain hk, mid_plain hk, g, g, X.vals_congr s, X.vals_congr (T := T + shift D j X.d δ) (T' := T' + shift D j X.d δ) fun b =>
      ⟨fun a c => by simp only [Pi.add_apply, (s b).1 a c], fun a c => by simp only [Pi.add_apply, (s b).2 a c]⟩]
variable {y : Moved G} {ω ω' : Coins G} (L : Tail D j h δ y ω ω' X)
include H hk L in
theorem bent_plain : Bent D X ω ω' := fun b => by
  let := Bad.of D
  obtain ⟨c, c0, cD, e⟩ := bend H (cut (X.P.count X.d.task b) (δ b))
  refine ⟨c, ?_⟩
  simp only [hk, if_true]
  refine ⟨cD, fun s hs => ?_, fun i hi hD => ?_⟩
  · obtain rfl : s = 0 := by omega
    exact c0
  have ho := Scene.seats_honest H.plan.2 hi (by rwa [corrupt_of])
  rw [Scene.points, Scene.points, Scene.points_eq ho, Scene.points_eq ho, (L.deal b).1.points (L.deal b).2, mid_plain hk, e]
  exact (shift_moves H hk ω.T δ b hD).2 hi
variable (solves : Solves D j X.crew X.d X.κ y.total δ)
include H hk L solves in
theorem out_plain : ∀ i ∈ X.d.task.holders \ D, X.κ.out i (holds D X.crew X.d ω'.T ω'.dith i) = X.κ.out i (holds D X.crew X.d ω.T ω.dith i) +
    (zeroOn D X.d.task.committee i - zeroOn (insert j D) X.d.task.committee i) • y.total := fun i hi => by
  let := Bad.of D
  obtain ⟨z, hz⟩ := shapes G X H.okD (H.plain hk) H.plan.2
  have m := mem_sdiff.1 hi
  have p := points_same (D := D) (X := X) L.deal ω.dith ω'.dith i
  rw [mid_plain hk] at p
  rw [← (solves i (mem_sdiff.2 ⟨X.d.task.holders_subset m.1, m.2⟩) ω.T ω.dith).2.2 m.1]
  funext x k
  simp only [hz.out, vals_same p, p]
include H hk L solves in
theorem speech_plain (hs : letI := Bad.of D; X.Sound (ω.T, ω.dith)) :
    ∀ i ∈ X.d.task.parties \ D, ∀ n, speech D X.crew X.d ω'.T ω'.dith i n = speech D X.crew X.d ω.T ω.dith i n := fun i hi n => by
  let := Bad.of D
  obtain ⟨len, m, z, ψ, A, cap, far, four, say⟩ := Scene.forms H.okD (H.plain hk) H.plan.2 n
  have sum (T e i) : (speech D X.crew X.d T e i n).sum = let o := holds D X.crew X.d T e i
      o.padded X.d.task i n len (z.term X.P m (X.P.vals X.d.task i o)) := by rw [speech_says H, say]
  have g := gap_eq (j := j) (δ := δ) sum
  have p := points_same (D := D) (X := X) L.deal ω.dith ω'.dith i
  rw [mid_plain hk] at p
  obtain ⟨s1, s2, -⟩ := solves i hi ω.T ω.dith
  replace s1 := s1 n
  simp only [speech_says H, say] at s1
  simp only [speech_says H, say, Message.mk.injEq, and_true]
  refine ⟨?_, ?_, by rw [p, s1], ?_, ?_⟩
  · by_cases hn : n < 32
    swap
    · rw [far (by omega), Shape.padded_zero, Shape.padded_zero]
    by_cases hD : i ∈ X.d.task.dealers.toFinset
    swap
    · simp only [PartyState.padded, weightIn, padOver, if_neg hD, zero_smul]
    have e := L.sums ⟨n, hn⟩ (by
      simp only [side_plain hk, mid_plain hk, g]
      funext k
      have := terms_kept H hk hs δ z m k
      simp only [Finset.sum_apply, cut, Nat.not_lt_zero, if_false, Pi.smul_apply, ofP, Pi.sub_apply, smul_eq_mul, Prod.fst_mul, mul_sub]
      refine Prod.ext ?_ (by simp [Prod.snd_sum])
      simp only [Prod.fst_sum]
      split_ifs
      · rw [sum_sub_distrib, this, sub_self]; rfl
      · simp) i (by rw [side_plain hk]; exact mem_sdiff.2 ⟨hD, (mem_sdiff.1 hi).2⟩)
    simp only [side_plain hk, mid_plain hk, g, pad_mid] at e
    have f : Fin.ofNat 32 n = ⟨n, hn⟩ := Fin.ext (Nat.mod_eq_of_lt hn)
    simp only [PartyState.padded, vals_same p, f, e]
    funext k
    simp only [cut, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ofP, smul_eq_mul, Nat.not_lt_zero, if_false]
    refine Prod.ext ?_ rfl
    dsimp only
    split_ifs with a b
    · simp only [Prod.fst_add, Prod.fst_mul, mul_sub]
      have v (T) : X.P.vals X.d.task i (holds D X.crew X.d T ω.dith i) = X.P.vals X.d.task i (view D X.crew T i) := rfl
      rw [v, v]; ring
    · omega
    · rfl
  · split_ifs with a b
    · rw [H.plan.1]; exact L.round i hi
    · obtain rfl := four b
      simp only [speech_says H, say, if_neg a, if_pos b] at s2
      rw [← s2]
      simp only [Plan.audit, Plan.cx_plain hk, p]
    · rfl
  · split_ifs
    · funext b
      refine ((L.deal b).1.entry (L.deal b).2 X.crew X.P X.d.task i).trans ?_
      rw [mid_plain hk]
      exact (shift_moves H hk ω.T δ b (mem_sdiff.1 hi).2).1
    · rfl
  · split_ifs
    · funext c
      simp only [Plan.audit]
      split_ifs with a
      · rw [L.seeds i c a.2]
      · rfl
    · rfl

theorem worksPlain : WorksPlain := fun G D j X y H hk hδ => by
  obtain ⟨h, hh⟩ := H.lead
  have solves := hδ
  obtain ⟨bij, all⟩ := tail H hh (base_plain (δ := delta X.d y.total) H hk) y
  rw [show coins D j X.crew X.d X.κ y = patched D j X.crew X.d X.κ h (delta X.d y.total) y from
    funext fun ω => coins_eq y ω hh]
  refine ⟨bij, fun ω => ?_⟩
  obtain ⟨law, L⟩ := all ω
  exact ⟨law, bent_plain H hk L, fun hs => L.kept (speech_plain H hk L solves hs) (out_plain H hk L solves)⟩
end MoulinHelped.Adaptive.Patch
