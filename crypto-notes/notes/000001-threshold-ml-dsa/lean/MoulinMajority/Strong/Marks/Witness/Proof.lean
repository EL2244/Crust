import MoulinMajority.Strong.Marks.Witness.Statement
import MoulinMajority.Strong.Marks.Proof.Link
import MoulinMajority.Strong.Witness.Tells
/-! # The two runs, by marks -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong.Marks
open Classical Finset Moulin.Proof.Chain MoulinMajority.Witness MoulinMajority.Witness.More
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
variable {G : Setup}
def sg (z : Vec 5 Fq) : Sig := ⟨take 48 full, z, fun _ => false⟩
theorem ok (pk m) (z) (hz : z = 0 ∨ z = 1) : okAt (fun _ => full) pk m (sg z) := by
  unfold okAt sg; generalize take 48 full = c
  refine ⟨⟨?_, rfl⟩, by simp [KeyOnly.weight]⟩
  refine (Finset.sup_lt_iff (by decide)).2 fun i _ => ?_
  rcases hz with rfl | rfl
  · simp [centred]
  · show (ZMod.valMinAbs (1 : Fq)).natAbs < _; decide
theorem at_table (b no m l) (s : State G) {j key sh} (h : s.stored[no]? = some (j, key, sh)) :
    fixed table (wins b (no, m, l) s) = .pure (decide ((∀ σ ∈ l, okAt (fun _ => full) (key.pk 0) m σ) ∧
      Beats (Excused b s key.keyNo m (take 64 full) (picksAt table s (take 64 full))) l)) := by
  have e : ∀ y, fixed table (hash y) = .pure ((fun _ => full) y) := fun _ => rfl
  simp only [wins, h, Option.elim, fixed_bind, Up.fixed_call, PMF.pure_bind, fixed_mapM (fixed_accepts e _ _), fixed_mu e, fixed_picks,
    fixed_pure, List.forall_mem_map]
  rfl
/-- With a stored share, at the constant hash, two short responses under one mark win, whatever was released. -/
theorem two_win (b no m) (s : State G) {j key sh} (h : s.stored[no]? = some (j, key, sh)) :
    fixed table (wins b (no, m, [sg 0, sg 1]) s) = .pure true := by
  have n : sg 0 ≠ sg 1 := fun e => absurd (congrFun (congrArg Sig.z e) 0) (by show (0 : Fq) ≠ 1; decide)
  rw [at_table b no m _ s h, decide_eq_true]
  refine ⟨by simp [ok], by simp [n], .inr ⟨sg 0, by simp, sg 1, by simp, n, rfl⟩⟩
/-- One valid signature wins exactly when its mark is not excused. -/
theorem one_wins (b no m) (s : State G) {j key sh} (h : s.stored[no]? = some (j, key, sh)) :
    fixed table (wins b (no, m, [sg 0]) s) =
      .pure (decide (¬ Excused b s key.keyNo m (take 64 full) (picksAt table s (take 64 full)) (take 48 full))) := by
  rw [at_table b no m _ s h]; congr 2; simp [ok, Beats]; rfl
theorem pick_full (r A mu wt) : Up.Table.pick table r A mu wt = some ⟨least r A wt 0, take 48 full, 0⟩ := by
  have h (y) : table (.h y) = full := rfl
  unfold Up.Table.pick
  dsimp only
  simp only [h, ball_full]
  rw [first_zero, Option.map_some]
theorem excused_iff {key no V D₀} {z : Play (trio 1)} (hk : key.committee = 0) (h : After key no V D₀ z)
    (len : ∀ y ∈ z.2.1.sessions, ∃ ts, y.2.1 = waveDg D₀ ts y.2.2.1) (m mu ct) :
    Excused false z.2.1 key.keyNo m mu (picksAt table z.2.1 mu) ct ↔ (m = [] ∧ Accepts (tb key).row V 0) ∧ ct = take 48 full := by
  have c := h.count hk len m
  constructor
  · rintro ⟨y, hy, k, q, sg, a, τ, p, hp, e, -, -, r⟩
    refine ⟨by_contra fun n => ?_, ?_⟩
    · rw [if_neg n, releases, Set.encard_eq_zero] at c
      exact Set.eq_empty_iff_forall_notMem.1 c _ ⟨y, hy, k, q, sg, r⟩
    obtain ⟨x, -, hx⟩ := List.mem_map.1 hp
    rw [pick_full] at hx
    rw [← e, ← Option.some.inj (congrArg (·.2.2) hx)]
  · rintro ⟨⟨rfl, acc⟩, rfl⟩
    obtain ⟨y, hy, k, e, q, sg⟩ := h.begun
    obtain ⟨a, ha, n, t, sf, -, -, e₁, he₁, A, part, st⟩ := h.top
    exact ⟨y, hy, k, q, e ▸ sg, a, 0, _, List.mem_map.2 ⟨(a, A, part, 0), List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2 ⟨e₁, he₁, by
      rw [st]; exact List.mem_map.2 ⟨0, by simp, rfl⟩⟩⟩, by rw [pick_full]⟩, rfl, e ▸ t, e ▸ sf,
      (h.released hk (by rw [e]; rfl)).2 ⟨by rw [n], e, acc⟩⟩
theorem excusesOne : ExcusesOne := by
  obtain ⟨key, no, D₀, z, hk, h, len, second⟩ := Witness.More.both bits_high
  obtain ⟨j, v, hv⟩ := h.stored
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hv
  have one (mu ct) := (excused_iff hk h len [] mu ct).trans (and_iff_right ⟨rfl, passes key⟩)
  have zero (mu ct) : ¬ _ := fun e => nomatch ((excused_iff hk h len [0] mu ct).1 e).1.1
  refine ⟨_, _, z, n, j, key, v, [], [0], _, _, sg 0, sg 1, plain3, h.reached, hn, h.begun, second, rfl, fun mu l hl ct => ?_, ?_, two_win _ _ _ _ hn, ?_⟩
  · rw [fixed_picks, PMF.mem_support_pure_iff] at hl; subst hl; exact ⟨one mu ct, zero mu ct⟩
  · rw [one_wins _ _ _ _ hn, decide_eq_false (not_not.2 ((one ..).2 rfl))]
  · rw [one_wins _ _ _ _ hn, decide_eq_true (zero _ _)]
theorem excusesNone : ExcusesNone := by
  obtain ⟨key, no, D₀, z, hk, h, len, -⟩ := Witness.More.both (cb := fun _ => false) fun _ _ => rfl
  obtain ⟨j, v, hv⟩ := h.stored
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hv
  have zero (mu ct) : ¬ _ := fun e => fails key ((excused_iff hk h len [] mu ct).1 e).1.2
  refine ⟨_, _, z, n, j, key, v, [], _, sg 0, plain3, h.reached, hn, h.begun, h.sent, fun mu l hl ct => ?_, ?_⟩
  · rw [fixed_picks, PMF.mem_support_pure_iff] at hl; subst hl; exact zero mu ct
  · rw [one_wins _ _ _ _ hn, decide_eq_true (zero _ _)]
end MoulinMajority.Strong.Marks
