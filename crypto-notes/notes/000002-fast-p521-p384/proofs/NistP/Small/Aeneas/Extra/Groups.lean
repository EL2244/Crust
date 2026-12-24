import NistP.Small.Aeneas.Extra.BatchApi
import NistP.Small.Aeneas.Glue.Base
/-! # check_claims, from one group and one claim -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase Finset
variable {C : Curve} {L : Usize} {e : curve.public.Extra L}

def numbersOf (random : List (Std.Array U8 16#usize)) (i : ℕ) : ℕ := ((random[i]?).map fun z => beNat (bl z.val)).getD 0
/-- What group returns -/
def Groups (C : Curve) (e : curve.public.Extra L) : Prop := ∀ p (room : Slice U64) (claims : Slice (curve.public.Claim L)) (random : Slice (Std.Array U8 16#usize)), 33792 ≤ room.length → claims.length ≤ 83 → random.length = claims.length →
  curve.public.Extra.group e p room claims random ⦃ y => y.2.2.length = room.length ∧ (y.1 = .Same → Weighted C claims.val (numbersOf random.val)) ∧ (y.1 = .Different → ∃ a ∈ claims.val, ¬ True' C a) ⦄
def Singles (C : Curve) (e : curve.public.Extra L) : Prop := ∀ w c, curve.public.Extra.check_claim e w c ⦃ y => y.1 = .Ok () ↔ True' C c ⦄

omit [Routines] in
open Classical in
theorem outcome_eq (a b) : curve.public.Outcome.Insts.CoreCmpPartialEqOutcome.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [curve.public.Outcome.Insts.CoreCmpPartialEqOutcome.eq, curve.public.Outcome.read_discriminant]

omit [Routines] in
theorem weighted_of {l : List (curve.public.Claim L)} (h : ∀ a ∈ l, True' C a) (ρ) : Weighted C l ρ := by
  choose A R a r s t q using fun i : Fin l.length => h l[i] (List.getElem_mem _)
  refine ⟨fun i => if h : i < l.length then A ⟨i, h⟩ else 0, fun i => if h : i < l.length then R ⟨i, h⟩ else 0, fun i hi => by simpa only [dif_pos hi] using ⟨a ⟨i, hi⟩, r ⟨i, hi⟩, s ⟨i, hi⟩, t ⟨i, hi⟩⟩, sum_eq_zero fun i _ => ?_⟩
  simp only [dif_pos i.2, Fin.eta, q i, add_sub_cancel_right, sub_self, zsmul_zero]

omit [Routines] in
theorem one_by_one_spec (s : Singles C e) : ∀ (n : ℕ) w (claims : Slice (curve.public.Claim L)), claims.length = n → 0 < n →
    curve.public.Extra.one_by_one e w claims ⦃ y => y.1 = .Ok () ↔ ∀ a ∈ claims.val, True' C a ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro w claims l pos
  unfold curve.public.Extra.one_by_one
  dsimp only
  split <;> rename_i c
  · have : claims.val.length = 1 := by scalar_tac
    obtain ⟨a, ea⟩ := List.length_eq_one_iff.1 this
    step as ⟨b, hb⟩
    simpa [ea, hb] using s w b
  have ne : n ≠ 1 := by scalar_tac
  step as ⟨h, hh⟩; step as ⟨u, hu, lu⟩
  have e2 : h.val = n / 2 := by scalar_tac
  refine spec_bind (ih (n / 2) (by omega) w u (by scalar_tac) (by omega)) fun ⟨r, w1⟩ hr => ?_
  have split : (∀ a ∈ claims.val, True' C a) ↔ (∀ a ∈ u.val, True' C a) ∧ ∀ a ∈ claims.val.drop (n / 2), True' C a := by
    rw [← List.forall_mem_append, show u.val = claims.val.take (n / 2) by simp [hu, e2, List.slice], List.take_append_drop]
  cases r with
  | Err _ => simpa [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, split] using fun a => absurd (hr.2 a) nofun
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
    step as ⟨h', hh'⟩; step as ⟨v, hv⟩
    have e3 : v.val = claims.val.drop (n / 2) := by rw [hv]; congr 1; scalar_tac
    exact spec_mono (ih (n - n / 2) (by omega) w1 v (by simp [Slice.length, e3]; scalar_tac) (by omega)) fun y hy => by rw [hy, split, e3]; exact (and_iff_right (hr.1 rfl)).symm

omit [Routines] in
theorem groupAt_facts {n j : ℕ} (pos : 0 < n) (hj : j < (n + 82) / 83) : groupAt n j < groupAt n (j + 1) ∧ groupAt n (j + 1) ≤ groupAt n j + 83 ∧ groupAt n (j + 1) ≤ n := by
  simp only [groupAt]
  generalize hg : (n + 82) / 83 = g at *
  have g0 : 0 < g := by omega
  have d := Nat.div_add_mod n g
  have m := Nat.mod_lt n g0
  have q1 : 1 ≤ n / g := Nat.div_pos (by omega) g0
  have q2 : n / g ≤ 83 ∧ (n / g = 83 → n % g = 0) := by
    have : n ≤ g * 83 := by omega
    refine ⟨Nat.div_le_of_le_mul this, fun e => by rw [e] at d; omega⟩
  have := Nat.mul_le_mul_left (n / g) (show j + 1 ≤ g by omega)
  rw [Nat.mul_comm g] at d
  rw [Nat.mul_succ] at this ⊢
  omega

omit [Routines] in
theorem group_at_spec (n j : Usize) (pos : 0 < n.val) (hj : j.val ≤ (n.val + 82) / 83) : curve.public.group_at n j ⦃ r => r.val = groupAt n.val j.val ⦄ := by
  have le : groupAt n.val j.val ≤ n.val := by
    rcases j.val.eq_zero_or_pos with z | p
    · simp [groupAt, z]
    · simpa only [Nat.sub_add_cancel p] using (groupAt_facts pos (j := j.val - 1) (by omega)).2.2
  unfold curve.public.group_at curve.public.GROUP
  simp only [groupAt] at le ⊢
  step as ⟨g, hg⟩
  have e : g.val = (n.val + 82) / 83 := by scalar_tac
  rw [← e] at le ⊢
  have := Nat.mod_lt n.val (show 0 < g.val by omega)
  step as ⟨q, hq⟩; step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩
  simp only [Std.lift, bind_tc_ok, uncurry_apply_pair]
  have : (core.num.Usize.saturating_sub j c).val = j.val - c.val := by
    show (BitVec.ofNat _ _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.hBounds; simp at this ⊢; omega)]; simp
  generalize core.num.Usize.saturating_sub j c = d at this
  step as ⟨f, hf⟩
  simp [*]

omit [Routines] in
theorem groups_spec (g : Groups C e) (s : Singles C e) {claims : Slice (curve.public.Claim L)} {random : Slice (Std.Array U8 16#usize)} (lr : random.length = claims.length) (pos : 0 < claims.length) :
    ∀ (n : ℕ) w (room : Slice U64) (a b : Usize), 33792 ≤ room.length → a.val + n = b.val → 0 < n → b.val ≤ (claims.length + 82) / 83 →
      curve.public.Extra.groups e w room claims random (Array.make 2#usize [a, b]) ⦃ y => y.2.2.length = room.length ∧ ((∀ x ∈ claims.val, True' C x) → y.1 = .Ok ()) ∧
        (y.1 = .Ok () → ∀ j, a.val ≤ j → j < b.val → Weighted C (group claims.val j) (numbersOf (group random.val j))) ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro w room a b lroom ab np hb
  unfold curve.public.Extra.groups
  step as ⟨a', ha⟩; step as ⟨b', hb'⟩
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ] at ha hb'
  subst a' b'
  step as ⟨d, hd⟩
  split <;> rename_i c
  · step as ⟨h, hh⟩; step as ⟨m, hm⟩
    refine spec_bind (ih (n / 2) (by scalar_tac) w room a m lroom (by scalar_tac) (by scalar_tac) (by scalar_tac)) fun ⟨r, w1, room1⟩ ⟨l1, t1, o1⟩ => ?_
    cases r with
    | Err _ => simpa [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using ⟨l1, by simpa using t1⟩
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
      step as ⟨h', hh'⟩; step as ⟨m', hm'⟩
      obtain rfl : m = m' := by scalar_tac
      exact spec_mono (ih (n - n / 2) (by scalar_tac) w1 room1 m b (l1 ▸ lroom) (by scalar_tac) (by scalar_tac) hb) fun y ⟨l2, t2, o2⟩ =>
        ⟨l2.trans l1, t2, fun ok j h1 h2 => if c : j < m.val then o1 rfl j h1 c else o2 ok j (by omega) h2⟩
  have eb : b.val = a.val + 1 := by scalar_tac
  obtain ⟨f1, f2, f3⟩ := groupAt_facts pos (j := a.val) (by omega)
  refine spec_bind (group_at_spec _ a pos (by simp only [Slice.len_val]; omega)) fun x hx => spec_bind (group_at_spec _ b pos hb) fun z hz => ?_
  simp only [Slice.len_val, eb] at hx hz
  step as ⟨u, hu, lu⟩; step as ⟨v, hv, lv⟩
  have eu : u.val = group claims.val a.val := by simp [hu, group, List.slice, hx, hz, List.drop_take]
  have ev : v.val = group random.val a.val := by simp [hv, group, List.slice, hx, hz, List.drop_take, show random.val.length = claims.val.length from lr]
  have sub : ∀ y ∈ u.val, y ∈ claims.val := fun y hy => List.mem_of_mem_take (List.mem_of_mem_drop (eu ▸ hy))
  refine spec_bind (g w.p room u v lroom (by scalar_tac) (by scalar_tac)) fun ⟨o, p, room1⟩ ⟨l1, same, diff⟩ => ?_
  have sole (j) (h1 : a.val ≤ j) (h2 : j < b.val) : j = a.val := by omega
  cases o <;> simp only [outcome_eq, bind_tc_ok, uncurry_apply_pair, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true]
  · step as ⟨r, hr⟩
    exact ⟨l1, fun _ => by simp [hr], fun _ j h1 h2 => sole j h1 h2 ▸ eu ▸ ev ▸ same rfl⟩
  · step as ⟨r, hr⟩
    obtain ⟨y, hy, bad⟩ := diff rfl
    exact ⟨l1, fun all => absurd (all y (sub y hy)) bad, fun ok => by simp [hr] at ok⟩
  · refine spec_bind (one_by_one_spec s _ _ u rfl (by scalar_tac)) fun ⟨r, w1⟩ hr => (spec_ok _).2 ⟨l1, fun all => hr.2 fun y hy => all y (sub y hy), fun ok j h1 h2 => ?_⟩
    exact sole j h1 h2 ▸ eu ▸ weighted_of (hr.1 ok) _

omit [Routines] in
theorem check_claims_of (g : Groups C e) (s : Singles C e) (w room claims random) : curve.public.Extra.check_claims e w room claims random ⦃ y => Checked C room claims.val random.val y.1 ⦄ := by
  have R : curve.public.ROOM_WORDS ⦃ r => r.val = 33792 ⦄ := by unfold curve.public.ROOM_WORDS curve.public.GROUP curve.public.ENTRIES; step*
  unfold curve.public.Extra.check_claims Checked
  step as ⟨n, hn⟩; step as ⟨r, hr⟩
  by_cases c1 : 33792 ≤ room.length; swap
  · simp [hr, hn, c1, show ¬ 33792 ≤ room.val.length from c1, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  rw [hr, if_pos (by scalar_tac)]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
  step as ⟨r1, hr1⟩
  by_cases c2 : random.length = claims.length; swap
  · rw [hr1, if_neg (by scalar_tac)]
    simp [show ¬ random.val.length = claims.val.length from c2, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  rw [hr1, if_pos (by scalar_tac)]
  simp only [bind_tc_ok, uncurry_apply_pair, if_pos (show 33792 ≤ room.length ∧ random.val.length = claims.val.length from ⟨c1, c2⟩), core.slice.Slice.is_empty]
  split <;> rename_i z
  · have : claims.val.length = 0 := by simpa using z
    simp [this]
  have pos : 0 < claims.length := by simpa [Nat.pos_iff_ne_zero] using z
  refine spec_bind (div_ceil_spec _ _ (by unfold curve.public.GROUP; decide)) fun k hk => ?_
  have ek : k.val = (claims.length + 82) / 83 := by unfold curve.public.GROUP at hk; scalar_tac
  exact spec_mono (groups_spec g s c2 pos k.val w room 0#usize k c1 (by simp) (by omega) ek.le) fun y ⟨_, a, b⟩ => ⟨a, fun ok j hj => b ok j (Nat.zero_le _) (ek ▸ hj)⟩

omit [Routines] in
/-- STATUS: if a claim of a group is not true, at most one in 2^128 of all choices of the random numbers meets the equation. -/
theorem weighted_rare {l : List (curve.public.Claim L)} (bad : ∃ a ∈ l, ¬ True' C a) :
    Vartime.share (fun r : Fin l.length → Fin (2 ^ 128) => Weighted C l fun i => if h : i < l.length then r ⟨i, h⟩ else 0) ≤ 1 / 2 ^ 128 := by
  classical
  by_cases f : ∃ ρ, Weighted C l ρ
  · obtain ⟨_, A, R, f, -⟩ := f
    obtain ⟨a, ha, bad⟩ := bad
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    refine le_of_eq_of_le (congrArg _ (funext fun r => propext ?_)) (weightAt_sound («D» := fun i : Fin l.length => (beNat (strings l[i] 4) : C.S) • C.G - (beNat (strings l[i] 5) : C.S) • A i - R i) (j := ⟨j, hj⟩)
      (fun z => bad ⟨_, _, (f j hj).1, (f j hj).2.1, (f j hj).2.2.1, (f j hj).2.2.2, by rw [sub_sub, sub_eq_zero, add_comm] at z; exact z⟩) (fun _ => 0) fun _ => 2 * stripOf C.bits)
    refine ⟨fun ⟨A', R', f', s⟩ => Eq.trans (sum_congr rfl fun i _ => ?_) s, fun s => ⟨A, R, f, Eq.trans (sum_congr rfl fun i _ => by simp only [dif_pos i.2]) s⟩⟩
    simp only [dif_pos i.2]; rw [(f' i i.2).1.2.2.point_eq (f i i.2).1.2.2, (f' i i.2).2.1.2.2.point_eq (f i i.2).2.1.2.2]
  · rw [Vartime.share, filter_eq_empty_iff.2 fun r _ w => f ⟨_, w⟩]; simp

end NistP.Small.Aeneas
