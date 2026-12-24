import MoulinHelped.Adaptive.Proof.PatchBijPads
/-! # The patch of the streams is injective

The uses of streams are read in order: points, pads of deals, pads of openings, and the two fields of the pads of the rounding. -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch.Bij
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {D : Finset (Party G)} {j h : Party G} {δ : Bool → Vals} {e : Party G → Fin 64 → Pair} {T T' : Table G}

section
variable {S : SessionView G} {d : Transcript G} {κ : PrepResult G} {u : Use}
theorem third_off (hu : ∀ n, u ≠ .opening n) : SameAt u (mid D j S d κ h δ T) (third D j S d κ h δ T e) := fun a b => by
  let := Bad.of D
  simp only [third, Pi.add_apply, Finset.sum_apply]
  rw [sum_eq_zero fun n _ => move_off _ a b (hu n), add_zero]
theorem fourth_off (hu : u ≠ .rounding) : SameAt u (third D j S d κ h δ T e) (fourth D j S d κ h δ T e) := fun a b => by
  let := Bad.of D
  simp only [fourth, Pi.add_apply, move_off _ a b hu, add_zero]
theorem fifth_off (hu : u ≠ .rounding) : SameAt u (third D j S d κ h δ T e) (fifth D j S d κ h δ T e) := fun a b => by
  let := Bad.of D
  simp only [fifth, Pi.add_apply, move_off _ a b hu, add_zero, fourth_off hu a b]
theorem third_round : SameAt .rounding T (third D j S d κ h δ T e) := fun a b =>
  (third_off (by simp) a b).trans (mid_off S d κ δ T _ (by simp) (by simp) a b)
theorem mid_point (a b : Party G) (c : Bool) : mid D j S d κ h δ T a b (.point c) = T a b (.point c) + shift D j d δ a b (.point c) := by
  let := Bad.of D
  unfold mid
  split_ifs <;> simp only [Pi.add_apply, veil_off d _ _ a b (show Use.point c ≠ .deal false by simp), add_zero]
theorem mid_step (hp : ∀ c, SameAt (.point c) T T') : mid D j S d κ h δ T' = mid D j S d κ h δ T + (T' - T) := by
  let := Bad.of D
  have v : Scene.veilMove ⟨d, d.task.plan, S.own, h, κ⟩ T' (T' + shift D j d δ) = Scene.veilMove ⟨d, d.task.plan, S.own, h, κ⟩ T (T + shift D j d δ) := by
    have hq (c) : SameAt (.point c) (T + shift D j d δ) (T' + shift D j d δ) := fun a b => by simp only [Pi.add_apply, hp c a b]
    funext x; simp only [Scene.veilMove, Scene.on_congr _ hp, Scene.on_congr _ hq]
  unfold mid
  simp only [v]
  split_ifs <;> (funext a b u n; simp only [Pi.add_apply, Pi.sub_apply]; ring)
theorem deals_back (E : ∀ c, SameAt (.point c) (mid D j S d κ h δ T) (mid D j S d κ h δ T') ∧
    SameAt (.deal c) (mid D j S d κ h δ T) (mid D j S d κ h δ T')) (c : Bool) : SameAt (.point c) T T' ∧ SameAt (.deal c) T T' := by
  have hp (c) : SameAt (.point c) T T' := fun a b => by
    have := (E c).1 a b
    rwa [mid_point, mid_point, add_left_inj] at this
  refine ⟨hp c, fun a b => ?_⟩
  have := (E c).2 a b
  rw [mid_step hp] at this
  simpa only [Pi.add_apply, Pi.sub_apply, add_eq_left, sub_eq_zero] using this
end

variable {X : Scene G}
theorem origin_bij (H : Due D j X) (n : ℕ) : Bijective (origin D j X.d n) ∧
    ∀ i, origin D j X.d n i ∈ X.d.task.rounders \ D ↔ i ∈ X.d.task.rounders \ D := by
  unfold origin
  split_ifs
  exacts [⟨source_bij H, source_mem H⟩, ⟨bijective_id, fun _ => Iff.rfl⟩]
/-- The part mod P of the pads of the rounding follows from that of the moved streams. -/
theorem pads_back (H : Due D j X) (hh : (X.d.task.holders \ insert j D).min = h)
    (deal : ∀ c, SameAt (.point c) T T' ∧ SameAt (.deal c) T T')
    (deal₃ : ∀ c, SameAt (.point c) (third D j X.crew X.d X.κ h δ T e) (third D j X.crew X.d X.κ h δ T' e) ∧
      SameAt (.deal c) (third D j X.crew X.d X.κ h δ T e) (third D j X.crew X.d X.κ h δ T' e))
    (E : ∀ a b n, (fourth D j X.crew X.d X.κ h δ T' e a b .rounding n).1 = (fourth D j X.crew X.d X.κ h δ T e a b .rounding n).1)
    {n : ℕ} (hn : n < 2816 * X.d.task.candidates) {i : Party G} (hi : i ∈ X.d.task.rounders \ D) :
    (padOver i X.d.task.rounders (holds D X.crew X.d T' e i).streams .rounding n).1 =
      (padOver i X.d.task.rounders (holds D X.crew X.d T e i).streams .rounding n).1 := by
  let := Bad.of D
  have cap := cands_le H.ok
  have key : X.crew.Keyed X.d.task.rounders X.d.task.rounders := H.keyed.mono rounders_old rounders_old
  have hR := (H.lead_mem hh).2.1
  obtain ⟨bij, mem⟩ := origin_bij H n
  let p (T : Table G) (k : Party G) := (padOver k X.d.task.rounders (X.crew.holds T k).streams .rounding n).1
  let w (T : Table G) (k : Party G) := (X.d.task.plan.weightedMask X.d.task k (X.crew.holds T k) n).1
  have four (T : Table G) (k) (hk : k ∈ X.d.task.rounders \ D) (ne : k ≠ h) : p (fourth D j X.crew X.d X.κ h δ T e) k =
      w T (origin D j X.d n k) + p T (origin D j X.d n k) - w (third D j X.crew X.d X.κ h δ T e) k := by
    have m := move_pad (u := .rounding) (h := h) (by rwa [corrupt_of]) key (third D j X.crew X.d X.κ h δ T e) (fun i => cut (2816 * X.d.task.candidates, 0)
      (ofP fun n => X.d.task.plan.additiveShare X.d.task (origin D j X.d n i) (holds D X.crew X.d T e (origin D j X.d n i)) n -
        X.d.task.plan.additiveShare X.d.task i (holds D X.crew X.d (third D j X.crew X.d X.κ h δ T e) e i) n)) (j := k) (by rwa [corrupt_of]) ne
    refine (congrArg (fun v : Vals => (v n).1) m).trans ?_
    simp only [Pi.add_apply, Prod.fst_add, cut, ofP, if_pos hn, if_pos (show n < 2 ^ 21 by omega)]
    show p _ k + ((w T _ + p T _) - (w _ k + p _ k)) = _
    ring
  have some (k) (hk : k ∈ X.d.task.rounders \ D) (ne : k ≠ h) : p T' (origin D j X.d n k) = p T (origin D j X.d n k) := by
    have a := four T k hk ne; have b := four T' k hk ne
    have c : p (fourth D j X.crew X.d X.κ h δ T' e) k = p (fourth D j X.crew X.d X.κ h δ T e) k := pad_part (AddMonoidHom.fst _ _) E _ _ _ _
    have w1 : w T' (origin D j X.d n k) = w T (origin D j X.d n k) := by simp only [w, mask_congr deal]
    have w3 : w (third D j X.crew X.d X.κ h δ T' e) k = w (third D j X.crew X.d X.κ h δ T e) k := by simp only [w, mask_congr deal₃]
    linear_combination c + a - b - w1 + w3
  have tot : ∑ k ∈ X.d.task.rounders \ D, p T' (origin D j X.d n k) = ∑ k ∈ X.d.task.rounders \ D, p T (origin D j X.d n k) := by
    have s := congrArg (fun v : Vals => (v n).1) (pads_sum key T T' .rounding)
    simp only [Finset.sum_apply, Prod.fst_sum, corrupt_of] at s
    rw [sum_bijective _ bij (fun i => (mem i).symm) fun _ _ => rfl, sum_bijective (g := p T) _ bij (fun i => (mem i).symm) fun _ _ => rfl]
    exact s
  obtain ⟨k, rfl⟩ := bij.2 i
  by_cases ne : k = h
  · subst ne
    rw [← add_sum_erase _ _ hR, ← add_sum_erase _ _ hR, sum_congr rfl fun k hk => some k (mem_of_mem_erase hk) (ne_of_mem_erase hk),
      add_left_inj] at tot
    exact tot
  · exact some k ((mem k).1 hi) ne
/-- The rounding message reads the part mod q of the pads as a summand. -/
theorem message_step {U U' : Table G} (deal : ∀ c, SameAt (.point c) U U' ∧ SameAt (.deal c) U U')
    (E : ∀ a b n, (U' a b .rounding n).1 = (U a b .rounding n).1) {i : Party G} (hi : i ∈ X.d.task.rounders) (n : ℕ) :
    X.d.task.plan.roundingMessage X.d.task i (holds D X.crew X.d U' e i) n = X.d.task.plan.roundingMessage X.d.task i (holds D X.crew X.d U e i) n +
      cut (0, 2816 * X.d.task.candidates) (padOver i X.d.task.rounders (holds D X.crew X.d U' e i).streams .rounding -
        padOver i X.d.task.rounders (holds D X.crew X.d U e i).streams .rounding) n := by
  let := Bad.of D
  have w : X.d.task.plan.weightedMask X.d.task i (holds D X.crew X.d U' e i) = X.d.task.plan.weightedMask X.d.task i (holds D X.crew X.d U e i) :=
    mask_congr deal X.crew _ _ i
  have s : X.d.task.plan.additiveShare X.d.task i (holds D X.crew X.d U' e i) = X.d.task.plan.additiveShare X.d.task i (holds D X.crew X.d U e i) := by
    funext n
    simp only [Plan.additiveShare, w, Prod.fst_add, add_right_inj]
    exact pad_part (AddMonoidHom.fst _ _) E _ _ _ _
  have r : X.d.task.plan.roundedShare X.d.task i (holds D X.crew X.d U' e i) = X.d.task.plan.roundedShare X.d.task i (holds D X.crew X.d U e i) := by
    funext c; simp only [Plan.roundedShare, s]; rfl
  simp only [Plan.roundingMessage, if_pos hi, w, r, cut, Nat.not_lt_zero, if_false, Pi.add_apply, Pi.sub_apply, Prod.mk_add_mk, add_zero,
    Prod.snd_add, Prod.snd_sub, Prod.mk.injEq, true_and]
  split_ifs <;> ring
theorem fifth_inj (H : Due D j X) (hh : (X.d.task.holders \ insert j D).min = h) (B : Base D j h δ X) (e : Party G → Fin 64 → Pair) :
    Injective fun T => fifth D j X.crew X.d X.κ h δ T e := fun T T' E => by
  let := Bad.of D
  replace E (a b u) : fifth D j X.crew X.d X.κ h δ T' e a b u = fifth D j X.crew X.d X.κ h δ T e a b u := (congrFun (congrFun (congrFun E a) b) u).symm
  have three {u} (hu : u ≠ .rounding) : SameAt u (third D j X.crew X.d X.κ h δ T e) (third D j X.crew X.d X.κ h δ T' e) := fun a b =>
    (fifth_off hu a b).symm.trans ((E a b u).trans (fifth_off hu a b))
  have two {u} (hu : u ≠ .rounding) (h2 : ∀ n, u ≠ .opening n) : SameAt u (mid D j X.crew X.d X.κ h δ T) (mid D j X.crew X.d X.κ h δ T') := fun a b =>
    (third_off h2 a b).symm.trans ((three hu a b).trans (third_off h2 a b))
  have deal := deals_back fun c => ⟨two (u := .point c) (by simp) (by simp), two (u := .deal c) (by simp) (by simp)⟩
  have deal₃ (c) := And.intro (three (u := .point c) (by simp)) (three (u := .deal c) (by simp))
  have zero (U e' i n) : (X.d.task.plan.roundingMessage X.d.task i (holds D X.crew X.d U e' i) n).1 = 0 := by
    unfold Plan.roundingMessage; split_ifs <;> simp [cut]
  have E4 (a b n) : (fourth D j X.crew X.d X.κ h δ T' e a b .rounding n).1 = (fourth D j X.crew X.d X.κ h δ T e a b .rounding n).1 := by
    have one (T : Table G) : (fifth D j X.crew X.d X.κ h δ T e a b .rounding n).1 = (fourth D j X.crew X.d X.κ h δ T e a b .rounding n).1 := by
      simp only [fifth, Pi.add_apply, Prod.fst_add, add_eq_left]
      exact move_part (AddMonoidHom.fst _ _) (fun i n => by simp [zero]) _ _ _ _
    rw [← one, ← one, E]
  have pads := @pads_back G D j h δ e T T' X H hh deal deal₃ E4
  have step4 (a b) : fourth D j X.crew X.d X.κ h δ T' e a b .rounding - T' a b .rounding =
      fourth D j X.crew X.d X.κ h δ T e a b .rounding - T a b .rounding := by
    simp only [fourth, Pi.add_apply, third_round a b, add_sub_cancel_left]
    refine congrArg (fun Z : Table G => Z a b .rounding) (move_congr fun i hi => ?_)
    rw [corrupt_of] at hi
    funext n
    simp only [cut, ofP, Nat.not_lt_zero, if_false]
    split_ifs with hn
    swap
    · rfl
    have w (k) : X.d.task.plan.weightedMask X.d.task k (holds D X.crew X.d T' e k) = X.d.task.plan.weightedMask X.d.task k (holds D X.crew X.d T e k) :=
      mask_congr deal X.crew _ _ k
    have w3 : X.d.task.plan.weightedMask X.d.task i (holds D X.crew X.d (third D j X.crew X.d X.κ h δ T' e) e i) =
        X.d.task.plan.weightedMask X.d.task i (holds D X.crew X.d (third D j X.crew X.d X.κ h δ T e) e i) := mask_congr deal₃ X.crew _ _ i
    have p3 (T : Table G) : padOver i X.d.task.rounders (holds D X.crew X.d (third D j X.crew X.d X.κ h δ T e) e i).streams .rounding =
        padOver i X.d.task.rounders (holds D X.crew X.d T e i).streams .rounding := third_round.pad X.crew i _
    simp only [Plan.additiveShare, Prod.fst_add, w, w3, p3, pads hn hi, pads hn (((origin_bij H n).2 i).2 hi)]
  have first (a b n) : (T' a b .rounding n).1 = (T a b .rounding n).1 := by
    have := congrArg (fun v => (v n).1) (step4 a b)
    simp only [Pi.sub_apply, Prod.fst_sub, E4] at this
    exact sub_right_injective this
  have step5 (a b) : fifth D j X.crew X.d X.κ h δ T' e a b .rounding - fourth D j X.crew X.d X.κ h δ T' e a b .rounding =
      fifth D j X.crew X.d X.κ h δ T e a b .rounding - fourth D j X.crew X.d X.κ h δ T e a b .rounding := by
    simp only [fifth, Pi.add_apply, add_sub_cancel_left]
    refine congrArg (fun Z : Table G => Z a b .rounding) (move_congr fun i hi => ?_)
    have deal₄ (c) : SameAt (.point c) (fourth D j X.crew X.d X.κ h δ T e) (fourth D j X.crew X.d X.κ h δ T' e) ∧
        SameAt (.deal c) (fourth D j X.crew X.d X.κ h δ T e) (fourth D j X.crew X.d X.κ h δ T' e) :=
      ⟨fun a b => (fourth_off (by simp) a b).trans (((deal₃ c).1 a b).trans (fourth_off (by simp) a b).symm),
        fun a b => (fourth_off (by simp) a b).trans (((deal₃ c).2 a b).trans (fourth_off (by simp) a b).symm)⟩
    have p4 (T : Table G) (n) : (padOver i X.d.task.rounders (holds D X.crew X.d (fourth D j X.crew X.d X.κ h δ T e) (turned D j X.d e) i).streams .rounding n).2 =
        (padOver i X.d.task.rounders (holds D X.crew X.d T e i).streams .rounding n).2 := by
      refine pad_part (AddMonoidHom.snd _ _) (fun a b n => ?_) X.crew i _ n
      simp only [fourth, Pi.add_apply, third_round a b, map_add, add_eq_left]
      exact move_part (AddMonoidHom.snd _ _) (fun i n => by simp [cut]) _ _ _ _
    funext n
    simp only [Pi.sub_apply, message_step deal first (mem_sdiff.1 hi).1 n, message_step deal₄ E4 (mem_sdiff.1 hi).1 n, cut,
      Nat.not_lt_zero, if_false, Prod.snd_sub, p4]
    ring
  funext a b u
  rcases u with c | c | n | _ | _
  · exact ((deal c).1 a b).symm
  · exact ((deal c).2 a b).symm
  · have one (T : Table G) : third D j X.crew X.d X.κ h δ T e a b (.opening n) = T a b (.opening n) +
        movePads (side X.d.task n) (.opening n) h (gap D X.crew X.d T (mid D j X.crew X.d X.κ h δ T) e n) a b (.opening n) := by
      simp only [third, Pi.add_apply, Finset.sum_apply, mid_off X.crew X.d X.κ δ T (.opening n) (by simp) (by simp) a b]
      rw [sum_eq_single n (fun m _ hm => move_off _ a b (by simpa using hm.symm)) (by simp)]
    have := three (u := .opening n) (by simp) a b
    rw [one, one, move_congr fun i hi => B.blind T T' e deal n i (by rwa [corrupt_of] at hi), add_left_inj] at this
    exact this.symm
  · have x := step4 a b; have y := step5 a b
    rw [E a b, sub_right_inj] at y
    rw [y, sub_right_inj] at x
    exact x.symm
  · have := two (u := .online) (by simp) (by simp) a b
    rw [mid_off X.crew X.d X.κ δ T .online (by simp) (by simp) a b, mid_off X.crew X.d X.κ δ T' .online (by simp) (by simp) a b] at this
    exact this.symm
end MoulinHelped.Adaptive.Patch.Bij
