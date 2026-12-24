import MoulinHelped.Adaptive.Proof.PackedMid
import MoulinHelped.Adaptive.Proof.PatchTail
/-! # The patch of a packed batch -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Packed
variable {G : Setup} {D : Finset (Party G)} {j h : Party G} {X : Scene G} {δ : Bool → Vals}

theorem pointsK_same {T T' : Table G} (s : ∀ b, SameAt (.point b) T T') (e e' : Party G → Fin 64 → Pair) (i : Party G) :
    points X.d.task i (holds D X.crew X.d T' e' i) = points X.d.task i (holds D X.crew X.d T e i) :=
  funext fun b => @SameAt.pointsK (Bad.of D) G T T' X.crew X.d.task i b (s b)
theorem valsK_same {T T' : Table G} (s : ∀ b, SameAt (.point b) T T') (e e' : Party G → Fin 64 → Pair) (i : Party G) :
    vals X.d.task i (holds D X.crew X.d T' e' i) = vals X.d.task i (holds D X.crew X.d T e i) := by
  funext b n; simp only [vals, pointsK_same s e e' i]
theorem cut_back {L : ℕ} (le : L ≤ 2 ^ 21) (a b p : Vals) : cut (L, 0) (b + (p + cut (2 ^ 21, 2 ^ 21) (cut (L, 0) (a - b)))) = cut (L, 0) (a + p) := by
  funext k
  simp only [cut, Nat.not_lt_zero, if_false, Pi.add_apply, Pi.sub_apply, Prod.fst_add, Prod.fst_sub]
  by_cases h1 : k < L
  · simp only [h1, h1.trans_le le, if_true]
    congr 1; ring
  · simp only [h1, if_false]
variable (H : Due D j X) (hp : X.d.task.slots ≠ 0)
include H hp
theorem gap_packed (T : Table G) (e : Party G → Fin 64 → Pair) (n : Fin 32) {i : Party G} (hi : i ∈ side X.d.task n) :
    gap D X.crew X.d T (mid D j X.crew X.d X.κ h δ T) e n i = cut (reach X.d.task n, 0)
      (ofP (Redraw.term X.d.task X.d.reply n i (vals X.d.task i (holds D X.crew X.d T e i))) -
        ofP (Redraw.term X.d.task X.d.reply n i (vals X.d.task i (holds D X.crew X.d (mid D j X.crew X.d X.κ h δ T) e i)))) := by
  let := Bad.of D
  have p : padOver i (side X.d.task n) (holds D X.crew X.d (mid D j X.crew X.d X.κ h δ T) e i).streams (.opening (.ofNat 32 n)) =
      padOver i (side X.d.task n) (holds D X.crew X.d T e i).streams (.opening (.ofNat 32 n)) :=
    (mid_off X.crew X.d X.κ δ T _ (by simp) (by simp)).pad X.crew i _
  rw [gap, sum_form H hp _ _ (side_subset _ _ hi), sum_form H hp _ _ (side_subset _ _ hi), if_pos hi, if_pos hi, p, ← cutL_apply,
    ← cutL_apply, ← map_sub, add_sub_add_right_eq_sub, cutL_apply]
theorem base_packed : Base D j h δ X := by
  let := Bad.of D
  have hS := (H.known hp).sized
  refine ⟨⟨Redraw.cxMove X.d.task (δ true), fun T e i hi => ?_⟩, fun T T' e s n i hi => ?_⟩
  · have W : i ∈ X.d.task.holders := hS.sizes.2.2.2.2.2.2.2.1 (hS.sizes.2.2.2.2.2.2.2.2.1 (mem_sdiff.1 hi).1)
    have m := (shift_points H hp T δ e (mem_sdiff.2 ⟨X.d.task.holders_subset W, (mem_sdiff.1 hi).2⟩) true).2 (Redraw.mem_seats.2 W)
    funext n
    simp only [Plan.cx_packed hp, nonceMask, pointsK_same (mid_point H hp T) e e i, m, bendK_true, Redraw.cxMove, Redraw.cxAt, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul, Prod.ext_iff, and_self]
  · rw [gap_packed H hp T e n (mem_sdiff.1 hi).1, gap_packed H hp T' e n (mem_sdiff.1 hi).1, valsK_same (fun b => (s b).1) e e i,
      valsK_same (fun b => mid_congr H hp b (s b).1) e e i]
variable {y : Moved G} {ω ω' : Coins G} (hT : Tail D j h δ y ω ω' X)
include hT
theorem point_packed (b : Bool) : SameAt (.point b) (ω.T + shift D j X.d δ) ω'.T := fun a c =>
  ((hT.deal b).1 a c).trans (mid_point H hp ω.T b a c)
theorem bent_packed : Bent D X ω ω' := fun b => by
  let := Bad.of D
  have hM := bends H hp (point_packed H hp hT)
  obtain ⟨c, hc⟩ := hM.deg b
  simp only [if_neg hp]
  refine ⟨c, fun i hi => ?_, fun s hs => ?_, fun i hi hD => ?_⟩
  · rw [← hc, bendK_eq, rawBend_fallen H b hi]; exact (cutL _).map_zero
  · rw [← hc]; exact hM.slot b s hs
  · have ho : i ∈ X.d.task.parties \ G.corrupt := by rw [corrupt_of]; exact mem_sdiff.2 ⟨seats_sub b (List.mem_toFinset.2 hi), hD⟩
    have hh : i ∈ X.d.task.honest := Scene.honestK (H.packed hp) ▸ ho
    rw [Scene.pointsK, Scene.pointsK, Scene.pointsK_eq hh, Scene.pointsK_eq hh, ← hc]
    exact hM.points i ho b hi
variable (hδ : Solves D j X.crew X.d X.κ y.total δ)
include hδ
theorem out_packed : ∀ i ∈ X.d.task.holders \ D, X.κ.out i (holds D X.crew X.d ω'.T ω'.dith i) = X.κ.out i (holds D X.crew X.d ω.T ω.dith i) +
    (zeroOn D X.d.task.committee i - zeroOn (insert j D) X.d.task.committee i) • y.total := fun i hi => by
  let := Bad.of D
  have m := mem_sdiff.1 hi
  rw [← (hδ i (mem_sdiff.2 ⟨X.d.task.holders_subset m.1, m.2⟩) ω.T ω.dith).2.2 m.1, Scene.out_eq (H.packed hp), Scene.out_eq (H.packed hp),
    valsK_same (point_packed H hp hT) ω.dith, pointsK_same (point_packed H hp hT) ω.dith]
omit hδ in
theorem sum_packed (hs : letI := Bad.of D; X.Sound (ω.T, ω.dith)) {i : Party G} (hi : i ∈ X.d.task.parties \ D) (n : ℕ) :
    (speech D X.crew X.d ω'.T ω'.dith i n).sum = (speech D X.crew X.d ω.T ω.dith i n).sum := by
  let := Bad.of D
  have hX := H.packed hp; have hK := H.known hp
  rw [sum_form H hp _ _ (mem_sdiff.1 hi).1, sum_form H hp _ _ (mem_sdiff.1 hi).1]
  split_ifs with hn
  swap
  · rfl
  by_cases o : n = 7 ∨ n = 13 ∨ n = 15
  swap
  · rw [reach, if_neg o]; funext k; simp [cut]
  obtain ⟨n, rfl⟩ : ∃ m : Fin 32, (m : ℕ) = n := ⟨⟨n, by omega⟩, rfl⟩
  have hM : X.Bends (bendK D j X.d.task δ) (ω.T, ω.dith).1 (mid D j X.crew X.d X.κ h δ ω.T, ω.dith).1 := bends H hp (mid_point H hp ω.T)
  have zero : ∑ i ∈ side X.d.task n \ D, gap D X.crew X.d ω.T (mid D j X.crew X.d X.κ h δ ω.T) ω.dith n i = 0 := by
    rw [sum_congr rfl fun i hi => gap_packed H hp _ _ n (mem_sdiff.1 hi).1]
    funext k
    have t := Scene.term_bend hX hK hM hs (Check.held sizes).2.2.2 n k
    rw [corrupt_of, ← side_packed hp] at t
    simp only [Finset.sum_apply, cut, ofP, Nat.not_lt_zero, if_false, Pi.sub_apply, Prod.fst_sub, Pi.zero_apply]
    split_ifs
    · refine Prod.ext ?_ (by simp [Prod.snd_sum])
      rw [Prod.fst_sum, sum_sub_distrib]
      exact sub_eq_zero.2 t.symm
    · simp
  have p : padOver i (side X.d.task n) (holds D X.crew X.d (mid D j X.crew X.d X.κ h δ ω.T) ω.dith i).streams (.opening n) =
      padOver i (side X.d.task n) (holds D X.crew X.d ω.T ω.dith i).streams (.opening n) :=
    (mid_off X.crew X.d X.κ δ ω.T _ (by simp) (by simp)).pad X.crew i _
  have le : reach X.d.task n ≤ 2 ^ 21 := by rw [reach, if_pos o]; exact Scene.span_le hX hK n
  rw [Fin.ofNat_val_eq_self, hT.sums n zero i (mem_sdiff.2 ⟨hn, (mem_sdiff.1 hi).2⟩), p, gap_packed H hp _ _ n hn,
    valsK_same (fun b => (hT.deal b).1) ω.dith]
  exact cut_back le _ _ _
theorem speech_kept (hs : letI := Bad.of D; X.Sound (ω.T, ω.dith)) :
    ∀ i ∈ X.d.task.parties \ D, ∀ n, speech D X.crew X.d ω'.T ω'.dith i n = speech D X.crew X.d ω.T ω.dith i n := fun i hi n => by
  let := Bad.of D
  have hX := H.packed hp; have hK := H.known hp
  have hi' : i ∈ X.d.task.parties \ G.corrupt := by rwa [corrupt_of]
  have pt := point_packed H hp hT
  have pts := pointsK_same (D := D) (X := X) pt ω.dith ω'.dith i
  have vs := valsK_same (D := D) (X := X) pt ω.dith ω'.dith i
  obtain ⟨en, au, -⟩ := hδ i hi ω.T ω.dith
  have sm := sum_packed H hp hT hs hi n
  have cv := SameAt.covers X.crew X.d.task i (fun b => (hT.deal b).1) (hT.deal false).2
  have mc := mid_covers (h := h) (δ := δ) H hp ω.T hi
  have hM : X.Bends (bendK D j X.d.task δ) (ω.T, ω.dith).1 (ω'.T, ω'.dith).1 := bends H hp pt
  have vm : X.veilMove ω.T ω'.T = X.veilMove ω.T (ω.T + shift D j X.d δ) := by funext e; simp only [Scene.veilMove, X.on_congr pt]
  have sh (n) (hn : n ∈ Icc 3 11) : covered X.d.task i (X.d.reply 3) n (showsAt X.d.task (X.d.reply 3) n) (holds D X.crew X.d ω'.T ω'.dith i) =
      covered X.d.task i (X.d.reply 3) n (showsAt X.d.task (X.d.reply 3) n) (holds D X.crew X.d ω.T ω.dith i) :=
    Scene.showing_bend hX hK hM hs hi' (fun n hn => by rw [vm]; exact (congrFun cv.2 n).trans (mc.2 n hn)) hn
  replace en := en n
  rw [speech_at H hp, speech_at H hp] at en au sm ⊢
  have list {s e : Finset (Party G)} {x : PartyState G → Vals}
      (h₁ : x (holds D X.crew X.d ω'.T ω'.dith i) = x (holds D X.crew X.d (ω.T + shift D j X.d δ) ω.dith i))
      (h₂ : ((listSent i s e x).body (holds D X.crew X.d (ω.T + shift D j X.d δ) ω.dith i)).entry =
        ((listSent i s e x).body (holds D X.crew X.d ω.T ω.dith i)).entry) :
      (listSent i s e x).body (holds D X.crew X.d ω'.T ω'.dith i) = (listSent i s e x).body (holds D X.crew X.d ω.T ω.dith i) := by
    simp only [listSent] at h₂ ⊢
    rw [h₁, h₂]
  obtain l | rfl | rfl | ⟨l, l'⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | l := flight_cases n
  · rw [sentAt_one l]
  · have e₁ : toldCovers X.d.task i (holds D X.crew X.d ω'.T ω'.dith i) = toldCovers X.d.task i (holds D X.crew X.d ω.T ω.dith i) :=
      cv.1.trans mc.1
    have e₂ (b) : entry X.d.task i (holds D X.crew X.d ω'.T ω'.dith i) b = entry X.d.task i (holds D X.crew X.d ω.T ω.dith i) b :=
      ((pt b).entryK X.crew X.d.task i).trans (shift_points H hp ω.T δ ω.dith hi b).1
    simp only [sentAt_two, e₁, e₂]
  · have e (o : PartyState G) : covered X.d.task i {} 3 (showsAt X.d.task {} 3) o =
        covered X.d.task i (X.d.reply 3) 3 (showsAt X.d.task (X.d.reply 3) 3) o := by
      simp only [covered, showsAt, Redraw.coverOf_cases, if_true, Nat.reduceEqDiff, false_and, or_self, if_false]
    simp only [sentAt_three, hT.round i hi, e, sh 3 (by simp)]
  · have a : X.d.task.plan.audit X.d.task i (holds D X.crew X.d ω'.T ω'.dith i) (X.d.reply 3) =
        X.d.task.plan.audit X.d.task i (holds D X.crew X.d ω.T ω.dith i) (X.d.reply 3) := by
      rw [sentAt_show (by omega) (by omega)] at au
      simp only [if_true, Plan.audit, Plan.cx_packed hp, nonceMask] at au
      simp only [Plan.audit, Plan.cx_packed hp, nonceMask, pts, au, Message.mk.injEq, true_and, and_true]
      funext c
      split_ifs with x
      · rw [hT.seeds i c x.2]
      · rfl
    rw [sentAt_show l l'] at sm ⊢
    dsimp only at sm ⊢
    rw [a, sm, sh n (mem_Icc.2 ⟨by omega, by omega⟩)]
  · simp only [sentAt_eleven, sh 11 (by simp)]
  · rw [sentAt_twelve] at en ⊢; exact list (by simp only [vs, pts]) en
  · rw [sentAt_thirteen] at sm ⊢; simp only [sumSent] at sm ⊢; rw [sm]
  · rw [sentAt_fourteen] at en ⊢; exact list (by simp only [vs]) en
  · rw [sentAt_fifteen] at sm ⊢; simp only [sumSent] at sm ⊢; rw [sm]
  · rw [sentAt_sixteen] at en ⊢; exact list (by simp only [vs]) en
  · rw [sentAt_seventeen] at en ⊢; exact list (by simp only [gate, fitOf, vs, pts]) en
  · rw [sentAt_lock l]
omit H hp hT hδ in
/-- In a packed batch the patch is a bijection that keeps mass, bends the points, and keeps all messages on sound draws. -/
theorem worksPacked : WorksPacked := fun G D j X y H hp hδ => by
  obtain ⟨h, hh⟩ := H.lead
  have e : coins D j X.crew X.d X.κ y = patched D j X.crew X.d X.κ h (delta X.d y.total) y := funext (coins_eq y · hh)
  have s := hδ
  obtain ⟨bij, rest⟩ := tail H hh (base_packed H hp) y
  rw [e]
  exact ⟨bij, fun ω => ⟨(rest ω).1, bent_packed H hp (rest ω).2, fun hs =>
    (rest ω).2.kept (speech_kept H hp (rest ω).2 s hs) (out_packed H hp (rest ω).2 s)⟩⟩
end MoulinHelped.Adaptive.Patch
