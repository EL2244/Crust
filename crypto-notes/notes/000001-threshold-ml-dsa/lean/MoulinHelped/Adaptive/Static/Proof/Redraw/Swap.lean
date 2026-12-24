-- Counterpart under static corruption: `MoulinHelped.Proof.Redraw.Swap`.
import MoulinHelped.Adaptive.Static.Proof.Redraw.Delta
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup}
namespace Scene
variable {X : Scene G} {y : Course} {ω ω' : Draw G} {x : Fresh} {u : Spare} {e : Party G → Fin 32 → Pair} {π : Table G}
variable (hG : G.Ok) (hX : X.Ended) (hn : X.d.task.receivers = ∅) (hy : X.Ran y)
variable (hM : X.Moved y (X.move y ω x u e) π (X.slide ω e) ω.1 ω'.1) (hd : ω'.2 = X.newDith ω e)
include hG hX hn hM in
theorem merge_back : Agrees X.P.top (X.tot ω) (X.merge ω' (X.backX ω x)) := merge_backX hX hn (tot_fixed hG hX hn hM)
include hG hX hn hy hM hd in
theorem newY_back {c : ℕ} (lt : c < 2 * X.d.task.attempts) :
    X.newY ω' (X.backX ω x) (X.backE ω e) c = X.P.roundedShare X.d.task X.h (X.holds ω X.h) c - X.rise ω e c := by
  have p := hX.fits.parts
  rw [newY, lone_back hd (live_ok hX hy), Plan.roundedShare, dith_h hG hX hn ω (by omega), ← sub_add_cancel (nth (ω.2 X.h) c) (X.rise ω e c),
    ← rounded_shift (cls_home hG hX.ok), add_sub_cancel_right]
  refine rounded_congr _ (fun g hg => ?_) _
  have k : 2816 * c + g < X.P.kept := by omega
  rw [share_h hG hX hn hM lt hg, merge_back hG hX hn hM true _ k, (kept_fst hG hX hn hM k).2, after]
  ring
include hG hX in
theorem nth_backU {m : ℕ} (lt : m < X.d.task.spares) : nth (X.backU ω u) m = (X.dealt ω true (5632 * X.d.task.attempts + m)).2 := by
  rw [nth_eq, dif_pos (lt.trans_le (spares_le hG hX.ok)), backU, if_pos lt]
include hG hX hn hy hM hd in
theorem runMove_back (hF : X.Fair y ω ω' (X.move y ω x u e) (X.slide ω e)) :
    X.move y ω' (X.backX ω x) (X.backU ω u) (X.backE ω e) = -X.move y ω x u e := by
  funext b
  refine blinded_neg _ _ (funext fun n => ?_)
  cases b
  · simp only [cut, body_false hX hn, Nat.not_lt_zero, if_false, Bool.false_eq_true, Pi.neg_apply, Prod.neg_mk, neg_zero, plainMove, ofP]
    refine Prod.ext ?_ rfl
    dsimp only
    split_ifs with a b
    · rw [merge_back hG hX hn hM false n b, tot_top hG hX hn hM false n b, neg_sub]
    · rw [(merge_back hG hX hn hM).change hy.below, ← (tot_top hG hX hn hM).change hy.below,
        funext (hF.changed.back (reads hy) hX.fits.sized)]
      simp only [flatten, map_neg, Pi.neg_apply]
    · exact neg_zero.symm
  · simp only [cut, body, if_true, Pi.neg_apply, Prod.neg_mk, keptMove]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · split_ifs with a
      · rw [merge_back hG hX hn hM true n a, (kept_fst hG hX hn hM a).2, neg_sub]
      · exact neg_zero.symm
    · split_ifs with a b c
      any_goals exact neg_zero.symm
      · rw [newY_back hG hX hn hy hM hd (by omega), y_move hG hX hn hM hd (h_round hG hX hn).1 (by omega), if_pos rfl, drift, if_pos rfl,
          Pi.neg_apply, ← sub_eq_add_neg, flat_sub', flat_sub']
        push_cast; ring
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 b)
        have lt : m < X.d.task.spares := by omega
        rw [Nat.add_sub_cancel_left, nth_backU hG hX lt, dealt_move hG hX hn hM, step_move hX hn, Pi.add_apply, Prod.snd_add,
          kept_key hX lt]
        ring
include hG hX hn hy hM hd in
theorem runAim_back (hF : X.Fair y ω ω' (X.move y ω x u e) (X.slide ω e)) :
    X.runAim ω' y.out (X.backX ω x) (X.backU ω u) (∑ i ∈ X.d.task.leastHonest, X.backE ω e i) = X.totals ω := by
  have held (z k) : y.out.shared z k (X.merge ω' (X.backX ω x)) = y.out.shared z k (X.tot ω) :=
    hy.kept z k _ _ fun b n lt => by
      cases b
      · simp at lt
      · exact merge_back hG hX hn hM true n lt
  funext z k
  rw [totals_eq hG hX hn hy]
  refine Prod.ext (held z k) ?_
  cases z
  case tieMask =>
    simp only [runAim, outOn, Task.spare]
    split_ifs with h
    · rw [nth_backU hG hX (by rw [Task.spares, if_pos h.1]; omega), h.1, mul_zero, zero_add]
    · rfl
  case macKeys =>
    simp only [runAim, outOn, Task.spare]
    by_cases K : X.d.task.attempts = 0
    · simp only [if_pos K]
      split_ifs with h
      · rw [nth_backU hG hX (by rw [Task.spares, if_pos K]; omega), K, mul_zero, zero_add]
      · rfl
    · simp only [if_neg K]
      split_ifs with h
      · rw [nth_backU hG hX (by rwa [Task.spares, if_neg K])]
      · rfl
  case tagTest =>
    simp only [runAim, outOn, Task.spare]
    split_ifs with h
    · rw [nth_backU hG hX (by rw [Task.spares, if_pos h.1]; omega), h.1, mul_zero, zero_add]
    · rfl
  case nonce τ =>
    simp only [runAim, outOn]
    by_cases told : (y.out.revealed τ).isSome
    swap
    · simp [told]
    obtain ⟨lt, form⟩ := hy.nx τ told
    have len := lives_length (audited_plain hX hy)
    have mem := mem_lives.1 (show candidateOf X.d.task (X.d.reply 3) τ ∈ lives X.d.task (X.d.reply 3) by
      rw [live_eq, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    rw [Task.cands_plain hX.fits.plain] at mem
    set c := candidateOf X.d.task (X.d.reply 3) τ with hc
    have p := hX.fits.parts
    have old : rounded X.d.task (fun g => y.out.shared (.nonce τ) g (X.merge ω' (X.backX ω x)) - ((X.totals ω' (.nonce τ) g).1 -
        X.P.additiveShare X.d.task X.h (X.holds ω' X.h) (2816 * c + g))) (nth (∑ i ∈ X.d.task.leastHonest, X.backE ω e i) τ - X.others ω' c) =
        X.P.roundedShare X.d.task X.h (X.holds ω X.h) c - X.rise ω e c := by
      have s := sum_back hd (live_ok hX hy) hG hX.ok hX.leads hn (by omega) (lt.trans_eq len.symm)
      change _ - X.others ω' c = nth (ω.2 X.h) c - X.rise ω e c at s
      rw [s, Plan.roundedShare, dith_h hG hX hn ω (by omega), ← sub_add_cancel (nth (ω.2 X.h) c) (X.rise ω e c),
        ← rounded_shift (cls_home hG hX.ok), add_sub_cancel_right]
      refine rounded_congr _ (fun g hg => ?_) _
      obtain ⟨a, ha⟩ := form g hg
      rw [held, totals_eq hG hX hn hy, outOn, ha, ha, share_h hG hX hn hM mem.1 hg, (kept_fst hG hX hn hM (by omega)).2, after]
      ring
    rw [if_pos told, mq, old, totals_eq hG hX hn hy, outOn]
    by_cases k' : k < 2816
    · have f := hF.field _ (h_round hG hX hn).1 (2816 * c + k) (by omega)
      rw [show (2816 * c + k) / 2816 = c by omega, show (2816 * c + k) % 2816 = k by omega, if_pos rfl, lean_slide, (slid_at _ _ c k').2,
        drift, if_pos rfl, Pi.neg_apply, flat_neg'] at f
      simp only [told, k', and_self, if_true, dealt_move hG hX hn hM, Pi.add_apply, Prod.snd_add, ← hc, flat_sub']
      push_cast at f ⊢
      linear_combination -f
    · simp [k', flat_high _ (not_lt.1 k')]
  all_goals rfl
include hG hX hn hM in
theorem backX_back : X.backX ω' (X.backX ω x) = x := by
  funext b n
  simp only [backX]
  split_ifs with f
  · rw [tot_top hG hX hn hM b n (free_top f), merge, if_pos f, nth_fin]
  · rfl
include hG hX hn hM in
theorem backU_back : X.backU ω' (X.backU ω u) = u := by
  funext k
  simp only [backU]
  split_ifs with K
  · rw [dealt_move hG hX hn hM, step_move hX hn, Pi.add_apply, Prod.snd_add, kept_key hX K, nth_fin, add_sub_cancel]
  · rfl
end Scene
open MoulinHelped.Adaptive.Scene in
theorem swapsRun (hs : Shifts) (hp : PadsMove) : SwapsRun := by
  intro G X y hG hX hn hy K Φ hK hΦ
  obtain ⟨turn, moved, undo⟩ := X.turns y hs hp hG hX hn
  obtain ⟨γ, trace⟩ := hy.trace
  let q := pair (unif (Spare)) (pair (freshLaw X.d.task) (unif (Table G)))
  have main := balance₂ drawLaw (unif Fresh) q (fun ω => K ω ∧ X.Sound ω) (fun ω x => Met (X.merge ω x) y.seen)
    (fun z => ((turn (X.move y z.1 z.2.1 z.2.2.1 z.2.2.2.1) z.2.2.2.2 (X.slide z.1 z.2.2.2.1) z.1.1, X.newDith z.1 z.2.2.2.1), X.backX z.1 z.2.1,
      X.backU z.1 z.2.2.1, X.backE z.1 z.2.2.2.1, -z.2.2.2.2))
    (fun ω => Φ (X.takes ω 0)) (fun ω x b => Φ (X.takes ω (X.added ω (X.runAim ω y.out x b.1 (∑ i ∈ X.d.task.leastHonest, b.2.1 i)) b.2.2)))
    (fun ω k => ⟨X.backX ω 0, ((merge_backX hX hn fun _ _ _ _ => rfl).met hy.below).2 (met_tot hX hn hy k.2),
      PMF.mem_support_uniformOfFintype _⟩) fun ω x ⟨u, e, π⟩ k met => ?_
  · refine (le_of_eq (tsum_congr fun ω => congrArg _ (by split_ifs <;> rfl))).trans
      (main.trans (le_of_eq (tsum_congr fun ω => congrArg _ ?_)))
    split_ifs
    · simp only [anew, Scene.redraw, hX.fits.plain, hn, ne_eq, not_true, if_false, trace, avg_bind₀, avg_pure₀, q, avg_pair₀,
        summed_law hG hX.ok hn, avg_map₀]
    · rfl
  set ω' : Draw G := (turn (X.move y ω x u e) π (X.slide ω e) ω.1, X.newDith ω e) with hω
  have hM : X.Moved y (X.move y ω x u e) π (X.slide ω e) ω.1 ω'.1 := moved _ _ _ _
  have hd : ω'.2 = X.newDith ω e := rfl
  have hF := fair hG hX hn hy hM hd met
  have L := live_ok hX hy
  refine ⟨⟨hK _ _ k.1 (same_move hG hX hn hy hM k.2 hF), sound_move hG hX hn hy hM k.2 hF⟩,
    ((merge_back hG hX hn hM).met hy.below).2 (met_tot hX hn hy k.2),
    funext fun x' => propext ((merge_same hG hX hn hM x').met hy.below), ?_, ?_, ?_⟩
  · have mass := mass_swap (ω := ω) (e := e) L hX.ok ω'.1
    simp only [q, pair_mass, PMF.uniformOfFintype_apply]
    have key (a b c : ℝ≥0∞) : drawLaw ω' * (a * (b * (freshLaw X.d.task (X.backE ω e) * c))) = drawLaw ω * (a * (b * (freshLaw X.d.task e * c))) :=
      calc _ = drawLaw ω' * freshLaw X.d.task (X.backE ω e) * (a * b * c) := by ring
        _ = drawLaw ω * freshLaw X.d.task e * (a * b * c) := congrArg (· * (a * b * c)) mass
        _ = _ := by ring
    exact key _ _ _
  · refine (hΦ _ _ fun j hj => ?_).le
    rw [Kin, if_pos hn]
    exact (takes_back hG hX hn hM hy (X.d.task.enters_subset hj)).trans (by rw [← runAim_back hG hX hn hy hM hd hF])
  · show ((turn (X.move y ω' _ _ _) (- π) (X.slide ω' _) ω'.1, X.newDith ω' _), X.backX ω' _, X.backU ω' _, X.backE ω' _, - -π) = _
    rw [runMove_back hG hX hn hy hM hd hF, slide_back hd L, undo, backX_back hG hX hn hM, backU_back hG hX hn hM, neg_neg,
      newDith_back hd L, backE_back hd L]
end MoulinHelped.Adaptive
