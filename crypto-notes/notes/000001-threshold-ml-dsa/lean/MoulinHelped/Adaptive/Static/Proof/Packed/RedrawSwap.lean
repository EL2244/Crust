-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.RedrawSwap`.
import MoulinHelped.Adaptive.Static.Proof.Packed.RedrawAgree
import MoulinHelped.Adaptive.Static.Proof.Packed.RedrawDelta
import MoulinHelped.Adaptive.Static.Proof.Redraw.Delta
open MoulinMajority MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Packed.Redraw
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup}
namespace Scene
variable {X : Scene G} {ω ω' : Draw G} {x : Fresh} {u : Spare} {e : Party G → Fin 32 → Pair} {π : Table G}
variable (hc : Changes) (hX : X.Packed) (hK : X.Known)
include hX hK in
theorem merge_backXK (h : AheadV X.d.task (X.mergeK ω x) (X.values ω')) : AheadV X.d.task (X.values ω) (X.mergeK ω' (X.backXK ω x)) := by
  have one (b n) (hn : ¬ Free X.d.task (X.d.reply 3) b n → X.values ω' b n = X.mergeK ω x b n) :
      X.mergeK ω' (X.backXK ω x) b n = X.values ω b n := by
    simp only [mergeK, Packed.merge] at hn ⊢
    split_ifs with f
    · rw [nth_eq, dif_pos (free_lt hK.sized (test3 hX) f), backXK, if_pos f]
    · rw [hn f, if_neg f]
  exact ⟨fun n hn => one _ _ fun _ => h.1 n hn, fun n hn => one _ _ fun _ => h.2 n hn⟩
theorem merge_sameK (h : AheadV X.d.task (X.mergeK ω x) (X.values ω')) (x' : Fresh) : AheadV X.d.task (X.mergeK ω x') (X.mergeK ω' x') := by
  have one (b n) (hn : X.values ω' b n = X.mergeK ω x b n) : X.mergeK ω' x' b n = X.mergeK ω x' b n := by
    simp only [mergeK, Packed.merge] at hn ⊢
    split_ifs with f
    · rfl
    · rw [hn, if_neg f]
  exact ⟨fun n hn => one _ _ (h.1 n hn), fun n hn => one _ _ (h.2 n hn)⟩
variable (hM : X.Turned (X.moveK ω x u e) π (X.slide ω e) ω.1 ω'.1) (hd : ω'.2 = X.newDith ω e) (hs : X.Sound ω) (met : X.MetK ω x)
include hX hM in
theorem guard_turned {k : ℕ} (h : k < X.d.task.macCount.2) : (X.dealtK ω' true 0 (2816 * X.d.task.candidates + k)).2 = nth u k := by
  rw [dealtK_move hX hM, moveAt_zero, cut_moveK, Pi.add_apply, Prod.snd_add, moveK_guard h, add_sub_cancel]
include hX in
theorem back_at {k : ℕ} (h : k < X.d.task.macCount.2) : nth (X.backUK ω u) k = (X.dealtK ω true 0 (2816 * X.d.task.candidates + k)).2 := by
  have : k < 2 ^ 16 := by
    have h1 := spares_le hX.ok.setup hX.ok.task
    rw [Task.spares, if_neg (triesK hX)] at h1
    omega
  rw [nth_eq, dif_pos this, backUK, if_pos h]
include hX hM in
theorem backUK_back : X.backUK ω' (X.backUK ω u) = u := by
  funext k
  simp only [backUK]
  split_ifs with h
  · rw [guard_turned hX hM h, nth_fin]
  · rfl
include hc hX hK hM hs met
theorem merge_backK : AheadV X.d.task (X.values ω) (X.mergeK ω' (X.backXK ω x)) := merge_backXK hX hK (ahead_new hc hX hK hM hs met)
theorem met_back : X.MetK ω' (X.backXK ω x) := (merge_backK hc hX hK hM hs met).met hK.sized hK.lists (met_values hX hs)
include hd
theorem aim_backK : (∀ n < (count X.d.task true).1 - 8, X.aimV ω' (X.backXK ω x) true n = X.values ω true n) ∧
    ∀ n, n / X.d.task.slots < (count X.d.task false).1 - 8 → X.aimV ω' (X.backXK ω x) false n = X.values ω false n := by
  have hF := fairK hc hX hK hM hd hs met
  have back := merge_backK hc hX hK hM hs met
  have tt := top_true (t := X.d.task); have tf := top_false (t := X.d.task); have st := stop_eq (t := X.d.task)
  let U := X.mergeK ω' (X.backXK ω x)
  let W : Dealt := fun b n => if (if b then n else n / X.d.task.slots) < (count X.d.task b).1 - 8 then X.values ω b n else U b n
  have wt (n) : W true n = if n < (count X.d.task true).1 - 8 then X.values ω true n else U true n := rfl
  have wf (n) : W false n = if n / X.d.task.slots < (count X.d.task false).1 - 8 then X.values ω false n else U false n := rfl
  have un : Unblind X.d.task (X.values ω) W := by
    refine ⟨⟨fun n hn => ?_, fun n hn => ?_⟩, fun n _ h => by rw [wt, if_pos (by omega)], fun n _ h => by rw [wf, if_pos h]⟩
    · rw [wt]; split_ifs; exacts [rfl, back.1 n hn]
    · rw [wf]; split_ifs; exacts [rfl, back.2 n hn]
  have e' : W = X.aimV ω' (X.backXK ω x) := (changes hc hX hK hF.met (met_back hc hX hK hM hs met)).2 W
    ⟨⟨fun n hn => by rw [wt]; split_ifs; exacts [(back.1 n (by omega)).symm, rfl], fun n hn => by
        rw [wt, if_pos (by omega), (values_low hX hM).1 _ (by omega), (aim_spec hc hX hK hs met).1.2.1 n hn],
      fun n hn => by rw [wf]; split_ifs; exacts [(back.2 n (by omega)).symm, rfl]⟩,
      shows_trans (shows_symm hF.shows) (un.shows hK.sized hK.lists)⟩
  exact ⟨fun n h => by rw [← e', wt, if_pos h], fun n h => by rw [← e', wf, if_pos h]⟩
theorem newY_backK {c : ℕ} (lt : c < X.d.task.candidates) :
    X.newYK ω' (X.backXK ω x) (X.backE ω e) c = X.P.roundedShare X.d.task X.h (X.holds ω X.h) c - X.rise ω e c := by
  rw [newYK, lone_back hd (live_okK hX hK), Plan.roundedShare, dith_hK hX ω, ← sub_add_cancel (nth (ω.2 X.h) c) (X.rise ω e c),
    ← rounded_shift (cls_home hX.ok.setup hX.ok.task), add_sub_cancel_right]
  refine rounded_congr _ (fun g hg => ?_) _
  have k := (cx_lt hK.sized (n := 2816 * c + g) (by omega)).2
  have := rest_le_top (t := X.d.task); have := top_true (t := X.d.task)
  rw [share_hK hX hK hM lt hg, (aim_backK hc hX hK hM hd hs met).1 _ (by omega), (values_low hX hM).1 _ (by omega), after]
  ring
theorem move_backK : X.moveK ω' (X.backXK ω x) (X.backUK ω u) (X.backE ω e) = -X.moveK ω x u e := by
  have a := aim_backK hc hX hK hM hd hs met; have lo := values_low hX hM
  funext b
  cases b
  · funext n
    have k : n % X.d.task.slots < X.d.task.slots := Nat.mod_lt _ (Nat.pos_of_ne_zero hX.ok.packed)
    refine congrFun (blinded_neg (δ := X.slotMove ω x (n % X.d.task.slots)) _ _ (funext fun m => ?_)) (n / X.d.task.slots)
    simp only [cut, Nat.not_lt_zero, if_false, Pi.neg_apply, Prod.neg_mk, neg_zero, slotMove, ofP]
    split_ifs with h
    · rw [a.2 _ (by rwa [(slot_div k _).1]), lo.2 _ (by rwa [(slot_div k _).1]), neg_sub]
    · rw [neg_zero]
  · refine blinded_neg _ _ (funext fun n => ?_)
    simp only [cut, Pi.neg_apply, Prod.neg_mk, keptMoveK]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs with h h'
    any_goals exact neg_zero.symm
    · rw [a.1 n h, lo.1 n h, neg_sub]
    swap
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2816 * X.d.task.candidates + k := ⟨n - 2816 * X.d.task.candidates, by omega⟩
      have hk : k < X.d.task.macCount.2 := by omega
      rw [Nat.add_sub_cancel_left, guard_turned hX hM hk, back_at hX hk, neg_sub]
    · rw [newY_backK hc hX hK hM hd hs met (by omega), y_moveK hX hK hM hd (h_roundK hX).1 (by omega), if_pos rfl, drift, if_pos rfl,
        Pi.neg_apply, ← sub_eq_add_neg, flat_sub', flat_sub']
      push_cast; ring
theorem packAim_back : X.packAim ω' (X.backXK ω x) (X.backUK ω u) (∑ i ∈ X.d.task.leastHonest, X.backE ω e i) = X.totals ω := by
  have hF := fairK hc hX hK hM hd hs met
  have held (z k) : (outs X.d.task X.d.reply).shared z k (X.mergeK ω' (X.backXK ω x)) = (outs X.d.task X.d.reply).shared z k (X.values ω) :=
    hK.shaped.outs z k _ _ fun n _ hn => (merge_backK hc hX hK hM hs met).1 n hn
  funext z k
  rw [totals_eqK hX hK.shaped]
  refine Prod.ext (held z k) ?_
  cases z
  case nonce τ =>
    have is : ((outs X.d.task X.d.reply).revealed τ).isSome = (Packed.coinOf X.d.task X.d.reply τ).isSome := Option.isSome_map
    simp only [packAim, outOnK, is]
    by_cases told : (Packed.coinOf X.d.task X.d.reply τ).isSome
    swap
    · simp [told]
    have lt : τ < X.d.task.attempts := by by_contra h; simp [Packed.coinOf, h] at told
    have len := lives_length (test3 hX)
    have mem := live_lt (test3 hX) lt
    set c := candidateOf X.d.task (X.d.reply 3) τ with hc'
    have form (g) (v : Dealt) : (outs X.d.task X.d.reply).shared (.nonce τ) g v = nonceCoeffs X.d.task (X.d.reply 3) τ g v := by
      simp only [outs, told, if_true]
    have old : rounded X.d.task (fun g => (outs X.d.task X.d.reply).shared (.nonce τ) g (X.mergeK ω' (X.backXK ω x)) - ((X.totals ω' (.nonce τ) g).1 -
        X.P.additiveShare X.d.task X.h (X.holds ω' X.h) (2816 * c + g))) (nth (∑ i ∈ X.d.task.leastHonest, X.backE ω e i) τ - X.others ω' c) =
        X.P.roundedShare X.d.task X.h (X.holds ω X.h) c - X.rise ω e c := by
      have s := sum_back hd (live_okK hX hK) hX.ok.setup hX.ok.task hX.leads (Task.new_packed hX.ok.packed) (triesK hX) (lt.trans_eq len.symm)
      change _ - X.others ω' c = nth (ω.2 X.h) c - X.rise ω e c at s
      rw [s, Plan.roundedShare, dith_hK hX ω, ← sub_add_cancel (nth (ω.2 X.h) c) (X.rise ω e c),
        ← rounded_shift (cls_home hX.ok.setup hX.ok.task), add_sub_cancel_right]
      refine rounded_congr _ (fun g hg => ?_) _
      obtain ⟨a, ha, hv⟩ := nx_cx hK.sized (X.d.reply 3) τ hg
      have k := (cx_lt hK.sized (n := 2816 * c + g) (by omega)).2
      have := rest_le_top (t := X.d.task); have := top_true (t := X.d.task)
      rw [held, totals_eqK hX hK.shaped, outOnK, form, form, hv, hv, ← hc', share_hK hX hK hM mem.1 hg, (stepK hX hM).kept a ha,
        (values_low hX hM).1 _ (by omega), after]
      ring
    rw [if_pos told, mq, old, totals_eqK hX hK.shaped, outOnK]
    by_cases k' : k < 2816
    · have f := hF.field _ (h_roundK hX).1 (2816 * c + k) (by omega)
      rw [show (2816 * c + k) / 2816 = c by omega, show (2816 * c + k) % 2816 = k by omega, if_pos rfl, lean_slide, (slid_at _ _ c k').2,
        drift, if_pos rfl, Pi.neg_apply, flat_neg', cxMove] at f
      dsimp only at f
      simp only [told, k', and_self, if_true, dealtK_move hX hM, moveAt_zero, Pi.add_apply, Prod.snd_add, ← hc', flat_sub']
      push_cast at f ⊢
      linear_combination -f
    · simp [k', flat_high _ (not_lt.1 k')]
  case macKeys =>
    simp only [packAim, outOnK, Task.spare, if_neg (triesK hX)]
    split_ifs with h
    exacts [back_at hX h, rfl]
  all_goals simp only [packAim, outOnK, Task.spare, triesK hX, false_and, if_false]
omit hd in
theorem backXK_back : X.backXK ω' (X.backXK ω x) = x := by
  have a := ahead_new hc hX hK hM hs met
  funext b n
  simp only [backXK]
  split_ifs with f
  · have t := Redraw.free_top hK.sized (test3 hX) f
    have v : X.values ω' b n = X.mergeK ω x b n := by cases b; exacts [a.2 n (.inl t), a.1 n (Or.imp_right .inl t)]
    rw [v, mergeK, Packed.merge, if_pos f, nth_fin]
  · rfl
end Scene
open MoulinHelped.Adaptive.Scene in
theorem swapsPack_of (hs : Packed.Shifts) (hp : PadsMove) (hsum : Summed) (hc : Changes)
    (known : ∀ (G : Setup) (X : Scene G), X.Packed → X.Known) : SwapsPack := by
  intro G X hX K Φ hK' hΦ
  have hK := known G X hX
  obtain ⟨turn, moved, undo⟩ := X.turnsK hs hp hX
  let q := pair (unif Spare) (pair (freshLaw X.d.task) (unif (Table G)))
  have main := balance₂ drawLaw (unif Fresh) q (fun ω => K ω ∧ X.Sound ω) X.MetK
    (fun z => ((turn (X.moveK z.1 z.2.1 z.2.2.1 z.2.2.2.1) z.2.2.2.2 (X.slide z.1 z.2.2.2.1) z.1.1, X.newDith z.1 z.2.2.2.1),
      X.backXK z.1 z.2.1, X.backUK z.1 z.2.2.1, X.backE z.1 z.2.2.2.1, -z.2.2.2.2))
    (fun ω => Φ (X.takes ω 0)) (fun ω x b => Φ (X.takes ω (X.added ω (X.packAim ω x b.1 (∑ i ∈ X.d.task.leastHonest, b.2.1 i)) b.2.2)))
    (fun ω k => ⟨X.backXK ω (X.backXK ω 0), ?_, PMF.mem_support_uniformOfFintype _⟩) fun ω x ⟨u, e, π⟩ k met => ?_
  · refine (le_of_eq (tsum_congr fun ω => congrArg _ (by split_ifs <;> rfl))).trans
      (main.trans (le_of_eq (tsum_congr fun ω => congrArg _ ?_)))
    split_ifs
    · simp only [anew, Scene.redraw, redrawK, hX.ok.packed, ne_eq, not_false_eq_true, if_true, avg_bind₀, avg_pure₀, q, avg_pair₀,
        summed_law hX.ok.setup hX.ok.task (Task.new_packed hX.ok.packed), avg_map₀]
    · rfl
  · have one (b n) : X.values ω b n = X.mergeK ω (X.backXK ω 0) b n := by
      simp only [mergeK, Packed.merge]
      split_ifs with f
      · rw [nth_eq, dif_pos (free_lt hK.sized (test3 hX) f), backXK, if_pos f]
      · rfl
    exact (merge_backXK hX hK ⟨fun n _ => one _ n, fun n _ => one _ n⟩).met hK.sized hK.lists (met_values hX k.2)
  set ω' : Draw G := (turn (X.moveK ω x u e) π (X.slide ω e) ω.1, X.newDith ω e) with hω
  have hM : X.Turned (X.moveK ω x u e) π (X.slide ω e) ω.1 ω'.1 := moved _ _ _ _
  have hd : ω'.2 = X.newDith ω e := rfl
  have hF := fairK hc hX hK hM hd k.2 met
  have L := live_okK hX hK
  have same (x' : Fresh) := merge_sameK (ahead_new hc hX hK hM k.2 met) x'
  refine ⟨⟨hK' _ _ k.1 (same_moveK hsum hX hK hM k.2 hF), sound_moveK hX hM k.2 hF⟩, met_back hc hX hK hM k.2 met,
    funext fun x' => propext ⟨(same x').symm.met hK.sized hK.lists, (same x').met hK.sized hK.lists⟩, ?_, ?_, ?_⟩
  · have mass := mass_swap (ω := ω) (e := e) L hX.ok.task ω'.1
    simp only [q, pair_mass, PMF.uniformOfFintype_apply]
    have key (a b c : ℝ≥0∞) : drawLaw ω' * (a * (b * (freshLaw X.d.task (X.backE ω e) * c))) = drawLaw ω * (a * (b * (freshLaw X.d.task e * c))) :=
      calc _ = drawLaw ω' * freshLaw X.d.task (X.backE ω e) * (a * b * c) := by ring
        _ = drawLaw ω * freshLaw X.d.task e * (a * b * c) := congrArg (· * (a * b * c)) mass
        _ = _ := by ring
    exact key _ _ _
  · refine (hΦ _ _ fun j hj => ?_).le
    rw [Kin, if_pos (Task.new_packed hX.ok.packed)]
    exact (takes_backK hX hM hK.shaped hj).trans (by rw [← packAim_back hc hX hK hM hd k.2 met])
  · show ((turn (X.moveK ω' _ _ _) (- π) (X.slide ω' _) ω'.1, X.newDith ω' _), X.backXK ω' _, X.backUK ω' _, X.backE ω' _, - -π) = _
    rw [move_backK hc hX hK hM hd k.2 met, slide_back hd L, undo, backXK_back hc hX hK hM k.2 met, backUK_back hX hM, neg_neg, newDith_back hd L,
      backE_back hd L]
end MoulinHelped.Adaptive
