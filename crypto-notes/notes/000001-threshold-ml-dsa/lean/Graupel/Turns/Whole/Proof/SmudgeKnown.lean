import Graupel.Turns.Whole.Proof.SmudgeFive
import Graupel.Turns.Whole.Proof.SmudgeTied
/-! The sums with tokens from the ideal box of smudging are those of the layer toSign over the signer with tokens. -/
open Common.Hop
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (compare')
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Up.Tokens.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Sums (more summed_wide rest_pos top_countable)
open Graupel.Proof.Two.Up.Sums (start_keys)
open Graupel.Proof.Sign.Tokens (shown)
open Graupel.Turns (Token Accepted lockLength)
open Graupel.Turns.Whole (ownPlaces)
open scoped ENNReal
variable {α : Type} {E : Engine} {C : Caps} {S : Setup E} {R : Rosters S} (H : ℕ) (g : (z : Sign.Top) → z.Ans E) (v : Ends E α)

theorem flooded_le (fits : Fits R) (cap : C.tries ≤ 2 ^ 60) {κ : Keys E} (ex : R.Exact κ) (pk : κ.k.pk = κ.table.pk) (p) :
    let M := flooded C R H (SumRequest.ideal (2 ^ C.bits)) g v
    Hop.val M.host M.fin p ((κ, State.start), (0 : SmudgeStep → ℕ)) ≤ Hop.val (layered C g v R H).host (layered C g v R H).fin p
      ((κ.table, State.start), ((κ.k, E.key κ.x), (Sign.Tries.start, ()), fun _ => none)) := by
  intro M
  refine val_le_lost (fun s s' => ∃ t c u zs, s = ((κ, t), c) ∧
    s' = ((κ.table, lowered R κ zs t), ((κ.k, E.key κ.x), (u, ()), entries zs t.t)) ∧ Good C R κ t c ∧ Linked R κ zs t.t u)
    (fun s => Long R s.1.1 s.1.2) ?_ ?_ ?_ ?_ p _ _ ⟨_, _, _, 0, rfl, rfl, .start, .start⟩
  · rintro a ⟨⟨κ, s⟩, c⟩ d
    exact (flooded_fin ..).trans (by simp [d.2, avg])
  · rintro x ⟨⟨κ, s⟩, c⟩ F d zero
    exact (flooded_host ..).trans (val_zero (serve_fixed R H _ _ x d.1) (fun y _ h => zero _ _ ⟨h.2, h.1 ▸ d.2⟩) _)
  · rintro a _ _ ⟨s, c, u, zs, rfl, rfl, -, t⟩
    refine (flooded_fin ..).trans_le (le_of_le_of_eq ?_ (layered_fin ..).symm)
    rw [t.mus, pk, ← Hyb.avg_ind]
    exact Hyb.avg_mono _ fun b => by
      cases b
      exacts [by simp, PMF.coe_le_one _ _]
  rintro x _ _ F F' ⟨s, c, u, zs, rfl, rfl, h, t⟩ next zero
  have go {r s c u zs} (h : Good C R κ s c) (t : Linked R κ zs s.t u) : F (r, (κ, s), c) ≤
    F' (r, (κ.table, lowered R κ zs s), ((κ.k, E.key κ.x), (u, ()), entries zs s.t)) := next _ _ _ ⟨s, c, u, zs, rfl, rfl, h, t⟩
  have rd := reads_up R.most g H (SumRequest.ideal (2 ^ C.bits))
  have rd' := reads_below C g v
  refine (flooded_host ..).trans_le (le_of_le_of_eq ?_ (layered_host ..).symm)
  rcases x with e | ⟨x, r, off⟩ | ρ
  · rw [serve, serve, val_pure, val_pure]
    have a := h.add e
    unfold State.add at a ⊢
    by_cases n : ¬ s.fixed ∧ R.spare e
    · rw [if_pos n] at a; rw [if_pos n, if_pos (show ¬ (lowered R κ zs s).fixed ∧ _ from n)]; exact go a t
    · rw [if_neg n, if_neg (show ¬ (¬ (lowered R κ zs s).fixed ∧ _) from n)]; exact go h t
  swap
  · rw [serve, serve]
    by_cases ok : Ranged ρ ∧ s.lists < H
    swap
    · rw [if_neg ok, if_neg (show ¬ (_ ∧ (lowered R κ zs s).lists < H) from ok), val_pure, val_pure]; exact go h t
    rw [if_pos ok, if_pos (show _ ∧ (lowered R κ zs s).lists < H from ok)]
    by_cases short : R.Short κ (added κ.table s.e)
    swap
    · refine ((val_map ..).trans (val_zero (leaves_true _) (fun _ _ _ => zero _ _ ?_) _)).trans_le zero_le
      exact ⟨rfl, short⟩
    refine ((val_map ..).trans (val_listing g H _ (listed E S R κ _ ρ ex short ok.1) (h.lists ▸ ok.2) _)).trans_le
      (le_of_le_of_eq ?_ ((val_map ..).trans (val_sample ..)).symm)
    exact (blinded_ideal _ fun y => F (some y, (κ, _), more c .reshare)).trans_le (Hyb.avg_mono _ fun y => go h.listed t)
  refine (val_sum ..).trans_le (le_of_le_of_eq ?_ (val_sum ..).symm)
  dsimp only [lowered]
  by_cases live : x.isOra ∨ R.Short κ (added κ.table s.e)
  swap
  · refine (val_zero (leaves_true _) (fun _ _ _ => zero _ _ ?_) _).trans_le zero_le
    exact ⟨by simp [(not_or.1 live).1], (not_or.1 live).2⟩
  rcases x with z | x | x | τ | ⟨τ, l'⟩ | ⟨τ, j, x⟩ | τ
  · rw [val_ora rd, val_ora rd']; exact go h.same t
  all_goals have ex' := ex.table _ h.spare (live.resolve_left Bool.false_ne_true)
  · rw [val_more rd, val_more rd']
    by_cases room : s.t.blocks.length + x.nb < C.blocks
    swap
    · exact (if_neg room).trans_le ((go (h.next h.sound rfl) t).trans_eq (if_neg room).symm)
    refine (if_pos room).trans_le (le_of_le_of_eq ?_ (if_pos room).symm)
    refine (val_sample ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans
      (box_more C g v (by rw [t.blocks, List.length_map]; exact room) _)).symm)
    refine Hyb.avg_mono _ fun d => go (h.next (h.sound.grown x d) rfl) ⟨?_, t.used, t.mus, t.new, t.held, t.kept⟩
    simp only [Up.Tokens.Tries.grown, List.map_append, List.map_ofFn, t.blocks]; rfl
  · by_cases a : ∃ b, Ready C (R.at r) (added κ.table s.e) x s.t b
    swap
    · rw [serve_refused (not_exists.1 a), serve_refused fun b e => a ⟨b, low_ready.1 e⟩, val_pure, val_pure]
      exact go (h.next h.sound rfl) t
    obtain ⟨b, a⟩ := a
    have some' := (fits.base.each r).nonempty a.2.2.2.2.1
    have pos := card_pos.2 some'
    have w := summed_wide pos
    let T := added κ.table s.e
    rw [asks_moment H _ g fits ex' cap h.sound a, val_moment rd' _ (low_ready.2 a)]
    refine (((answer_ideal fits (NeZero.ne _) (fits_x fits ex' a.2.2.2.2.1 a.2.2.2.2.2) _).old .nonce).x pos fun y e =>
      avg (lot #x.set (x.set \ R.bad r)) fun tk => F (some (T.A.app y + e), (κ, { s with
        t := s.t.after g (R.at r) T x b (T.A.app y + e, y, r, off) tk, fixed := s.fixed || true }), more c .nonce)).trans_le ?_
    refine le_of_le_of_eq ?_ ((val_map ..).trans ((congrArg (Hop.val _ _ · _) (dif_pos w)).trans ((val_bind ..).trans (val_sample ..)))).symm
    refine Hyb.avg_mono _ fun k => le_of_le_of_eq ?_ ((val_map ..).trans
      (box_moment C g v (t.ready a _ w _ _) _ _ _)).symm
    refine Hyb.avg_mono _ fun y => ?_
    refine le_of_le_of_eq ?_ (congrArg (avg (unif (Token #x.set))) (funext fun tk => val_lot ..)).symm
    refine le_of_le_of_eq (Hyb.avg_mono _ fun tk => ?_) (lot_apart (first_least some').1 _)
    obtain ⟨e1, e2, t'⟩ := t.after (g := g) (T := T) pk a.2.1 b _ w (halves k) y r off tk
    refine (go (h.next (h.sound.after a _ _ fun _ c => ⟨a.2.2.2.2.1, a.2.2.2.2.2, c⟩).2 (more_h4 nofun)) t').trans_eq ?_
    rw [show κ.k.pk.A = T.A from congrArg (·.A) pk, lowered, ← e1, ← e2]
    rfl
  · by_cases e : ∃ k, s.t.stage τ = .picked k
    swap
    · rw [serve_untold (not_exists.1 e), serve_untold fun k n => e (low_picked n), val_pure, val_pure]
      exact go (h.next h.sound rfl) t
    obtain ⟨k, e⟩ := e
    have ok := (h.sound.kept τ k (.inl e)).2
    rw [asks_tell H _ g fits ex' cap h.sound e, val_tell (k := lowKept R κ k) _ (congrArg (lowStage R κ) e)]
    refine (((answer_ideal fits (by norm_num) (fits_rest fits ex' ok).1 _).old .value).told
      (card_pos.2 ((fits.base.each _).nonempty ok.1)) fun y =>
      F (some y, (κ, { s with t := s.t.set τ (.told k), fixed := s.fixed || true }), more c .value)).trans_le
      (le_of_le_of_eq ?_ ((val_map ..).trans (val_sample ..)).symm)
    refine Hyb.avg_mono _ fun y => (go (h.next (h.sound.told e).2 (more_h4 nofun)) ?_).trans_eq (by rw [lowered, ← low_set]; rfl)
    refine t.keep nofun (fun k' n => ?_) (by simp [Holds, e])
    obtain rfl : k = k' := by simpa using n
    exact t.held τ k (.inl e)
  · by_cases e : ∃ k, s.t.stage τ = .told k
    swap
    · rw [serve_unclosed (not_exists.1 e), serve_unclosed fun k n => e (low_told n), val_pure, val_pure]
      exact go (h.next h.sound rfl) t
    obtain ⟨k, e⟩ := e
    obtain ⟨rfl, ok⟩ := h.sound.kept τ k (.inr (.inl e))
    obtain ⟨j, held⟩ := t.held _ k (.inr e)
    have crew := (t.kept _ k (.inr (.inl e))).1
    have some' := (fits.base.each _).nonempty ok.1
    have pos := card_pos.2 some'
    have size := crew_size fits ok.1
    have few := (Turns.length_holds _ size.1 size.2).1
    let B := k.x.set \ R.bad k.y.2.1
    rw [asks_close H _ g fits ex' cap h.sound l' e, val_close (k := lowKept R κ k) _ l' (congrArg (lowStage R κ) e)]
    simp only [shut_apart some' sdiff_subset]
    refine (((answer_ideal fits (by norm_num) ((fits_rest fits ex' ok).2.1 _ _) _).old .lock).lock pos
      (fun π => 16 * ownPlaces k.x.set (first B) (k.tk (first B)) π) fun y =>
      F (some (shown (lockLength #k.x.set) y + ∑ i ∈ B.erase (first B), carried k.x.set i (blank B k.tk i)),
        (κ, { s with t := s.t.set k.x.τ (.locked k), fixed := s.fixed || true }), more c .lock)).trans_le ?_
    refine le_of_le_of_eq ?_ ((congrArg (Hop.val _ _ · _) (dif_pos ⟨rest_pos pos, rest_le ((card_le_card sdiff_subset).trans size.2)⟩)).trans
      ((yields_mult (rd'.yields _ _) _ _ _ _).trans ((val_bind ..).trans (val_sample ..)))).symm
    refine Hyb.avg_mono _ fun w => le_of_le_of_eq ?_ ((val_bind ..).trans (box_lock C g v held (congrArg (Option.map _) crew) few _)).symm
    refine le_of_eq_of_le (congrArg (avg · _) (congrArg _ (funext fun π => ?_))) (Hyb.avg_mono _ fun y => ?_)
    · refine congrArg (fun x => (wrappedDraw _ _ x).map _) (congrArg₂ (· + ·) ?_ ?_)
      · exact congrArg (Lock.mask _ _ _ _) (Fin.ofNat_val_eq_self (π.castLE (few.trans (by norm_num))))
      · refine Eq.trans ?_ (congrArg (· + _) (dif_pos π.2)).symm
        have (o : ℕ) (w : ℝ) : (((16 * o : ℕ) : ℝ) - w) / 2 ^ 11 = -w / 2 ^ 11 + 16 * o / 2 ^ 11 := by push_cast; ring
        exact this ..
    refine le_of_le_of_eq ?_ (val_pure ..).symm
    rw [show (lowTries R κ zs s.t).set k.x.τ (.locked (lowKept R κ k)) = _ from low_set (.locked k)]
    exact go (h.next (h.sound.closed e).2 (more_h4 nofun)) (t.set nofun nofun (by simp [Holds, e]))
  · by_cases ok : ∃ e, s.t.Tests τ j e
    swap
    · rw [serve_untested (not_exists.1 ok), serve_untested fun e n => ok (tests_low n), val_pure, val_pure]
      exact go (h.next h.sound rfl) t
    obtain ⟨e, ok⟩ := ok
    have low := first_least ⟨j, ok.2.1⟩
    by_cases least : IsLeast (e.hon : Set Party) j
    · obtain rfl := least.unique low
      rw [val_verdict _ x ok least, val_verdict _ x (low_tests ok) least]
      refine (val_pure ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans (box_test C g v x (congrArg (Option.map _) ok.1)
        (decide_eq_false ok.2.2) _ _)).symm)
      refine (go (h.next (h.sound.clear ..) rfl) (t.clear ok.1 _ _)).trans_eq ?_
      rw [lowered, ← low_clear, ← entries_clear ok.1]
      by_cases pass : Accepted #e.set (fun i => x i) (e.tk (e.hon.min.getD 0))
      · rw [if_pos pass, if_pos (show (entry zs s.t.tested τ e).Passes x from pass)]; rfl
      · rw [if_neg pass, if_neg (show ¬ (entry zs s.t.tested τ e).Passes x from pass)]; rfl
    · have ne : j ≠ first e.hon := fun n => least (n ▸ low)
      rw [serve_other x ok least, serve_other x (low_tests ok) least, val_pure, val_pure,
        show (lowCrew e).tk j = e.tk j from update_of_ne ne ..]
      refine (go (h.next (h.sound.mark _) rfl) (t.mark ok.1 _)).trans_eq ?_
      rw [entries_mark ok.1 ne]; rfl
  · by_cases e : ∃ k z, s.t.Responds τ k z
    swap
    · rw [serve_silent fun k z n => e ⟨k, z, n⟩, serve_silent fun k z n => e (responds_low n), val_pure, val_pure]
      exact go (h.next h.sound rfl) t
    obtain ⟨k, z, e⟩ := e
    have ok := (h.sound.kept τ k e.1).2
    have t' : Linked R κ zs (s.t.set τ .over) u := t.keep nofun nofun (by simp [Holds])
    rw [val_respond _ (low_responds e), (t.kept τ k e.1).2, show (lowTries R κ zs s.t).set τ .over = _ from low_set .over]
    by_cases n : k.x.exact
    · rw [val_respond _ e]
      refine ((congrArg (Hop.val _ _ · _) (if_pos n)).trans (val_pure ..)).trans_le (le_of_le_of_eq ?_
        ((congrArg (Hop.val _ _ · _) (if_pos n)).trans (val_pure ..)).symm)
      rw [weights_away ((fits.base.each _).few.trans_le ok.1.2), one_smul, ← modq_scale]
      exact go (h.next h.sound.over rfl) t'
    · rw [asks_respond H _ g fits ex' cap h.sound e n]
      refine ((answer_ideal fits (NeZero.ne _) (fits_rest fits ex' ok).2.2 _).z (card_pos.2 ((fits.base.each _).nonempty ok.1)) k.y.1 fun y =>
        F (some y, (κ, { s with t := s.t.set τ .over, fixed := s.fixed || true }), more c .response)).trans_le
        (le_of_le_of_eq ?_ ((congrArg (Hop.val _ _ · _) (if_neg n)).trans ((val_map ..).trans (val_sample ..))).symm)
      exact Hyb.avg_mono _ fun y => go (h.next (h.sound.responded e.1).2 (more_h4 nofun)) t'
theorem known_held : Known := fun C H E S R eK a r α v B => by
  have := @top_countable E
  rw [← chance_comp, ← chance_comp]
  refine compare' (ν := Top.dist E) (floodedPart C R H _ v) (layeredPart C v R H) B B fun g => ?_
  rw [flooded_eq, layered_eq]
  refine (flooded_first ..).trans_le (le_of_le_of_eq (avg_le_avg fun κ hκ => ?_) (layered_first ..).symm)
  obtain ⟨table, pk⟩ := start_keys g hκ
  rw [table]
  by_cases ex : R.Exact κ
  · exact flooded_le H g v r.fits r.base.tries ex pk _
  · refine (val_le_falls (fun s => if R.Exact s.1.1 then 1 else 0) ?_ ?_ _ _).trans ((if_neg ex).trans_le zero_le)
    · rintro o ⟨⟨κ, s⟩, c⟩
      refine (flooded_fin ..).trans_le ?_
      split_ifs with e
      exacts [Hyb.avg_le_one _ fun _ => PMF.coe_le_one _ _, by simp [e, avg]]
    · rintro x ⟨⟨κ, s⟩, c⟩
      exact (flooded_host ..).trans_le (le_trans (by exact le_rfl) (avg_const ..).le)
theorem simulated : Simulated := chain hop5 hop6 known_held
end Graupel.Proof.Two.Up.Tokens.Held
