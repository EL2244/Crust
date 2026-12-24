import Graupel.Proof.TwoUpHeldMoreAsk
import Graupel.Proof.TwoUpHeldMoreSign
import Graupel.Proof.UpHeldMoreAsk
import Graupel.Proof.UpHeldMoreSign
import Graupel.Proof.UpMoreFive
import Graupel.Proof.UpMoreKnown
open Common.Hop
namespace Graupel.Proof.Two.Up.Held
export Graupel.Proof.Up.Held (Ends added close_law more_h4 retabled swap swapStage swapped swapped_after swapped_picked swapped_ready swapped_set swapped_told swapped_live val_le_lost val_zero)
end Graupel.Proof.Two.Up.Held
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Keys Ready compare' halves serve_refused serve_unclosed serve_untold val_close val_moment val_more val_ora val_tell yields_mult)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Up.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Sums (Tied held_cases more val_masks summed_wide rest_pos places_mono top_countable)
open Graupel.Proof.Two.Up.Sums (reads_below box_more box_moment box_lock start_keys)
open scoped ENNReal
variable {α : Type} {E : Engine} {C : Caps} {S : Setup E} {R : Rosters S} (H : ℕ) (g : (z : Sign.Top) → z.Ans E) (v : Ends E α)

theorem flooded_le (fit : Fitted) (small : Listed) (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) {κ : Keys E} (ex : R.Exact κ)
    (pk : κ.k.pk = κ.table.pk) (p) : let M := flooded C R H (SumRequest.ideal (2 ^ C.bits)) g v
    Hop.val M.host M.fin p ((κ, State.start), (0 : SmudgeStep → ℕ)) ≤ Hop.val (layered C R H g v).host (layered C R H g v).fin p
      ((κ.table, State.start), ((κ.k, E.key κ.x), Sign.Tries.start, ())) := by
  intro M
  refine val_le_lost (fun s s' => ∃ t c u, s = ((κ, t), c) ∧ s' = ((κ.table, lowered κ t), ((κ.k, E.key κ.x), u, ())) ∧
    Good C R κ t c ∧ Tied κ (swapped (·.y.1) t.t) u) (fun s => Long R s.1.1 s.1.2) ?_ ?_ ?_ ?_ p _ _ ⟨_, _, _, rfl, rfl, .start, .start⟩
  · rintro a ⟨⟨κ, s⟩, c⟩ d
    exact (flooded_fin ..).trans (by simp [d.2, avg])
  · rintro x ⟨⟨κ, s⟩, c⟩ F d zero
    exact (flooded_host ..).trans (val_zero (serve_fixed R H _ _ x d.1) (fun y _ h => zero _ _ ⟨h.2, h.1 ▸ d.2⟩) _)
  · rintro a _ _ ⟨s, c, u, rfl, rfl, -, t⟩
    refine (flooded_fin ..).trans_le (le_of_le_of_eq ?_ (layered_fin ..).symm)
    rw [t.mus, pk, ← Hyb.avg_ind]
    exact Hyb.avg_mono _ fun b => by
      cases b
      exacts [by simp, PMF.coe_le_one _ _]
  rintro x _ _ F F' ⟨s, c, u, rfl, rfl, h, t⟩ next zero
  have go {r s c u} (h : Good C R κ s c) (t : Tied κ (swapped (·.y.1) s.t) u) : F (r, (κ, s), c) ≤
    F' (r, (κ.table, lowered κ s), ((κ.k, E.key κ.x), u, ())) := next _ _ _ ⟨s, c, u, rfl, rfl, h, t⟩
  have rd := reads_up R.most g H (SumRequest.ideal (2 ^ C.bits))
  have rd' := reads_below C g
  refine (flooded_host ..).trans_le (le_of_le_of_eq ?_ (layered_host ..).symm)
  rcases x with e | ⟨x, r, off⟩ | ρ
  · rw [serve, serve, val_pure, val_pure]
    have a := h.add e
    unfold State.add at a ⊢
    by_cases n : ¬ s.fixed ∧ R.spare e
    · rw [if_pos n] at a; rw [if_pos n, if_pos (show ¬ (lowered κ s).fixed ∧ _ from n)]; exact go a t
    · rw [if_neg n, if_neg (show ¬ (¬ (lowered κ s).fixed ∧ _) from n)]; exact go h t
  swap
  · rw [serve, serve]
    by_cases ok : Ranged ρ ∧ s.lists < H
    swap
    · rw [if_neg ok, if_neg (show ¬ (_ ∧ (lowered κ s).lists < H) from ok), val_pure, val_pure]; exact go h t
    rw [if_pos ok, if_pos (show _ ∧ (lowered κ s).lists < H from ok)]
    by_cases short : R.Short κ (added κ.table s.e)
    swap
    · refine ((val_map ..).trans (val_zero (leaves_true _) (fun _ _ _ => zero _ _ ?_) _)).trans_le zero_le
      exact ⟨rfl, short⟩
    refine ((val_map ..).trans (val_listing g H _ (small E S R κ _ ρ ex short ok.1) (h.lists ▸ ok.2) _)).trans_le
      (le_of_le_of_eq ?_ ((val_map ..).trans (val_sample ..)).symm)
    exact (blinded_ideal _ fun y => F (some y, (κ, _), more c .reshare)).trans_le (Hyb.avg_mono _ fun y => go h.listed t)
  refine (val_sum ..).trans_le (le_of_le_of_eq ?_ (val_sum ..).symm)
  dsimp only [lowered]
  by_cases live : x.isOra ∨ R.Short κ (added κ.table s.e)
  swap
  · refine (val_zero (leaves_true _) (fun _ _ _ => zero _ _ ?_) _).trans_le zero_le
    exact ⟨by simp [(not_or.1 live).1], (not_or.1 live).2⟩
  rcases x with z | x | x | τ | ⟨τ, l'⟩
  · rw [val_ora rd, val_ora rd']; exact go h.same t
  all_goals have ex' := ex.table _ h.spare (live.resolve_left Bool.false_ne_true)
  · rw [val_more rd, val_more rd']
    by_cases room : s.t.blocks.length + x.nb < C.blocks
    swap
    · exact (if_neg room).trans_le ((go (h.next h.sound rfl) t).trans_eq (if_neg room).symm)
    refine (if_pos room).trans_le (le_of_le_of_eq ?_ (if_pos room).symm)
    refine (val_sample ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans
      (box_more C g (by rw [t.blocks, List.length_map]; exact room) _)).symm)
    refine Hyb.avg_mono _ fun d => go (h.next (h.sound.grown x d) rfl) ⟨?_, t.used, t.mus, t.new, t.held⟩
    simp only [swapped, Up.Tries.grown, List.map_append, List.map_ofFn, t.blocks]; rfl
  · by_cases a : ∃ b, Ready C (R.at r) (added κ.table s.e) x s.t b
    swap
    · rw [serve_refused (not_exists.1 a), serve_refused fun b e => a ⟨b, swapped_ready.1 e⟩, val_pure, val_pure]
      exact go (h.next h.sound rfl) t
    obtain ⟨b, a⟩ := a
    have pos := card_pos.2 ((fits.each r).nonempty a.2.2.2.2.1)
    have w := summed_wide pos
    let T := added κ.table s.e
    rw [asks_moment H _ g fits fit ex' cap h.sound a, val_moment rd' _ (swapped_ready.2 a)]
    refine (Up.Held.Ideal.x pos (answer_ideal fits (fits_x fits fit ex' a.2.2.2.2.1 a.2.2.2.2.2) _) fun y e => F (some (T.A.app y + e),
      (κ, { s with t := s.t.after g T x b (T.A.app y + e, y, r, off), fixed := s.fixed || true }), more c .nonce)).trans_le ?_
    refine le_of_le_of_eq ?_ ((val_map ..).trans ((congrArg (Hop.val _ _ · _) (dif_pos w)).trans ((val_bind ..).trans (val_sample ..)))).symm
    refine Hyb.avg_mono _ fun k => le_of_le_of_eq ?_ ((val_map ..).trans
      (box_moment C g (t.ready (swapped_ready.2 a) _ w _) _)).symm
    refine Hyb.avg_mono _ fun y => ?_
    have t' := ((retabled (T' := T) t).after (g := g) pk x b _ w (halves k) y).2
    rw [swapped_after (y := (modq y.1, r, off)) fun _ _ => rfl] at t'
    refine (go (h.next (h.sound.after a _ fun _ c => ⟨a.2.2.2.2.1, a.2.2.2.2.2, c⟩).2 (more_h4 nofun)) (retabled t')).trans_eq ?_
    rw [show κ.k.pk.A = T.A from congrArg (·.A) pk, lowered, ← swapped_after fun o e => ?_]
    · rfl
    · rcases held_cases (κ := { κ with table := T }) (g := g) pk x b _ w (halves k) y with ⟨n, -⟩ | ⟨p, j, n, n'⟩
      · exact nomatch n.symm.trans e
      · obtain rfl := Option.some.inj (n.symm.trans e)
        exact congrArg (fun z : Option Sign.Held => (z.map (·.2.1.v), r, off)) n'
  · by_cases e : ∃ k, s.t.stage τ = .picked k
    swap
    · rw [serve_untold (not_exists.1 e), serve_untold fun k n => e (swapped_picked n), val_pure, val_pure]
      exact go (h.next h.sound rfl) t
    obtain ⟨k, e⟩ := e
    have ok := (h.sound.kept τ k (.inl e)).2
    rw [asks_tell H _ g fits fit ex' cap h.sound e, val_tell (k := swap (lower κ) k) _ (congrArg (swapStage _) e)]
    refine (Up.Held.Ideal.told (card_pos.2 ((fits.each _).nonempty ok.1)) (answer_ideal fits (fits_rest fits fit ex' ok).1 _) fun y =>
      F (some y, (κ, { s with t := s.t.set τ (.told k), fixed := s.fixed || true }), more c .value)).trans_le
      (le_of_le_of_eq ?_ ((val_map ..).trans (val_sample ..)).symm)
    refine Hyb.avg_mono _ fun y => (go (h.next (h.sound.told e).2 (more_h4 nofun)) ?_).trans_eq (by rw [lowered, ← swapped_set]; rfl)
    exact swapped_set (f := (·.y.1)) (.told k) ▸ t.told (congrArg (swapStage _) e)
  · by_cases e : ∃ k, s.t.stage τ = .picked k ∨ s.t.stage τ = .told k
    swap
    · rw [serve_unclosed (not_exists.1 e), serve_unclosed fun k n => e (swapped_live n), val_pure, val_pure]
      exact go (h.next h.sound rfl) t
    obtain ⟨k, e⟩ := e
    obtain ⟨rfl, ok⟩ := h.sound.kept τ k e
    obtain ⟨j, held⟩ := t.held _ (plain k) (e.imp (congrArg (swapStage _)) (congrArg (swapStage _)))
    have pos := card_pos.2 ((fits.each _).nonempty ok.1)
    have few : lockPlaces #k.x.set ≤ 64 * 256 := (places_mono (ok.1.card_le.trans (fits.each _).room.2)).trans (by decide)
    obtain ⟨-, f, f'⟩ := fits_rest fits fit ex' ok
    rw [asks_close H _ g fits fit ex' cap h.sound l' e, val_close (k := swap (lower κ) k) _ l'
      (e.imp (congrArg (swapStage _)) (congrArg (swapStage _)))]
    refine (close_law (S := R.at k.y.2.1) g (h := plain k) pos (answer_ideal fits (f _ _) _) (answer_ideal fits f' _) fun y =>
      F (some y, (κ, { s with t := s.t.set k.x.τ .over, fixed := s.fixed || true }), more (more c .lock) .response)).trans_le ?_
    refine le_of_le_of_eq ?_ ((congrArg (Hop.val _ _ · _) (dif_pos ⟨pos, rest_pos pos, few⟩)).trans
      ((yields_mult (rd'.yields _ _) _ _ _ _).trans ((val_bind ..).trans (val_sample ..)))).symm
    refine Hyb.avg_mono _ fun sd => le_of_le_of_eq ?_ ((val_bind ..).trans (val_sample ..)).symm
    refine Hyb.avg_mono _ fun w => le_of_le_of_eq ?_ ((val_bind ..).trans (box_lock C g held _)).symm
    refine Hyb.avg_mono _ fun b => le_of_eq_of_le (congrArg (avg · _) (congrArg _ (funext fun π => ?_))) (Hyb.avg_mono _ fun y => ?_)
    · exact congrArg (fun x => (wrappedDraw _ _ (Lock.mask _ _ _ _ x + _)).map _) (Fin.ofNat_val_eq_self (π.castLE few))
    refine le_of_le_of_eq (Hyb.avg_mono _ fun z => ?_) ((val_bind ..).trans (val_sample ..)).symm
    refine le_of_le_of_eq ?_ (val_masks g rd' ..).symm
    refine le_of_le_of_eq ?_ (val_pure ..).symm
    rw [show (swapped (lower κ) s.t).set k.x.τ .over = _ from swapped_set .over]
    refine go (h.next (h.sound.closed e).2.2 ((more_h4 (k := .response) nofun).trans (more_h4 nofun))) ?_
    exact t.put t.blocks t.used t.mus (v := .over) (congrArg Up.Tries.stage (swapped_set (t := s.t) .over).symm) rfl nofun nofun
theorem known_held : Known := fun fit small C H E S R eK a r α v B => by
  have := @top_countable E
  rw [← chance_comp, ← chance_comp]
  refine compare' (ν := Top.dist E) (floodedPart C R H _ v) (layeredPart C R H v) B B fun g => ?_
  rw [flooded_eq, layered_eq]
  refine (flooded_first ..).trans_le (le_of_le_of_eq (avg_le_avg fun κ hκ => ?_) (layered_first ..).symm)
  obtain ⟨table, pk⟩ := start_keys g hκ
  rw [table]
  by_cases ex : R.Exact κ
  · exact flooded_le H g v fit small r.fits r.tries ex pk _
  · refine (val_le_falls (fun s => if R.Exact s.1.1 then 1 else 0) ?_ ?_ _ _).trans ((if_neg ex).trans_le zero_le)
    · rintro o ⟨⟨κ, s⟩, c⟩
      refine (flooded_fin ..).trans_le ?_
      split_ifs with e
      exacts [Hyb.avg_le_one _ fun _ => PMF.coe_le_one _ _, by simp [e, avg]]
    · rintro x ⟨⟨κ, s⟩, c⟩
      exact (flooded_host ..).trans_le (le_trans (by exact le_rfl) (avg_const ..).le)
end Graupel.Proof.Two.Up.Held
