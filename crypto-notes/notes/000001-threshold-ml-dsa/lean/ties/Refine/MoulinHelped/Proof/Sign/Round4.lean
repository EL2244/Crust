import Refine.MoulinHelped.Proof.Sign.Choose
import Refine.MoulinHelped.Proof.Sign.Round2
open Common MoulinMajority MoulinHelped
/-! # The rounds of an online phase -/
noncomputable section
namespace Refine.Helped.Sign
open Rust hiding le span_loop slice_eq array_eq
open Classical Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {pub : ℕ → ℕ → Fq} {H0 H : Here G} {keep : OutputShares} {p : ReadyBatch} {ts : List ℕ} {mu : Bytes}
  {r : ℕ} {wt} {s : sign.Signing} {k : Rest G} {b : sign.Batch} {y : Slice U8} {o : Host} {x : Cut G} {common : Bytes} {d c}

variable (h : SignAt X role pub H0 keep p ts mu r wt s H k) (hb : Loaded role b H0 keep p) (ht : Took X role s H y o x common d c)
include h hb ht
/-- Round 4 picks the challenges and lists the masked statistics. -/
theorem round4 (hr : r = 2) (hl : LiveIs role keep pub (imageIn p ts) s.live.val ts) (hp : s.picks.val = []) (hs : H.spread = false) {taken} :
    sign.Signing.round (X := X.ext) s b y ⦃ Goes X role pub H0 keep p ts mu 3 (digitsAfter H0 p ts 2 wt (H.landingAt X x common).lst) taken
      (H.afterAt X o x common) (answered X (after3 H0.l.task H0.l.party p ts mu (H.landingAt X x common).r (H.landingAt X x common).lst)) ⦄ := by
  subst hr
  let I := X.ext
  have ph := h.after hb o x common
  have h32 := h.asked.le
  have g := (groups_bounds H0.l.task (1536 * ts.length)).1
  have f0 : H.l.fields = [.echo "w listed" H.l.task.partyList H.l.task.partyList [(true, H.l.task.groups (1536 * ts.length))]] := by
    rw [h.phase.fields h.asked, h.phase.t]; rfl
  obtain ⟨rows, cuts⟩ := echo_rows (X := X) (h := true) (L := fqLaws) side_q ht.landed hs f0
  unfold sign.Signing.round sign.Signing.pick
  simp only [belongs_eq (h.phase.belongs hb.past h.ch) hb, req_true, try_ok, bind_tc_ok, ht.take, uncurry_apply_pair, ph.round ht.ch, Std.lift,
    LawfulMonad.bind_assoc, Steer.LEN_K_eq]
  refine spec_bind (count_spec _ (by simp) hl.length_eq h32) fun n en => ?_
  replace en : n.val = 1536 * ts.length := en
  refine spec_bind (gathered_spec hb.ch.group.sound.wide (t := H.l.task) (h.phase.t ▸ ph.t ▸ ht.ch.group) n (by omega) (en ▸ rows)) fun z hz => ?_
  rw [en] at hz
  have := opened_cases cuts hz
  rw [h.phase.t] at this
  rcases this with ⟨ea, rfl⟩ | ⟨a, v, ea, rfl, hv⟩ <;>
    simp only [after3, answered, digitsAfter, ea, Option.elim, try_ok, try_err, try_back, bind_tc_ok, LawfulMonad.bind_assoc, uncurry_apply_pair, if_true]
  · exact (spec_ok _).2 (failed h hb ht)
  refine spec_bind (to_vec_spec _) fun nm enm => ?_
  replace enm : bytes nm.val = text "gv" := by rw [enm]; simp [Array.make]; rfl
  have nd := h.asked.nodup
  have dig (i : ℕ) (hi : i < ts.length) : digitsOf H0.l.task p ts a ts[i] =
      some (enc' 14 fun k => (a ((1536 * i + k) % (H0.l.task.f + 1)) ((1536 * i + k) / (H0.l.task.f + 1))).2 + imageIn p ts ts[i] k) := by
    rw [digitsOf, List.idxOf?_eq_some_iff.2 ⟨hi, rfl, fun j hj u => absurd (nd.getElem_inj_iff.1 u) (by omega)⟩, Option.map_some]
    congr 2; funext k
    have := k.isLt
    simp only [wOf, cut]; rw [if_pos (by nlinarith)]
  have off (τ) (hτ : τ ∉ ts) : digitsOf H0.l.task p ts a τ = none := by rw [digitsOf, List.idxOf?_eq_none_iff.2 hτ]; rfl
  generalize digitsOf H0.l.task p ts a = wt' at dig off ⊢
  refine spec_bind (pick_loop_spec hb s.mu hl h32 (holdsQ_tab.1 (holdsIn_q.1 hv)) (fun τ => (wt' τ).getD 0)
    (fun i hi => by rw [dig i hi]; rfl) s.picks hp nm (by rw [← bytes_length, enm]; decide)) ?_
  rintro ⟨picks, marks, called⟩ ⟨r1, r2, r3⟩
  dsimp only at r1 r2 r3
  have got (τ) (hτ : τ ∈ ts) : Steer.steerOf H0.l.task.row I.toExt.H p.A (bytes s.mu.val) ((wt' τ).getD 0) = picked X H0 p mu wt' τ ∧
      wt' τ = some ((wt' τ).getD 0) := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
    rw [picked, pickAt, if_pos (h.asked.low _ hτ), dig i hi, h.digest]; exact ⟨rfl, rfl⟩
  replace r1 : List.Forall₂ (fun u τ => Option.Rel (Steer.PickIs p.A ((wt' τ).getD 0)) u (picked X H0 p mu wt' τ)) picks.val ts :=
    rel_mem r1 fun u τ hτ e => (got τ hτ).1 ▸ e
  have em : marks.val = ts.map fun τ => decide (chosen (picked X H0 p mu wt') τ ≠ none) := by
    rw [r2]; refine List.map_congr_left fun τ hτ => ?_
    rw [(got τ hτ).1, chosen]
    cases picked X H0 p mu wt' τ <;> simp
  simp only [uncurry_apply_pair, LawfulMonad.bind_assoc]
  refine spec_bind (keep_spec { s with ch := c, picks := picks } marks.deref (by rw [Gate.deref_val, em, hl.length_eq]; simp)
    (by rw [Gate.deref_val, em, r1.length_eq]; simp)) fun s1 ⟨e1, e2, _, e3, e4⟩ => ?_
  rw [Gate.deref_val] at e3 e4
  have tk : marked marks.val ts = liveOf ts (picked X H0 p mu wt') := by rw [em, marked_map]; rfl
  have hl1 : LiveIs role keep pub (imageIn p ts) s1.live.val (liveOf ts (picked X H0 p mu wt')) := by rw [e3, ← tk]; exact marked_rel hl _
  have hp1 : PicksAre p.A wt' (picked X H0 p mu wt') s1.picks.val (liveOf ts (picked X H0 p mu wt')) := by
    have := marked_rel r1 marks.val
    rw [← e4, tk] at this
    refine rel_mem this fun u τ hτ e => ?_
    obtain ⟨m1, m2⟩ := List.mem_filter.1 hτ
    have g1 := got τ m1
    rw [chosen] at m2
    generalize picked X H0 p mu wt' τ = z at e m2 g1
    cases e with
    | none => simp at m2
    | some e => exact ⟨_, _, _, rfl, g1.2, rfl, e, steer_small g1.1⟩
  have mem (τ) : τ ∈ liveOf ts (picked X H0 p mu wt') ↔ τ < 32 ∧ decide (chosen (picked X H0 p mu wt') τ ≠ none) = true := by
    refine List.mem_filter.trans ⟨fun u => ⟨h.asked.low _ u.1, u.2⟩, fun u => ⟨by_contra fun w => ?_, u.2⟩⟩
    simp [chosen, picked, pickAt, off τ w] at u
  have all := rising_eq (h.asked.rises.filter _) mem
  have hc1 : ChannelIs role false 0 s1.ch (H.afterAt X o x common) := e1 ▸ ht.ch
  have nm1 : bytes called.val = text "gv" ++ Here.picksOf (chosen (picked X H0 p mu wt')) := by
    rw [r3, enm]; congr 1
    let B (τ : ℕ) : Bytes := (chosen (picked X H0 p mu wt') τ).elim [] chalBytes
    have z (τ) (u : ¬ decide (chosen (picked X H0 p mu wt') τ ≠ none) = true) : B τ = [] := by
      simp only [B, show chosen (picked X H0 p mu wt') τ = none by simpa using u, Option.elim]
    refine (List.flatMap_congr (g := B) fun τ hτ => ?_).trans ((flatMap_filter _ B ts fun τ _ => z τ).symm.trans ?_)
    · rw [(got τ hτ).1]
      simp only [B, chosen]; cases picked X H0 p mu wt' τ <;> simp only [Option.elim, Option.map]
    · exact (congrArg (List.flatMap B) all).trans (flatMap_filter _ B _ fun τ _ => z τ)
  have cnt : (List.range 32).countP (fun τ => decide (chosen (picked X H0 p mu wt') τ ≠ none)) = (liveOf ts (picked X H0 p mu wt')).length := by
    rw [List.countP_eq_length_filter, ← all]; rfl
  unfold fourth
  generalize el : liveOf ts (picked X H0 p mu wt') = l at *
  have l32 : l.length ≤ 32 := cnt ▸ List.countP_le_length.trans (by simp)
  simp only [try_ok, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (points_gv hb hc1 (ph.round hc1) hl1 hp1 l32 _) ?_
  rintro ⟨q, _⟩ hq
  simp only [uncurry_apply_pair, Moulin.secret_deref, bind_tc_ok]
  let m := listSent H0.l.task H0.l.party (gvPoints H0.l.task p l (chosen (picked X H0 p mu wt'))) (.testValue (chosen (picked X H0 p mu wt')))
  have ph2 := ph.sending (m.body keep) m.echo m.lists m.spread m.step
  have lv : ((H.afterAt X o x common).sending (m.body keep) m.echo m.lists m.spread m.step).l.live = l.length := cnt
  have fs : ((H.afterAt X o x common).sending (m.body keep) m.echo m.lists m.spread m.step).l.fields =
    [.echo "gv" H0.l.task.partyList H0.l.task.partyList [(false, l.length)]] := by rw [ph2.fields h.asked, lv]; rfl
  have own (j) : (m.body keep).entry j = gvPoints H0.l.task p l (chosen (picked X H0 p mu wt')) keep := if_pos hb.old
  have ln : s1.live.len.val = l.length := by simpa using hl1.length_eq
  refine spec_bind (list_spec (h := false) (L := fpLaws) X side_p hc1 (H' := (H.afterAt X o x common).sending (m.body keep) m.echo m.lists m.spread m.step)
    rfl rfl (ph.t ▸ hb.plain.1) (w := "gv") _ _ (by rw [fs, ln, ph.t]) (by rw [Gate.deref_val]; exact nm1) _ (b := m.body keep) (by omega)
    (by rw [Gate.deref_val, ln, own]; exact role_p hq)) fun msg hm => ?_
  split <;> rename_i u
  · refine spec_mono (finish_empty (X := X) (s := s1) (m := msg) (by subst u; exact List.forall₂_nil_right_iff.1 hl1)) ?_
    rintro ⟨e, _⟩ ⟨he, rfl⟩
    exact ⟨rfl, he, ph.belongs hb.past hc1, e1 ▸ ht.closed, by subst u; exact List.forall₂_nil_right_iff.1 hl1⟩
  refine goes_on (m := m) (s := s1) hb h.asked (by omega) ph hc1 (live_ne hl1 u) (e2 ▸ h.digest) rfl Bool.false_ne_true
    (not_last fs ph2.party hb) (no_spread fs) hm (fun _ => back_list (ph2.ok hb h.asked (by omega)) rfl fs ph2.party hb ?_)
    fun ch => .four el.symm u hl1 hp1 rfl lv
  show (m.body keep).entry _ = cut _ ((m.body keep).entry _)
  rw [own]; exact cut_byAttempt_one ..
end Refine.Helped.Sign
