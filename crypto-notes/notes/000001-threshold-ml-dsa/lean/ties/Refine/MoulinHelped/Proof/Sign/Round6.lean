import Refine.MoulinHelped.Proof.Sign.Choose
import Refine.MoulinHelped.Proof.Sign.Round2
open Common MoulinHelped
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
/-- Round 6 sends the responses of the accepted attempts. -/
theorem round6 (hr : r = 4) {l} (el : l = liveOf ts (picked X H0 p mu wt)) (hl : LiveIs role keep pub (imageIn p ts) s.live.val l)
    (hp : PicksAre p.A wt (picked X H0 p mu wt) s.picks.val l) (hs : H.spread = false) (hn : H.l.live = l.length) :
    sign.Signing.round (X := X.ext) s b y ⦃ Goes X role pub H0 keep p ts mu 5 wt (takenAfter X H0 p ts mu wt (H.landingAt X x common).lst)
      (H.afterAt X o x common) (after5 H0.l.task l (chosen (picked X H0 p mu wt)) (H.landingAt X x common).r (H.landingAt X x common).lst) ⦄ := by
  subst hr
  let _ := X.ext
  have ph := h.after hb o x common
  have h32 : l.length ≤ 32 := hn ▸ h.phase.live
  have nd : l.Nodup := el ▸ h.asked.nodup.filter _
  have f0 : H.l.fields = [.echo "acc" H.l.task.partyList H.l.task.partyList [(false, l.length)]] := by rw [h.phase.fields h.asked, hn, h.phase.t]; rfl
  obtain ⟨rows, cuts⟩ := echo_rows (X := X) (h := false) (L := fpLaws) side_p ht.landed hs f0
  unfold sign.Signing.round sign.Signing.respond
  simp only [belongs_eq (h.phase.belongs hb.past h.ch) hb, req_true, try_ok, bind_tc_ok, ht.take, uncurry_apply_pair, ph.round ht.ch, Std.lift,
    LawfulMonad.bind_assoc]
  refine spec_bind (listed_spec hb.ch.group.sound.wide (t := H.l.task) (h.phase.t ▸ ph.t ▸ ht.ch.group) rows (by omega)) fun z hz => ?_
  have := opened_cases cuts hz
  rw [h.phase.t] at this
  rcases this with ⟨ea, rfl⟩ | ⟨a, v, ea, rfl, hv⟩ <;>
    simp only [after5, takenAfter, ea, Option.elim, try_ok, try_err, try_back, bind_tc_ok, LawfulMonad.bind_assoc, uncurry_apply_pair, ← el]
  · exact (spec_ok _).2 (failed h hb ht)
  refine spec_bind (respond_loop_spec (holdsP_tab.1 (holdsIn_p.1 hv))) fun marks hm => ?_
  have em : marks.val = l.map fun τ => decide ((a 0 (l.idxOf τ)).1 = 1) := by
    rw [hm]; exact List.ext_getElem (by simp) fun i h1 h2 => by simp [nd.idxOf_getElem]
  refine spec_bind (keep_spec { s with ch := c } marks.deref (by rw [Gate.deref_val, em, hl.length_eq]; simp)
    (by rw [Gate.deref_val, em, hp.length_eq]; simp)) fun s1 ⟨e1, e2, _, e3, e4⟩ => ?_
  rw [Gate.deref_val] at e3 e4
  have tk : marked marks.val l = takenOf l (a 0) := by rw [em, marked_map]; rfl
  have hl1 : LiveIs role keep pub (imageIn p ts) s1.live.val (takenOf l (a 0)) := by rw [e3, ← tk]; exact marked_rel hl _
  have hp1 : PicksAre p.A wt (picked X H0 p mu wt) s1.picks.val (takenOf l (a 0)) := by rw [e4, ← tk]; exact marked_rel hp _
  have t32 : (takenOf l (a 0)).length ≤ 32 := (List.length_filter_le ..).trans h32
  have hc1 : ChannelIs role false 0 s1.ch (H.afterAt X o x common) := e1 ▸ ht.ch
  have lst : (H.landingAt X x common).lst = (H.landingAt X x common).r.list := by simp only [Here.landingAt, hs]; rfl
  have tn : (H.afterAt X o x common).l.taken = (takenOf l (a 0)).length := by
    rw [(afterAt_parts (h.ne hb) o x common).2.2, h.phase.t, ← lst, ea, hn, ← tk, marked, List.length_map, ← List.countP_eq_length_filter, hm]
    conv_rhs => rw [show l.zip ((List.range l.length).map fun i => decide ((a 0 i).1 = 1)) =
      (List.range l.length).map fun i => (l.getD i 0, decide ((a 0 i).1 = 1)) from List.ext_getElem (by simp) fun i h1 h2 => by
        simp [show i < l.length by simpa using h2], List.countP_map]
    rfl
  generalize takenOf l (a 0) = taken at *
  simp only [Steer.LEN_L_eq, bind_tc_ok]
  refine spec_bind (count_spec _ (by simp) hl1.length_eq t32) fun n en => ?_
  replace en : n.val = 1280 * taken.length := en
  refine spec_bind (values_q_spec n) fun form hform => spec_bind hc1.group.olds_spec fun olds ho => ?_
  let body : Message G := { toCoordinator := zPoints taken (chosen (picked X H0 p mu wt)) keep }
  have ph2 := ph.sending body ∅ false false .other
  have fs : ((H.afterAt X o x common).sending body ∅ false false .other).l.fields = [.toCoordinator H0.l.task.partyList [(true, 1280 * taken.length)]] := by
    rw [ph2.fields h.asked, ← tn]; rfl
  refine spec_bind (plain_spec (l := ((H.afterAt X o x common).sending body ∅ false false .other).l)
    (f := .toCoordinator H0.l.task.partyList [(true, 1280 * taken.length)]) hc1.group rfl rfl (by rw [Gate.deref_val, ho, ph.t, ph2.t]; rfl)
    fun j _ => by rw [one_slice]; exact .cons (en ▸ hform) .nil) fun f hf => ?_
  refine spec_bind (points_z hb hc1 (ph.round hc1) hl1 hp1 t32 _) ?_
  rintro ⟨_, q⟩ hq
  simp only [uncurry_apply_pair, Moulin.secret_deref, bind_tc_ok, LawfulMonad.bind_assoc]
  refine spec_bind (entry_role (h := true) (L := fqLaws) side_q (role := role) (by rw [Gate.deref_val]; exact role_q hq) (by omega)) fun z ez => ?_
  refine spec_bind (message_one X fs hf (b := body) fun u _ => ez u) fun msg hm' => ?_
  simp only [bind_tc_ok, try_ok]
  have bl := ph.belongs hb.past hc1
  split <;> rename_i u
  · refine spec_mono (finish_empty (X := X) (s := s1) (m := msg) (by subst u; exact List.forall₂_nil_right_iff.1 hl1)) ?_
    rintro ⟨e, _⟩ ⟨he, rfl⟩
    exact ⟨rfl, he, bl, e1 ▸ ht.closed, by subst u; exact List.forall₂_nil_right_iff.1 hl1⟩
  have hc2 : ChannelIs role false 0 s1.ch ((H.afterAt X o x common).sending body ∅ false false .other) := hc1.sending ..
  have fl := ph2.flies (role := role) hb h.asked (fun _ => tn.trans_le t32) (.inl rfl) fun _ _ _ u => by rw [fs] at u; simp at u
  refine spec_mono (finish_sent (live_ne hl1 u) hc2 ph2 fl (by rw [fs]; simp) hm') ?_
  rintro e ⟨v, ev, he⟩
  rw [if_neg (by omega)] at he
  have last : ((H.afterAt X o x common).sending body ∅ false false .other).IsLast := by
    simp [Here.IsLast, fs, ph2.attempts, h.asked.ne]
  refine ⟨v, ev, by simp, ?_⟩
  show if _ then _ else _
  rw [if_pos last]
  refine ⟨he.1, ?_⟩
  unfold Final
  split_ifs at he ⊢
  · rw [he.2]
    exact ⟨bl, ⟨hc2.fields .., ⟨hm', by rw [fs]; simp⟩, fl, e2 ▸ h.digest⟩, t32, fs, hl1, hp1⟩
  · exact ⟨⟨he.2.2.1 ▸ bl.1, he.2.2.2 ▸ bl.2⟩, he.2.1⟩
end Refine.Helped.Sign
