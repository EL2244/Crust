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
/-- Round 5 lists the accept bits. -/
theorem round5 (hr : r = 3) {l} (el : l = liveOf ts (picked X H0 p mu wt)) (ne : l ≠ []) (hl : LiveIs role keep pub (imageIn p ts) s.live.val l)
    (hp : PicksAre p.A wt (picked X H0 p mu wt) s.picks.val l) (hs : H.spread = false) (hn : H.l.live = l.length) {taken} :
    sign.Signing.round (X := X.ext) s b y ⦃ Goes X role pub H0 keep p ts mu 4 wt taken (H.afterAt X o x common)
      (after4 H0.l.task H0.l.party l (chosen (picked X H0 p mu wt)) (H.landingAt X x common).r (H.landingAt X x common).lst) ⦄ := by
  subst hr
  let _ := X.ext
  have ph := h.after hb o x common
  have h32 : l.length ≤ 32 := hn ▸ h.phase.live
  have nd : l.Nodup := el ▸ h.asked.nodup.filter _
  have f0 : H.l.fields = [.echo "gv" H.l.task.partyList H.l.task.partyList [(false, l.length)]] := by rw [h.phase.fields h.asked, hn, h.phase.t]; rfl
  obtain ⟨rows, cuts⟩ := echo_rows (X := X) (h := false) (L := fpLaws) side_p ht.landed hs f0
  unfold sign.Signing.round
  simp only [belongs_eq (h.phase.belongs hb.past h.ch) hb, req_true, try_ok, bind_tc_ok, ht.take, uncurry_apply_pair, ph.round ht.ch, Std.lift]
  refine spec_bind (listed_spec hb.ch.group.sound.wide (t := H.l.task) (h.phase.t ▸ ph.t ▸ ht.ch.group) rows (by omega)) fun z hz => ?_
  have := opened_cases cuts hz
  rw [h.phase.t] at this
  rcases this with ⟨ea, rfl⟩ | ⟨a, v, ea, rfl, hv⟩ <;> simp only [after4, ea, Option.elim, try_ok, try_err, try_back, bind_tc_ok]
  · exact (spec_ok _).2 (failed h hb ht)
  refine spec_bind (points_acc (s := { s with ch := c }) hb ht.ch (ph.round ht.ch) hl nd h32 (v := a 0)
    (by rw [Gate.deref_val]; exact holdsIn_p.1 hv)) ?_
  rintro ⟨q, _⟩ hq
  simp only [uncurry_apply_pair, Moulin.secret_deref, bind_tc_ok]
  let m := listSent H0.l.task H0.l.party (accPoints H0.l.task l (a 0)) (.accept (gvOf l (a 0)))
  have ph2 := ph.sending (m.body keep) m.echo m.lists m.spread m.step
  have lv : ((H.afterAt X o x common).sending (m.body keep) m.echo m.lists m.spread m.step).l.live = l.length :=
    (afterAt_parts (h.ne hb) o x common).1.trans hn
  have fs : ((H.afterAt X o x common).sending (m.body keep) m.echo m.lists m.spread m.step).l.fields =
    [.echo "acc" H0.l.task.partyList H0.l.task.partyList [(false, l.length)]] := by rw [ph2.fields h.asked, lv]; rfl
  have own (j) : (m.body keep).entry j = accPoints H0.l.task l (a 0) keep := if_pos hb.old
  have ln : s.live.len.val = l.length := by simpa using hl.length_eq
  refine spec_bind (list_spec (h := false) (L := fpLaws) X side_p ht.ch (H' := (H.afterAt X o x common).sending (m.body keep) m.echo m.lists m.spread m.step)
    rfl rfl (ph.t ▸ hb.plain.1) (w := "acc") _ _ (by rw [fs, ln, ph.t]) (by simp [Array.make]; rfl) _ (b := m.body keep) (by omega)
    (by rw [Gate.deref_val, ln, own]; exact role_p hq)) fun msg hm => ?_
  refine goes_on (m := m) (s := { s with ch := c }) hb h.asked (by omega) ph ht.ch (live_ne hl ne) h.digest rfl Bool.false_ne_true
    (not_last fs ph2.party hb) (no_spread fs) hm (fun _ => back_list (ph2.ok hb h.asked (by omega)) rfl fs ph2.party hb ?_)
    fun ch => .five el ne hl hp rfl lv
  show (m.body keep).entry _ = MoulinMajority.cut _ ((m.body keep).entry _)
  rw [own]; exact cut_byAttempt_one ..
end Refine.Helped.Sign
