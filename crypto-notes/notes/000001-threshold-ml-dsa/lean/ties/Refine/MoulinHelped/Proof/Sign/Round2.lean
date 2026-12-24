import Refine.MoulinHelped.Proof.Sign.Opens
import Refine.MoulinHelped.Proof.Wire.Back
import MoulinMajority.Proof.AlgVals
open Common MoulinMajority MoulinHelped
/-! # The rounds of an online phase -/
noncomputable section
namespace Refine.Helped.Sign
open Rust hiding le span_loop slice_eq array_eq
open Classical Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {pub : ℕ → ℕ → Fq} {H0 H : Here G} {keep : OutputShares} {p : ReadyBatch} {ts : List ℕ} {mu : Bytes}
  {r : ℕ} {wt} {s : sign.Signing} {k : Rest G} {b : sign.Batch} {y : Slice U8} {o : Host} {x : Cut G} {common : Bytes} {d c}

instance (h : Bool) : Fact (modulus h).Prime := by
  cases h
  exacts [inferInstanceAs (Fact Moulin.P.Prime), inferInstanceAs (Fact q.Prime)]
theorem SignAt.after (h : SignAt X role pub H0 keep p ts mu r wt s H k) (hb : Loaded role b H0 keep p) (o x common) :
    InPhase H0 ts (r + 1) (H.afterAt X o x common) := h.phase.afterAt hb.past o x common
theorem SignAt.ne (h : SignAt X role pub H0 keep p ts mu r wt s H k) (hb : Loaded role b H0 keep p) : H.l.n ≠ 0 := by
  have := hb.past; rw [h.phase.n]; omega
theorem live_ne {img l} {v : List (Option sign.Attempt)} (h : LiveIs role keep pub img v l) (hl : l ≠ []) : v ≠ [] := by
  rintro rfl; cases h; exact hl rfl
theorem count_spec (w : Usize) {v : alloc.vec.Vec (Option sign.Attempt)} {n : ℕ} (hw : w.val ≤ 1536) (h : v.val.length = n) (h32 : n ≤ 32) :
    w * v.len ⦃ i => i.val = w.val * n ⦄ := by
  have : v.len.val = n := by simpa using h
  have : w.val * n ≤ 1536 * 32 := Nat.mul_le_mul hw h32
  step as ⟨i, e⟩
  scalar_tac
theorem role_q {l : List U32} {n z} (h : if role = .follower then l = [] else HoldsQ l n z) :
    if role = .follower then l = [] else HoldsIn (m := modulus true) fqLaws true l n z := by
  split_ifs at h ⊢
  exacts [h, holdsIn_q.2 h]
theorem role_p {l : List U64} {n z} (h : if role = .follower then l = [] else HoldsP l n z) :
    if role = .follower then l = [] else HoldsIn (m := modulus false) fpLaws false l n z := by
  split_ifs at h ⊢
  exacts [h, holdsIn_p.2 h]
theorem not_last {H : Here G} {w F} (hf : H.l.fields = [.echo w H0.l.task.partyList H0.l.task.partyList F]) (e : H.l.party = H0.l.party)
    (hb : Loaded role b H0 keep p) : ¬ H.IsLast := by
  simp [Here.IsLast, hf, e, mem_olds.2 hb.old]
/-- A round that sends the message of m and waits again. -/
theorem goes_on {H1 : Here G} {m : Outgoing G OutputShares} {k' taken msg} (hb : Loaded role b H0 keep p) (ha : Asked ts) (r5 : r < 5)
    (ph : InPhase H0 ts r H1) (hc : ChannelIs role false 0 s.ch H1) (hl : s.live.val ≠ []) (hu : bytes s.mu.val = mu)
    (he : m.echo = H0.l.task.parties) (hk : ¬ (m.step matches .commit)) : let H2 := H1.sending (m.body keep) m.echo m.lists m.spread m.step
    ¬ H2.IsLast → (role = .live → ∀ w x, .batched w x ∈ H2.l.fields → ∀ j ∈ H2.l.task.parties,
      H2.l.last.entry j = codeword H2.l.task.f (cut (span x) H2.l.last.toCoordinator) (G.point j)) →
    MessageIs X role H2 (m.body keep) msg → (role = .live → H2.ReadsBack X) →
    (∀ ch, Holds X role pub H0 keep p ts mu wt { s with ch := ch } H2 r k') →
    finish X s msg ⦃ Goes X role pub H0 keep p ts mu r wt taken H1 (.send m k') ⦄ := by
  intro H2 last sp hm back holds
  have ph2 : InPhase H0 ts r H2 := ph.sending ..
  have hc2 : ChannelIs role false 0 s.ch H2 := hc.sending ..
  have fl : Flies role H2 := ph2.flies hb ha (by omega) (.inr he) sp
  have fs : H2.l.fields ≠ [] ∧ ∀ f ∈ H2.l.fields, ¬ (f matches .nonces | .ciphertexts .. | .octets _) := by
    rw [ph2.fields ha]
    match r, r5 with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [onlineRounds]
  refine spec_mono (finish_sent hl hc2 ph2 fl fs.2 hm) ?_
  rintro e ⟨v, ev, h⟩
  rw [if_pos r5] at h
  subst h
  exact ⟨v, ev, hk, by rw [if_neg last]; exact ⟨rfl, ⟨hc2.fields .., ⟨hm, fs.1⟩, fl, hu⟩, back, ha, ph2, holds _⟩⟩
theorem back_list {H2 : Here G} {w h n} (ok : RoundOk H2.l) (hs : H2.spread = false) (hf : H2.l.fields = [.echo w H0.l.task.partyList H0.l.task.partyList [(h, n)]])
    (e : H2.l.party = H0.l.party) (hb : Loaded role b H0 keep p)
    (hc : H2.l.last.entry H2.l.party = cut (span (h, n)) (H2.l.last.entry H2.l.party)) : H2.ReadsBack X :=
  back_of_cut X ok hs (f := .echo w H0.l.task.partyList H0.l.task.partyList [(h, n)]) (hf ▸ List.mem_singleton_self _) rfl nofun (by rw [e]; exact mem_olds.2 hb.old) (by rw [echo_entry, span_one]; exact hc)
theorem no_spread {H2 : Here G} {w a a' F} (hf : H2.l.fields = [.echo w a a' F]) {P : String → Bool × ℕ → Prop} :
    role = .live → ∀ w x, .batched w x ∈ H2.l.fields → P w x := fun _ _ _ u => by rw [hf] at u; simp at u
theorem failed (h : SignAt X role pub H0 keep p ts mu r wt s H k) (hb : Loaded role b H0 keep p) (ht : Took X role s H y o x common d c)
    {r' wt' taken H'} : Goes X role pub H0 keep p ts mu r' wt' taken H' .fail (.Err .Inconsistent, { s with ch := c }) :=
  ⟨rfl, (h.after hb o x common).belongs hb.past ht.ch, ht.closed⟩

variable (h : SignAt X role pub H0 keep p ts mu r wt s H k) (hb : Loaded role b H0 keep p) (ht : Took X role s H y o x common d c)
include h hb ht
/-- Round 2 spreads the images of the masks. -/
theorem round2 (hr : r = 0) (hl : LiveIs role keep pub (imageIn p ts) s.live.val ts) (hp : s.picks.val = []) {taken} :
    sign.Signing.round (X := X.ext) s b y ⦃ Goes X role pub H0 keep p ts mu 1 wt taken (H.afterAt X o x common)
      (.send (spreadSent H0.l.task p ts) (after2 H0.l.task H0.l.party p ts mu)) ⦄ := by
  subst hr
  let _ := X.ext
  have ph := h.after hb o x common
  have h32 := h.asked.le
  unfold sign.Signing.round
  simp only [belongs_eq (h.phase.belongs hb.past h.ch) hb, req_true, try_ok, bind_tc_ok, ht.take, uncurry_apply_pair, ph.round ht.ch, Std.lift]
  refine spec_bind (points_w (X := X.ext) (s := { s with ch := c }) hb ht.ch (ph.round ht.ch) hl h32 _) ?_
  rintro ⟨_, q⟩ hq
  simp only [uncurry_apply_pair, Moulin.secret_deref, bind_tc_ok, Steer.LEN_K_eq]
  refine spec_bind (count_spec _ (by simp) hl.length_eq h32) fun n en => ?_
  replace en : n.val = 1536 * ts.length := en
  let m := spreadSent H0.l.task p ts
  have ph2 := ph.sending (m.body keep) m.echo m.lists m.spread m.step
  have fs := ph2.fields h.asked
  refine spec_bind (open_spread_spec (h := true) (L := fqLaws) X side_q ht.ch (H' := (H.afterAt X o x common).sending (m.body keep) m.echo m.lists m.spread m.step)
    rfl (w := "w") _ n (by rw [fs, en]; rfl) (by simp [Array.make]; rfl) _ (b := m.body keep) (x := wPoints p ts keep) (by omega)
    (by rw [en]; rfl) (by rw [Gate.deref_val, en]; exact role_q hq)) ?_
  rintro ⟨msg, own⟩ ⟨hm, ho⟩
  refine goes_on (m := m) (s := { s with ch := c, own := own }) hb h.asked (by omega) ph ht.ch (live_ne hl h.asked.ne) h.digest rfl Bool.false_ne_true
    (by simp [Here.IsLast, show _ = _ from fs, onlineRounds]) (fun _ w z u j hj => ?_) hm (fun _ => back_of_spread X rfl (ph2.t ▸ hb.plain.1))
    fun ch => .two hl hp rfl fun u => ?_
  · rw [show _ = _ from fs] at u
    obtain ⟨-, rfl⟩ : w = "w" ∧ z = (true, 1536 * ts.length) := by simpa [onlineRounds] using u
    rw [ph2.t] at hj ⊢
    show (if j ∈ _ then _ else _) = codeword _ (cut (0, _) (cut (0, _) _)) _
    rw [if_pos hj, cut_cut]; simp
  · rw [if_neg u, en, ph.t, ph.party] at ho
    replace ho := holdsIn_q.1 ho
    rw [ph2.party, show ((H.afterAt X o x common).sending (m.body keep) m.echo m.lists m.spread m.step).l.last.entry H0.l.party = _ from if_pos hb.old]
    exact ⟨ho, symbols_cut ..⟩
end Refine.Helped.Sign
