import Refine.MoulinHelped.Proof.Sign.Round2
open Common MoulinMajority MoulinMajority.Check MoulinHelped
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
/-- Round 3 lists the own symbols of w. -/
theorem round3 (hr : r = 1) (hl : LiveIs role keep pub (imageIn p ts) s.live.val ts) (hp : s.picks.val = []) (hs : H.spread = true)
    (ho : role ≠ .follower → HoldsQ s.own.val (H0.l.task.groups (1536 * ts.length)) (H.l.last.entry H.l.party))
    (hc : role ≠ .follower → H.l.last.entry H.l.party = cut (0, H0.l.task.groups (1536 * ts.length)) (H.l.last.entry H.l.party)) {l taken}
    (e : if role = .follower then (fit G.point H0.l.task.parties H0.l.task.f l).isSome = true else l = (H.landingAt X x common).lst) :
    sign.Signing.round (X := X.ext) s b y ⦃ Goes X role pub H0 keep p ts mu 2 wt taken (H.afterAt X o x common)
      (after2 H0.l.task H0.l.party p ts mu (H.landingAt X x common).r l) ⦄ := by
  subst hr
  let _ := X.ext
  have ph := h.after hb o x common
  have h32 := h.asked.le
  have f0 : H.l.fields = [.batched "w" (true, 1536 * ts.length)] := h.phase.fields h.asked
  have g := (groups_bounds H0.l.task (1536 * ts.length)).1
  unfold sign.Signing.round sign.Signing.symbols
  simp only [belongs_eq (h.phase.belongs hb.past h.ch) hb, req_true, try_ok, bind_tc_ok, ht.take, uncurry_apply_pair, ph.round ht.ch, Std.lift,
    Moulin.secret_deref, Steer.LEN_K_eq, LawfulMonad.bind_assoc]
  refine spec_bind (count_spec _ (by simp) hl.length_eq h32) fun n en => ?_
  replace en : n.val = 1536 * ts.length := en
  refine spec_bind (symbol_form_spec (h := true) (L := fqLaws) side_q ht.ch.group n) fun form hform => ?_
  rw [ph.t, en] at hform
  refine spec_bind (Pₘ := fun z => (fit G.point H0.l.task.parties H0.l.task.f l = none ∧ z = .Err .Inconsistent) ∨ ∃ a, ∃ v : alloc.vec.Vec U32,
    fit G.point H0.l.task.parties H0.l.task.f l = some a ∧ z = .Ok v ∧
      if role = .follower then v.val = [] else HoldsIn (m := modulus true) fqLaws true v.val (H0.l.task.groups (1536 * ts.length)) (a 0)) ?_ ?_
  · refine spec_mono (own_symbols_spec (h := true) (L := fqLaws) hb.ch.group.sound.wide side_q copies_q ht.ch ht.landed (h.phase.t.trans ph.t.symm)
      (h.phase.party.trans ph.party.symm) (h.phase.t ▸ hb.plain.1) (h.phase.t ▸ hb.plain.2.1) f0 (by omega) _
      fun u => by rw [Gate.deref_val, h.phase.t]; exact holdsIn_q.2 (ho u)) fun z hz => ?_
    split_ifs at e hz ⊢ with u
    · obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 e
      obtain ⟨v, rfl, ev⟩ := hz
      exact .inr ⟨a, v, ea, rfl, ev⟩
    · have el : l = H.l.received x false := by rw [e]; simp only [Here.landingAt, hs, if_true]; rfl
      have := opened_cases (spread_cut ht.landed (h.phase.t ▸ hb.plain.1) f0 (h.phase.t ▸ hc u) (h.phase.t ▸ h.phase.party ▸ hb.old)) hz
      rwa [← el, h.phase.t] at this
  rintro _ (⟨ea, rfl⟩ | ⟨a, v, ea, rfl, hv⟩) <;> simp only [after2, ea, Option.elim, try_ok, try_err, try_back, bind_tc_ok, LawfulMonad.bind_assoc]
  · exact (spec_ok _).2 (failed h hb ht)
  let m := listSent H0.l.task H0.l.party (fun _ => cat (ceilDiv 0 (H0.l.task.f + 1), H0.l.task.groups (1536 * ts.length)) (a 0) 0) .other
  have ph2 := ph.sending (m.body keep) m.echo m.lists m.spread m.step
  have fs : ((H.afterAt X o x common).sending (m.body keep) m.echo m.lists m.spread m.step).l.fields =
    [.echo "w listed" H0.l.task.partyList H0.l.task.partyList [(true, H0.l.task.groups (1536 * ts.length))]] := ph2.fields h.asked
  have p0 : ceilDiv 0 (H0.l.task.f + 1) = 0 := by simp [ceilDiv]
  have own (j) : (m.body keep).entry j = cat (0, H0.l.task.groups (1536 * ts.length)) (a 0) 0 := by
    show (if _ ∈ _ then _ else _) = _
    rw [if_pos hb.old, p0]
  refine spec_bind (echo_spec (l := ((H.afterAt X o x common).sending (m.body keep) m.echo m.lists m.spread m.step).l) (w := "w listed")
    ht.ch.group (by simp [Array.make]; rfl) (by rw [one_slice]; exact .cons hform .nil)) fun f hf => ?_
  refine spec_bind (entry_role (h := true) (L := fqLaws) side_q (role := role) (z := cat (0, H0.l.task.groups (1536 * ts.length)) (a 0) 0) (by
    rw [Gate.deref_val]; split_ifs at hv ⊢
    · exact hv
    · exact HoldsIn.congr hv fun k hk => by rw [half_cat, if_pos (by simpa using hk)]) (by omega)) fun z ez => ?_
  rw [ph2.t, hb.holders] at hf
  refine spec_bind (message_one X fs hf (b := m.body keep) fun u _ => by rw [ez u, Here.entryAt, echo_entry, own]) fun msg hm => ?_
  refine goes_on (m := m) (s := { s with ch := c }) hb h.asked (by omega) ph ht.ch (live_ne hl h.asked.ne) h.digest rfl Bool.false_ne_true
    (not_last fs ph2.party hb) (no_spread fs) hm (fun _ => back_list (ph2.ok hb h.asked (by omega)) rfl fs ph2.party hb ?_) fun ch => .three hl hp rfl
  show (m.body keep).entry _ = cut _ ((m.body keep).entry _)
  rw [own]; funext k; simp only [cut, cat, span]; by_cases u : k < H0.l.task.groups (1536 * ts.length) <;> simp [u]
end Refine.Helped.Sign
