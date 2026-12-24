import Refine.MoulinHelped.Proof.Prepare.Start
import Refine.MoulinHelped.Proof.Prepare.Turn
open Common MoulinMajority MoulinHelped
/-! # A follower and a replay of a batch meet what the coordinator uses of them -/
noncomputable section
namespace Refine.Helped
namespace Prep
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ
variable {G : Setup} (X : Tables) (role : Role) (key : KeyInfo) (t : MoulinHelped.Task G) (parts : List Bytes) (At : prepare.Either → Here G → EarlyRest G → Prop)

def wordAt (H : Here G) : Vals := (H.reply (if t.slots = 0 then 4 else 7)).word
def CourseAt (s : Batcher) (H : Here G) : Course G → Prop
  | .early k => H.l.task = t ∧ H.l.parts = parts ∧ EarlyAt X role key 0 At s H k
  | .locked κ => H.l.task = t ∧ LockedAt X role key 0 s H κ
  | .spread κ => H.l.task = t.afterCommit ∧ 7 ≤ H.past.length ∧ Holding X role s.early.ch H ∧ ∃ keep o own, s.stage = .Spread o own ∧
      Lately X role key keep (wordAt t H) κ.revealed s o H 17 ∧ OwnSymbols role own H
  | .listed κ => H.l.task = t.afterCommit ∧ 7 ≤ H.past.length ∧ Holding X role s.early.ch H ∧ ∃ keep o, s.stage = .Listed o ∧
      Lately X role key keep (wordAt t H) κ.revealed s o H 18 ∧ H.spread = false
variable {X role key t parts At}
theorem wordAt_cons {H H' : Here G} {r} (e : H'.past = r :: H.past) (h : 7 ≤ H.past.length) : wordAt t H' = wordAt t H := by
  simp only [wordAt, Here.reply, e, List.reverse_cons]; rw [List.getD_append _ _ _ _ (by simp; split <;> omega)]
theorem lands_of (hr : role ≠ .live) {H : Here G} {z : Bytes × Bytes} {common p x} (e : z = (common, if role = .follower then [] else p))
    (hx : H.l.cut common p = some x) : Lands X role H z x := by
  subst e
  cases role with
  | live => exact absurd rfl hr
  | replay => exact hx
  | follower => exact ⟨rfl, p, hx⟩
theorem course_follows (hr : role ≠ .live) (hb : IsBatch t key) (hP : Programs X role t (either X).new (either X).step (either X).outputs At)
    (hB : ∀ p H k, At p H k → H.l.n < lockAt t) : Follows X role key t parts (CourseAt X role key t parts At) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := after_facts hb
  refine ⟨fun s H k ⟨ht, hp, _, w, p, st, _⟩ => ⟨⟨w.toEarlyBut, ?_⟩, w.waits, w.flies, by simp [st], ht, hp, ht ▸ w.bound, w.quiet⟩,
    fun s H c h nc => ?_, fun s H k y common p x ⟨ht, hp, h⟩ e hx => ?_, fun rf s H c y common p x h e hx => ?_⟩
  · have := w.ch; rwa [show keysStand role H = true by simp [keysStand, hr]] at this
  · cases c with
    | early => simp at nc
    | locked κ =>
      obtain ⟨ht, h⟩ := h
      obtain ⟨o, st, -⟩ := h.outputs
      exact ⟨⟨0, h.ch⟩, h.waits, h.flies, by simp [st], h.link.2.1, h.link.2.2.1, ht, ht ▸ h.link.1, ht ▸ h.fields⟩
    | spread κ =>
      obtain ⟨ht, -, w, keep, o, own, st, h, -⟩ := h
      exact ⟨h.ch, w.waits, w.flies, by simp [st], h.link.2.1, h.link.2.2.1, ht, h.link.1, h.fields.1 rfl⟩
    | listed κ =>
      obtain ⟨ht, -, w, keep, o, st, h, -⟩ := h
      refine ⟨h.ch, w.waits, w.flies, by simp [st], h.link.2.1, h.link.2.2.1, ht, h.link.1, ?_⟩
      rw [h.fields.2 rfl, ht]; simp only [Task.groups, Task.f, a1]
  · have W := h.2.1
    have l := lands_of (X := X) hr e hx
    refine spec_mono (round_of_step (early_step hP hB h l ⟨0, 0, 0⟩)) fun r ⟨s1, ⟨q0, q⟩, e1, e3, e4, e2, _⟩ => ?_
    rw [e] at q
    dsimp only at q0 q ⊢
    rw [show (H.landingAt X x common).lst = (H.landingAt X x common).r.list by simp only [Here.landingAt, W.quiet]; rfl] at q
    split_ifs at q ⊢ with sp
    · exact ⟨⟨_, q.1⟩, fun n0 => e4.trans (q0 ⟨_, q.1⟩ n0)⟩
    have T := took_next (X := X) role H ⟨0, 0, 0⟩ x common
    have rn : H.l.n = 0 → (nextAt X role H ⟨0, 0, 0⟩ x common).runs = H.runs ∨ role ≠ .replay := fun n0 => by
      by_cases c : role = .replay
      · left; rw [nextAt, if_pos ⟨c, n0⟩]; rfl
      · exact .inr c
    generalize nextAt X role H ⟨0, 0, 0⟩ x common = H' at *
    generalize k _ _ = f at q ⊢
    cases f with
    | done => exact q.elim
    | ask y => exact y.elim
    | fail => exact ⟨⟨_, q.1⟩, fun n0 => e4.trans (q0 ⟨_, q.1⟩ n0)⟩
    | send m k' =>
      obtain ⟨v, ev, q⟩ := q
      have t' : H'.l.task = t := T.t.trans ht
      refine ⟨H', T, rn, ?_⟩
      by_cases lk : (m.step matches .commit) = true
      · obtain ⟨au, -, q⟩ := (if_pos lk).mp q
        refine (if_pos lk).mpr fun c => ?_
        have c' : H'.l.party ∈ H'.l.task.holders := by rw [t', T.party]; exact c
        obtain ⟨q1, q2⟩ := (if_neg fun a => a.2 c').mp q
        obtain ⟨κ, a, b⟩ := q2 c'
        obtain ⟨o, st, -⟩ := b.outputs
        exact ⟨⟨v, q1⟩, e3.trans au, κ, a, t', e2 (by simp [show s1.stage = _ from st]) ▸ b⟩
      · obtain ⟨q1, q2, -, q3⟩ := (if_neg lk).mp q
        obtain ⟨p, st, -⟩ := q3.2.2
        exact (if_neg lk).mpr ⟨v, q1, ev, q2, t', by rw [← hp]; show H'.l.parts = _; rw [T.link]; rfl, e2 (by simp [show s1.stage = _ from st]) ▸ q3⟩
  · subst rf
    have l : Lands X .follower H (unframe (bytes y.val)) x := lands_of hr e hx
    have ec : (unframe (bytes y.val)).1 = common := by rw [e]
    have T := took_afterAt X H ⟨0, 0, 0⟩ x common
    have sl : H.l.n ≠ 0 → ∃ k, (H.afterAt X ⟨0, 0, 0⟩ x common).l = { H.linkAt X x common with taken := k } := fun n0 => (afterAt_eq x common n0 _).2.2.2
    cases c with
    | early => trivial
    | locked κ =>
      obtain ⟨ht, h⟩ := h
      have n16 : 16 ≤ H.l.n := by rw [h.link.1]; unfold lockAt; split <;> omega
      let H₁ : Here G := { passedAt (H.afterAt X ⟨0, 0, 0⟩ x common) with keys := H.keys, past := (H.landingAt X x common).r :: H.past }
      refine spec_mono (round_of_step (locked_step (role := .follower) (by simp) h l ⟨0, 0, 0⟩ (H₁ := H₁) (by rw [ec]) rfl nofun))
        fun r ⟨s1, ⟨au, v, o, own, q1, _, q3, q4, q5, q6⟩, _, e3, _, e2, _⟩ => ?_
      obtain ⟨k, ek⟩ := sl (by omega)
      have pl : 7 ≤ H.past.length := by rw [h.link.2.2.2]; omega
      have t1 : H₁.l = { narrowed (H.linkAt X x common) with taken := k, runBelow := .inr 0 } := by
        show (passedAt _).l = _
        have et : (H.afterAt X ⟨0, 0, 0⟩ x common).l.task = (H.linkAt X x common).task := by rw [ek]
        unfold passedAt narrowed
        rw [et]; split <;> simp only [ek]
      have := e2 (by simp [show s1.stage = _ from q3])
      refine ⟨⟨v, q1⟩, e3.trans au, sentL H₁ _ (loadSent H₁.l.task), ⟨?_, by show 7 ≤ (_ :: H.past).length; simp; omega, this ▸ q5, keepOf (H.afterAt X ⟨0, 0, 0⟩ x (unframe (bytes y.val)).1) κ 0, o, own, this ▸ q3, ?_, q6⟩,
        by show _ = _; simp only [sentL, Here.sending, Here.staged, t1], rfl⟩
      · show H₁.l.task = _
        rw [t1]; unfold narrowed; split
        · next z => exact (ht.trans (a5 (ht ▸ z)).symm)
        · exact congrArg Task.afterCommit ht
      · rw [wordAt_cons (H := H) rfl pl, this]
        have : wordAt t H = H.images := by rw [wordAt, Here.images, ht]
        rw [this]; exact q4
    | spread κ =>
      obtain ⟨ht, pl, w, keep, o, own, st, h, ho⟩ := h
      have f0 : (fit G.point H.l.task.parties H.l.task.f (0 : Party G → Vals)).isSome = true := fit_isSome.2 ⟨0, fun j _ => by
        funext k; simp [curve_at]⟩
      obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 f0
      refine spec_mono (round_of_step (spread_step h w ho st l ⟨0, 0, 0⟩ (l := 0) ((if_pos rfl).mpr f0))) fun r ⟨s1, ⟨au, q⟩, _, e3, _, e2, _⟩ => ?_
      rw [ea, ec] at q
      obtain ⟨v, q1, _, q3, q4, q5, q6⟩ := q
      obtain ⟨k, ek⟩ := sl (by rw [h.link.1]; omega)
      have := e2 (by simp [show s1.stage = _ from q3])
      refine ⟨⟨v, q1⟩, e3.trans au, sentL (H.afterAt X ⟨0, 0, 0⟩ x common) keep (listedSent H.l.task H.l.party a),
        ⟨T.t.trans ht, by show 7 ≤ (H.afterAt X _ x common).past.length; rw [T.past]; simp; omega, this ▸ q5, keep, o,
        this ▸ q3, ?_, q6⟩, by show _ = _; simp only [sentL, Here.sending, Here.staged, ek], T.past⟩
      rw [wordAt_cons (H := H) (H' := sentL (H.afterAt X ⟨0, 0, 0⟩ x common) keep (listedSent H.l.task H.l.party a)) T.past pl, this]; exact q4
    | listed κ =>
      obtain ⟨ht, pl, w, keep, o, st, h, hq⟩ := h
      intro _ a ea
      refine spec_mono (round_of_step (listed_step (role := .follower) (by simp) h w hq st l ⟨0, 0, 0⟩)) fun r ⟨s1, ⟨au, _, q⟩, _, e3, _⟩ => ?_
      rw [ec, show (H.landingAt X x common).lst = (H.landingAt X x common).r.list by simp only [Here.landingAt, hq]; rfl, ht,
        show t.afterCommit.f = t.f by simp only [Task.f, a1], ea] at q
      obtain ⟨b, v, q1, _, q3, -⟩ := q
      obtain ⟨k, ek⟩ := sl (by rw [h.link.1]; omega)
      refine ⟨b, v, _, keep, q1, e3.trans au, by show _ = _; rw [ek], ?_⟩
      have rw' : ∀ x, rounded t.afterCommit x 0 = rounded t x 0 := fun x => by simp only [rounded, Task.row, a1]
      have e1 : pubOf t.afterCommit = fun x => Moulin.Engine.nth fun k => ((rounded t x 0).1 k : Fq) := funext fun x => by rw [pubOf, rw']
      have e2 : poolAt t.afterCommit key (wordAt t H) κ.revealed (X.ora (.a key.rho)) a = poolOf X t key (wordAt t H) κ a := by
        simp only [poolAt, poolOf, rw', Task.f, a1]
      rw [e1, e2] at q3; exact q3
end Prep
open Shared.Games Aeneas.Std.WP in
theorem follows (X : Tables) {G : Setup} (key : KeyInfo) {t : MoulinHelped.Task G} (s : Sound t) {S K} (e : t = .batch S key K) (parts : List Bytes) :
    ∃ AtF AtR, Follows X .follower key t parts AtF ∧ Follows X .replay key t parts AtR ∧ Starts' X key t parts AtF AtR := by
  have hb : Prep.IsBatch t key := ⟨S, K, e⟩
  obtain ⟨AF, pF, bF⟩ := Prep.either_programs X .follower s hb
  obtain ⟨AR, pR, bR⟩ := Prep.either_programs X .replay s hb
  refine ⟨_, _, Prep.course_follows (parts := parts) (by simp) hb pF bF, Prep.course_follows (parts := parts) (by simp) hb pR bR, fun c k i hc hk hi => ?_,
    fun c k i place nonce seeds keys sd runs hc hk hi hp h1 h2 h3 h4 h5 h6 => ?_⟩
  · refine spec_mono (Prep.follow_spec pF hb hc k (t.holders_subset hi)) fun z ⟨H, ⟨b1, b3, b4, b5⟩, s1, s2, el⟩ => ⟨H, ?_, by rw [el]; rfl⟩
    have e1 : H.l.task = t := by rw [el]; rfl
    have e2 : H.l.party = i := by rw [el]; rfl
    exact ⟨e1, by rw [el]; rfl, ⟨b1 ▸ hk, (if_neg (by simp)).mpr ⟨s1, s2⟩, b3⟩, b5, by rw [← e1, ← e2]; exact b4⟩
  · refine spec_mono (Prep.replay_spec' pR hb hc k hi hp h1 h2 h3 h4 h5 h6) fun z ⟨H, ⟨b1, b3, b4, b5⟩, s1, s2, el, r⟩ => ⟨H, ?_, by rw [el]; rfl, r⟩
    have e1 : H.l.task = t := by rw [el]; rfl
    have e2 : H.l.party = i := by rw [el]; rfl
    exact ⟨e1, by rw [el]; rfl, ⟨b1 ▸ hk, (if_neg (by simp)).mpr ⟨s1, s2⟩, b3⟩, b5, by rw [← e1, ← e2]; exact b4⟩
end Refine.Helped
