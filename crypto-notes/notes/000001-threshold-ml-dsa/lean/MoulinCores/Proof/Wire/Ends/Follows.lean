import MoulinCores.Proof.Wire.Ends.Step

/-! # The record of the board follows the desk through each move -/
noncomputable section
namespace MoulinCores.Wire.First.Ends
open Common Common.KeyOnly Finset Function Classical Outer Reader
variable {p : Profile} {R : Rings p} {panel : p.Crew → Finset p.Party} {C : Finset p.Party} {N : Counts} {key : Key} {W W' : Desk R}
  {V V' : Vault p} {y y' : Name → p.Party → Vec 5 Fq} {j : p.Party} {l : Label R} {Bd : Record R} {who : Label R → Finset p.Party}
  {round : Option Name} {sends : Option (p.Party × Label R)} {test : Option (Name × p.Party × View)}

/-- The record after the rounding of an attempt, if there is one. -/
def afterFix (key : Key) (W : Desk R) (V : Vault p) (Bd : Record R) : Option Name → Record R
  | some a => Bd.note (.fix a (fixedOf key W V a)) ()
  | none => Bd

namespace Follows
variable (m : Follows key W V y Bd who) (k : Held C N W V y) (mv : Moved C N W V y W' V' y' round sends test)
include m mv
theorem unfixed {a} (h : round = some a) : Bd.fixed a = none := by rw [m.fixed, if_neg (mv.change.new a h).1]
theorem fixed_after (a : Name) :
    (afterFix key W' V' Bd round).fixed a = if a ∈ W'.book.rounded then some (fixedOf key W' V' a) else none := by
  by_cases e : round = some a
  · subst e; rw [if_pos ((mv.change.rounded a).2 (.inr rfl))]; simp [afterFix, Record.note]
  · have : (afterFix key W' V' Bd round).fixed a = Bd.fixed a := by
      cases round with
      | none => rfl
      | some a' => exact update_of_ne (fun x => e (by rw [x])) ..
    rw [this, m.fixed]
    by_cases x : a ∈ W.book.rounded
    · rw [if_pos x, if_pos ((mv.change.rounded a).2 (.inl x)), mv.stays.fixedOf x]
    · rw [if_neg x, if_neg fun z => ((mv.change.rounded a).1 z).elim x e]
omit m in
theorem still {l j} (h : Sent W.book j l) : Sent W'.book j l := (mv.change.sent j l).2 (.inl h)
theorem answers' (a v e j) (h : j ∈ who (.answer a v e)) : (a, j) ∈ W'.answered ∧ W'.book.releases a j = some v :=
  ⟨mv.same.2.1 ▸ (m.answers a v e j h).1, still mv (l := .release a v) (m.answers a v e j h).2⟩
include k in
theorem jobs' (l J) (h : Bd.jobs l = some J) : ∃ j r, Sent W'.book j (down l) ∧ W'.book.At l.attempt.1 r ∧ J = jobOf key W' V' y' r l := by
  obtain ⟨j, r, a, b, c⟩ := m.jobs l J h
  exact ⟨j, r, still mv a, mv.stays.still.requests _ _ b, c.trans (mv.stays.job k a b).symm⟩
theorem lots' (z J) (h : Bd.lots z = some J) : Settled W' z ∧ Canon key W' V' J z :=
  ⟨mv.stays.settled (m.lots z J h).1, mv.stays.canon (m.lots z J h).1 (m.lots z J h).2⟩
theorem tested' (a j) (h : (a, j) ∈ Bd.tested) : Late W'.book j a := by
  have t := m.tested a j h
  refine ⟨mv.stays.grows.passed _ _ t.1, (mv.stays.grows.late j a t).elim .inl fun e => e ▸ t.2⟩
theorem checked' (a j v) (h : Bd.checked a j = some v) : W'.book.status j a.1 = .passed ∧
    (W'.book.phase j a = none ∨ W'.book.phase j a = some (.releasing, v)) := by
  have t := m.checked a j v h
  refine ⟨mv.stays.grows.passed _ _ t.1, (mv.stays.grows.late j a ⟨t.1, t.2.imp id fun e => ⟨v, e⟩⟩).elim .inl fun e => e ▸ t.2⟩
theorem answered' (κ j) (h : (κ, j) ∈ Bd.answered) : ∃ a v, W'.book.releases a j = some v ∧ v.kit = κ ∧ (a, j) ∈ W'.answered := by
  obtain ⟨a, v, x, z, u⟩ := m.answered κ j h
  exact ⟨a, v, still mv (l := .release a v) x, z, mv.same.2.1 ▸ u⟩
end Follows

theorem option_ext {α : Type} {a b : Option α} (h : ∀ v, a = some v ↔ b = some v) : a = b := Option.ext h

/-- A step with no message. -/
theorem Follows.quiet (m : Follows key W V y Bd who) (k : Held C N W V y) (mv : Moved C N W V y W' V' y' round none test) :
    Follows key W' V' y' (afterFix key W' V' Bd round) who := by
  have s (j l) : Sent W'.book j l ↔ Sent W.book j l := by rw [mv.change.sent]; simp
  have f := m.fixed_after mv
  cases round <;> exact ⟨f, fun l j h => (m.sent l j h).trans (s ..).symm, m.answers' mv, m.jobs' k mv, m.filed, m.lots' mv,
    m.given.trans mv.same.2.2.symm, fun a j => (m.last a j).trans (option_ext fun v => (s j (.stage a p.last v)).symm), m.tested' mv,
    m.checked' mv, fun a j h => m.passes a j (mv.same.1 ▸ h), fun κ j a v => (m.opened κ j a v).trans (and_congr_left' (s j (.release a v)).symm),
    m.answered' mv⟩

theorem read_lots (m : ∀ z J, Bd.lots z = some J → Settled W z ∧ Canon key W V J z) {J : Job R} {ys : List Lot}
    (h : ∀ z ∈ ys, Settled W z ∧ Canon key W V J z) (z J') (e : (Bd.read J ys).lots z = some J') : Settled W z ∧ Canon key W V J' z := by
  simp only [Record.read] at e
  split_ifs at e with c
  · cases x : Bd.lots z with
    | none => rw [x] at e; cases e; exact h z c
    | some J₀ => rw [x] at e; cases e; exact m z _ x
  · exact m z _ e
theorem fits (m : ∀ z J, Bd.lots z = some J → Settled W z ∧ Canon key W V J z) {J : Job R} {z} (h : Canon key W V J z) : Bd.Fits J z :=
  fun J' e => h.agree (m z J' e).2
/-- A signer releases on a kit once. -/
theorem Held.release_once (k : Held C N W V y) {a a' v v'} (h : W.book.releases a j = some v) (h' : W.book.releases a' j = some v')
    (e : v.kit = v'.kit) : a = a' :=
  k.once a a' j _ _ ((k.sound.releases a j v h).1.2.2.1 p.last (Nat.lt_succ_self _))
    ((k.sound.releases a' j v' h').1.2.2.1 p.last (Nat.lt_succ_self _)) (by rw [View.cut_kit, View.cut_kit, e])

/-- The parts of the record that each message changes alike. -/
theorem filed_after {J : Job R} (jobs : ∀ l J, Bd.jobs l = some J → ∃ j r, Sent W.book j (down l) ∧ W.book.At l.attempt.1 r ∧ J = jobOf key W V y r l)
    (filed : ∀ l j, j ∈ who l → Bd.jobs l ≠ none) (now : Sent W.book j (down l)) {r} (hr : W.book.At l.attempt.1 r) (hJ : J = jobOf key W V y r l) :
    (Bd.jobs l = none ∨ Bd.jobs l = some J) ∧ (∀ l' J', update Bd.jobs l (some J) l' = some J' →
      ∃ j r, Sent W.book j (down l') ∧ W.book.At l'.attempt.1 r ∧ J' = jobOf key W V y r l') ∧
      ∀ l' j', j' ∈ update who l (insert j (who l)) l' → update Bd.jobs l (some J) l' ≠ none := by
  refine ⟨?_, fun l' J' h => ?_, fun l' j' h => ?_⟩
  · cases e : Bd.jobs l with
    | none => exact .inl rfl
    | some J₀ => obtain ⟨-, r', -, b, c⟩ := jobs l J₀ e; rw [c, b.unique hr, hJ]; exact .inr rfl
  · by_cases e : l' = l
    · subst e; rw [update_self] at h; cases h; exact ⟨j, r, now, hr, hJ⟩
    · exact jobs l' J' (by simpa [e] using h)
  · by_cases e : l' = l
    · subst e; simp
    · rw [update_of_ne e] at h ⊢; exact filed l' j' h

/-- A step with a message rounds nothing. The board allows the message, and follows the desk after it. -/
theorem Follows.send (m : Follows key W V y Bd who) (k : Held C N W V y) (mv : Moved C N W V y W' V' y' round (some (j, l)) test) :
    round = none ∧ ∃ r, W'.book.At l.attempt.1 r ∧ Bd.Allows panel C who (.send j l (jobOf key W' V' y' r l)) ∧
      ∀ o, Follows key W' V' y' (Bd.note (.send j l (jobOf key W' V' y' r l)) o) (update who l (insert j (who l))) := by
  obtain rfl : round = none := by
    cases round with
    | none => rfl
    | some a => exact nomatch (mv.change.new a rfl).2
  obtain ⟨bk, bf⟩ := mv.before j l rfl
  have s (j' l') : Sent W'.book j' l' ↔ Sent W.book j' l' ∨ (j = j' ∧ down l = l') := by rw [mv.change.sent]; simp
  have now : Sent W'.book j (down l) := (s ..).2 (.inr ⟨rfl, rfl⟩)
  have new : ¬ Sent W.book j (down l) := mv.change.once j _ rfl
  obtain ⟨-, -, r, tr, -⟩ := mv.held.kept.sender now
  have hr : W'.book.At l.attempt.1 r := down_attempt l ▸ tr.1
  obtain ⟨ro, hj, -⟩ := mv.held.sender now hr
  have fx := m.fixed_after mv
  have cn := mv.held.canon (key := key) now hr
  obtain ⟨f₁, f₂, f₃⟩ := filed_after (m.jobs' k mv) m.filed now hr rfl
  have w₁ (l' j') (h : Booked l') : j' ∈ update who l (insert j (who l)) l' ↔ Sent W'.book j' (down l') := by
    rw [s]
    by_cases e : l' = l
    · subst e; rw [update_self, mem_insert, m.sent _ _ h]; simp [or_comm, eq_comm]
    · rw [update_of_ne e, m.sent _ _ h]; simp [show down l ≠ down l' from fun z => e (down_inj bk h z).symm]
  have w₂ (a v e j') (h : j' ∈ update who l (insert j (who l)) (.answer a v e)) : (a, j') ∈ W'.answered ∧ W'.book.releases a j' = some v := by
    rw [update_of_ne (by rintro rfl; exact bk)] at h; exact m.answers' mv a v e j' h
  have ls := read_lots (m.lots' mv) cn
  have gv := m.given.trans mv.same.2.2.symm
  have ps (a j) (h : (a, j) ∈ W'.checked) := m.passes a j (mv.same.1 ▸ h)
  refine ⟨rfl, r, hr, ⟨by rw [jobOf_crew, mv.held.signers now hr]; exact hj, fun e => new ((m.sent l j bk).1 e),
    by rw [jobOf_fixed]; exact (fx _).trans (if_pos ro), f₁, fun z h => fits (m.lots' mv) (cn z h).2, ?_⟩, fun o => ?_⟩
  · cases l with
    | top => trivial
    | stage a t v =>
      show Bd.last a j = none
      rw [m.last]
      cases e : W.book.opens a p.last j with
      | none => rfl
      | some w =>
        have x := (k.sound.opens a _ j w e).2.2.2.1 t (mv.held.sound.opens a t j v now).1
        have z : W'.book.opens a t j = some (w.cut p t) := Follows.still mv (l := .stage a t _) x
        rw [show W'.book.opens a t j = some v from now] at z
        cases z; exact (new x).elim
    | «open» a v =>
      refine ⟨congrArg Job.kit (show jobOf key W' V' y' r (.open a v) = _ from if_pos trivial), ?_, ?_⟩
      · obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 (m.passes a j bf.2)
        rcases (m.checked a j w e).2 with z | z <;> rw [bf.1] at z <;> cases z
        exact e
      · cases e : Bd.opened v.kit j with
        | none => rfl
        | some u =>
          obtain ⟨x, z⟩ := (m.opened _ j u.1 u.2).1 e
          have x' : W'.book.releases u.1 j = some u.2 := Follows.still mv (l := .release _ _) x
          obtain rfl := mv.held.release_once x' now z
          rw [show W'.book.releases u.1 j = some v from now] at x'
          cases x'; exact (new x).elim
    | answer => exact bk.elim
  · have l₀ (h : ∀ a v, l ≠ .stage a p.last v) (a j') : Bd.last a j' = W'.book.opens a p.last j' :=
      (m.last a j').trans (option_ext fun v => ((s j' (.stage a p.last v)).trans (or_iff_left fun z =>
        h a v (down_inj bk (l' := .stage a p.last v) trivial z.2))).symm)
    have o₀ (h : ∀ a v, l ≠ .open a v) (κ j' a v) : Bd.opened κ j' = some (a, v) ↔ W'.book.releases a j' = some v ∧ v.kit = κ :=
      (m.opened κ j' a v).trans (and_congr_left' ((s j' (.release a v)).trans (or_iff_left fun z =>
        h a v (down_inj bk (l' := .open a v) trivial z.2))).symm)
    cases l with
    | top a msg => exact ⟨fx, w₁, w₂, f₂, f₃, ls, gv, l₀ nofun, m.tested' mv, m.checked' mv, ps, o₀ nofun, m.answered' mv⟩
    | stage a t v =>
      simp only [Record.note]
      split_ifs with c
      · subst c
        refine ⟨fx, w₁, w₂, f₂, f₃, ls, gv, fun a' j' => option_ext fun v' => ?_, m.tested' mv, m.checked' mv, ps, o₀ nofun, m.answered' mv⟩
        refine Iff.trans ?_ (s j' (.stage a' p.last v')).symm
        by_cases e : a' = a ∧ j' = j
        · obtain ⟨rfl, rfl⟩ := e
          have : W.book.opens a' p.last j' ≠ some v' := fun z => by
            have z' : W'.book.opens a' p.last j' = some v' := Follows.still mv (l := .stage _ _ _) z
            rw [show W'.book.opens a' p.last j' = some v from now] at z'
            cases z'; exact new z
          simp [Sent, down, this]
        · have : update Bd.last a (update (Bd.last a) j (some v)) a' j' = Bd.last a' j' := by
            by_cases x : a' = a
            · subst x; rw [update_self, update_of_ne fun z => e ⟨rfl, z⟩]
            · rw [update_of_ne x]
          show update Bd.last a _ a' j' = _ ↔ _
          rw [this, m.last]
          exact (or_iff_left fun z => e ⟨by cases z.2; rfl, z.1.symm⟩).symm
      · exact ⟨fx, w₁, w₂, f₂, f₃, ls, gv, l₀ fun _ _ z => c (by cases z; rfl), m.tested' mv, m.checked' mv, ps, o₀ nofun, m.answered' mv⟩
    | «open» a v =>
      refine ⟨fx, w₁, w₂, f₂, f₃, ls, gv, l₀ nofun, m.tested' mv, m.checked' mv, ps, fun κ j' a' v' => ?_, m.answered' mv⟩
      show update Bd.opened v.kit (update (Bd.opened v.kit) j (some (a, v))) κ j' = _ ↔ _
      by_cases e : κ = v.kit ∧ j' = j
      · obtain ⟨rfl, rfl⟩ := e
        rw [update_self, update_self]
        refine ⟨fun z => by cases z; exact ⟨now, rfl⟩, fun z => ?_⟩
        obtain rfl := mv.held.release_once z.1 now z.2
        rw [show W'.book.releases a' j' = some v from now] at z
        cases z.1; rfl
      · have : update Bd.opened v.kit (update (Bd.opened v.kit) j (some (a, v))) κ j' = Bd.opened κ j' := by
          by_cases x : κ = v.kit
          · subst x; rw [update_self, update_of_ne fun z => e ⟨rfl, z⟩]
          · rw [update_of_ne x]
        rw [this, m.opened]
        refine ⟨fun z => ⟨Follows.still mv (l := .release _ _) z.1, z.2⟩, fun z => ⟨((s j' (.release a' v')).1 z.1).resolve_right fun u => e ?_, z.2⟩⟩
        cases u.2; exact ⟨z.2.symm, u.1.symm⟩
    | answer => exact bk.elim

theorem Held.check (k : Held C N W V y) (a j ok) : Held C N (Ends.check W a j ok) V y := ⟨k.kept, k.once, k.pooled, k.crews⟩
theorem Held.answered (k : Held C N W V y) (a j) : Held C N (Ends.answered W a j) V y := ⟨k.kept, k.once, k.pooled, k.crews⟩
/-- A test. -/
theorem Follows.tests (m : Follows key W V y Bd who) (k : Held C N W V y) {a v} (mv : Moved C N W V y W' V' y' round sends (some (a, j, v))) (t) :
    round = none ∧ sends = none ∧ Bd.Allows panel C who (.test a j v t) ∧
      ∀ ok, Follows key (check W' a j ok) V' y' (Bd.note (.test a j v t) ok) who := by
  obtain ⟨rfl, rfl, ph, v₀, ph₀, e₁, e₂⟩ := mv.test a j v rfl
  have m' : Follows key W' V' y' Bd who := m.quiet k mv
  have pa := mv.stays.grows.passed _ _ (k.sound.phase j a _ _ ph₀).1
  refine ⟨rfl, rfl, ⟨fun h => ?_, v₀, (m.last a j).trans (k.sound.phase j a _ _ ph₀).2.2.2.1, e₁, e₂⟩, fun ok => ?_⟩
  · rcases (m.tested a j h).2 with z | ⟨w, z⟩ <;> rw [ph₀] at z <;> cases z
  · refine ⟨m'.fixed, m'.sent, m'.answers, m'.jobs, m'.filed, m'.lots, m'.given, m'.last, fun a' j' h => ?_, fun a' j' v' h => ?_,
      fun a' j' h => ?_, m'.opened, m'.answered⟩
    · rcases h with h | h
      · cases h; exact ⟨pa, ph.imp id fun z => ⟨v, z⟩⟩
      · exact m'.tested a' j' h
    · simp only [Record.note] at h
      split_ifs at h
      · by_cases x : a' = a ∧ j' = j
        · obtain ⟨rfl, rfl⟩ := x
          simp only [update_self] at h; cases h; exact ⟨pa, ph⟩
        · refine m'.checked a' j' v' ?_
          by_cases z : a' = a
          · subst z; rwa [update_self, update_of_ne fun u => x ⟨rfl, u⟩] at h
          · rwa [update_of_ne z] at h
      · exact m'.checked a' j' v' h
    · simp only [Record.note, check] at h ⊢
      split_ifs at h ⊢
      · by_cases x : a' = a ∧ j' = j
        · obtain ⟨rfl, rfl⟩ := x; simp
        · have := m'.passes a' j' (h.resolve_left fun u => x (Prod.mk.inj u))
          by_cases z : a' = a
          · subst z; rwa [update_self, update_of_ne fun u => x ⟨rfl, u⟩]
          · rwa [update_of_ne z]
      · exact m'.passes a' j' h
/-- An answer. -/
theorem Follows.answer (m : Follows key W V y Bd who) (k : Held C N W V y) {a v r} (e : Twin R) (h : W.book.releases a j = some v)
    (hr : W.book.At a.1 r) (hn : (a, j) ∉ W.answered) (hl : l = .answer a v e) :
    Bd.Allows panel C who (.send j l (jobOf key W V y r l)) ∧
      ∀ o, Follows key (Ends.answered W a j) V y (Bd.note (.send j l (jobOf key W V y r l)) o) (update who l (insert j (who l))) := by
  subst hl
  have now : Sent W.book j (down (.answer a v e)) := h
  obtain ⟨ro, hj, -⟩ := k.sender now hr
  have cn := k.canon (key := key) now hr
  obtain ⟨f₁, f₂, f₃⟩ := filed_after m.jobs m.filed now hr rfl
  refine ⟨⟨by rw [jobOf_crew, k.signers now hr]; exact hj, fun x => hn (m.answers a v e j x).1,
    by rw [jobOf_fixed, m.fixed]; exact if_pos ro, f₁, fun z x => fits m.lots (cn z x).2, (m.opened ..).2 ⟨h, rfl⟩, ?_, fun x => ?_⟩, fun o => ?_⟩
  · obtain ⟨J, x⟩ := Option.ne_none_iff_exists'.1 (m.filed (.open a v) j ((m.sent (.open a v) j trivial).2 h))
    obtain ⟨-, r', -, b, c⟩ := m.jobs _ J x
    rw [x, c, b.unique hr]; rfl
  · obtain ⟨a', v', x₁, x₂, x₃⟩ := m.answered _ j x
    exact hn (k.release_once x₁ h x₂ ▸ x₃)
  · refine ⟨m.fixed, fun l' j' b => ?_, fun a' v' e' j' x => ?_, f₂, f₃, read_lots m.lots cn, m.given, m.last, m.tested, m.checked, m.passes,
      m.opened, fun κ j' x => ?_⟩
    · rw [update_of_ne (by rintro rfl; exact b)]; exact m.sent l' j' b
    · by_cases z : Label.answer a' v' e' = .answer a v e
      · cases z
        rw [update_self, mem_insert] at x
        rcases x with rfl | x
        · exact ⟨.inl rfl, h⟩
        · exact ⟨.inr (m.answers _ _ _ _ x).1, (m.answers _ _ _ _ x).2⟩
      · rw [update_of_ne z] at x; exact ⟨.inr (m.answers _ _ _ _ x).1, (m.answers _ _ _ _ x).2⟩
    · rcases x with x | x
      · cases x; exact ⟨a, v, h, rfl, .inl rfl⟩
      · obtain ⟨a', v', x₁, x₂, x₃⟩ := m.answered κ j' x
        exact ⟨a', v', x₁, x₂, .inr x₃⟩
/-- A deposit. -/
theorem Follows.give (m : Follows key W V y Bd who) (k : Held C N W V y) {z c} (named) (h : W.Deposits panel C j z c) :
    let W' := gave W j z named; let J := jobAt key W' V y c 0 (lotNames W z).1 (lotNames W z).2
    Held C N W' V y ∧ Bd.Allows panel C who (.give j z J) ∧ ∀ o, Follows key W' V y (Bd.note (.give j z J) o) who := by
  intro W' J
  have hn (n) (e : W.named n ≠ none) : W'.named n = W.named n := names_stay W named _ n e
  have hb (n) (e : (base W).named n ≠ none) : (base W').named n = (base W).named n :=
    congrArg (Option.map _) (hn n fun x => e (by simp [base, x]))
  have k' : Held C N W' V y := ⟨{ k.kept with
    named := fun j n e => by rw [hb _ (k.kept.named j n e).1, hb _ (k.kept.named j n e).2]; exact k.kept.named j n e }, k.once, k.pooled, k.crews⟩
  have st : Stays W V y W' V y := ⟨⟨fun _ _ e => e, hb, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩, hn,
    fun _ _ => rfl, .refl⟩
  have un {n pr} (e : W.program n = some (pr, c)) : W'.book.Under n c := by
    obtain ⟨r, a, b⟩ := Option.map_eq_some_iff.1 e
    exact (Prod.mk.inj b).2 ▸ Book.At.under a
  have n₀ : W'.named none ≠ none := by simp [W', gave, Desk.name]
  have n₁ : W'.named (some z.batch) ≠ none := by simp [W', gave, Desk.name]
  have cn : ∀ u ∈ [Lot.pool J.kit.1, z], Settled W' u ∧ Canon key W' V J u := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have h := h.2.2.2
    cases z with
    | pool n => exact ⟨⟨⟨n₁, n₀⟩, un h, rfl, rfl, rfl⟩, ⟨n₁, n₀⟩, un h, rfl, rfl, rfl⟩
    | kit κ => exact ⟨⟨⟨n₁, n₀⟩, un h.1, rfl, rfl, rfl⟩, ⟨n₁, h.2⟩, un h.1, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | nonce ν => exact ⟨⟨⟨(hn _ h.2.2.2).symm ▸ h.2.2.2, n₀⟩, un h.2.2.1, rfl, rfl, rfl⟩, ⟨n₁, h.2.1⟩, un h.1, rfl, rfl, rfl⟩
  have ls (u J') (e : Bd.lots u = some J') : Settled W' u ∧ Canon key W' V J' u :=
    ⟨st.settled (m.lots u J' e).1, st.canon (m.lots u J' e).1 (m.lots u J' e).2⟩
  refine ⟨k', ⟨h.1, m.given ▸ h.2.1, fits ls (cn _ (by simp)).2, fits ls (cn _ (by simp)).2, by cases z <;> rfl⟩, fun o =>
    ⟨m.fixed, m.sent, m.answers, fun l J' e => ?_, m.filed, read_lots ls cn, congrArg (insert (j, z)) m.given, m.last, m.tested, m.checked,
      m.passes, m.opened, m.answered⟩⟩
  obtain ⟨j', r, a, b, c⟩ := m.jobs l J' e
  exact ⟨j', r, a, b, c.trans (st.job k a b).symm⟩

theorem Held.first (ok : p.Ok) (hC : #C ≤ p.f) : Held C N ({} : Desk R) {} 0 := by
  refine ⟨⟨⟨_, Inv.first ok hC⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp [base]
theorem Follows.first : Follows key ({} : Desk R) {} 0 {} fun _ => ∅ := by
  refine ⟨?_, fun l j _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 => cases l <;> simp [Sent, down]
  all_goals simp

end MoulinCores.Wire.First.Ends
