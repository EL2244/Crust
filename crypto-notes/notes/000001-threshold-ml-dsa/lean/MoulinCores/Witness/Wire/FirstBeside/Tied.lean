import MoulinCores.Witness.Wire.FirstBeside.Respond
import MoulinCores.Witness.Wire.FirstBeside.Steps
import MoulinCores.Witness.Wire.FirstRun.Tied

/-! # The first kind: what ties the run on messages to the run on the ideal steps -/
noncomputable section
namespace MoulinCores.Wire.First.Witness.Beside
open Common Common.KeyOnly Finset Function Classical Ends
open Relay (withG half Plain)
open Outer (noiseAfter Sent rounds)
open Wire.Witness (topOf)
open Wire.Witness.Beside (All)
open Run (jobFor jobFor_eq crew_at desk_crew job_crew Passes)
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (g : (z : Table R) → z.Val) (C C' : Finset p.Party) (N : Counts) (key : Key)
  (c : p.Crew) (ν a₀ : Name)

/-- The desk holds zero points alone. -/
def Zero (W : Desk R) : Prop := ∀ k z, W.named k = some z → z = zeros
/-- The sums follow the book. -/
def Sums (T : Tally R) (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) : Prop :=
  (∀ l j, Booked l → (j ∈ T.who l ↔ Sent W.book j (Ends.down l))) ∧
    ∀ l, Booked l → T.sum l = ∑ j ∈ T.who l, l.shown j (sent panel g C C' (jobFor key c W V y l) j l)
structure Tied (B : Book p) (T : Tally R) (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (kp : Name → p.Party → Tag R) : Prop where
  book : W.book = Relay.blank B
  held : Held C N W V y
  crew : ∀ r ∈ B.requests, r.crew = c ∧ r.nonce = fun _ => ν
  pool : W.pool = 0
  lead : T.lead = W.lead
  sums : Sums panel g C C' key c T W V y
  final : ∀ a j v, B.opens a p.last j = some v → T.final a j = v ∧
    kp a j = (sent panel g C C' (jobFor key c W V y (.stage a p.last v)) j (.stage a p.last v)).2.2 j
  last : ∀ a v, p.signers c \ C ⊆ T.who (.open a v) → T.last a = v
  agreed : ∀ a v, B.agreed a = some v → p.signers c \ C ⊆ T.who (.open a v) ∧ v.mask = (jobFor key c W V y (.open a v)).base.masked v.chal
  tested : W.tested ⊆ {a₀}
  fresh : W.deposited = ∅ ∧ W.answered = ∅ ∧ Zero W
/-- All signers sent the last stage on the prefix of `v`, and its top and low part are true. -/
def Clean (B : Book p) (V : Vault p) (a : Name) (v : View) : Prop :=
  (∀ l ∈ p.signers c \ C, B.opens a p.last l = some (v.cut p p.last)) ∧ v.top = (V.tries a).arc ∧ v.low = V.low key a v.chal

variable {panel g C C' N key c ν a₀} {ε : ℝ} {B B' : Book p} {T T' : Tally R} {W W' : Desk R} {V V' : Vault p}
  {y y' : Name → p.Party → Vec 5 Fq} {kp : Name → p.Party → Tag R} {j : p.Party} {l : Label R} {round : Option Name}
  {sends : Option (p.Party × Label R)} {test : Option (Name × p.Party × View)}
theorem Zero.points (h : Zero W) (a ν κ) : W.points a ν κ = {} := by
  have : ∀ k i, W.at' k i = {} := fun k i => by
    rw [Desk.at']; cases e : W.named k with
    | none => rfl
    | some z => rw [h k z e]; rfl
  simp only [Desk.points, this]
theorem Zero.job (h : Zero W) : (jobFor key c W V y l).named = {} := by
  simp only [jobFor, Ends.jobOf]; split_ifs
  · exact h.points ..
  · exact (congrArg bareNamed (h.points ..)).trans rfl
theorem Zero.name (h : Zero W) (n) : Zero (W.name n zeros) := fun k z e => by
  simp only [Desk.name, update_apply] at e; split_ifs at e
  · cases x : W.named n <;> simp only [x, Option.getD_none, Option.getD_some, Option.some.injEq] at e
    exacts [e.symm, e ▸ h _ _ x]
  · exact h k z e
theorem Zero.note (h : Zero W) (B x r) : Zero (W.note zeros 0 B x r).1 := by
  unfold Desk.note; split
  case h_2 => exact (h.name none).name _
  all_goals exact h
theorem honest_nonempty (F : Fits panel C C' R ε) (c : p.Crew) : (p.signers c \ C).Nonempty :=
  sdiff_nonempty_of_card_lt_card (by have := card_le_card F.within; have := F.size; have := F.profile.sizes.1; have := F.profile.sizes.2.2 c; omega)
theorem few (F : Fits panel C C' R ε) : #C ≤ p.f := F.size ▸ card_le_card F.within
theorem job_still (k : Held C N W V y) (st : Stays W V y W' V' y') (h : Sent W.book j (Ends.down l)) : jobFor key c W' V' y' l = jobFor key c W V y l := by
  obtain ⟨-, -, r, tr, -⟩ := k.kept.sender h
  rw [down_attempt] at tr
  rw [jobFor_eq key c tr.1, jobFor_eq key c (st.still.requests _ _ tr.1), st.job k h tr.1]
theorem Sums.within (h : Sums panel g C C' key c T W V y) (k : Held C N W V y) (book : W.book = Relay.blank B)
    (crew : ∀ r ∈ B.requests, r.crew = c ∧ r.nonce = fun _ => ν) (hl : Booked l) : T.who l ⊆ p.signers c \ C := fun j hj => by
  obtain ⟨-, -, r, tr, m⟩ := k.kept.sender ((h.1 l j hl).1 hj)
  exact crew_at crew (show B.At _ r from (book ▸ (show W.book.At _ r from tr.1) : (Relay.blank B).At _ r)) ▸ m
theorem Sums.all (h : Sums panel g C C' key c T W V y) (book : W.book = Relay.blank B) (hl : Booked l) (O : Finset p.Party) :
    All C B O (Ends.down l) ↔ O \ C ⊆ T.who l := by
  have : ∀ i, Sent B i (Ends.down l) ↔ i ∈ T.who l := fun i => by rw [h.1 _ _ hl, book]; cases l <;> rfl
  simp only [All, this]; rfl
theorem Sums.quiet (h : Sums panel g C C' key c T W V y) (k : Held C N W V y) (mv : Moved C N W V y W' V' y' round none test)
    (e : T'.who = T.who) (e' : T'.sum = T.sum) : Sums panel g C C' key c T' W' V' y' :=
  ⟨fun l j hl => by rw [e, h.1 _ _ hl, mv.change.sent]; simp, fun l hl => by
    rw [e, e', h.2 _ hl]; exact sum_congr rfl fun j hj => by rw [job_still k mv.stays ((h.1 l j hl).1 hj)]⟩
theorem Sums.add (h : Sums panel g C C' key c T W V y) (k : Held C N W V y) (mv : Moved C N W V y W' V' y' round (some (j, l)) test) :
    Sums panel g C C' key c (T.add j l (l.shown j (sent panel g C C' (jobFor key c W' V' y' l) j l))) W' V' y' := by
  have bl := (mv.before j l rfl).1
  have old (l) (hl : Booked l) : T.sum l = ∑ j ∈ T.who l, l.shown j (sent panel g C C' (jobFor key c W' V' y' l) j l) :=
    (h.2 l hl).trans (sum_congr rfl fun j hj => by rw [job_still k mv.stays ((h.1 l j hl).1 hj)])
  refine ⟨fun l' j' hl => ?_, fun l' hl => ?_⟩ <;> by_cases e : l' = l
  · subst e; simp only [Tally.add, update_self, mem_insert, h.1 _ _ hl, mv.change.sent]; simp [or_comm, eq_comm]
  · have : Ends.down l ≠ Ends.down l' := fun x => e (down_inj bl hl x).symm
    simp only [Tally.add, update_of_ne e, h.1 _ _ hl, mv.change.sent]; simp [this]
  · subst e; simp only [Tally.add, update_self]
    rw [sum_insert fun x => mv.change.once j _ rfl ((h.1 _ _ hl).1 x), old _ hl, add_comm]
  · simp only [Tally.add, update_of_ne e, old _ hl]
section Values
variable (s : Sums panel g C C' key c T W V y) (k : Held C N W V y) (book : W.book = Relay.blank B)
  (crew : ∀ r ∈ B.requests, r.crew = c ∧ r.nonce = fun _ => ν) (F : Fits panel C C' R ε) (z : Zero W)
include s k book crew F z
theorem Sums.top (lead : T.lead = W.lead) {a m i} (hi : p.openers c (p.slot i) \ C ⊆ T.who (.top a m)) :
    topOf (T.lead a) (T.sum (.top a m)) i = (V.tries a).arc i := by
  have e := job_crew (key := key) (V := V) (y := y) (l := .top a m) book crew
  have := part_top (g := g) (J := jobFor key c W V y (.top a m)) F z.job (disjoint_of_subset_left (s.within k book crew (l := .top a m) trivial) sdiff_disjoint) a m (e.symm ▸ hi)
  rw [jobFor, jobOf_fixed] at this
  rw [lead, s.2 (.top a m) trivial]; exact this
theorem Sums.low {a n v i} (hs : p.stage (p.slot i) = n) (hi : p.openers c (p.slot i) \ C ⊆ T.who (.stage a n v)) :
    (T.sum (.stage a n v)).1 i = V.low key a v.chal i := by
  have e := job_crew (key := key) (V := V) (y := y) (l := .stage a n v) book crew
  have := part_low (g := g) (J := jobFor key c W V y (.stage a n v)) F z.job (disjoint_of_subset_left (s.within k book crew (l := .stage a n v) trivial) sdiff_disjoint) a n v hs (e.symm ▸ hi)
  rw [Wire.Job.low, show (jobFor key c W V y (.stage a n v)).base.fixed = _ from jobOf_fixed _] at this
  rw [s.2 (.stage a n v) trivial]; exact this
theorem Sums.mask {a v} (hi : p.signers c \ C ⊆ T.who (.stage a p.last v)) : (T.sum (.stage a p.last v)).2.1 = V.masked key a v := by
  have e := job_crew (key := key) (V := V) (y := y) (l := .stage a p.last v) book crew
  have := part_mask (g := g) (J := jobFor key c W V y (.stage a p.last v)) F z.job a v
  rw [e] at this
  rw [s.2 (.stage a p.last v) trivial, (s.within k book crew (l := .stage a p.last v) trivial).antisymm hi, this]
  obtain ⟨j, hj⟩ := honest_nonempty F c
  obtain ⟨-, sta, r, tr, -⟩ := k.kept.sender ((s.1 (.stage a p.last v) j trivial).1 (hi hj))
  obtain ⟨r', tr', -, pn, -⟩ := k.kept.plans _ sta
  obtain rfl := tr.1.unique tr'.1
  rw [jobFor_eq key c (l := .stage a p.last v) tr.1, Vault.masked, show (V.tries a).plan.nonce = _ from pn]
  simp only [Ends.jobOf, if_pos (show Masks (Label.stage (R := R) a p.last v) from rfl)]; rfl
end Values
theorem Tied.sound (h : Tied panel g C C' N key c ν a₀ B T W V y kp) : (Relay.blank B).Sound C := h.book ▸ h.held.sound
theorem Tied.check (h : Tied panel g C C' N key c ν a₀ B T W V y kp) (a j ok) : Tied panel g C C' N key c ν a₀ B T (check W a j ok) V y kp :=
  { h with held := h.held.check .. }
theorem Tied.member (h : Tied panel g C C' N key c ν a₀ B T W V y kp) {n} (e : B.status j n ≠ .idle) : j ∈ p.signers c \ C := by
  obtain ⟨r, hr, m, -⟩ := h.sound.joined j n e
  exact crew_at h.crew (show B.At n r from hr) ▸ m
/-- On a clean view the clerk's reply passes the test. -/
theorem Tied.passes (h : Tied panel g C C' N key c ν a₀ B T W V y kp) (F : Fits panel C C' R ε) {a v} (hj : j ∈ p.signers c \ C)
    (cl : Clean C key c B V a v) : Passes g C' ⟨W, V, y, kp⟩ ((T.sum (.stage a p.last (T.final a j))).2.2 j) a j v := by
  obtain ⟨e₁, e₂⟩ := h.final a j _ (cl.1 j hj)
  let l : Label R := .stage a p.last (v.cut p p.last)
  have e := job_crew (key := key) (V := V) (y := y) (l := l) h.book h.crew
  have w : T.who l = p.signers c \ C := (h.sums.within h.held h.book h.crew (l := l) trivial).antisymm
    ((h.sums.all h.book (l := l) trivial _).1 fun i hi => cl.1 i hi)
  have fx : (jobFor key c W V y l).fixed = _ := jobOf_fixed _
  have := checks (g := g) (J := jobFor key c W V y l) F a (v.cut p p.last) (v := v) (by rw [fx]; exact cl.2.1)
    (by rw [Wire.Job.low, show (jobFor key c W V y l).base.fixed = _ from fx]; exact cl.2.2) (i := j) (by rw [e]; exact hj)
  have nm : (jobFor key c W V y l).named.tagKey = (W.at' none 0).tagKey := by simp only [jobFor, Ends.jobOf]; split_ifs <;> rfl
  simp only [known_zero F h.fresh.2.2.job, add_zero, e, fx, nm] at this
  rw [Passes, e₁, h.sums.2 l trivial, w]
  exact (congrArg _ e₂).trans this
theorem Tied.stays (h : Tied panel g C C' N key c ν a₀ B T W V y kp) (F : Fits panel C C' R ε) (mv : Moved C N W V y W' V' y' round sends test)
    (s' : Sums panel g C C' key c T' W' V' y') {a v} (e : B.agreed a = some v) :
    p.signers c \ C ⊆ T'.who (.open a v) ∧ v.mask = (jobFor key c W' V' y' (.open a v)).base.masked v.chal := by
  obtain ⟨a₁, a₂⟩ := h.agreed a v e
  obtain ⟨j, hj⟩ := honest_nonempty F c
  exact ⟨fun i hi => (s'.1 (.open a v) _ trivial).2 ((mv.change.sent _ _).2 (.inl ((h.sums.1 (.open a v) _ trivial).1 (a₁ hi)))),
    job_still h.held mv.stays ((h.sums.1 (.open a v) _ trivial).1 (a₁ hj)) ▸ a₂⟩
/-- The record of the last stage stays for all that sent it before the step. -/
theorem Tied.final' (h : Tied panel g C C' N key c ν a₀ B T W V y kp) (mv : Moved C N W V y W' V' y' round sends test) {a j v}
    (e : B.opens a p.last j = some v) : T.final a j = v ∧
      kp a j = (sent panel g C C' (jobFor key c W' V' y' (.stage a p.last v)) j (.stage a p.last v)).2.2 j := by
  rw [job_still h.held mv.stays (l := .stage a p.last v) (j := j) (by rw [h.book]; exact e)]; exact h.final a j v e
theorem opens_iff (book : W.book = Relay.blank B) (book' : W'.book = Relay.blank B') (mv : Moved C N W V y W' V' y' round sends test) (a s j v) :
    B'.opens a s j = some v ↔ B.opens a s j = some v ∨ sends = some (j, .stage a s v) := by
  have := mv.change.sent j (.stage a s v)
  rw [book, book'] at this
  refine this.trans (or_congr_right ⟨fun z => ?_, fun z => by rw [z]; rfl⟩)
  obtain ⟨⟨j', l⟩, z₁, u⟩ := Option.map_eq_some_iff.1 z
  obtain ⟨u₁, u₂⟩ := Prod.mk.inj u
  rw [z₁, ← u₁, down_inj (l' := .stage a s v) (mv.before _ _ z₁).1 trivial u₂]
end MoulinCores.Wire.First.Witness.Beside
