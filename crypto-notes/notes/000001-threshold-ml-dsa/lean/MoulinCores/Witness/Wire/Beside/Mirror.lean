import MoulinCores.Witness.Wire.Beside.Tally
import MoulinCores.Proof.Wire.Kept

/-! # The clerk gives the replies of the ideal steps, beside a corrupt set -/
noncomputable section
namespace MoulinCores.Wire.Witness.Beside
open Common Common.KeyOnly Finset Function Classical Relay Outer
open Run (jobAt jobAt_eq Asks Permits Passed Fine Joint blur mirror)
variable {p : Profile} {R : Rings p} (H : Bytes → Out) (g : (z : Table R) → z.Val) (C C' : Finset p.Party) (N : Counts) (key : Key) (c : p.Crew)
  (a₀ : Name)

/-- The sums follow the book. -/
def Sums (T : Tally R) (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) : Prop :=
  (∀ l j, j ∈ T.who l ↔ Sent W.book j l) ∧ ∀ l, T.sum l = ∑ j ∈ T.who l, sent g C C' (jobAt key c W V y l) j l
/-- The desk holds zero as all named points. -/
def Zero (W : Desk R) : Prop := (∀ k x, W.named k = some x → x = fun _ => default) ∧ ∀ a v m, W.marks a v = some m → m = noMarks R
theorem Zero.note {W : Desk R} (z : Zero W) (B x r) : Zero (W.note (fun _ => default) (noMarks R) B x r).1 := by
  have opt {β : Type} {o : Option β} {b x : β} (h : ∀ x, o = some x → x = b) (e : some (o.getD b) = some x) : x = b := by
    cases o with
    | none => exact (Option.some.inj e).symm
    | some y => exact (Option.some.inj e).symm.trans (h y rfl)
  unfold Desk.note; split
  · exact ⟨fun k x e => by dsimp only at e; split_ifs at e; exacts [opt (z.1 k) e, z.1 k x e], z.2⟩
  · exact z
  · exact z
  · exact z
  · refine ⟨z.1, fun a v m e => ?_⟩
    simp only [update_apply] at e
    split_ifs at e with h₁
    · rw [update_apply] at e; split_ifs at e
      exacts [opt (z.2 _ _) e, z.2 _ _ _ e]
    · exact z.2 _ _ _ e
  · exact z
theorem Zero.blank {W : Desk R} (z : Zero W) (key c V y l) : Blank (jobAt key c W V y l) := by
  have a (n : Option ℕ) (i : ℕ) : (W.named n).elim default (· i) = default := by
    cases e : W.named n with
    | none => rfl
    | some x => rw [z.1 n x e]; rfl
  have h (r b κ) : W.holds r b κ = default := by simp only [Desk.holds, a]
  have m (r l) : (W.setting r l).marks = noMarks R := by
    cases l with
    | release a v =>
      show (W.marks a v).getD _ = _
      cases e : W.marks a v with
      | none => rfl
      | some x => exact z.2 a v x e
    | _ => rfl
  simp only [Blank, jobAt, jobOf]
  generalize (W.book.requests[l.attempt.1]?).getD _ = r
  split_ifs
  · exact ⟨h .., m r l⟩
  · exact ⟨by rw [show (W.setting r l).holds = _ from h ..]; rfl, m r l⟩
/-- What ties a run on messages to a run on the ideal steps with the book `B`. -/
structure Tied (B : Book p) (T : Tally R) (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) : Prop where
  book : W.book = blank B
  kept : Kept C N W V y
  crew : ∀ r ∈ B.requests, r.crew = c
  lead : T.lead = W.lead
  sums : Sums g C C' key c T W V y
  last : ∀ a v, p.signers c \ C ⊆ T.who (.release a v) → T.last a = v
  agreed : ∀ a v, B.agreed a = some v → p.signers c \ C ⊆ T.who (.release a v) ∧ (jobAt key c W V y (.release a v)).True v
  tested : W.tested ⊆ {a₀}
  zero : Zero W
def Rel (s : Book p × Vault p) (t : Tally R × State (R := R)) : Prop := t.2.2.1 = s.2 ∧ Tied g C C' N key c a₀ s.1 t.1 t.2.1 t.2.2.1 t.2.2.2
/-- The result of a call beside the clerk, from the result of the book's step. -/
def after (T : Tally R) (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (x : Call p) (o : (x.Reply × Book p) × Vault p) :
    x.Reply × Tally R × State (R := R) :=
  let W' := W.note (fun _ => default) (noMarks R) o.1.2 x o.1.1; let s := (W'.1, o.2, noiseAfter V o.2 y x)
  let u := reading C c T x (o.1.1, outcome g C C' key s (target o.1.2 W'.2)); (u.1, u.2, s)

variable {H g C C' N key c a₀} {ε : ℝ} {B B' : Book p} {T T' : Tally R} {W W' : Desk R} {V V' : Vault p}
  {y y' : Name → p.Party → Vec 5 Fq} {j : p.Party} {l : Label} {round : Option Name} {sends : Option (p.Party × Label)}
theorem job_still (k : Kept C N W V y) (st : Still W V y W' V' y') (h : Sent W.book j l) : jobAt key c W' V' y' l = jobAt key c W V y l := by
  obtain ⟨-, -, r, tr, -⟩ := k.sender h
  rw [jobAt_eq key c tr.1, jobAt_eq key c (st.requests _ _ tr.1), st.job k h tr.1]
theorem crew_at (crew : ∀ r ∈ B.requests, r.crew = c) {n r} (h : B.At n r) : r.crew = c := crew r (List.mem_of_getElem? h)
theorem job_crew (book : W.book = blank B) (crew : ∀ r ∈ B.requests, r.crew = c) : (jobAt key c W V y l).setting.crew = c := by
  rw [jobAt, jobOf_crew, book]
  cases e : (blank B).requests[l.attempt.1]? with
  | none => rfl
  | some r => exact crew_at crew e
theorem job_fits (ok : p.Ok) (hR : R.Ok ε) (hs : C ⊆ C') (hC : #C' = p.f) : Fits C C' (jobAt key c W V y l) ε := ⟨ok, hR, hs, hC, jobOf_lead _⟩
theorem Sums.within (h : Sums g C C' key c T W V y) (k : Kept C N W V y) (book : W.book = blank B) (crew : ∀ r ∈ B.requests, r.crew = c) :
    T.who l ⊆ p.signers c \ C := fun j hj => by
  obtain ⟨-, -, r, tr, m⟩ := k.sender ((h.1 l j).1 hj)
  exact crew_at crew (show B.At _ r from (book ▸ tr.1 : (blank B).At _ r)) ▸ m
theorem Sums.all (h : Sums g C C' key c T W V y) (book : W.book = blank B) (O : Finset p.Party) : All C B O l ↔ O \ C ⊆ T.who l := by
  have : ∀ i, Sent B i l ↔ i ∈ T.who l := fun i => by rw [h.1, book]; cases l <;> rfl
  simp only [All, this]; rfl
theorem Sums.quiet (h : Sums g C C' key c T W V y) (k : Kept C N W V y) (st : Still W V y W' V' y') (ch : Change W.book W'.book round none)
    (e : T'.who = T.who) (e' : T'.sum = T.sum) : Sums g C C' key c T' W' V' y' :=
  ⟨fun l j => by rw [e, h.1, ch.sent]; simp, fun l => by
    rw [e, e', h.2]; exact sum_congr rfl fun j hj => by rw [job_still k st ((h.1 l j).1 hj)]⟩
theorem Sums.add (h : Sums g C C' key c T W V y) (k : Kept C N W V y) (st : Still W V y W' V' y') (ch : Change W.book W'.book round (some (j, l))) :
    Sums g C C' key c (T.add j l (sent g C C' (jobAt key c W' V' y' l) j l)) W' V' y' := by
  have old (l) : T.sum l = ∑ j ∈ T.who l, sent g C C' (jobAt key c W' V' y' l) j l :=
    (h.2 l).trans (sum_congr rfl fun j hj => by rw [job_still k st ((h.1 l j).1 hj)])
  refine ⟨fun l' j' => ?_, fun l' => ?_⟩ <;> by_cases e : l' = l
  · subst e; simp only [Tally.add, update_self, mem_insert, h.1, ch.sent]; simp [or_comm, eq_comm]
  · simp only [Tally.add, update_of_ne e, h.1, ch.sent]; simp [Ne.symm e]
  · subst e; simp only [Tally.add, update_self]; rw [sum_insert fun x => ch.once j l' rfl ((h.1 _ _).1 x), old, add_comm]
  · simp only [Tally.add, update_of_ne e, old]
section Values
variable (s : Sums g C C' key c T W V y) (k : Kept C N W V y) (book : W.book = blank B) (crew : ∀ r ∈ B.requests, r.crew = c)
  (ok : p.Ok) (hR : R.Ok ε) (hs : C ⊆ C') (hC : #C' = p.f) (z : Zero W)
include s k book crew ok hR hs hC z
theorem Sums.top (lead : T.lead = W.lead) {a m i} (hi : p.openers c (p.slot i) \ C ⊆ T.who (.top a m)) :
    topOf (T.lead a) (T.sum (.top a m)) i = (V.tries a).arc i := by
  rw [lead]
  have e := job_crew (key := key) (V := V) (y := y) (l := .top a m) book crew
  rw [s.2]; exact part_top (job_fits ok hR hs hC) (z.blank ..) (e.symm ▸ s.within k book crew) a m (e.symm ▸ hi)
theorem Sums.low {a n v i} (hn : p.stage (p.slot i) = n) (hi : p.openers c (p.slot i) \ C ⊆ T.who (.stage a n v)) :
    (T.sum (.stage a n v)).1 i = V.low key a v.chal i := by
  have e := job_crew (key := key) (V := V) (y := y) (l := .stage a n v) book crew
  rw [s.2]; exact part_low (job_fits ok hR hs hC) (z.blank ..) (e.symm ▸ s.within k book crew) a n v hn (e.symm ▸ hi)
theorem Sums.mask {a v} (hi : p.signers c \ C ⊆ T.who (.stage a p.last v)) : (T.sum (.stage a p.last v)).2 = V.masked key a v := by
  have e := job_crew (key := key) (V := V) (y := y) (l := .stage a p.last v) book crew
  have := part_mask (g := g) (job_fits (key := key) (c := c) (W := W) (V := V) (y := y) (l := .stage a p.last v) ok hR hs hC) (z.blank ..) a v
  rw [e] at this
  rw [s.2, (s.within k book crew).antisymm hi, this]
  simp only [Job.masked, jobAt, jobOf, if_pos (show (Label.stage a p.last v).Masks (p := p) from rfl)]; rfl
end Values
theorem signers_nonempty (ok : p.Ok) (hf : #C ≤ p.f) (c : p.Crew) : (p.signers c \ C).Nonempty :=
  sdiff_nonempty_of_card_lt_card (by have := ok.sizes.1; have := ok.sizes.2.2 c; omega)
theorem Tied.stays (h : Tied g C C' N key c a₀ B T W V y) (ok : p.Ok) (hf : #C ≤ p.f) (st : Still W V y W' V' y') (ch : Change W.book W'.book round sends)
    (s' : Sums g C C' key c T' W' V' y') {a v} (e : B.agreed a = some v) :
    p.signers c \ C ⊆ T'.who (.release a v) ∧ (jobAt key c W' V' y' (.release a v)).True v := by
  obtain ⟨a₁, a₂⟩ := h.agreed a v e
  obtain ⟨j, hj⟩ := signers_nonempty ok hf c
  exact ⟨fun i hi => (s'.1 _ _).2 ((ch.sent _ _).2 (.inl ((h.sums.1 _ _).1 (a₁ hi)))), job_still h.kept st ((h.sums.1 _ _).1 (a₁ hj)) ▸ a₂⟩
theorem Tied.admits (h : Tied g C C' N key c a₀ B T W V y) (hN : 1 ≤ N.tests) {x : Call p} (hx : Permits c a₀ x) : W.Admits N x := by
  cases x with
  | act n x =>
    cases x with
    | release i j =>
      obtain rfl : (n, i) = a₀ := hx
      rcases subset_singleton_iff.1 h.tested with e | e
      · exact .inr (by rw [e]; exact hN)
      · exact .inl (e ▸ mem_singleton_self _)
    | ask => exact hx
    | _ => trivial
  | _ => trivial
theorem not_asks {x : Call p} (hx : Permits c a₀ x) : ¬ Asks x := by
  cases x with
  | act n x => cases x <;> first | exact not_false | exact fun _ => hx
  | _ => exact not_false
theorem Tied.clerk_eq (h : Tied g C C' N key c a₀ B T W V y) (hN : 1 ≤ N.tests) {x : Call p} (hx : Permits c a₀ x) :
    onClerk H g C C' N key c (.inr x) (T, W, V, y) =
      (lawWith (withG H (half key)) (Book.step C N x (blank B)) V).map (after g C C' key c T W V y x) := by
  rw [onClerk_call _ _ _ _ _ _ _ (not_asks hx), onWire_call _ _ _ _ _ _ (h.admits hN hx), PMF.map_comp, h.book]; rfl
theorem Tied.stepped (h : Tied g C C' N key c a₀ B T W V y) (ok : p.Ok) (hf : #C ≤ p.f) (hN : 1 ≤ N.tests) {x : Call p} (hx : Permits c a₀ x) {o}
    (ho : o ∈ (lawWith (withG H (half key)) (Book.step C N x (blank B)) V).support) : Stepped C N W V y x (fun _ => default) (noMarks R) o.1 o.2 :=
  (h.kept.step ok hf x (h.admits hN hx) (fun _ => default) (noMarks R)).support (withG H (half key))
    (fun _ _ r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]) (fun _ _ => rfl) o (h.book ▸ ho)
theorem steps_eq (x : Call p) : onSteps H C N key (.inr x) (B, V) =
    (lawWith (withG H (Vault.answer key)) (Book.step C N x B) V).map fun r => (r.1.1, r.1.2, r.2) := rfl

/-- A step with no message. -/
theorem Tied.quiet (h : Tied g C C' N key c a₀ B T W V y) (ok : p.Ok) (hf : #C ≤ p.f) {x : Call p} {r : x.Reply}
    (hx : Plain x ∨ ∃ n z, ∃ e : x = .act n z, (e ▸ r : (Call.act n z).Reply) = none) (s : Stepped C N W V y x (fun _ => default) (noMarks R) (r, blank B') V')
    (e : B'.agreed = B.agreed) (crew : ∀ r ∈ B'.requests, r.crew = c) :
    let u := after g C C' key c T W V y x ((r, blank B'), V')
    u.1 = blur x r ∧ Rel g C C' N key c a₀ (B', V') u.2 := by
  obtain ⟨book, k', st, ch⟩ := s
  have : (W.note (fun _ => default) (noMarks R) (blank B') x r).2 = none ∧ (W.note (fun _ => default) (noMarks R) (blank B') x r).1.tested = W.tested ∧
      (reading C c T x (r, none)).1 = blur x r ∧ (reading C c T x (r, none)).2.who = T.who ∧ (reading C c T x (r, none)).2.sum = T.sum ∧
      (reading C c T x (r, none)).2.last = T.last ∧ (reading C c T x (r, none)).2.lead = (W.note (fun _ => default) (noMarks R) (blank B') x r).1.lead := by
    have l := h.lead
    rcases hx with hx | ⟨n, z, rfl, rfl⟩
    · cases x with
      | act n x =>
        cases x <;> first | exact hx.elim | skip
        all_goals cases r <;> refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩ <;> first | exact l | exact congrArg (update · _ _) l
      | _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, l⟩
    · cases z <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, l⟩
  obtain ⟨n₁, n₂, r₁, r₂, r₃, r₄, r₅⟩ := this
  replace ch : Change W.book (W.note (fun _ => default) (noMarks R) (blank B') x r).1.book (rounds x r) none := by rw [← n₁, book]; exact ch
  have s' := h.sums.quiet h.kept st ch r₂ r₃
  simp only [after, n₁, target, Option.bind_none, outcome]
  exact ⟨r₁, rfl, book, k', crew, r₅, s', fun a v x => r₄ ▸ h.last a v (r₂ ▸ x), fun a v x => h.stays ok hf st ch s' (e ▸ x), n₂ ▸ h.tested, h.zero.note ..⟩

/-- A step with a message, apart from the record of views and verdicts. -/
theorem Tied.sending (h : Tied g C C' N key c a₀ B T W V y) {x : Call p} {r : x.Reply} (s : Stepped C N W V y x (fun _ => default) (noMarks R) (r, blank B') V)
    (hy : noiseAfter V V y x = y) (n₁ : (W.note (fun _ => default) (noMarks R) (blank B') x r).2 = some (j, l)) (req : B'.requests = B.requests) {q}
    (hq : B.At l.attempt.1 q) : let W' := (W.note (fun _ => default) (noMarks R) (blank B') x r).1
    let m := sent g C C' (jobAt key c W' V y l) j l
    after g C C' key c T W V y x ((r, blank B'), V) = ((reading C c T x (r, some ⟨l, m⟩)).1, (reading C c T x (r, some ⟨l, m⟩)).2, W', V, y) ∧
    q.crew = c ∧ W'.book = blank B' ∧ Kept C N W' V y ∧ (∀ r ∈ B'.requests, r.crew = c) ∧ Sums g C C' key c (T.add j l m) W' V y ∧
    Still W V y W' V y ∧ Change W.book W'.book (rounds x r) (some (j, l)) ∧ jobAt key c W' V y l = jobOf key W' V y q l := by
  obtain ⟨book, k', st, ch⟩ := s
  simp only [hy] at k' st
  have hq' : B'.At l.attempt.1 q := by rw [Book.At, req]; exact hq
  have at' : (W.note (fun _ => default) (noMarks R) (blank B') x r).1.book.At l.attempt.1 q := by rw [book]; exact hq'
  have ch' : Change W.book (W.note (fun _ => default) (noMarks R) (blank B') x r).1.book (rounds x r) (some (j, l)) := by rw [← n₁, book]; exact ch
  refine ⟨?_, crew_at h.crew hq, book, k', req ▸ h.crew, h.sums.add h.kept st ch', st, ch', jobAt_eq key c at'⟩
  have : target (blank B') (some (j, l)) = some ((j, l), q) := by
    simp [target, show B'.requests[l.attempt.1]? = some q from hq']
  simp only [after, hy, n₁, this, outcome, jobAt_eq key c at']
theorem add_who (T : Tally R) (j) {l l' : Label} (e : l' ≠ l) (m) : (T.add j l m).who l' = T.who l' := update_of_ne e ..
theorem Tied.last_add (h : Tied g C C' N key c a₀ B T W V y) (hl : ∀ a v, l ≠ .release a v) (m) (a v)
    (x : p.signers c \ C ⊆ (T.add j l m).who (.release a v)) : (T.add j l m).last a = v :=
  h.last a v (add_who T j (hl a v).symm m ▸ x)

theorem Tied.step (h : Tied g C C' N key c a₀ B T W V y) (ok : p.Ok) (hR : R.Ok ε) (hs : C ⊆ C') (hC : #C' = p.f) (hN : 1 ≤ N.tests) {x : Call p}
    (hx : Permits c a₀ x) : Joint (fun r r' => r'.1 = blur x r.1 ∧ Rel g C C' N key c a₀ r.2 r'.2) (onSteps H C N key (.inr x) (B, V))
      (onClerk H g C C' N key c (.inr x) (T, W, V, y)) := by
  have hf : #C ≤ p.f := hC ▸ card_le_card hs
  rw [h.clerk_eq hN hx, steps_eq]
  have both {r r' B'} (b : Both C H N key B V x r r' B') (e : Stepped C N W V y x (fun _ => default) (noMarks R) (r, blank B') V →
      let u := after g C C' key c T W V y x ((r, blank B'), V); u.1 = blur x r' ∧ Rel g C C' N key c a₀ (B', V) u.2) :
      Joint (fun r r' => r'.1 = blur x r.1 ∧ Rel g C C' N key c a₀ r.2 r'.2)
        ((lawWith (withG H (Vault.answer key)) (Book.step C N x B) V).map fun r => (r.1.1, r.1.2, r.2))
        ((lawWith (withG H (half key)) (Book.step C N x (blank B)) V).map (after g C C' key c T W V y x)) := by
    have := e (h.stepped (H := H) ok hf hN hx (o := ((r, blank B'), V)) (by rw [b.1]; simp))
    rw [b.1, b.2, PMF.pure_map, PMF.pure_map]; exact .pure this
  by_cases pl : Plain x
  · have run := (plain_runs H C N key B V x pl).1
    rw [run, PMF.map_comp]
    refine Joint.map _ _ (Joint.diag fun o ho => ?_)
    obtain ⟨e, req⟩ := (plain_keeps C N B x pl).support _ V o ho
    refine h.quiet ok hf (.inl pl) (h.stepped (H := H) ok hf hN hx (o := ((o.1.1, blank o.1.2), o.2))
      (run ▸ (PMF.mem_support_map_iff ..).2 ⟨o, ho, rfl⟩)) e ?_
    rcases req with req | ⟨r, rfl, req⟩ <;> rw [req]
    · exact h.crew
    · exact List.forall_mem_append.2 ⟨h.crew, List.forall_mem_singleton.2 hx⟩
  cases x with
  | act n x =>
    have no (b : Both C H N key B V (.act n x) none none B) := both b fun s =>
      h.quiet ok hf (.inr ⟨n, x, rfl, rfl⟩) s rfl h.crew
    cases x with
    | top i j msg =>
      rcases top_runs C H N key B V n i j msg with b | ⟨q, B', hq, ag, req, b⟩
      · exact no b
      refine both b fun s => ?_
      obtain ⟨e, rfl, book, k', crew, s', st, ch, -⟩ := h.sending (j := j) (l := .top (n, i) msg) s rfl rfl req hq
      rw [e]
      refine ⟨congrArg some ?_, rfl, book, k', crew, h.lead, s', h.last_add (by simp) _, fun a v x => h.stays ok hf st ch s' (ag ▸ x), h.tested, h.zero.note ..⟩
      simp only [s'.all book]
      split_ifs with a
      · exact funext fun l => s'.top k' book crew ok hR hs hC (h.zero.note ..) h.lead ((sdiff_subset_sdiff (ok.openers _ _).1 Subset.rfl).trans a)
      · exact funext fun l => if_ctx_congr Iff.rfl (fun x => s'.top k' book crew ok hR hs hC (h.zero.note ..) h.lead (mem_filter.1 x).2.2) fun _ => rfl
    | «open» i j κ =>
      rcases open_runs C H N key B V n i j κ with b | ⟨q, B', s, v, r, r', hq, ag, req, ph, b, bl⟩
      · exact no b
      refine both b fun z => ?_
      obtain ⟨e, rfl, book, k', crew, s', st, ch, -⟩ := h.sending (j := j) (l := .stage (n, i) s v) z rfl (by simp only [Desk.note, ph]) req hq
      rw [e, bl]
      refine ⟨congrArg some (Prod.ext ?_ ?_), rfl, book, k', crew, h.lead, s', h.last_add (by simp) _,
        fun a v x => h.stays ok hf st ch s' (ag ▸ x), h.tested, h.zero.note ..⟩ <;> simp only [s'.all book]
      · exact funext fun l => if_ctx_congr Iff.rfl (fun x => s'.low k' book crew ok hR hs hC (h.zero.note ..) (mem_filter.1 x).2.1 (mem_filter.1 x).2.2.2) fun _ => rfl
      · refine if_ctx_congr Iff.rfl (fun x => ?_) fun _ => rfl
        obtain ⟨rfl, x⟩ := x
        exact congrArg (fun D => some (D, False, none)) (s'.mask k' book crew ok hR hs hC (h.zero.note ..) x)
    | release i j =>
      rcases release_runs C H N key B V n i j with b | ⟨q, B', v, r, r', hq, req, re, b, ag⟩
      · exact no b
      refine both b fun z => ?_
      obtain ⟨e, rfl, book, k', crew, s', st, ch, job⟩ := h.sending (j := j) (l := .release (n, i) v) z rfl (by simp only [Desk.note, re]; rfl) req hq
      rw [e]
      obtain ⟨j₀, hj₀⟩ := signers_nonempty ok hf q.crew
      have te : (W.note (fun _ => default) (noMarks R) (blank B') (.act n (.release i j)) (some r)).1.tested ⊆ {a₀} :=
        insert_subset (mem_singleton.2 hx) h.tested
      have ag' (a u) (x : B'.agreed a = some u) := (ag a u x).elim (h.stays ok hf st ch s') fun ⟨e₁, e₂, al, t₁, t₂, t₃⟩ => by
        subst e₁ e₂
        refine ⟨(s'.all book _).1 al, t₁, t₂, t₃.trans ?_⟩
        simp only [Job.masked, jobAt, jobOf, if_pos (show (Label.release (n, i) u).Masks (p := p) from trivial)]; rfl
      refine ⟨rfl, rfl, ?_⟩
      simp only [reading]
      split_ifs with a
      · refine ⟨book, k', crew, h.lead, s', fun a' u x => ?_, ag', te, h.zero.note ..⟩
        by_cases e' : a' = (n, i)
        · subst e'
          exact (update_self ..).trans (Option.some.inj (((s'.1 _ _).1 (a hj₀)).symm.trans ((s'.1 _ _).1 (x hj₀))))
        · exact (update_of_ne e' ..).trans (h.last a' u (x.trans (add_who T j (l' := .release a' u) (l := .release (n, i) v) (by simp [e']) 0).subset))
      · refine ⟨book, k', crew, h.lead, s', fun a' u x => h.last a' u ?_, ag', te, h.zero.note ..⟩
        exact add_who T j (l' := .release a' u) (l := .release (n, i) v) (by rintro ⟨⟩; exact a x) _ ▸ x
    | ask => exact hx.elim
    | _ => exact (pl trivial).elim
  | _ => exact (pl trivial).elim

theorem Tied.ask (h : Tied g C C' N key c a₀ B T W V y) (ok : p.Ok) (hR : R.Ok ε) (hs : C ⊆ C') (hC : #C' = p.f) {x : Call p} (hx : Asks x) :
    Joint (fun r r' => (Passed x r.1 → r'.1 = r.1) ∧ r'.2.2.2.1 = r.2.2 ∧ r'.2.2.1.book.signed = r.2.1.signed) (onSteps H C N key (.inr x) (B, V))
      (onClerk H g C C' N key c (.inr x) (T, W, V, y)) := by
  have hf : #C ≤ p.f := hC ▸ card_le_card hs
  cases x with
  | act n x =>
    cases x with
    | ask i =>
      obtain ⟨r, B', e, sg, z⟩ := ask_runs C H N key B V n i
      rw [steps_eq, e, PMF.pure_map, onClerk_ask]
      refine .pure ⟨fun b => ?_, rfl, by rw [h.book, sg]⟩
      rcases r with _ | _ | r <;> first | exact b.elim | skip
      obtain ⟨v, q, hq, ag, pa, rfl⟩ := z r rfl
      obtain ⟨al, tr⟩ := h.agreed _ _ ag
      obtain ⟨j, hj⟩ := signers_nonempty ok hf c
      have ec := job_crew (key := key) (V := V) (y := y) (l := .release (n, i) v) h.book h.crew
      have cell : ((jobAt key c W V y (.release (n, i) v)).cell.val : ℤ) = (V.kits v.kit).cell := by
        simp only [jobAt, jobOf, if_pos (show (Label.release (n, i) v).Masks (p := p) from trivial), Fin.val_ofNat, Label.kit,
          Nat.mod_eq_of_lt (cell_lt _)]
      have pa' : Passes (jobAt key c W V y (.release (n, i) v)) v.mask := by rw [Passes, cell]; exact pa
      have := part_release (g := g) (job_fits ok hR hs hC) (h.zero.blank ..) (n, i) tr pa'
      rw [ec, Job.verdict, if_pos (show _ ≤ _ from pa'), ec] at this
      obtain ⟨ro, sta, -⟩ := h.kept.sender ((h.sums.1 _ _).1 (al hj))
      obtain ⟨q', tq, -, -, -, no⟩ := h.kept.plans _ sta
      rw [h.kept.full _ ro q' tq.1, Request.honest, crew_at h.crew (show B.At _ q' from (h.book ▸ tq.1 : (blank B).At _ q'))] at no
      refine congrArg some ?_
      rw [h.last _ _ al, h.sums.2, (h.sums.within h.kept h.book h.crew).antisymm al, this, modq_add, modq_scale]
      exact congrArg (fun u => some (u + _)) no.symm
    | _ => exact hx.elim
  | _ => exact hx.elim

/-- The two runs of a program end with one vault and one list of signed messages, and a good result on the ideal steps is the result on messages. -/
theorem joint_runs {α : Type} {Good : α → Prop} {A : Adversary p α} (hA : Fine c a₀ Good A) (ok : p.Ok) (hR : R.Ok ε) (hs : C ⊆ C') (hC : #C' = p.f)
    (hN : 1 ≤ N.tests) : Joint (fun r r' => (Good r.1 → r'.1 = r.1) ∧ r'.2.2.2.1 = r.2.2 ∧ r'.2.2.1.book.signed = r.2.1.signed)
      (lawWith (onSteps H C N key) A ({}, {})) (lawWith (onClerk H g C C' N key c) A ({}, {}, {}, 0)) :=
  have hf : #C ≤ p.f := hC ▸ card_le_card hs
  mirror (Rel := Rel g C C' N key c a₀) (Last := fun s t => t.2.2.1 = s.2 ∧ t.2.1.book.signed = s.1.signed) (onSteps_hash H C N key)
    (onClerk_hash H g C C' N key c) (fun _ _ h => ⟨h.1, by rw [h.2.book]⟩)
    (fun _ ⟨_, _⟩ ⟨_, _, _, _⟩ hx ⟨e, h⟩ => by cases e; exact h.step ok hR hs hC hN hx)
    (fun _ ⟨_, _⟩ ⟨_, _, _, _⟩ hx ⟨e, h⟩ => by cases e; exact h.ask ok hR hs hC hx) hA
    ⟨rfl, rfl, Kept.first ok hf, by simp, rfl, ⟨fun l j => by cases l <;> simp [Sent], fun _ => rfl⟩,
      fun _ _ x => absurd (subset_empty.1 x) (signers_nonempty ok hf c).ne_empty, nofun, empty_subset _, nofun, nofun⟩

end MoulinCores.Wire.Witness.Beside
