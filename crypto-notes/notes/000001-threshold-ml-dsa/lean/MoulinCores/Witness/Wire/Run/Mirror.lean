import MoulinCores.Witness.Wire.Run.Tally
import MoulinCores.Proof.Wire.Kept

/-! # The clerk gives the replies of the ideal steps -/
noncomputable section
namespace MoulinCores.Wire.Witness.Run
open Common Common.KeyOnly Finset Function Classical Relay Outer
variable {p : Profile} {R : Rings p} (H : Bytes → Out) (g : (z : Table R) → z.Val) (C' : Finset p.Party) (N : Counts) (key : Key) (c : p.Crew)
  (named : ℕ → R.Holds) (marks : R.Marks) (a₀ : Name)

/-- The sums follow the book. -/
def Sums (T : Tally R) (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) : Prop :=
  (∀ l j, j ∈ T.who l ↔ Sent W.book j l) ∧ ∀ l, T.sum l = ∑ j ∈ T.who l, sent g ∅ C' (jobAt key c W V y l) j l
/-- What ties a run on messages to a run on the ideal steps with the book `B`. -/
structure Tied (B : Book p) (T : Tally R) (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) : Prop where
  book : W.book = blank B
  kept : Kept ∅ N W V y
  crew : ∀ r ∈ B.requests, r.crew = c
  lead : T.lead = W.lead
  sums : Sums g C' key c T W V y
  last : ∀ a v, p.signers c ⊆ T.who (.release a v) → T.last a = v
  agreed : ∀ a v, B.agreed a = some v → p.signers c ⊆ T.who (.release a v) ∧ (jobAt key c W V y (.release a v)).True v
  tested : W.tested ⊆ {a₀}
def Rel (s : Book p × Vault p) (t : Tally R × State (R := R)) : Prop := t.2.2.1 = s.2 ∧ Tied g C' N key c a₀ s.1 t.1 t.2.1 t.2.2.1 t.2.2.2
/-- The result of a call beside the clerk, from the result of the book's step. -/
def after (T : Tally R) (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (x : Call p) (o : (x.Reply × Book p) × Vault p) :
    x.Reply × Tally R × State (R := R) :=
  let W' := W.note named marks o.1.2 x o.1.1; let s := (W'.1, o.2, noiseAfter V o.2 y x)
  let u := T.read c x (o.1.1, outcome g C' key s (target o.1.2 W'.2)); (u.1, u.2, s)

variable {H g C' N key c named marks a₀} {ε : ℝ} {B B' : Book p} {T T' : Tally R} {W W' : Desk R} {V V' : Vault p}
  {y y' : Name → p.Party → Vec 5 Fq} {j : p.Party} {l : Label} {round : Option Name} {sends : Option (p.Party × Label)}
theorem job_still (k : Kept ∅ N W V y) (st : Still W V y W' V' y') (h : Sent W.book j l) : jobAt key c W' V' y' l = jobAt key c W V y l := by
  obtain ⟨-, -, r, tr, -⟩ := k.sender h
  rw [jobAt_eq key c tr.1, jobAt_eq key c (st.requests _ _ tr.1), st.job k h tr.1]
theorem crew_at (crew : ∀ r ∈ B.requests, r.crew = c) {n r} (h : B.At n r) : r.crew = c := crew r (List.mem_of_getElem? h)
theorem job_crew (book : W.book = blank B) (crew : ∀ r ∈ B.requests, r.crew = c) : (jobAt key c W V y l).setting.crew = c := by
  rw [jobAt, jobOf_crew, book]
  cases e : (blank B).requests[l.attempt.1]? with
  | none => rfl
  | some r => exact crew_at crew e
theorem job_fits (ok : p.Ok) (hR : R.Ok ε) (hC : #C' = p.f) : Fits ∅ C' (jobAt key c W V y l) ε := ⟨ok, hR, empty_subset _, hC, jobOf_lead _⟩
theorem Sums.within (h : Sums g C' key c T W V y) (k : Kept ∅ N W V y) (book : W.book = blank B) (crew : ∀ r ∈ B.requests, r.crew = c) :
    T.who l ⊆ p.signers c := fun j hj => by
  obtain ⟨-, -, r, tr, m⟩ := k.sender ((h.1 l j).1 hj)
  exact crew_at crew (show B.At _ r from (book ▸ tr.1 : (blank B).At _ r)) ▸ (mem_sdiff.1 m).1
theorem Sums.all (h : Sums g C' key c T W V y) (book : W.book = blank B) (O : Finset p.Party) : All B O l ↔ O ⊆ T.who l := by
  have : ∀ i, Sent B i l ↔ i ∈ T.who l := fun i => by rw [h.1, book]; cases l <;> rfl
  simp only [All, sdiff_empty, this]; rfl
theorem Sums.quiet (h : Sums g C' key c T W V y) (k : Kept ∅ N W V y) (st : Still W V y W' V' y') (ch : Change W.book W'.book round none)
    (e : T'.who = T.who) (e' : T'.sum = T.sum) : Sums g C' key c T' W' V' y' :=
  ⟨fun l j => by rw [e, h.1, ch.sent]; simp, fun l => by
    rw [e, e', h.2]; exact sum_congr rfl fun j hj => by rw [job_still k st ((h.1 l j).1 hj)]⟩
theorem Sums.add (h : Sums g C' key c T W V y) (k : Kept ∅ N W V y) (st : Still W V y W' V' y') (ch : Change W.book W'.book round (some (j, l))) :
    Sums g C' key c (T.add j l (sent g ∅ C' (jobAt key c W' V' y' l) j l)) W' V' y' := by
  have old (l) : T.sum l = ∑ j ∈ T.who l, sent g ∅ C' (jobAt key c W' V' y' l) j l :=
    (h.2 l).trans (sum_congr rfl fun j hj => by rw [job_still k st ((h.1 l j).1 hj)])
  refine ⟨fun l' j' => ?_, fun l' => ?_⟩ <;> by_cases e : l' = l
  · subst e; simp only [Tally.add, update_self, mem_insert, h.1, ch.sent]; simp [or_comm, eq_comm]
  · simp only [Tally.add, update_of_ne e, h.1, ch.sent]; simp [Ne.symm e]
  · subst e; simp only [Tally.add, update_self]; rw [sum_insert fun x => ch.once j l' rfl ((h.1 _ _).1 x), old, add_comm]
  · simp only [Tally.add, update_of_ne e, old]
section Values
variable (s : Sums g C' key c T W V y) (k : Kept ∅ N W V y) (book : W.book = blank B) (crew : ∀ r ∈ B.requests, r.crew = c)
  (ok : p.Ok) (hR : R.Ok ε) (hC : #C' = p.f)
include s k book crew ok hR hC
theorem Sums.top (lead : T.lead = W.lead) {a m i} (hi : p.openers c (p.slot i) ⊆ T.who (.top a m)) :
    topOf (T.lead a) (T.sum (.top a m)) i = (V.tries a).arc i := by
  rw [lead]
  have e := job_crew (key := key) (V := V) (y := y) (l := .top a m) book crew
  rw [s.2]; exact part_top (job_fits ok hR hC) (e.symm ▸ s.within k book crew) a m (e.symm ▸ hi)
theorem Sums.low {a n v i} (hs : p.stage (p.slot i) = n) (hi : p.openers c (p.slot i) ⊆ T.who (.stage a n v)) :
    (T.sum (.stage a n v)).1 i = V.low key a v.chal i := by
  have e := job_crew (key := key) (V := V) (y := y) (l := .stage a n v) book crew
  rw [s.2]; exact part_low (job_fits ok hR hC) (e.symm ▸ s.within k book crew) a n v hs (e.symm ▸ hi)
theorem Sums.mask {a v} (hi : p.signers c ⊆ T.who (.stage a p.last v)) : (T.sum (.stage a p.last v)).2 = V.masked key a v := by
  have e := job_crew (key := key) (V := V) (y := y) (l := .stage a p.last v) book crew
  have := part_mask (g := g) (job_fits (key := key) (c := c) (W := W) (V := V) (y := y) (l := .stage a p.last v) ok hR hC) a v
  rw [e] at this
  rw [s.2, (s.within k book crew).antisymm hi, this]
  simp only [Job.masked, jobAt, jobOf, if_pos (show (Label.stage a p.last v).Masks (p := p) from rfl)]; rfl
end Values
theorem signers_nonempty (ok : p.Ok) (c : p.Crew) : (p.signers c).Nonempty :=
  card_pos.1 (by have := ok.sizes.1; have := ok.sizes.2.2 c; omega)
theorem Tied.stays (h : Tied g C' N key c a₀ B T W V y) (ok : p.Ok) (st : Still W V y W' V' y') (ch : Change W.book W'.book round sends)
    (s' : Sums g C' key c T' W' V' y') {a v} (e : B.agreed a = some v) :
    p.signers c ⊆ T'.who (.release a v) ∧ (jobAt key c W' V' y' (.release a v)).True v := by
  obtain ⟨a₁, a₂⟩ := h.agreed a v e
  obtain ⟨j, hj⟩ := signers_nonempty ok c
  exact ⟨fun i hi => (s'.1 _ _).2 ((ch.sent _ _).2 (.inl ((h.sums.1 _ _).1 (a₁ hi)))), job_still h.kept st ((h.sums.1 _ _).1 (a₁ hj)) ▸ a₂⟩
theorem Tied.admits (h : Tied g C' N key c a₀ B T W V y) (hN : 1 ≤ N.tests) {x : Call p} (hx : Permits c a₀ x) : W.Admits N x := by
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
theorem Tied.clerk_eq (h : Tied g C' N key c a₀ B T W V y) (hN : 1 ≤ N.tests) {x : Call p} (hx : Permits c a₀ x) :
    onClerk H g C' N key c named marks (.inr x) (T, W, V, y) =
      (lawWith (withG H (half key)) (Book.step ∅ N x (blank B)) V).map (after g C' key c named marks T W V y x) := by
  rw [onClerk_call _ _ _ _ _ _ _ _ (not_asks hx), onWire_call _ _ _ _ _ _ _ (h.admits hN hx), PMF.map_comp, h.book]; rfl
theorem Tied.stepped (h : Tied g C' N key c a₀ B T W V y) (ok : p.Ok) (hN : 1 ≤ N.tests) {x : Call p} (hx : Permits c a₀ x) {o}
    (ho : o ∈ (lawWith (withG H (half key)) (Book.step ∅ N x (blank B)) V).support) : Stepped ∅ N W V y x named marks o.1 o.2 :=
  (h.kept.step ok (Nat.zero_le _) x (h.admits hN hx) named marks).support (withG H (half key))
    (fun _ _ r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]) (fun _ _ => rfl) o (h.book ▸ ho)
theorem steps_eq (x : Call p) : onSteps H N key (.inr x) (B, V) =
    (lawWith (withG H (Vault.answer key)) (Book.step ∅ N x B) V).map fun r => (r.1.1, r.1.2, r.2) := rfl

/-- A step with no message. -/
theorem Tied.quiet (h : Tied g C' N key c a₀ B T W V y) (ok : p.Ok) {x : Call p} {r : x.Reply}
    (hx : Plain x ∨ ∃ n z, ∃ e : x = .act n z, (e ▸ r : (Call.act n z).Reply) = none) (s : Stepped ∅ N W V y x named marks (r, blank B') V')
    (e : B'.agreed = B.agreed) (crew : ∀ r ∈ B'.requests, r.crew = c) :
    let u := after g C' key c named marks T W V y x ((r, blank B'), V')
    u.1 = blur x r ∧ Rel g C' N key c a₀ (B', V') u.2 := by
  obtain ⟨book, k', st, ch⟩ := s
  have : (W.note named marks (blank B') x r).2 = none ∧ (W.note named marks (blank B') x r).1.tested = W.tested ∧
      (T.read c x (r, none)).1 = blur x r ∧ (T.read c x (r, none)).2.who = T.who ∧ (T.read c x (r, none)).2.sum = T.sum ∧
      (T.read c x (r, none)).2.last = T.last ∧ (T.read c x (r, none)).2.lead = (W.note named marks (blank B') x r).1.lead := by
    have l := h.lead
    rcases hx with hx | ⟨n, z, rfl, rfl⟩
    · cases x with
      | act n x =>
        cases x <;> first | exact hx.elim | skip
        all_goals cases r <;> refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩ <;> first | exact l | exact congrArg (update · _ _) l
      | _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, l⟩
    · cases z <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, l⟩
  obtain ⟨n₁, n₂, r₁, r₂, r₃, r₄, r₅⟩ := this
  replace ch : Change W.book (W.note named marks (blank B') x r).1.book (rounds x r) none := by rw [← n₁, book]; exact ch
  have s' := h.sums.quiet h.kept st ch r₂ r₃
  simp only [after, n₁, target, Option.bind_none, outcome]
  exact ⟨r₁, rfl, book, k', crew, r₅, s', fun a v x => r₄ ▸ h.last a v (r₂ ▸ x), fun a v x => h.stays ok st ch s' (e ▸ x), n₂ ▸ h.tested⟩

/-- A step with a message, apart from the record of views and verdicts. -/
theorem Tied.sending (h : Tied g C' N key c a₀ B T W V y) {x : Call p} {r : x.Reply} (s : Stepped ∅ N W V y x named marks (r, blank B') V)
    (hy : noiseAfter V V y x = y) (n₁ : (W.note named marks (blank B') x r).2 = some (j, l)) (req : B'.requests = B.requests) {q}
    (hq : B.At l.attempt.1 q) : let W' := (W.note named marks (blank B') x r).1
    let m := sent g ∅ C' (jobAt key c W' V y l) j l
    after g C' key c named marks T W V y x ((r, blank B'), V) = ((T.read c x (r, some ⟨l, m⟩)).1, (T.read c x (r, some ⟨l, m⟩)).2, W', V, y) ∧
    q.crew = c ∧ W'.book = blank B' ∧ Kept ∅ N W' V y ∧ (∀ r ∈ B'.requests, r.crew = c) ∧ Sums g C' key c (T.add j l m) W' V y ∧
    Still W V y W' V y ∧ Change W.book W'.book (rounds x r) (some (j, l)) ∧ jobAt key c W' V y l = jobOf key W' V y q l := by
  obtain ⟨book, k', st, ch⟩ := s
  simp only [hy] at k' st
  have hq' : B'.At l.attempt.1 q := by rw [Book.At, req]; exact hq
  have at' : (W.note named marks (blank B') x r).1.book.At l.attempt.1 q := by rw [book]; exact hq'
  have ch' : Change W.book (W.note named marks (blank B') x r).1.book (rounds x r) (some (j, l)) := by rw [← n₁, book]; exact ch
  refine ⟨?_, crew_at h.crew hq, book, k', req ▸ h.crew, h.sums.add h.kept st ch', st, ch', jobAt_eq key c at'⟩
  have : target (blank B') (some (j, l)) = some ((j, l), q) := by
    simp [target, show B'.requests[l.attempt.1]? = some q from hq']
  simp only [after, hy, n₁, this, outcome, jobAt_eq key c at']
theorem add_who (T : Tally R) (j) {l l' : Label} (e : l' ≠ l) (m) : (T.add j l m).who l' = T.who l' := update_of_ne e ..
theorem Tied.last_add (h : Tied g C' N key c a₀ B T W V y) (hl : ∀ a v, l ≠ .release a v) (m) (a v)
    (x : p.signers c ⊆ (T.add j l m).who (.release a v)) : (T.add j l m).last a = v :=
  h.last a v (add_who T j (hl a v).symm m ▸ x)

theorem Tied.step (h : Tied g C' N key c a₀ B T W V y) (ok : p.Ok) (hR : R.Ok ε) (hC : #C' = p.f) (hN : 1 ≤ N.tests) {x : Call p}
    (hx : Permits c a₀ x) : Joint (fun r r' => r'.1 = blur x r.1 ∧ Rel g C' N key c a₀ r.2 r'.2) (onSteps H N key (.inr x) (B, V))
      (onClerk H g C' N key c named marks (.inr x) (T, W, V, y)) := by
  rw [h.clerk_eq hN hx, steps_eq]
  have both {r r' B'} (b : Both H N key B V x r r' B') (e : Stepped ∅ N W V y x named marks (r, blank B') V →
      let u := after g C' key c named marks T W V y x ((r, blank B'), V); u.1 = blur x r' ∧ Rel g C' N key c a₀ (B', V) u.2) :
      Joint (fun r r' => r'.1 = blur x r.1 ∧ Rel g C' N key c a₀ r.2 r'.2)
        ((lawWith (withG H (Vault.answer key)) (Book.step ∅ N x B) V).map fun r => (r.1.1, r.1.2, r.2))
        ((lawWith (withG H (half key)) (Book.step ∅ N x (blank B)) V).map (after g C' key c named marks T W V y x)) := by
    have := e (h.stepped (H := H) ok hN hx (o := ((r, blank B'), V)) (by rw [b.1]; simp))
    rw [b.1, b.2, PMF.pure_map, PMF.pure_map]; exact .pure this
  by_cases pl : Plain x
  · have run := (plain_runs H ∅ N key B V x pl).1
    rw [run, PMF.map_comp]
    refine Joint.map _ _ (Joint.diag fun o ho => ?_)
    obtain ⟨e, req⟩ := (plain_keeps N B x pl).support _ V o ho
    refine h.quiet ok (.inl pl) (h.stepped (H := H) ok hN hx (o := ((o.1.1, blank o.1.2), o.2))
      (run ▸ (PMF.mem_support_map_iff ..).2 ⟨o, ho, rfl⟩)) e ?_
    rcases req with req | ⟨r, rfl, req⟩ <;> rw [req]
    · exact h.crew
    · exact List.forall_mem_append.2 ⟨h.crew, List.forall_mem_singleton.2 hx⟩
  cases x with
  | act n x =>
    have no (b : Both H N key B V (.act n x) none none B) := both b fun s =>
      h.quiet ok (.inr ⟨n, x, rfl, rfl⟩) s rfl h.crew
    cases x with
    | top i j msg =>
      rcases top_runs H N key B V n i j msg with b | ⟨q, B', hq, ag, req, b⟩
      · exact no b
      refine both b fun s => ?_
      obtain ⟨e, rfl, book, k', crew, s', st, ch, -⟩ := h.sending (j := j) (l := .top (n, i) msg) s rfl rfl req hq
      rw [e]
      refine ⟨congrArg some ?_, rfl, book, k', crew, h.lead, s', h.last_add (by simp) _, fun a v x => h.stays ok st ch s' (ag ▸ x), h.tested⟩
      simp only [s'.all book]
      split_ifs with a
      · exact funext fun l => s'.top k' book crew ok hR hC h.lead ((ok.openers _ _).1.trans a)
      · exact funext fun l => if_ctx_congr Iff.rfl (fun x => s'.top k' book crew ok hR hC h.lead (mem_filter.1 x).2.2) fun _ => rfl
    | «open» i j κ =>
      rcases open_runs H N key B V n i j κ with b | ⟨q, B', s, v, r, r', hq, ag, req, ph, b, bl⟩
      · exact no b
      refine both b fun z => ?_
      obtain ⟨e, rfl, book, k', crew, s', st, ch, -⟩ := h.sending (j := j) (l := .stage (n, i) s v) z rfl (by simp only [Desk.note, ph]) req hq
      rw [e, bl]
      refine ⟨congrArg some (Prod.ext ?_ ?_), rfl, book, k', crew, h.lead, s', h.last_add (by simp) _,
        fun a v x => h.stays ok st ch s' (ag ▸ x), h.tested⟩ <;> simp only [s'.all book]
      · exact funext fun l => if_ctx_congr Iff.rfl (fun x => s'.low k' book crew ok hR hC (mem_filter.1 x).2.1 (mem_filter.1 x).2.2.2) fun _ => rfl
      · refine if_ctx_congr Iff.rfl (fun x => ?_) fun _ => rfl
        obtain ⟨rfl, x⟩ := x
        exact congrArg (fun D => some (D, False, none)) (s'.mask k' book crew ok hR hC x)
    | release i j =>
      rcases release_runs H N key B V n i j with b | ⟨q, B', v, r, r', hq, req, re, b, ag⟩
      · exact no b
      refine both b fun z => ?_
      obtain ⟨e, rfl, book, k', crew, s', st, ch, job⟩ := h.sending (j := j) (l := .release (n, i) v) z rfl (by simp only [Desk.note, re]; rfl) req hq
      rw [e]
      obtain ⟨j₀, hj₀⟩ := signers_nonempty ok q.crew
      have te : (W.note named marks (blank B') (.act n (.release i j)) (some r)).1.tested ⊆ {a₀} :=
        insert_subset (mem_singleton.2 hx) h.tested
      have ag' (a u) (x : B'.agreed a = some u) := (ag a u x).elim (h.stays ok st ch s') fun ⟨e₁, e₂, al, t₁, t₂, t₃⟩ => by
        subst e₁ e₂
        refine ⟨(s'.all book _).1 al, t₁, t₂, t₃.trans ?_⟩
        simp only [Job.masked, jobAt, jobOf, if_pos (show (Label.release (n, i) u).Masks (p := p) from trivial)]; rfl
      refine ⟨rfl, rfl, ?_⟩
      simp only [Tally.read]
      split_ifs with a
      · refine ⟨book, k', crew, h.lead, s', fun a' u x => ?_, ag', te⟩
        by_cases e' : a' = (n, i)
        · subst e'
          exact (update_self ..).trans (Option.some.inj (((s'.1 _ _).1 (a hj₀)).symm.trans ((s'.1 _ _).1 (x hj₀))))
        · exact (update_of_ne e' ..).trans (h.last a' u (x.trans (add_who T j (l' := .release a' u) (l := .release (n, i) v) (by simp [e']) 0).subset))
      · refine ⟨book, k', crew, h.lead, s', fun a' u x => h.last a' u ?_, ag', te⟩
        exact add_who T j (l' := .release a' u) (l := .release (n, i) v) (by rintro ⟨⟩; exact a x) _ ▸ x
    | ask => exact hx.elim
    | _ => exact (pl trivial).elim
  | _ => exact (pl trivial).elim

theorem Tied.ask (h : Tied g C' N key c a₀ B T W V y) (ok : p.Ok) (hR : R.Ok ε) (hC : #C' = p.f) {x : Call p} (hx : Asks x) :
    Joint (fun r r' => (Passed x r.1 → r'.1 = r.1) ∧ r'.2.2.2.1 = r.2.2 ∧ r'.2.2.1.book.signed = r.2.1.signed) (onSteps H N key (.inr x) (B, V))
      (onClerk H g C' N key c named marks (.inr x) (T, W, V, y)) := by
  cases x with
  | act n x =>
    cases x with
    | ask i =>
      obtain ⟨r, B', e, sg, z⟩ := ask_runs H N key B V n i
      rw [steps_eq, e, PMF.pure_map, onClerk_ask]
      refine .pure ⟨fun b => ?_, rfl, by rw [h.book, sg]⟩
      rcases r with _ | _ | r <;> first | exact b.elim | skip
      obtain ⟨v, q, hq, ag, pa, rfl⟩ := z r rfl
      obtain ⟨al, tr⟩ := h.agreed _ _ ag
      obtain ⟨j, hj⟩ := signers_nonempty ok c
      have ec := job_crew (key := key) (V := V) (y := y) (l := .release (n, i) v) h.book h.crew
      have cell : ((jobAt key c W V y (.release (n, i) v)).cell.val : ℤ) = (V.kits v.kit).cell := by
        simp only [jobAt, jobOf, if_pos (show (Label.release (n, i) v).Masks (p := p) from trivial), Fin.val_ofNat, Label.kit,
          Nat.mod_eq_of_lt (cell_lt _)]
      have pa' : Passes (jobAt key c W V y (.release (n, i) v)) v.mask := by rw [Passes, cell]; exact pa
      have := part_release (g := g) (job_fits ok hR hC) (n, i) tr pa'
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
theorem joint_runs {α : Type} {Good : α → Prop} {A : Adversary p α} (hA : Fine c a₀ Good A) (ok : p.Ok) (hR : R.Ok ε) (hC : #C' = p.f)
    (hN : 1 ≤ N.tests) : Joint (fun r r' => (Good r.1 → r'.1 = r.1) ∧ r'.2.2.2.1 = r.2.2 ∧ r'.2.2.1.book.signed = r.2.1.signed)
      (lawWith (onSteps H N key) A ({}, {})) (lawWith (onClerk H g C' N key c named marks) A ({}, {}, {}, 0)) :=
  mirror (Rel := Rel g C' N key c a₀) (Last := fun s t => t.2.2.1 = s.2 ∧ t.2.1.book.signed = s.1.signed) (onSteps_hash H N key)
    (onClerk_hash H g C' N key c named marks) (fun _ _ h => ⟨h.1, by rw [h.2.book]⟩)
    (fun _ ⟨_, _⟩ ⟨_, _, _, _⟩ hx ⟨e, h⟩ => by cases e; exact h.step ok hR hC hN hx)
    (fun _ ⟨_, _⟩ ⟨_, _, _, _⟩ hx ⟨e, h⟩ => by cases e; exact h.ask ok hR hC hx) hA
    ⟨rfl, rfl, Kept.first ok (Nat.zero_le _), by simp, rfl, ⟨fun l j => by cases l <;> simp [Sent], fun _ => rfl⟩,
      fun _ _ x => absurd (subset_empty.1 x) (signers_nonempty ok c).ne_empty, nofun, empty_subset _⟩

end MoulinCores.Wire.Witness.Run
