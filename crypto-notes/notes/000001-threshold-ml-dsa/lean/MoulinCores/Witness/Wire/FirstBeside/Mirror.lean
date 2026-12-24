import MoulinCores.Witness.Wire.FirstBeside.Tied
import MoulinCores.Witness.Wire.FirstRun.Mirror

/-! # The first kind: the clerk gives the replies of the ideal steps -/
noncomputable section
namespace MoulinCores.Wire.First.Witness.Beside
open Common Common.KeyOnly Finset Function Classical Ends
open Relay (withG half Plain plain_runs)
open Outer (noiseAfter Sent rounds)
open Wire.Witness.Run (Joint blur Permits Asks Passed not_asks)
open Wire.Witness.Beside (Both top_runs open_runs release_runs ask_runs plain_keeps)
open Run (jobFor jobFor_eq crew_at testing_blank Serves reply_eq add_who)
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (g : (z : Table R) → z.Val) (C C' : Finset p.Party) (N : Counts) (key : Key)
  (c : p.Crew) (ν a₀ : Name)

def Rel (s : Book p × Vault p) (t : Tally R × State R) : Prop :=
  t.2.vault = s.2 ∧ Tied panel g C C' N key c ν a₀ s.1 t.1 t.2.desk t.2.vault t.2.noise t.2.kept
/-- What a step keeps, and what a test gives. -/
structure Next (x : Call p) (B : Book p) (W : Desk R) (r : x.Reply) (B' : Book p) (V' : Vault p) (W' : Desk R) : Prop where
  passed : ∀ j n, B.status j n = .passed → B'.status j n = .passed
  requests : B'.requests = B.requests ∨ ∃ q, x = .propose q ∧ B'.requests = B.requests ++ [q]
  opens : (∀ n i j κ, x ≠ .act n (.open i j κ)) → B'.opens = B.opens
  checked : W.checked ⊆ W'.checked
  test : ∀ a j v, testing B' x r = some (a, j, v) → Clean C key c B' V' a v → (a, j) ∈ W'.checked

variable {panel g C C' N key c ν a₀} {H : Bytes → Out} {ε : ℝ} {B B' : Book p} {T : Tally R} {W : Desk R} {V V' : Vault p}
  {y : Name → p.Party → Vec 5 Fq} {kp : Name → p.Party → Tag R} {j : p.Party} {l : Label R}
variable (C N W V y) in
def Stepped (x : Call p) (r : x.Reply) (B' : Book p) (V' : Vault p) : Prop := let W' := W.note zeros 0 (Relay.blank B') x r
  W'.1.book = Relay.blank B' ∧ Moved C N W V y W'.1 V' (noiseAfter V V' y x) (rounds x r) W'.2 (testing (Relay.blank B') x r)
theorem Tied.stepped (h : Tied panel g C C' N key c ν a₀ B T W V y kp) (F : Fits panel C C' R ε) {x : Call p} (ad : W.Admits N x) {r B' V'}
    (ho : ((r, Relay.blank B'), V') ∈ (lawWith (withG H (half key)) (Book.step C N x (Relay.blank B)) V).support) : Stepped C N W V y x r B' V' :=
  (h.held.step F.profile (few F) x ad zeros 0).support (withG H (half key))
    (fun _ _ r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]) (fun _ _ => rfl) ((r, Relay.blank B'), V') (h.book ▸ ho)
theorem passed_of {W' : Desk R} {y' round sends test} (book : W.book = Relay.blank B) (book' : W'.book = Relay.blank B')
    (mv : Moved C N W V y W' V' y' round sends test) (j n) (e : B.status j n = .passed) : B'.status j n = .passed := by
  have := mv.stays.grows.passed j n
  rw [book, book'] at this; exact this e
theorem opens_same {W' : Desk R} {y' round sends test} (book : W.book = Relay.blank B) (book' : W'.book = Relay.blank B')
    (mv : Moved C N W V y W' V' y' round sends test) (hs : ∀ j a s v, sends ≠ some (j, .stage a s v)) : B'.opens = B.opens := by
  funext a s j
  exact Option.ext fun v => (opens_iff book book' mv a s j v).trans (or_iff_left (hs j a s v))

/-- A step with no message. -/
theorem Tied.quiet (h : Tied panel g C C' N key c ν a₀ B T W V y kp) (F : Fits panel C C' R ε) {x : Call p} {r : x.Reply}
    (hx : Plain x ∨ ∃ n z, ∃ e : x = .act n z, (e ▸ r : (Call.act n z).Reply) = none) (s : Stepped C N W V y x r B' V')
    (e : B'.agreed = B.agreed) (sv : Serves c ν a₀ x) (req : B'.requests = B.requests ∨ ∃ q, x = .propose q ∧ B'.requests = B.requests ++ [q]) :
    let u := after panel g C' key c C T ⟨W, V, y, kp⟩ x ((r, Relay.blank B'), V')
    u.1 = blur x r ∧ Rel panel g C C' N key c ν a₀ (B', V') u.2 ∧ Next C key c x B W r B' V' u.2.2.desk := by
  obtain ⟨book, mv⟩ := s
  have : (W.note zeros 0 (Relay.blank B') x r).2 = none ∧ (W.note zeros 0 (Relay.blank B') x r).1.tested = W.tested ∧
      (W.note zeros 0 (Relay.blank B') x r).1.pool = 0 ∧ ∀ b, (T.readBy c C x (r, none, b)).1 = blur x r ∧ (T.readBy c C x (r, none, b)).2.who = T.who ∧
      (T.readBy c C x (r, none, b)).2.sum = T.sum ∧ (T.readBy c C x (r, none, b)).2.last = T.last ∧ (T.readBy c C x (r, none, b)).2.final = T.final ∧
      (T.readBy c C x (r, none, b)).2.lead = (W.note zeros 0 (Relay.blank B') x r).1.lead := by
    have l := h.lead; have pl := h.pool
    rcases hx with hx | ⟨n, z, rfl, rfl⟩
    · cases x with
      | act n x =>
        cases x <;> first | exact hx.elim | skip
        all_goals cases r <;> refine ⟨rfl, rfl, pl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩⟩ <;> first | exact l | exact congrArg (update · _ _) l
      | propose q => exact ⟨rfl, rfl, by simp only [Desk.note, pl]; exact update_eq_self .., fun _ => ⟨rfl, rfl, rfl, rfl, rfl, l⟩⟩
      | _ => exact ⟨rfl, rfl, pl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, l⟩⟩
    · cases z <;> exact ⟨rfl, rfl, pl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, l⟩⟩
  obtain ⟨n₁, n₂, n₃, rd⟩ := this
  rw [n₁] at mv
  have op := opens_same h.book book mv nofun
  have crew : ∀ q ∈ B'.requests, q.crew = c ∧ q.nonce = fun _ => ν := by
    rcases req with req | ⟨q, rfl, req⟩ <;> rw [req]
    · exact h.crew
    · exact List.forall_mem_append.2 ⟨h.crew, List.forall_mem_singleton.2 ⟨sv.1, sv.2 _ rfl⟩⟩
  have tied (b) : Tied panel g C C' N key c ν a₀ B' (T.readBy c C x (r, none, b)).2 (W.note zeros 0 (Relay.blank B') x r).1 V' (noiseAfter V V' y x) kp := by
    obtain ⟨-, r₂, r₃, r₄, r₅, r₆⟩ := rd b
    have s' := h.sums.quiet h.held mv r₂ r₃
    exact ⟨book, mv.held, crew, n₃, r₆, s', fun a j v z => r₅ ▸ h.final' mv (op ▸ z), fun a v z => r₄ ▸ h.last a v (r₂ ▸ z),
      fun a v z => h.stays F mv s' (e ▸ z), n₂ ▸ h.tested, mv.same.2.2.trans h.fresh.1, mv.same.2.1.trans h.fresh.2.1, h.fresh.2.2.note _ _ _⟩
  simp only [after, n₁, toSend, Option.bind_none]
  rcases ht : testing (Relay.blank B') x r with _ | ⟨a, j, v⟩
  · exact ⟨(rd _).1, ⟨rfl, tied _⟩, passed_of h.book book mv, req, fun _ => op, mv.same.1.ge, fun a j v z => by rw [← testing_blank, ht] at z; cases z⟩
  · refine ⟨(rd _).1, ⟨rfl, (tied _).check ..⟩, passed_of h.book book mv, req, fun _ => op, fun z hz => ?_, fun a' j' v' z cl => ?_⟩
    · simp only [outcome, Ends.check]; split_ifs
      exacts [.inr (mv.same.1 ▸ hz), mv.same.1 ▸ hz]
    · rw [← testing_blank, ht] at z; cases z
      obtain ⟨-, -, -, v₀, ph, -⟩ := mv.test a j v ht
      have mem := (tied False).member (j := j) (n := a.1) (by
        rw [passed_of h.book book mv j a.1 (h.sound.phase j a _ _ (h.book ▸ ph)).1]; simp)
      have ps := (tied False).passes F mem cl
      rw [(rd False).2.2.1, (rd False).2.2.2.2.1] at ps
      have rp : T.reply x = (T.sum (.stage a p.last (T.final a j))).2.2 j := by
        exact reply_eq T ht
      simp only [outcome, Ends.check, rp, if_pos ps]; exact .inl rfl

/-- A step with a message, apart from the records of views and verdicts. -/
theorem Tied.sending (h : Tied panel g C C' N key c ν a₀ B T W V y kp) {x : Call p} {r : x.Reply} (s : Stepped C N W V y x r B' V)
    (hy : noiseAfter V V y x = y) (n₁ : (W.note zeros 0 (Relay.blank B') x r).2 = some (j, l)) (req : B'.requests = B.requests) {q}
    (hq : B.At l.attempt.1 q) : let W' := (W.note zeros 0 (Relay.blank B') x r).1
    let m := sent panel g C C' (jobFor key c W' V y l) j l; let o := T.readBy c C x (r, some ⟨l, l.shown j m⟩, False)
    after panel g C' key c C T ⟨W, V, y, kp⟩ x ((r, Relay.blank B'), V) = (o.1, o.2, ⟨W', V, y, keep kp j l m⟩) ∧
    q.crew = c ∧ W'.book = Relay.blank B' ∧ (∀ r ∈ B'.requests, r.crew = c ∧ r.nonce = fun _ => ν) ∧
    Sums panel g C C' key c (T.add j l (l.shown j m)) W' V y ∧
    Moved C N W V y W' V y (rounds x r) (some (j, l)) (testing (Relay.blank B') x r) ∧ W'.deposited = ∅ ∧ W'.answered = ∅ ∧ Zero W' := by
  obtain ⟨book, mv⟩ := s
  simp only [hy, n₁] at mv
  have hq' : B'.At l.attempt.1 q := by rw [Book.At, req]; exact hq
  have at' : (W.note zeros 0 (Relay.blank B') x r).1.book.At l.attempt.1 q := by rw [book]; exact hq'
  refine ⟨?_, crew_at h.crew hq, book, req ▸ h.crew, h.sums.add h.held mv, mv, mv.same.2.2.trans h.fresh.1, mv.same.2.1.trans h.fresh.2.1, h.fresh.2.2.note _ _ _⟩
  simp only [after, hy, n₁, toSend_some (B := Relay.blank B') (j := j) hq', outcome, jobFor_eq key c at']
theorem Tied.last_add (h : Tied panel g C C' N key c ν a₀ B T W V y kp) (hl : ∀ a v, l ≠ .open a v) (m) (a v)
    (x : p.signers c \ C ⊆ (T.add j l m).who (.open a v)) : (T.add j l m).last a = v :=
  h.last a v (add_who T j (hl a v).symm m ▸ x)

theorem Tied.step (h : Tied panel g C C' N key c ν a₀ B T W V y kp) (F : Fits panel C C' R ε) {x : Call p} (hx : Serves c ν a₀ x)
    (ad : W.Admits N x) : Joint (fun r r' => r'.1 = blur x r.1 ∧ Rel panel g C C' N key c ν a₀ r.2 r'.2 ∧ Next C key c x B W r.1 r.2.1 r.2.2 r'.2.2.desk)
      (onSteps C H N key (.inr x) (B, V)) (onClerk panel H g C' N key c ν C (.inr x) (T, ⟨W, V, y, kp⟩)) := by
  have ok := F.profile
  rw [onClerk_call _ _ _ _ _ _ _ _ _ (not_asks hx.1) T (s := ⟨W, V, y, kp⟩) ad, steps_eq, show (⟨W, V, y, kp⟩ : State R).desk.book = _ from h.book]
  have both {r r' B'} (b : Both C H N key B V x r r' B') (e : Stepped C N W V y x r B' V →
      let u := after panel g C' key c C T ⟨W, V, y, kp⟩ x ((r, Relay.blank B'), V)
      u.1 = blur x r' ∧ Rel panel g C C' N key c ν a₀ (B', V) u.2 ∧ Next C key c x B W r' B' V u.2.2.desk) :
      Joint (fun r r' => r'.1 = blur x r.1 ∧ Rel panel g C C' N key c ν a₀ r.2 r'.2 ∧ Next C key c x B W r.1 r.2.1 r.2.2 r'.2.2.desk)
        ((lawWith (withG H (Vault.answer key)) (Book.step C N x B) V).map fun r => (r.1.1, r.1.2, r.2))
        ((lawWith (withG H (half key)) (Book.step C N x (Relay.blank B)) V).map (after panel g C' key c C T ⟨W, V, y, kp⟩ x)) := by
    have := e (h.stepped (H := H) F ad (by rw [b.1]; simp))
    rw [b.1, b.2, PMF.pure_map, PMF.pure_map]; exact .pure this
  by_cases pl : Plain x
  · have run := (plain_runs H C N key B V x pl).1
    rw [run, PMF.map_comp]
    refine Joint.map _ _ (Joint.diag fun o ho => ?_)
    obtain ⟨e, req⟩ := (plain_keeps C N B x pl).support _ V o ho
    exact h.quiet F (.inl pl) (h.stepped (H := H) F ad (run ▸ (PMF.mem_support_map_iff ..).2 ⟨o, ho, rfl⟩)) e hx req
  cases x with
  | act n x =>
    have no (b : Both C H N key B V (.act n x) none none B) := both b fun s => h.quiet F (.inr ⟨n, x, rfl, rfl⟩) s rfl hx (.inl rfl)
    cases x with
    | top i j msg =>
      rcases top_runs C H N key B V n i j msg with b | ⟨q, B', hq, ag, req, b⟩
      · exact no b
      refine both b fun s => ?_
      obtain ⟨e, rfl, book, crew, s', mv, fr⟩ := h.sending (j := j) (l := .top (n, i) msg) s rfl rfl req hq
      have op := opens_same h.book book mv nofun
      rw [e]
      refine ⟨congrArg some ?_, ⟨rfl, book, mv.held, crew, h.pool, h.lead, s', fun a j v z => h.final' mv (op ▸ z), h.last_add (by simp) _,
        fun a v x => h.stays F mv s' (ag ▸ x), h.tested, fr⟩, passed_of h.book book mv, .inl req, fun _ => op, subset_rfl, nofun⟩
      have al := s'.all book (l := .top (n, i) msg) trivial
      simp only [Ends.down] at al
      simp only [al]
      split_ifs with a
      · exact funext fun l => s'.top mv.held book crew F fr.2.2 h.lead ((sdiff_subset_sdiff (ok.openers _ _).1 subset_rfl).trans a)
      · exact funext fun l => if_ctx_congr Iff.rfl (fun x => s'.top mv.held book crew F fr.2.2 h.lead (mem_filter.1 x).2.2) fun _ => rfl
    | «open» i j κ =>
      rcases open_runs C H N key B V n i j κ with b | ⟨q, B', s, v, r, r', hq, ag, req, ph, b, bl⟩
      · exact no b
      refine both b fun st => ?_
      obtain ⟨e, rfl, book, crew, s', mv, fr⟩ := h.sending (j := j) (l := .stage (n, i) s v) st rfl (by simp only [Desk.note, ph]) req hq
      have al := s'.all book (l := .stage (n, i) s v) trivial
      simp only [Ends.down] at al
      have now : B'.opens (n, i) s j = some v := (opens_iff h.book book mv _ _ _ _).2 (.inr rfl)
      have late : ∀ s', s < s' → B'.opens (n, i) s' j = none := ((book ▸ mv.held.sound : (Relay.blank B').Sound C).phase j _ _ _ ph).2.2.2.2.2
      have old {a l u} (z : B'.opens a p.last l = some u) (ne : ¬ (a = (n, i) ∧ l = j)) := h.final' mv
        (((opens_iff h.book book mv _ _ _ _).1 z).resolve_right fun z => ne (by cases z; exact ⟨rfl, rfl⟩))
      have kp' (a l m) (ne : ¬ (a = (n, i) ∧ l = j)) : keep kp j (.stage (n, i) s v) m a l = kp a l := by
        simp only [keep]
        by_cases x₁ : a = (n, i)
        · subst x₁; rw [update_self, update_of_ne fun x₂ => ne ⟨rfl, x₂⟩]
        · rw [update_of_ne x₁]
      rw [e, bl]
      refine ⟨congrArg some (Prod.ext ?_ ?_), ⟨rfl, ?_⟩, passed_of h.book book mv, .inl req, fun z => (z _ _ _ _ rfl).elim, subset_rfl, ?_⟩
      · simp only [al]
        exact funext fun l => if_ctx_congr Iff.rfl (fun x => s'.low mv.held book crew F fr.2.2 (mem_filter.1 x).2.1 (mem_filter.1 x).2.2.2) fun _ => rfl
      · simp only [al]
        refine if_ctx_congr Iff.rfl (fun x => ?_) fun _ => rfl
        obtain ⟨rfl, x⟩ := x
        exact congrArg (fun D => some (D, False, none)) (s'.mask mv.held book crew F fr.2.2 x)
      · simp only [Tally.readBy]
        split_ifs with sl
        · subst sl
          refine ⟨book, mv.held, crew, h.pool, h.lead, s', fun a l u z => ?_, fun a u x => h.last a u
            (x.trans (add_who T j (l' := .open a u) (l := .stage (n, i) p.last v) (by simp) 0).subset),
            fun a v x => h.stays F mv s' (ag ▸ x), h.tested, fr⟩
          by_cases ne : a = (n, i) ∧ l = j
          · obtain ⟨rfl, rfl⟩ := ne
            obtain rfl : v = u := Option.some.inj (now.symm.trans ‹B'.opens (n, i) p.last l = some u›)
            simp only [keep, update_self, and_self]
          · rw [kp' _ _ _ ne]
            refine ⟨?_, (old z ne).2⟩
            by_cases x₁ : a = (n, i)
            · subst x₁; simp only [update_self]; rw [update_of_ne fun x₂ => ne ⟨rfl, x₂⟩]; exact (old z ne).1
            · simp only [update_of_ne x₁]; exact (old z ne).1
        · refine ⟨book, mv.held, crew, h.pool, h.lead, s', fun a l u z => ?_, h.last_add (by simp) _, fun a v x => h.stays F mv s' (ag ▸ x), h.tested, fr⟩
          have ne : ¬ (a = (n, i) ∧ l = j) := fun ⟨x₁, x₂⟩ => by
            have := ((book ▸ mv.held.sound : (Relay.blank B').Sound C).opens _ _ _ _ now).1
            have w := late p.last (by omega)
            rw [← x₁, ← x₂] at w
            exact Option.some_ne_none _ (Eq.trans (Eq.symm ‹B'.opens a p.last l = some u›) w)
          rw [kp' _ _ _ ne]; exact old z ne
      · rcases r' with _ | r' <;> exact nofun
    | release i j =>
      rcases release_runs C H N key B V n i j with b | ⟨q, B', v, r, r', hq, req, re, b, ag⟩
      · exact no b
      refine both b fun z => ?_
      obtain ⟨e, rfl, book, crew, s', mv, fr⟩ := h.sending (j := j) (l := .open (n, i) v) z rfl (by simp only [Desk.note, re]; rfl) req hq
      have op := opens_same h.book book mv nofun
      have al := s'.all book (l := .open (n, i) v) trivial
      rw [e]
      obtain ⟨j₀, hj₀⟩ := honest_nonempty F q.crew
      have te : (W.note zeros 0 (Relay.blank B') (.act n (.release i j)) (some r)).1.tested ⊆ {a₀} := insert_subset (mem_singleton.2 hx.1) h.tested
      have ag' (a u) (x : B'.agreed a = some u) := (ag a u x).elim (h.stays F mv s') fun ⟨e₁, e₂, all, _, _, t₃⟩ => by
        subst e₁ e₂
        refine ⟨(al _).1 all, t₃.trans ?_⟩
        obtain ⟨-, sta, q', tr, -⟩ := mv.held.kept.sender (j := j) (l := .release (n, i) u) (by
          show (W.note zeros 0 (Relay.blank B') (.act n (.release i j)) (some r)).1.book.releases _ _ = _; rw [book]; exact re)
        obtain ⟨q'', tr', -, pn, -⟩ := mv.held.kept.plans _ sta
        obtain rfl := tr.1.unique tr'.1
        rw [jobFor_eq key _ (l := .open (n, i) u) tr.1, Vault.masked, show (V.tries (n, i)).plan.nonce = _ from pn]
        simp only [Ends.jobOf, if_pos (show Masks (Label.open (R := R) (n, i) u) from trivial)]; rfl
      refine ⟨rfl, ⟨rfl, ?_⟩, passed_of h.book book mv, .inl req, fun _ => op, subset_rfl, nofun⟩
      simp only [Tally.readBy]
      split_ifs with a
      · refine ⟨book, mv.held, crew, h.pool, h.lead, s', fun a j v z => h.final' mv (op ▸ z), fun a' u x => ?_, ag', te, fr⟩
        by_cases e' : a' = (n, i)
        · subst e'
          exact (update_self ..).trans (Option.some.inj (((s'.1 (.open _ v) _ trivial).1 (a hj₀)).symm.trans ((s'.1 (.open _ u) _ trivial).1 (x hj₀))))
        · exact (update_of_ne e' ..).trans (h.last a' u (x.trans (add_who T j (l' := .open a' u) (l := .open (n, i) v) (by simp [e']) 0).subset))
      · refine ⟨book, mv.held, crew, h.pool, h.lead, s', fun a j v z => h.final' mv (op ▸ z), fun a' u x => h.last a' u ?_, ag', te, fr⟩
        exact add_who T j (l' := .open a' u) (l := .open (n, i) v) (by rintro ⟨⟩; exact a x) _ ▸ x
    | ask => exact hx.1.elim
    | _ => exact (pl trivial).elim
  | _ => exact (pl trivial).elim

end MoulinCores.Wire.First.Witness.Beside
