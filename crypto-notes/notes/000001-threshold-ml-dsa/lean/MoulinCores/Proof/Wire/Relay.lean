import MoulinCores.Proof.Wire.Relay.Message
import MoulinCores.Proof.Wire.Kept

/-! # The last board reads only what the ideal steps show -/
noncomputable section
namespace MoulinCores.Wire.Relay
open Common Common.KeyOnly Finset Function Classical Outer Reader
open scoped ENNReal
variable {p : Profile} {R : Rings p} (g : Bytes → Out) (C C' : Finset p.Party) (N : Counts) (key : Key)

theorem bind_same {α β γ : Type} {Rel : β → γ → Prop} (μ : PMF α) {f : α → PMF β} {f' : α → PMF γ}
    (h : ∀ a ∈ μ.support, Coupled Rel 1 0 (f a) (f' a)) : Coupled Rel 1 0 (μ.bind f) (μ.bind f') := fun F F' h1 e => by
  rw [mean_bind, mean_bind, one_mul, add_zero]
  exact mean_mono _ fun a ha => by simpa only [one_mul, add_zero] using h a ha F F' h1 e

/-- The verdicts that were asked for. -/
def Asked (W : Desk R) (B : Book p) : Prop := ∃ F ⊆ W.tested, B.asked = F ∧ B.tests = #F ∧
  ∀ a ∈ F, ∃ r, W.book.At a.1 r ∧ ∀ l ∈ r.honest C, ∃ v, Sent W.book l (.release a v)
/-- The board, the notes of the translator and the book of the ideal steps follow one desk. -/
structure Tied (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (Bd : Board R) (M : Notes R) (B : Book p) : Prop where
  book : W.book = blank B
  who : Bd.who = M.who
  sent : Bd.sent = M.sent
  set : Bd.set = M.set
  kept : Kept C N W V y
  follows : Matches key W V y Bd
  known : Known C key W.book V M.arc M.low M.mask
  asked : Asked C W B
def Rel (s : Left R) (t : Right R) : Prop :=
  t.1.1 = s.1.1 ∧ t.2.1 = s.2.2.1 ∧ t.2.2.2 = s.1.2.1 ∧ Tied C N key s.1.1 s.1.2.1 s.1.2.2 s.2.1 t.1.2 t.2.2.1

variable {C C' N key} {W W' : Desk R} {V V' : Vault p} {y y' : Name → p.Party → Vec 5 Fq} {Bd : Board R} {M : Notes R} {B B' : Book p}
theorem Asked.step {sends} (h : Asked C W B) (k : Kept C N W V y) (k' : Kept C N W' V' y') (f : Frame key W.book V W'.book V' sends)
    (e : B'.asked = B.asked ∧ B'.tests = B.tests) : Asked C W' B' := by
  obtain ⟨F, a, b, c, d⟩ := h
  refine ⟨F, fun x hx => ?_, e.1.trans b, e.2.trans c, fun x hx => ?_⟩
  · obtain ⟨j, hj⟩ := (k.tested.1 x).1 (a hx)
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hj
    exact (k'.tested.1 x).2 ⟨j, by rw [show W'.book.releases x j = _ from (f.sent j (.release x v)).2 (.inl hv)]; simp⟩
  · obtain ⟨r, u, w⟩ := d x hx
    exact ⟨r, f.requests _ _ u, fun l hl => (w l hl).imp fun v hv => (f.sent ..).2 (.inl hv)⟩

theorem Tied.unlock (t : Tied C N key W V y Bd M B) (σ : Setting R) (sχ a v z) (e : blank B = blank B') (h : Asked C W B') :
    Tied C N key W V y { Bd with toNotes := Bd.toNotes.unlock C C' σ sχ a v z } (M.unlock C C' σ sχ a v z) B' :=
  ⟨t.book.trans e, t.who, t.sent, by simp only [Notes.unlock, t.sent, t.set], t.kept, ⟨t.follows.fixed, t.follows.who, t.follows.jobs⟩,
    t.known, h⟩

theorem plain_or_late {x : Call p} (hx : W.Admits N x) : Plain x ∨ Call.Late x := by
  cases x with
  | act n x => cases x <;> first | exact .inl trivial | exact .inr rfl | exact hx.elim
  | _ => exact .inl trivial
theorem plain_facts {x : Call p} (hx : Plain x) (r : x.Reply) (named marks) :
    Call.Late x = false ∧ (W.note named marks B x r).2 = none ∧ M.learn x r = M := by
  cases x with
  | act n x => cases x <;> first | exact hx.elim | (cases r <;> exact ⟨rfl, rfl, rfl⟩)
  | _ => exact ⟨rfl, rfl, rfl⟩
theorem late_rounds {x : Call p} (hx : Call.Late x) (r : x.Reply) : rounds x r = none := by
  cases x with
  | act n x => cases x <;> first | rfl | cases hx
  | _ => rfl

variable (ok : p.Ok) (hC : #C ≤ p.f) (T : Tab (Table.Val (R := R))) {x : Call p} (named : ℕ → R.Holds) (marks : R.Marks)
include ok hC
/-- A step with no message. -/
theorem rest_quiet (t : Tied C N key W V y Bd M B) {r r' m : x.Reply} (st : Stepped C N W V y x named marks (r, blank B') V')
    (hr : (if Call.Late x then m else r') = r) (none : (W.note named marks (blank B') x r).2 = none) (learn : M.learn x r' = M)
    (e : B'.asked = B.asked ∧ B'.tests = B.tests) :
    Coupled (fun a b => a.1 = b.1 ∧ Rel C N key a.2 b.2) 1 0
      ((lawWith (below g C C') (restL key W V y x named marks ((r, blank B'), V')) (Bd, T, ())).map fun r => (r.1.1, r.1.2, r.2))
      ((lawWith (above g C N key) (restR C C' W M x named marks r' (m, blank B')) (T, B', V')).map fun r => (r.1.1, r.1.2, r.2)) := by
  obtain ⟨hb, k', still, ch⟩ := st
  dsimp only at hb k' still ch
  rw [none, ← hb] at ch
  have f := frame (key := key) t.kept still ch
  have l : lawWith (below g C C') (restL key W V y x named marks ((r, blank B'), V')) (Bd, T, ()) = .pure (((r, Option.none),
      (W.note named marks (blank B') x r).1, V', noiseAfter V V' y x),
        afterFix key (W.note named marks (blank B') x r).1 V' Bd (rounds x r), T, ()) := by
    simp only [restL, toSend, none, Option.bind_none]
    cases h : rounds x r with
    | none => rfl
    | some a => rw [lawWith_seq, below_fix g C C' a _ Bd (t.follows.unfixed ch h), PMF.pure_bind]; rfl
  rw [l]
  simp only [restR, hr, toSend, none, Option.bind_none, learn, lawWith_pure, PMF.pure_map]
  have n := afterFix_notes (key := key) (W := (W.note named marks (blank B') x r).1) (V := V') (Bd := Bd) (round := rounds x r)
  exact .pure ⟨rfl, rfl, rfl, rfl, hb, (congrArg Notes.who n).trans t.who, (congrArg Notes.sent n).trans t.sent,
    (congrArg Notes.set n).trans t.set, k', t.follows.quiet t.kept still ch, t.known.quiet ok hC f (fun _ _ _ => nofun) (fun _ _ _ _ => nofun),
    t.asked.step t.kept k' f e⟩

/-- A step with a message. -/
theorem rest_send (t : Tied C N key W V y Bd M B) (hx : Call.Late x) {r r' : x.Reply} (st : Stepped C N W V y x named marks (r, blank B') V)
    {j l q} (sends : (W.note named marks (blank B') x r).2 = some (j, l)) (hq : B.At l.attempt.1 q)
    (learnt : Learnt C key V B' q.crew j M (M.learn x r') (Call.Agreed x r') l) (e : B'.asked = B.asked ∧ B'.tests = B.tests) :
    Coupled (fun a b => a.1 = b.1 ∧ Rel C N key a.2 b.2) 1 0
      ((lawWith (below g C C') (restL key W V y x named marks ((r, blank B'), V)) (Bd, T, ())).map fun r => (r.1.1, r.1.2, r.2))
      ((lawWith (above g C N key) (restR C C' W M x named marks r' (r, blank B')) (T, B', V)).map fun r => (r.1.1, r.1.2, r.2)) := by
  obtain ⟨hb, k', still, ch⟩ := st
  dsimp only at hb k' still ch
  replace hq : W.book.At l.attempt.1 q := by rw [t.book]; exact hq
  have ts : toSend (blank B') (some (j, l)) = some ((j, l), q) := by
    have : (blank B').At l.attempt.1 q := hb ▸ still.requests _ _ hq
    simp only [toSend, Option.bind_some, show (blank B').requests[l.attempt.1]? = some q from this, Option.map_some]
  simp only [restL, restR, if_pos hx, late_rounds hx, sends, ts, pure_bind, fake_eq, bind_map_left]
  generalize (W.note named marks (blank B') x r).1 = W', noiseAfter V V y x = y', M.learn x r' = M', Call.Agreed x r' = P at *
  rw [sends, ← hb] at ch
  have f := frame (key := key) t.kept still ch
  obtain ⟨-, q', hq', al, next⟩ := t.follows.send t.kept k' still ch
  obtain rfl := (still.requests _ _ hq).unique hq'
  have allB (O l) : All C W'.book O l ↔ All C B' O l := by rw [hb]; rfl
  have now : Sent W'.book j l := (ch.sent j l).2 (.inr rfl)
  obtain ⟨ro, -, q₁, tr, hj⟩ := k'.sender now
  obtain rfl := hq'.unique tr.1
  have same : M'.who = M.who ∧ M'.sent = M.sent ∧ M'.set = M.set := by
    cases l with
    | top => obtain ⟨w, rfl, -⟩ := learnt; exact ⟨rfl, rfl, rfl⟩
    | stage => obtain rfl := learnt; exact ⟨rfl, rfl, rfl⟩
    | release => obtain ⟨rfl, -⟩ := learnt; exact ⟨rfl, rfl, rfl⟩
  have known : Known C key W'.book V M'.arc M'.low M'.mask := by
    cases l with
    | top a m => obtain ⟨w, rfl, h₁, -, h₂⟩ := learnt; exact t.known.top ok hC f hq' ro h₁ fun h => h₂ ((allB ..).1 h)
    | stage a s v =>
      obtain rfl := learnt
      have := t.known.stage ok hC f hq' (mem_sdiff.1 hj).2 (ch.once j _ rfl)
      rw [hb] at this ⊢; exact this
    | release a v => obtain ⟨rfl, -⟩ := learnt; exact t.known.quiet ok hC f (fun _ _ _ => nofun) fun _ _ _ _ => nofun
  have all (O) : (O \ C).erase j ⊆ M'.who l → All C W'.book O l := fun h i hi => (ch.sent i l).2 <| by
    by_cases u : i = j
    · exact .inr (by rw [u])
    · exact .inl ((t.follows.who l i).1 (t.who ▸ same.1 ▸ h (mem_erase.2 ⟨u, hi⟩)))
  have msg := msg_eq (C' := C') (y := y') (M := Bd.toNotes) ok hC k'.sound hq' (t.who.trans same.1.symm) (t.sent.trans same.2.1.symm) known all
    fun a m u i hi h => by
      subst u
      obtain ⟨w, rfl, -, h₁, -⟩ := learnt
      have u := h₁ i hi ((allB ..).1 h)
      show update M.arc a _ a i = _
      rw [update_self]
      split_ifs with z
      · exact (t.known.part a i).elim (fun s => by rw [s, ← u, z]) (·.2)
      · exact u
  have dr : drawn C' (jobOf key W' V y' q l).setting j l = drawn C' (W'.setting q l) j l := by
    funext mk T; rw [drawn, drawn, draws_congr C' (jobOf_crew q) (job_marks l)]
  rw [lawWith_map, below_send g C C' j l _ Bd al, msg, dr, lawWith_seq, above, lawWith_draws, PMF.map_comp, PMF.map_comp, PMF.bind_map,
    PMF.map_bind, ← PMF.bind_pure_comp]
  refine bind_same _ fun d _ => ?_
  have asked := t.asked.step t.kept k' f e
  have notes : ((jobOf key W' V y' q l).notes Bd.toNotes l).who = Bd.who ∧ ((jobOf key W' V y' q l).notes Bd.toNotes l).sent = Bd.sent ∧
      ((jobOf key W' V y' q l).notes Bd.toNotes l).set = Bd.set := by cases l <;> exact ⟨rfl, rfl, rfl⟩
  have quiet : Tied C N key W' V y' { Bd with
        toNotes := noted ((jobOf key W' V y' q l).notes Bd.toNotes l) j l d.1.2.1
        jobs := update Bd.jobs l (some (jobOf key W' V y' q l)) } (noted M' j l d.1.2.1) B' :=
    ⟨hb, by simp only [noted, notes.1, same.1, t.who], by simp only [noted, notes.2.1, same.2.1, t.sent],
      notes.2.2.trans (t.set.trans same.2.2.symm), k', next _ (by simp only [noted, notes.1]), known, asked⟩
  simp only [comp_apply, lawWith_map, PMF.map_comp]
  cases l with
  | top | stage => simp only [asking, lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, rfl, rfl, quiet⟩
  | release a v =>
    obtain ⟨rfl, truth, agreed⟩ := learnt
    have cond : (p.signers (jobOf key W' V y' q (.release a v)).setting.crew \ C ⊆
        (noted ((jobOf key W' V y' q (.release a v)).notes Bd.toNotes (.release a v)) j (.release a v) d.1.2.1).who (.release a v) ∧
        (jobOf key W' V y' q (.release a v)).True v) ↔ P := by
      rw [truth, jobOf_crew, Job.True, job_masked (l := .release a v) trivial rfl, ← allB]
      refine and_congr_left' ⟨fun h => all _ fun i hi => ?_, fun h i hi => ?_⟩
      · have := h (mem_of_mem_erase hi)
        simp only [noted, update_self, mem_insert, notes.1, t.who] at this
        exact this.resolve_left (ne_of_mem_erase hi)
      · simp only [noted, update_self, mem_insert, notes.1]
        exact ((ch.sent i _).1 (h i hi)).symm.imp (fun u => by cases u; rfl) (t.follows.who _ i).2
    by_cases hP : P
    · obtain ⟨F, sub, a₁, a₂, a₃⟩ := asked
      obtain ⟨F₀, -, b₁, -, b₃⟩ := t.asked
      have fresh : a ∉ F := fun u => by
        obtain rfl : F = F₀ := coe_injective (a₁.symm.trans (e.1.trans b₁))
        obtain ⟨r₀, u₁, u₂⟩ := b₃ a u
        obtain rfl := hq'.unique (f.requests _ _ u₁)
        obtain ⟨w, hw⟩ := u₂ j hj
        obtain rfl : w = v := Option.some.inj (((f.sent j _).2 (.inl hw)).symm.trans now)
        exact ch.once j _ rfl hw
      have mem : a ∈ W'.tested := (k'.tested.1 a).2 ⟨j, by rw [show W'.book.releases a j = _ from now]; simp⟩
      have room : B'.tests < N.tests := by
        have := card_le_card (insert_subset mem sub)
        rw [card_insert_of_notMem fresh] at this
        have := k'.tested.2
        omega
      have hk : B'.key ≠ none := by
        have := k'.active j _ (by rw [now.passed k'.sound]; simp)
        rwa [hb] at this
      have run := ask_run g C N key hk (show B'.At a.1 q from by have := hq'; rwa [hb] at this) (agreed hP) (by rw [a₁]; exact fresh) room V
      simp only [asking, if_pos hP, lawWith_map]
      erw [above_call g C N key]
      rw [run]
      simp only [afterSend, if_pos (cond.2 hP)]
      simp only [PMF.pure_map, comp_apply, Option.join_some, job_verdict (a := a) k' ro hq',
        job_setting (l := .release a v) trivial]
      refine .pure ⟨rfl, rfl, rfl, rfl, quiet.unlock (C' := C') (B' := { B' with asked := insert a B'.asked, tests := B'.tests + 1 })
        (W'.setting q (.release a v)) d.1.2.2 a v
        (if (V.kits v.kit).Passes p.k v.mask then some (modq ((V.tries a).noise.1 + scale v.chal key.2.1)) else none) rfl ⟨insert a F, insert_subset mem sub, ?_, ?_, fun b hb => ?_⟩⟩
      · rw [coe_insert, ← a₁]
      · rw [card_insert_of_notMem fresh, ← a₂]
      · rcases mem_insert.1 hb with rfl | hb
        · exact ⟨q, hq', fun i hi => ⟨v, (allB ..).2 (truth.1 hP).1 i hi⟩⟩
        · exact a₃ b hb
    · simp only [asking, if_neg hP, lawWith_pure, PMF.pure_map, afterSend, if_neg (mt cond.1 hP)]
      exact .pure ⟨rfl, rfl, rfl, rfl, quiet⟩

/-- Each move keeps the relation. -/
theorem step (z : Bytes ⊕ Move R) (s : Left R) (u : Right R) (h : Rel C N key s u) :
    Coupled (fun a b => a.1 = b.1 ∧ Rel C N key a.2 b.2) 1 0 (hostL g C C' N key z s) (hostR g C C' N key z u) := by
  obtain ⟨⟨W, V, y⟩, Bd, T, ⟨⟩⟩ := s
  obtain ⟨⟨W', M⟩, T', B, V'⟩ := u
  obtain ⟨rfl, rfl, rfl, t⟩ : W' = W ∧ T' = T ∧ V' = V ∧ Tied C N key W V y Bd M B := h
  rcases z with z | z | ⟨x, named, marks⟩
  · simp only [hostL, hostR, under, outerHost, relayHost, lawWith_map]
    erw [below_post, above_hash]
    simp only [PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, t⟩
  · simp only [hostL, hostR, under, outerHost, relayHost, outerMove, relay, post, lawWith_map, lawWith_call, below, boardHost, lockBoard, board,
      t.follows.answers, t.set]
    split_ifs
    · cases M.set z with
      | some v => simp only [Option.elim, lawWith_map, lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, rfl, rfl, t⟩
      | none =>
        simp only [Option.elim, look, lawWith_map, lawWith_call, above, both, PMF.map_comp]
        exact ((Coupled.refl _).mono (fun a b e => by subst e; exact ⟨rfl, rfl, rfl, rfl, t⟩) le_rfl le_rfl).map
    · simp only [lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, rfl, rfl, t⟩
  by_cases hx : W'.Admits N x
  · have goes := (t.kept.step (key := key) ok hC x hx named marks).support (withG g (half key))
      (fun z V r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]) fun _ _ => rfl
    rw [hostL_call g C C' N key named marks hx, hostR_call g C C' N key named marks hx]
    rw [t.book] at goes ⊢
    rcases plain_or_late hx with hp | hl
    · obtain ⟨e, rest⟩ := plain_runs g C N key B V' x hp
      rw [e] at goes ⊢
      rw [PMF.bind_map]
      refine bind_same _ fun o ho => ?_
      obtain ⟨a, b, m, c⟩ := rest o ho
      obtain ⟨late, none, learn⟩ := plain_facts (W := W') (B := blank o.1.2) (M := M) hp o.1.1 named marks
      rw [c, PMF.pure_bind]
      exact rest_quiet g ok hC T' named marks t (goes _ ((PMF.mem_support_map_iff ..).2 ⟨o, ho, rfl⟩)) (by simp [late]) none learn ⟨a, b⟩
    · obtain ⟨r, r', B', runs, rest⟩ := late_runs g C N key B V' x hl M
      have h₁ := runs.idle _ _ _ (idle_half key V')
      have h₂ := runs.idle _ _ _ (idle_echoed x r')
      rw [Gives] at h₁ h₂
      rw [h₁] at goes
      have st := goes _ ((PMF.mem_support_pure_iff ..).2 rfl)
      rw [h₁, runs.true, PMF.pure_bind, PMF.pure_bind, h₂, PMF.pure_bind]
      rcases rest W' named marks with ⟨none, learn⟩ | ⟨j, l, q, sends, hq, learnt⟩
      · exact rest_quiet g ok hC T' named marks t st (if_pos hl) none learn runs.asked
      · exact rest_send g ok hC T' named marks t hl st sends hq learnt runs.asked
  · simp only [hostL, hostR, under, outerHost, relayHost, outerMove, relay, if_neg hx, lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, t⟩

end Relay

theorem stepRelay : StepRelay := fun _ _ C C' N A ok hC =>
  Relay.of_coupled C C' N A (Relay.Rel C N) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .first ok hC, .first, .first ok hC,
      ∅, subset_rfl, by simp, rfl, nofun⟩)
    (fun g _ z s u h => Relay.step g ok hC z s u h) fun _ _ _ h => by rw [h.2.2.2.book]; exact ⟨rfl, rfl⟩

end MoulinCores.Wire
