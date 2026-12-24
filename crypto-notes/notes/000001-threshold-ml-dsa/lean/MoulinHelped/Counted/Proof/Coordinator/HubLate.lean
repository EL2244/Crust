import MoulinHelped.Counted.Proof.Coordinator.HubPost
import MoulinHelped.Counted.Proof.Coordinator.HubServe
import MoulinHelped.Counted.Proof.Programs.GameSettle
open Common Cost MoulinHelped.ByteBlame MoulinHelped.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Counted.Programs
open Cost.Data (code)
open MoulinHelped.Counted.Programs.Safe (exLe exPure exBind)
variable {G : Setup} {k : Kit G} {E : Library} {δ : ENNReal} {φ : Fees} {v w : Val} {c c' : Code} {a m m' j n β π : ℕ} {b : Turn G} {l : Link G}

theorem evGather {y : ByteBlame.View G} {opens : Bool} {x : Hand G} {o : After G} (h : Ev E v (b, l, y, opens, x, o) (Cost.both (turn β j)
    (Cost.both (along β b (o.task b)) (Cost.both (seen b.task) (Cost.both flag (Cost.both (hand β) (after β b l)))))) c m) :
    Ev E v (Next.gather b l y opens x o) (next β j) (.pair (.num 1) c) (m + 3) := (h.tag 1 fun _ g => ⟨rfl, g⟩).le (by simp; omega)
theorem sent_of {O : Type} {t : Task G} {s : Outgoing G O} {o : O} (h : flown t (s, s.body o) w) : sent t o s w := h
theorem alive_made : Made 1024 fun c => ∀ (G : Setup) E β (b : Turn G) l s wl ws, trails β b l wl → Programs.step s ws →
    Ev E (pair wl ws) (alive l s) (fun l' w => trails β b l' w ∧ l'.n = l.n) c (2 ^ 13) :=
  ⟨_, fun G E β b l s wl ws h h' => by
    have : Has _ l wl := ⟨h⟩
    refine' Ev.le (Ev.branch (p := ∃ y, s = .testValue y) (t := ()) (rt := same (num (if ws.fst = num 3 then 1 else 0)))
      (c := ap .eq (.comp .fst .snd) (.num 3)) (m := 16) ⟨_, _, rfl, rfl, ?g0⟩ ?g1 (fun e => ?g2) fun e => ?g3) ?g4
    case g0 =>
      have := h'.2; cases s
      case tag => obtain ⟨_, _, _, _, _, rfl, -⟩ := this; change 3 + 3 + 1 + (4 + 3) + 1 ≤ 16; decide
      all_goals first | rw [show (pair wl ws).snd.fst = _ from this.1] | rw [show (pair wl ws).snd.fst = _ from this]
      all_goals decide
    case g1 =>
      rintro _ rfl; have := h'.2; cases s
      case tag => obtain ⟨_, _, _, _, _, rfl, -⟩ := this; simp [tuple, Val.fst]
      all_goals simp_all
    case g2 =>
      obtain ⟨y, rfl⟩ := e
      have A : Ev E (pair wl ws) y (table (maybe chal)) (.comp .snd .snd) 3 := ⟨_, _, rfl, h'.2.2, le_rfl⟩
      have B : ∀ z : Cost.Held (upto 32), Ev E (pair (pair wl ws) z.w) (decide (y z.a ≠ none)) (sized 2) _ _ := fun z =>
        Ev.caseOption (fun o => decide (o ≠ none)) (table.get A.inRound (ev_snd (r := sized 7) ⟨z.ok.1, z.ok.1 ▸ size_le_of_lt (d := 6)
          (z.ok.2.trans_lt (by decide))⟩)) evNo (c'' := .num 1) (m'' := 2) fun _ => ⟨_, _, rfl, ⟨rfl, show (num 1).size ≤ 2 by decide⟩, by decide⟩
      have C : Ev E (pair wl ws) (List.range 32) (many (upto 32) 32) (quote (code (List.range 32))) 256 :=
        ⟨_, _, run_quote .., many_code fun x e => ⟨rfl, by simp at e; omega⟩, by decide +kernel⟩
      exact (evLive (Ev.want (e := l)) (Ev.want (e := (List.range 32).countP (y · ≠ none)))).as fun _ g => ⟨g, rfl⟩
    case g3 => exact (Ev.want (e := l) (r := trails β b)).as fun _ g => by cases s <;> first | exact ⟨g, rfl⟩ | exact absurd ⟨_, rfl⟩ e
    case g4 => decide +kernel, by
    have : Sized (quote (code (List.range 32))) 256 := ⟨(size_quote _).trans_le (by decide +kernel)⟩
    exact Sized.out.trans (by decide +kernel)⟩
variable (k) in
theorem ahead_made : Made (2 ^ 24 + 2 ^ 8) fun c => ∀ E β π [Lends E G k β π] (b : Turn G) l n q p wl wp, trails β b l wl →
    flowing β b b.task.afterCommit (hubKind β G) n q p wp → Ev E (pair wl wp) p (fun p => front β b.task.afterCommit 0 (asked β 0) Programs.answer (maybe pool) (p, [])) c
      (2 ^ 49 + 3 * 2 ^ 10 * π) :=
  ⟨.comp (late_made k).code (.pair (.pair (.comp (placeCode 1) .fst) (three (.comp .fst .fst) (.num 0) (.comp .fst .snd))) (.comp .snd .snd)),
    fun E β π _ b l n q p wl wp h ⟨⟨_, _, es, _, _, ⟨s, e, e₀⟩, e₁, e₂, _⟩, _⟩ => by
    have ht : task l.task wl.snd.fst := h.1.1.1.1.2.1
    rw [h.1.2] at ht
    have := ((late_made k).spec E β π b.task.afterCommit b.i 0 s _ _ _ ht h.seat keep_zero e₀).out es _ e₁
    dsimp only at e
    rw [← e, show play Answer.get es _ = _ from e₂, ← h.2.1, ← show wl.fst = code l.party from h.1.1.1.1.1.1] at this
    exact (Ev.comp (e := ()) (r := same (pair (tuple [place 1 wl, wl.fst, num 0, wp.fst]) wp.snd))
      ⟨_, _, rfl, rfl, le_rfl⟩ fun _ g => (g ▸ this).as (e' := p) fun _ => id).le (by simp only [sizes]; omega), Sized.out.trans (by decide +kernel)⟩
abbrev LateIn (G : Setup) := Turn G × Bytes × Post G × PostCommit G (Option ReadyBatch) × Link G × ByteBlame.View G × Hand G × Bool × At G × Option MoulinMajority.Vals
def lateIn (β j n : ℕ) : Cost.Rep (LateIn G) := fun x w => Cost.both (turn β j) (Cost.both dig (Cost.both (post β x.1) (Cost.both (lateFlow β x.1 x.2.2.1 x.2.2.2.2.1 n)
  (Cost.both (trails β x.1) (Cost.both (seen x.1.task) (Cost.both (hand β) (Cost.both flag (Cost.both spots (maybe vals))))))))) x w ∧ x.2.2.1.Fits x.2.2.2.2.1
variable (k) in
def Lates (i : ℕ) (c : Code) : Prop := ∀ E β π [Lends E G k β π] δ φ j (b : Turn G) rid o p l y x new cs due w,
  lateIn β j i (b, rid, o, p, l, y, x, new, cs, due) w → Cost.Ex E δ (wiredPort β φ) w (lateAt b rid o l y x new cs due p) (next β j) c
    ((i + 1) * (2 ^ 50 + (3 * 2 ^ 10 + 2 ^ 7) * π) + i * (2 ^ 10 * φ.ora))
variable (k) in
theorem late_step (more : Code) : Made (2 ^ 24 + 2 ^ 21 + more.size) fun c => ∀ i, (∀ n, i = n + 1 → Lates k n more) → Lates k i c :=
  ⟨_, fun i ih E β π L δ φ j b rid o p l y x new cs due w ⟨h, f⟩ => by
    dsimp only at h f
    have := L.large
    have : Has _ b w.fst := ⟨h.1⟩; have : Has _ rid w.snd.fst := ⟨h.2.1⟩; have : Has _ o w.snd.snd.fst := ⟨h.2.2.1⟩
    have : Has _ p w.snd.snd.snd.fst := ⟨h.2.2.2.1⟩; have : Has _ l w.snd.snd.snd.snd.fst := ⟨h.2.2.2.2.1⟩
    have : Has _ y w.snd.snd.snd.snd.snd.fst := ⟨h.2.2.2.2.2.1⟩; have : Has _ x w.snd.snd.snd.snd.snd.snd.fst := ⟨h.2.2.2.2.2.2.1⟩
    have : Has _ new w.snd.snd.snd.snd.snd.snd.snd.fst := ⟨h.2.2.2.2.2.2.2.1⟩
    have : Has _ cs w.snd.snd.snd.snd.snd.snd.snd.snd.fst := ⟨h.2.2.2.2.2.2.2.2.1⟩
    have : Has _ due w.snd.snd.snd.snd.snd.snd.snd.snd.snd := ⟨h.2.2.2.2.2.2.2.2.2⟩
    apply exLe
    · apply exOpen 9; simp only [nest]
      refine' exFront (use2 (Ev.want (e := l) (r := trails β b)) (ev p) fun _ _ => (ahead_made k).spec E β π b l _ _ p _ _) (fun z u e g => ?g0) (fun u e => ?g1)
        (fun s q u e g => ?g2) (n₃ := 2 ^ 48 + 2 ^ 14 + 2 ^ 7 * π + i * (2 ^ 50 + (3 * 2 ^ 10 + 2 ^ 7) * π) + i * (2 ^ 10 * φ.ora)) fun z q u e g => ?g3
      case g0 =>
        subst e
        exact exPure (evGather (ev_pair (ev b) (ev_pair (Ev.want (e := l) (r := trails β b)) (ev_pair (ev y) (ev_pair evNo (ev_pair (ev x)
          (Ev.tag 3 (ev_pair (ev rid) (ev_pair (ev o) (ev_pair (Ev.some (ev_snd g)) (ev cs)))) fun _ q => ⟨rfl, q, f⟩)))))))
      case g1 =>
        subst e
        exact exPure (evGather (ev_pair (ev b) (ev_pair (Ev.want (e := l) (r := trails β b)) (ev_pair (ev y) (ev_pair evNo (ev_pair (ev x)
          (Ev.tag 3 (ev_pair (ev rid) (ev_pair (ev o) (ev_pair evNone (ev cs)))) fun _ q => ⟨rfl, q, f⟩)))))))
      case g2 =>
        subst e
        have : Has _ s u := ⟨sent_of g⟩
        refine' exPure (Ev.keep (use2 (Ev.want (e := l) (r := trails β b)) (ev s.step) fun _ _ => alive_made.spec G E β b l _ _ _) fun u' g' => ?g4)
        case g4 =>
          exact evGather (ev_pair (ev b) (ev_pair (ev_snd g'.1) (ev_pair (ev y) (ev_pair (ev new) (ev_pair (ev x)
            (Ev.tag 2 (ev_pair (ev rid) (ev_pair (ev o) (ev_pair (ev s) (ev_pair (ev (PartySteps.send s q)) (ev_pair (ev new)
              (ev_pair (ev cs) (ev due))))))) fun _ r => ⟨rfl, ⟨r.1, r.2.1, r.2.2.1, ⟨r.2.2.2.1.1.imp fun _ => going.fly, g'.2 ▸ r.2.2.2.1.2⟩,
                r.2.2.2.2⟩, by unfold Post.Fits; rw [g'.2]; exact f⟩))))))
      case g3 =>
        subst e
        obtain ⟨⟨past, gp⟩, wp⟩ := h.2.2.2.1
        obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := let ⟨_, _, _, _, _, _, _, _, _, _, _, _, q⟩ := gp; ⟨i - 1, by have := q.1; omega⟩
        have ok : Light z := let ⟨_, _, _, _, _, _, _, _, _, _, _, q, _⟩ := gp; q.1
        have : Has _ (PartySteps.ask z q) w.snd.snd.snd.fst := ⟨gp⟩
        refine' exLe (exBind (Ex.from (ev_snd g) fun _ r => serveW_made.spec G E β δ φ l z _ L.large.1 r ok) fun r => ?g5) ?g6
        case g5 =>
          obtain ⟨r, wr, an, rfl, ha⟩ := r
          exact Ex.from (ev_pair (ev b) (ev_pair (ev rid) (ev_pair (ev o) (ev_pair (going.answer (K := hubKind β G) (ev (PartySteps.ask z q))
            (ev_snd ha)) (ev_pair (Ev.want (e := l) (r := trails β b)) (ev_pair (ev y) (ev_pair (ev x) (ev_pair (ev new) (ev_pair (ev cs) (ev due))))))))))
            fun _ r => ih n rfl E β π δ φ j b rid o _ l y x new cs due _ ⟨⟨r.1, r.2.1, r.2.2.1,
              ⟨⟨_, r.2.2.2.1⟩, (wp.2 _).mono (Nat.sub_le ..)⟩, r.2.2.2.2⟩, f⟩
        case g6 => simp only [Nat.succ_mul]; omega
    · simp only [Nat.succ_mul, sizes]; omega, by
    have : Sized more more.size := ⟨le_rfl⟩
    exact Sized.out.trans (by simp only [zero_add, Nat.reduceAdd, Nat.reduceMul, sizes, sizes']; omega)⟩
variable (k) in
theorem lates_made : Made (2 ^ 26 + 2 ^ 23 + 1) (Lates k 3) :=
  have h₀ := late_step k (.num 0); have h₁ := late_step k h₀.code; have h₂ := late_step k h₁.code; have h₃ := late_step k h₂.code
  ⟨h₃.code, h₃.spec 3 fun j e => by
    obtain rfl : j = 2 := by omega
    exact h₂.spec 2 fun j e => by
      obtain rfl : j = 1 := by omega
      exact h₁.spec 1 fun j e => by
        obtain rfl : j = 0 := by omega
        exact h₀.spec 0 fun _ e => by omega, by
    have := h₀.choose_spec.2; have := h₁.choose_spec.2; have := h₂.choose_spec.2; have := h₃.choose_spec.2
    simp only [Made.code, Code.size, sizes] at *; omega⟩
end MoulinHelped.Counted.Cheaters.Coordinator
