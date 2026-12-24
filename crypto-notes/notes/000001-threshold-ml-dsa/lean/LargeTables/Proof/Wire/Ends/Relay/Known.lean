import LargeTables.Proof.Wire.Ends.Relay.Book
import LargeTables.Proof.Wire.Ends.StrictlyRec

/-! # The records of the ideal book, as the record of the board fixes them -/
noncomputable section
namespace LargeTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item)
open MoulinCores (Chal)
open LargeTables.Signer.Using (baseOf tossed)
variable {p : Profile} {R : Rings p} (C : Finset p.Party) (B : Rec R) (toss : Name → Option p.Toss)

/-- Coin and numbers of the view are true. -/
def True' (v : View p) : Prop := numbered v ∈ B.opened ∧ ∃ y ∈ B.jobs (.number (numbered v)), v.numbers = y.1.numbers y.2
structure Known (n : Name) (r : Record p) (J : Job R) : Prop where
  coin : r.list.coin = n
  done : Done C B (.list r.list)
  base : B.bases r.list = some J
  toss : r.toss = J.coin ∧ toss n = some r.toss
  numbers : ∀ t y, Done C B (.number (tossed r.list t)) → B.jobs (.number (tossed r.list t)) = some y → r.numbers = y.2.zip (y.1.numbers y.2)
  true : r.true ↔ tossed r.list r.toss ∈ B.opened
  passed : ∀ k, r.passed = some k ↔ (r.list, k) ∈ B.passed
  asked : r.passed = none → r.asked = r.ready
  ready : r.ready = 0 ∨ ∃ v, v.list = r.list ∧ Done C B (.release v) ∧ r.ready = v.sent
  upto : ∀ v, v.list = r.list → Done C B (.release v) → True' B v → v.sent ≤ r.ready
  verdicts : ∀ v, v.list = r.list → True' B v → (r.passed = none → ∀ k < r.asked, ¬ J.Passes v k) ∧ ∀ k, r.passed = some k → J.Passes v k
  early : ∀ k, r.passed = some k → k < r.ready
structure Recs (ρ : Name → Option (Record p)) : Prop where
  known : ∀ n r, ρ n = some r → ∃ J, Known C B toss n r J
  complete : ∀ l, Done C B (.list l) → ∃ r, ρ l.coin = some r ∧ r.list = l
  opens : ∀ u ∈ B.opened, Done C B (.number u) ∧ B.jobs (.number u) ≠ none ∧ ∃ J ∈ B.bases u.list, u.toss = some J.coin
  passes : ∀ l k, (l, k) ∈ B.passed → Done C B (.list l)

variable {C B toss} {j : p.Party} {l : Label p} {J : Job R} {chals : List Chal} {ρ : Name → Option (Record p)}
theorem sent_who : (B.sent C j l J chals).who = update B.who l (insert j (B.who l)) := by cases l <;> rfl
theorem sent_jobs : (B.sent C j l J chals).jobs = update B.jobs l (some (J, chals)) := by cases l <;> rfl
theorem done_other {m : Label p} (h : m ≠ l) : Done C (B.sent C j l J chals) m ↔ Done C B m := by simp only [Done, sent_who, update_of_ne h]
theorem done_self : Done C (B.sent C j l J chals) l ↔ B.Last C l l.signers j := done_insert (by rw [sent_who, update_self])
theorem done_up {m : Label p} (h : Done C B m) : Done C (B.sent C j l J chals) m := by
  by_cases e : m = l
  · subst e; exact done_self.2 fun x hx => h.1 (mem_of_mem_erase hx)
  · exact (done_other e).2 h
theorem jobs_stay (a : B.Allows C (.send j l J chals)) {m y} (e : B.jobs m = some y) : (B.sent C j l J chals).jobs m = some y := by
  rw [sent_jobs]
  by_cases z : m = l
  · subst z; rw [update_self]; exact (a.2.2.1.resolve_left (by simp [e])).symm.trans e
  · rw [update_of_ne z, e]
theorem bases_stay (a : B.Allows C (.send j l J chals)) {m y} (e : B.bases m = some y) : (B.sent C j l J chals).bases m = some y := by
  cases l with
  | list l =>
    show update B.bases l (some J) m = some y
    by_cases z : m = l
    · subst z; rw [update_self]; exact (a.2.2.2.2.2.2.2.2.2.resolve_left (by simp [e])).symm.trans e
    · rw [update_of_ne z, e]
  | _ => exact e

/-- What a record reads of a new state of the board. -/
theorem Known.frame {n r J₀} {B' : Rec R} {toss'} (k : Known C B toss n r J₀) (up : ∀ m, Done C B m → Done C B' m) (base : B'.bases r.list = some J₀)
    (ts : toss' n = toss n) (num : ∀ t, Done C B' (.number (tossed r.list t)) → Done C B (.number (tossed r.list t)) ∧
      B'.jobs (.number (tossed r.list t)) = B.jobs (.number (tossed r.list t)))
    (op : tossed r.list r.toss ∈ B'.opened ↔ tossed r.list r.toss ∈ B.opened) (tr : ∀ v, v.list = r.list → True' B' v → True' B v)
    (ps : ∀ k, (r.list, k) ∈ B'.passed ↔ (r.list, k) ∈ B.passed)
    (rel : ∀ v, v.list = r.list → Done C B' (.release v) → True' B v → Done C B (.release v)) : Known C B' toss' n r J₀ :=
  ⟨k.coin, up _ k.done, base, ⟨k.toss.1, ts ▸ k.toss.2⟩, fun t y d e => k.numbers t y (num t d).1 ((num t d).2 ▸ e), k.true.trans op.symm,
    fun i => (k.passed i).trans (ps i).symm, k.asked, k.ready.imp id fun ⟨v, a, b, c⟩ => ⟨v, a, up _ b, c⟩,
    fun v a b c => k.upto v a (rel v a b (tr v a c)) (tr v a c), fun v a c => k.verdicts v a (tr v a c), k.early⟩
/-- A message that completes no step after the message for the list of the record. -/
theorem Known.idle {n r J₀ toss'} (k : Known C B toss n r J₀) (h : Recs C B toss ρ) (a : B.Allows C (.send j l J chals)) (ts : toss' n = toss n)
    (num : ∀ t, l = .number (tossed r.list t) → ¬ B.Last C l l.signers j) (op : ∀ u, u.list = r.list → (u ∈ (B.sent C j l J chals).opened ↔ u ∈ B.opened))
    (ps : ∀ k, (r.list, k) ∈ (B.sent C j l J chals).passed ↔ (r.list, k) ∈ B.passed)
    (rel : ∀ v, v.list = r.list → l = .release v → B.Last C l l.signers j → ¬ True' B v) : Known C (B.sent C j l J chals) toss' n r J₀ := by
  refine k.frame (fun _ => done_up) (bases_stay a k.base) ts (fun t d => ?_) (op _ rfl) (fun v e ⟨x, y, z, w⟩ => ?_) ps fun v e d t => ?_
  · have ne : Label.number (tossed r.list t) ≠ l := fun z => num t z.symm (by subst z; exact done_self.1 d)
    exact ⟨(done_other ne).1 d, by rw [sent_jobs, update_of_ne ne]⟩
  · have o := (op (numbered v) e).1 x
    refine ⟨o, y, ?_, w⟩
    by_cases ne : Label.number (numbered v) = l
    · subst ne
      rcases a.2.2.1 with c | c
      · exact ((h.opens _ o).2.1 c).elim
      · rw [c]; rw [sent_jobs, update_self] at z; exact z
    · rwa [sent_jobs, update_of_ne ne] at z
  · by_cases ne : Label.release v = l
    · subst ne; exact (rel v e rfl (done_self.1 d) t).elim
    · exact (done_other ne).1 d
/-- The fields on all lists, when no new list completes. -/
theorem Recs.next (h : Recs C B toss ρ) (a : B.Allows C (.send j l J chals)) {toss' ρ'} (kn : ∀ n r, ρ' n = some r → ∃ J₀, Known C (B.sent C j l J chals) toss' n r J₀)
    (cp : ∀ m, Done C (B.sent C j l J chals) (.list m) → ∃ r, ρ' m.coin = some r ∧ r.list = m)
    (op : ∀ u ∈ (B.sent C j l J chals).opened, u ∈ B.opened ∨ l = .number u ∧ B.Last C l l.signers j ∧ B.bases u.list = some J ∧ u.toss = some J.coin)
    (ps : ∀ m k, (m, k) ∈ (B.sent C j l J chals).passed → (m, k) ∈ B.passed ∨ Done C B (.list m)) : Recs C (B.sent C j l J chals) toss' ρ' := by
  refine ⟨kn, cp, fun u hu => ?_, fun m k e => done_up ((ps m k e).elim (h.passes m k) id)⟩
  rcases op u hu with o | ⟨rfl, b, c, d⟩
  · obtain ⟨x, y, J', z, w⟩ := h.opens u o
    obtain ⟨y', hy⟩ := Option.ne_none_iff_exists'.1 y
    exact ⟨done_up x, by simp [jobs_stay a hy], J', bases_stay a z, w⟩
  · exact ⟨done_self.2 b, by simp [sent_jobs], J, bases_stay a c, d⟩
theorem Recs.same (h : Recs C B toss ρ) (nl : ∀ m, l = .list m → ¬ B.Last C l l.signers j) (m) (d : Done C (B.sent C j l J chals) (.list m)) :
    ∃ r, ρ m.coin = some r ∧ r.list = m := by
  have ne : Label.list m ≠ l := fun z => nl m z.symm (by subst z; exact done_self.1 d)
  exact h.complete m ((done_other ne).1 d)
theorem Recs.commit {x} (h : Recs C B toss ρ) (a : B.Allows C (.send j (.commit x) J chals)) : Recs C (B.sent C j (.commit x) J chals) toss ρ :=
  h.next a (fun n r e => (h.known n r e).imp fun _ k => k.idle h a rfl nofun (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) nofun) (h.same nofun)
    (fun _ e => .inl e) fun _ _ e => .inl e
theorem Recs.waits {m} (h : Recs C B toss ρ) (a : B.Allows C (.send j (.list m) J chals)) (nl : ¬ B.Last C (.list m) m.signers j) :
    Recs C (B.sent C j (.list m) J chals) toss ρ :=
  h.next a (fun n r e => (h.known n r e).imp fun _ k => k.idle h a rfl nofun (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) nofun) (h.same fun _ _ => nl)
    (fun _ e => .inl e) fun _ _ e => .inl e
theorem Recs.completes {m} (h : Recs C B toss ρ) (a : B.Allows C (.send j (.list m) J chals)) (last : B.Last C (.list m) m.signers j) (new : ρ m.coin = none)
    (early : ∀ v, v.list = m → ¬ Done C B (.number v) ∧ ¬ Done C B (.release v)) :
    Recs C (B.sent C j (.list m) J chals) (update toss m.coin (some J.coin)) (update ρ m.coin (some { list := m, toss := J.coin })) := by
  have nd : ¬ Done C B (.list m) := not_done a.2.2.2.1 a.1 a.2.1
  refine h.next a (fun n r e => ?_) (fun m' d => ?_) (fun _ e => .inl e) fun _ _ e => .inl e
  · by_cases z : n = m.coin
    · subst z
      rw [update_self] at e; cases e
      refine ⟨J, rfl, done_self.2 last, by simp [Rec.sent], ⟨rfl, update_self ..⟩, fun t y d _ => ((early _ rfl).1 ((done_other (by nofun)).1 d)).elim,
        iff_of_false id fun o => (early _ rfl).1 (h.opens _ o).1, fun k => iff_of_false nofun fun o => nd (h.passes _ _ o), fun _ => rfl, .inl rfl,
        fun v e d _ => ((early v e).2 ((done_other (by nofun)).1 d)).elim, fun _ _ _ => ⟨fun _ _ e => (Nat.not_lt_zero _ e).elim, nofun⟩, nofun⟩
    · rw [update_of_ne z] at e
      exact (h.known n r e).imp fun _ k => k.idle h a (update_of_ne z ..) nofun (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) nofun
  · by_cases z : m' = m
    · subst z; exact ⟨_, update_self .., rfl⟩
    · obtain ⟨r, b, c⟩ := h.complete m' ((done_other (by simpa using z)).1 d)
      exact ⟨r, (update_of_ne (fun e => by rw [e, new] at b; cases b) ..).trans b, c⟩
theorem Recs.numbering {v} (h : Recs C B toss ρ) (a : B.Allows C (.send j (.number v) J chals)) (nl : ¬ B.Last C (.number v) v.list.signers j) :
    Recs C (B.sent C j (.number v) J chals) toss ρ :=
  h.next a (fun n r e => (h.known n r e).imp fun _ k => k.idle h a rfl (fun _ _ => nl) (fun _ _ => or_iff_left fun z => nl z.2.1) (fun _ => Iff.rfl) nofun)
    (h.same nofun) (fun _ e => e.imp id fun z => (nl z.2.1).elim) fun _ _ e => .inl e
theorem Recs.numbered {m t r} (h : Recs C B toss ρ) (a : B.Allows C (.send j (.number (tossed m t)) J chals)) (last : B.Last C (.number (tossed m t)) m.signers j)
    (hr : ρ m.coin = some r) (hl : r.list = m) (one : ∀ t', ¬ Done C B (.number (tossed m t'))) (early : ∀ v, v.list = m → ¬ Done C B (.release v)) :
    Recs C (B.sent C j (.number (tossed m t)) J chals) toss
      (update ρ m.coin (some { r with numbers := chals.zip (J.numbers chals), true := t = r.toss })) := by
  subst hl
  have base : B.bases r.list = some J := a.2.2.2.2.2.2.1
  refine h.next a (fun n r' e => ?_) (fun m' d => ?_) (fun u e => e.imp id fun ⟨x, y, z⟩ => by subst x; exact ⟨rfl, y, base, z⟩) fun _ _ e => .inl e
  · by_cases z : n = r.list.coin
    · subst z
      rw [update_self] at e; cases e
      obtain ⟨J₀, k⟩ := h.known _ r hr
      obtain rfl : J = J₀ := Option.some.inj (base.symm.trans k.base)
      have zero : r.ready = 0 := k.ready.resolve_right fun ⟨v, x, y, _⟩ => early v x y
      refine ⟨J, rfl, done_up k.done, bases_stay a base, k.toss, fun t' y d e => ?_, ⟨fun e => .inr ⟨by rw [show t = r.toss from e], last, ?_⟩, fun e => ?_⟩, k.passed,
        k.asked, .inl zero, fun v e d _ => (early v e ((done_other (by nofun)).1 d)).elim, fun v _ _ => ⟨fun e i lt => ?_, fun i e => ?_⟩, k.early⟩
      · by_cases q : t' = t
        · subst q; rw [sent_jobs, update_self] at e; cases e; rfl
        · exact (one t' ((done_other (by simpa using q)).1 d)).elim
      · rw [show t = r.toss from e, k.toss.1]
      · rcases e with e | e
        · exact (one _ (h.opens _ e).1).elim
        · exact (Option.some.inj (congrArg View.toss e.1)).symm
      · rw [show _ = r.ready from k.asked e, zero] at lt; cases lt
      · have := k.early i e; omega
    · rw [update_of_ne z] at e
      refine (h.known n r' e).imp fun _ k => ?_
      have ne : r'.list ≠ r.list := fun q => z (by rw [← k.coin, q])
      exact k.idle h a rfl (fun _ q => (ne (congrArg View.list (Label.number.inj q)).symm).elim)
        (fun u q => or_iff_left fun x => ne (q.symm.trans (congrArg View.list x.1))) (fun _ => Iff.rfl) nofun
  · obtain ⟨r', b, c⟩ := h.same (j := j) (J := J) (chals := chals) (fun _ e => by cases e) m' d
    by_cases z : m'.coin = r.list.coin
    · rw [z, hr] at b; cases b; exact ⟨{ r with numbers := chals.zip (J.numbers chals), true := t = r.toss }, by rw [z, update_self], c⟩
    · exact ⟨r', (update_of_ne z ..).trans b, c⟩
theorem Recs.silent {v} (h : Recs C B toss ρ) (a : B.Allows C (.send j (.release v) J chals)) (q : ¬ (B.Last C (.release v) v.list.signers j ∧ True' B v)) :
    (∀ i, ¬ B.Shows C J chals j v i) ∧ Recs C (B.sent C j (.release v) J chals) toss ρ := by
  have ns (i) : ¬ B.Shows C J chals j v i := fun x => q ⟨x.2.1, x.2.2.1, _, a.2.2.2.2.2.2.2.2.2.1, x.2.2.2.1⟩
  have ps (y) : y ∈ (B.sent C j (.release v) J chals).passed ↔ y ∈ B.passed := or_iff_left fun ⟨i, x, _⟩ => ns i x
  exact ⟨ns, h.next a (fun n r e => (h.known n r e).imp fun _ k => k.idle h a rfl nofun (fun _ _ => Iff.rfl) (fun _ => ps _)
    fun u _ e x y => q (by cases e; exact ⟨x, y⟩)) (h.same nofun) (fun _ e => .inl e) fun _ _ e => .inl ((ps _).1 e)⟩
theorem Recs.test (h : Recs C B toss ρ) (j v π r) : Recs C (B.after C (.test j v π) r) toss ρ :=
  ⟨fun n r e => (h.known n r e).imp fun _ k => { k with }, h.complete, h.opens, h.passes⟩

end LargeTables.Wire.Ends.Relay
