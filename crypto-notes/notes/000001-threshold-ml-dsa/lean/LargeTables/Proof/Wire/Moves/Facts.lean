import LargeTables.Proof.Wire.Moves.Defs
import LargeTables.Proof.Wire.Sums

/-! # The record under strict replies -/
noncomputable section
namespace LargeTables.Wire.Moves
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open LargeTables.Wire.Rare (mem_who last_sent)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {B : Rec R} {U : Set (KeyAt p)} {j : p.Party} {J : Job R} {chals : List Chal}

theorem Good.start : Good C ({} : Rec R) ∅ := ⟨nofun, nofun, fun _ _ h => absurd h (notMem_empty _), nofun, fun _ _ h => absurd h (notMem_empty _),
  fun _ _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
theorem before_list (v : View p) : (before v).list = v.list ∧ (before v).toss = v.toss ∧ numbered (before v) = numbered v := by
  unfold before; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
/-- The facts on the list of an allowed message of step 2 or 3. -/
theorem Good.of_number (h : Good C B U) {v} (a : B.Allows C (.send j (.number v) J chals)) : j ∈ v.list.signers \ C ∧ B.bases v.list = some J ∧
    #v.list.signers = p.T ∧ v.list.positions.length ≤ p.most ∧ v.list.items.Nodup :=
  let ⟨_, _, _, _, _, a₁, a₂, _⟩ := a; ⟨(h.last _ _ _ a₁).1, a₂, h.list _ _ a₂⟩
theorem Good.of_release (h : Good C B U) {v} (a : B.Allows C (.send j (.release v) J chals)) : j ∈ v.list.signers \ C ∧ B.bases v.list = some J ∧
    #v.list.signers = p.T ∧ v.list.positions.length ≤ p.most ∧ v.list.items.Nodup := by
  obtain ⟨-, -, -, -, -, -, -, -, a₁, a₂, -⟩ := a
  have b := h.jobs _ _ a₂
  exact ⟨(before_list v).1 ▸ (h.last _ _ _ a₁).1, b, h.list _ _ b⟩
/-- What the sender of a release has done before. -/
theorem Good.earlier (h : Good C B U) {v} (a : B.Allows C (.send j (.release v) J chals)) : j ∈ B.who (.number (numbered v)) ∧
    (j ∈ keepers v.list.signers → numbered v ∈ B.opened ∧ ∃ y ∈ B.jobs (.number (numbered v)), v.numbers = y.1.numbers y.2) := by
  obtain ⟨-, -, -, t, c, -, -, -, a₁, -, a₃⟩ := a
  obtain ⟨e₁, e₂, e₃⟩ := before_list v
  have l := h.last _ _ _ a₁
  refine ⟨e₃ ▸ l.2.1 (e₂ ▸ t), fun k => ?_⟩
  by_cases one : v.counts.length = 1
  · exact h.cleared _ _ (a₃ k one)
  · have n : ¬ v.counts.length ≤ 1 := fun le => one (le_antisymm le (List.length_pos_iff.2 c))
    have e : before v = { v with counts := v.counts.dropLast } := if_neg n
    rw [e] at l
    exact (h.release _ _ (l.2.2 fun z => by have := congrArg List.length z; simp at this; omega)).2.2 k

section
variable {l : Label p} (a : B.Allows C (.send j l J chals))
theorem jobs_sent : (B.sent C j l J chals).jobs = update B.jobs l (some (J, chals)) := by cases l <;> rfl
theorem who_up {j' l'} (m : j' ∈ B.who l') : j' ∈ (B.sent C j l J chals).who l' := mem_who.2 (.inl m)
theorem opened_up : B.opened ⊆ (B.sent C j l J chals).opened := fun v m => by cases l <;> first | exact m | exact .inl m
theorem cleared_sent : (B.sent C j l J chals).cleared = B.cleared := by cases l <;> rfl
include a
theorem jobs_up {l' y} (e : B.jobs l' = some y) : (B.sent C j l J chals).jobs l' = some y := by
  rw [jobs_sent, update_apply]; split_ifs with c
  · subst c; exact (a.2.2.1.resolve_left (by rw [e]; nofun)).symm.trans e
  · exact e
theorem bases_up {l' J'} (e : B.bases l' = some J') : (B.sent C j l J chals).bases l' = some J' := by
  cases l with
  | list l =>
    show update B.bases l (some J) l' = _
    rw [update_apply]; split_ifs with c
    · subst c; exact (a.2.2.2.2.2.2.2.2.2.resolve_left (by rw [e]; nofun)).symm.trans e
    · exact e
  | _ => exact e
theorem Shown.up {c} (s : Shown C B c) : Shown C (B.sent C j l J chals) c := by
  obtain ⟨u, v, i, o⟩ := c
  cases u
  · exact ⟨s.1, s.2.1, opened_up s.2.2⟩
  all_goals exact ⟨s.1, fun _ m => who_up (s.2.1 m), s.2.2.1, s.2.2.2.imp fun _ x => ⟨bases_up a x.1, x.2⟩⟩
end
theorem all_sent {l : Label p} {S : Finset p.Party} (last : B.Last C l S j) : S \ C ⊆ (B.sent C j l J chals).who l := fun x m => by
  by_cases c : x = j
  · exact mem_who.2 (.inr ⟨rfl, c⟩)
  · exact who_up (last (mem_erase.2 ⟨c, m⟩))

theorem Good.sent (h : Good C B U) {l} (a : B.Allows C (.send j l J chals)) : Good C (B.sent C j l J chals) (U ∪ shownKeys C B j J chals l) := by
  have tr {v : View p} (x : numbered v ∈ B.opened ∧ ∃ y ∈ B.jobs (.number (numbered v)), v.numbers = y.1.numbers y.2) :
      numbered v ∈ (B.sent C j l J chals).opened ∧ ∃ y ∈ (B.sent C j l J chals).jobs (.number (numbered v)), v.numbers = y.1.numbers y.2 :=
    ⟨opened_up x.1, x.2.imp fun _ y => ⟨jobs_up a y.1, y.2⟩⟩
  have old {j' n u} (x : B.last j' n = some u) : j' ∈ u.list.signers \ C ∧ (u.toss ≠ none → j' ∈ (B.sent C j l J chals).who (.number (numbered u))) ∧
      (u.counts ≠ [] → j' ∈ (B.sent C j l J chals).who (.release u)) :=
    let y := h.last _ _ _ x; ⟨y.1, fun t => who_up (y.2.1 t), fun t => who_up (y.2.2 t)⟩
  refine ⟨fun l' J' e => ?_, fun j' n u e => ?_, fun j' v m => ?_, fun v y e => ?_, fun j' v m => ?_, fun j' v m => tr (h.cleared j' v (cleared_sent ▸ m)),
    fun v m => ?_, fun c m => ?_⟩
  · cases l with
    | list l =>
      replace e : update B.bases l (some J) l' = some J' := e
      rw [update_apply] at e; split_ifs at e with c
      · subst c; exact ⟨a.2.2.2.2.1, a.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.1⟩
      · exact h.list _ _ e
    | _ => exact h.list _ _ e
  · cases l with
    | commit _ => exact old e
    | list l =>
      have := (last_sent B.last { list := l }).1 e
      split_ifs at this with c
      · rw [this, c.1]; exact ⟨mem_sdiff.2 ⟨a.2.2.2.1, a.1⟩, fun t => (t rfl).elim, fun t => (t rfl).elim⟩
      · exact old this
    | number v =>
      have := (last_sent B.last v).1 e
      split_ifs at this with c
      · have n : v = numbered v := a.2.2.2.2.1
        rw [this, c.1]; exact ⟨(h.of_number a).1, fun _ => mem_who.2 (.inr ⟨by rw [← n], rfl⟩), fun t => (t (by rw [n]; rfl)).elim⟩
      · exact old this
    | release v =>
      have := (last_sent B.last v).1 e
      split_ifs at this with c
      · rw [this, c.1]; exact ⟨(h.of_release a).1, fun _ => who_up (h.earlier a).1, fun _ => mem_who.2 (.inr ⟨rfl, rfl⟩)⟩
      · exact old this
  · rcases mem_who.1 m with x | ⟨x, rfl⟩
    · obtain ⟨s, n, J', ch, e₁, e₂, e₃⟩ := h.number _ _ x
      exact ⟨s, n, J', ch, jobs_up a e₁, bases_up a e₂, e₃⟩
    · subst x
      exact ⟨(h.of_number a).1, a.2.2.2.2.1, J, chals, by rw [jobs_sent, update_self], bases_up a (h.of_number a).2.1, a.2.2.2.2.2.2.2⟩
  · rw [jobs_sent, update_apply] at e; split_ifs at e with c
    · subst c; cases e; exact bases_up a (h.of_number a).2.1
    · exact bases_up a (h.jobs _ _ e)
  · rcases mem_who.1 m with x | ⟨x, rfl⟩
    · obtain ⟨s, e, k⟩ := h.release _ _ x
      obtain ⟨-, -, J', ch, e₁, -⟩ := h.number _ _ s
      exact ⟨who_up s, (jobs_up a (e.trans e₁)).trans (jobs_up a e₁).symm, fun z => tr (k z)⟩
    · subst x
      refine ⟨who_up (h.earlier a).1, ?_, fun z => tr ((h.earlier a).2 z)⟩
      rw [jobs_up a a.2.2.2.2.2.2.2.2.2.1, jobs_sent, update_self]
  · have keep (x : v ∈ B.opened) : v.list.signers \ C ⊆ (B.sent C j l J chals).who (.number v) ∧
        ∀ l' ∈ v.list.signers \ C, (⟨.wrap, v, 0, l'⟩ : KeyAt p) ∈ U ∪ shownKeys C B j J chals l :=
      ⟨fun _ y => who_up ((h.opened v x).1 y), fun l' y => .inl ((h.opened v x).2 l' y)⟩
    cases l with
    | number w =>
      rcases m with m | ⟨rfl, d, t⟩
      · exact keep m
      · exact ⟨all_sent d, fun l' y => .inr ⟨d, t, l', y, rfl⟩⟩
    | _ => exact keep m
  · rcases m with m | m
    · exact (h.keys c m).up a
    cases l with
    | number v => obtain ⟨d, t, l', y, rfl⟩ := m; exact ⟨y, rfl, .inr ⟨rfl, d, t⟩⟩
    | release v =>
      obtain ⟨i, s, l', y, rfl⟩ := m
      by_cases ps : J.Passes v i
      · rw [if_pos ps]; exact ⟨y, all_sent s.2.1, s.1, J, bases_up a (h.of_release a).2.1, by simp [ps]⟩
      · rw [if_neg ps]; exact ⟨y, all_sent s.2.1, s.1, J, bases_up a (h.of_release a).2.1, by simp [ps]⟩
    | _ => exact m.elim
/-- One keeper is honest. -/
theorem exists_keeper {S : Finset p.Party} (hS : p.f + 1 ≤ #S) (hC : #C ≤ p.f) : ∃ g ∈ keepers S, g ∉ C := by
  have : p.f + 1 ≤ #(keepers S) := by
    let e := S.orderEmbOfFin rfl
    have := card_le_card_of_injOn (s := (univ : Finset (Fin (p.f + 1)))) (t := keepers S) (fun i => e (i.castLE hS)) (fun i _ => ?_)
      fun i _ k _ x => Fin.castLE_injective _ (e.injective x)
    · simpa using this
    refine mem_coe.2 (mem_filter.2 ⟨orderEmbOfFin_mem .., le_trans ?_ (Nat.lt_succ_iff.1 i.2)⟩)
    refine le_trans (card_le_card (t := (Iio (i.castLE hS)).image e) fun x m => ?_) (card_image_le.trans (by simp))
    obtain ⟨m₁, m₂⟩ := mem_filter.1 m
    obtain ⟨k, rfl⟩ : x ∈ Set.range e := by rw [range_orderEmbOfFin]; exact m₁
    exact mem_image_of_mem _ (mem_Iio.2 (e.lt_iff_lt.1 m₂))
  exact exists_mem_notMem_of_card_lt_card (by omega)
/-- A release completes only on true values. -/
theorem Good.complete (F : Fine (R := R) C C') (h : Good C B U) {v} (a : B.Allows C (.send j (.release v) J chals))
    (last : B.Last C (.release v) v.list.signers j) : numbered v ∈ B.opened ∧ v.numbers = J.numbers chals := by
  obtain ⟨g, k, n⟩ := exists_keeper (C := C) (S := v.list.signers) (by have := F.two; have := (h.of_release a).2.2.1; omega)
    (F.card ▸ card_le_card F.sub)
  have : numbered v ∈ B.opened ∧ ∃ y ∈ B.jobs (.number (numbered v)), v.numbers = y.1.numbers y.2 := by
    by_cases c : g = j
    · exact (h.earlier a).2 (c ▸ k)
    · exact (h.release g v (last (mem_erase.2 ⟨c, mem_sdiff.2 ⟨(mem_filter.1 k).1, n⟩⟩))).2.2 k
  obtain ⟨o, y, e, q⟩ := this
  rw [a.2.2.2.2.2.2.2.2.2.1] at e; cases e; exact ⟨o, q⟩
/-- After a position that passes, a key in the chain of each later body never opens. -/
theorem Good.dead (h : Good C B U) {v : View p} {k : ℕ} (b : B.bases v.list = some J) (ps : J.Passes v k) (l : p.Party) :
    (⟨.next, home v k, k, l⟩ : KeyAt p) ∉ U := fun m => by
  obtain ⟨-, -, -, J', e, q⟩ := h.keys _ m
  cases b.symm.trans e
  exact nomatch q.2 ps
theorem Good.test (h : Good C B U) {v π} {r : Prop} (s : B.Strict (.test j v π) r) : Good C (B.after C (.test j v π) r) U :=
  ⟨h.1, h.2, h.3, h.4, h.5, fun j' w m => m.elim (h.cleared j' w) fun x => by cases x.2; exact s x.1, h.7, h.8⟩

end LargeTables.Wire.Moves
