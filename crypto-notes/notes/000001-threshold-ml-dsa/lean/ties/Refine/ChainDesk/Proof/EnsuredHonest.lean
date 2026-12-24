import Refine.ChainDesk.Proof.EnsuredReceipts
/-! # The board's premise on receipts -/
namespace Refine.ChainDesk.Spec
open Classical Refine.ChainStreams.Spec
open Refine.ChainBoard.Spec (Session Entry Parties Run)

variable {P : Type} [LinearOrder P]

theorem fold_stage (h : ℕ) : ∀ (es : List Entry) (s s' : Session), es.foldlM (fun s e => Session.apply s h e) s = some s' →
    ∀ e ∈ es, ∀ x ∈ e.place, x.2.1 ≠ .posts → x.1 = s.round ∧ x.2.1 = s.stage := by
  intro es
  induction es with
  | nil => simp
  | cons a l ih =>
    intro s s' hf e he x hx np
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
    obtain ⟨s1, h1, h2⟩ := hf
    unfold Session.apply at h1
    split at h1
    case isFalse => cases h1
    rename_i ad
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨(ad.1.1 x hx).1, (ad.1.1 x hx).2.1⟩
    · have := ih s1 s' h2 e he x hx np
      cases a <;> simp only [Session.put, Option.some.injEq] at h1
      any_goals (subst h1; exact this)
      obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 h1
      exact absurd this.2 (by simpa [Session.next] using np)
theorem block_stage (s s' : Session) w h es (hb : s.block w h es = some s') :
    ∀ e ∈ es, ∀ x ∈ e.place, x.2.1 ≠ .posts → x.1 = s.round ∧ x.2.1 = s.stage := by
  obtain ⟨t, ht, -⟩ := Option.map_eq_some_iff.1 hb
  exact fold_stage h es { s with closed := none } t ht
theorem bare_place (e : Entry) : (bare e).place = e.place := by cases e <;> rfl
theorem bare_backs (t : Shelf P) st void (c : Session) (e : Entry) : t.Backs st void c (bare e) ↔ t.Backs st void c e := by
  cases e <;> exact Iff.rfl
theorem reply_place (t : Shelf P) st void (c : Session) me e waits (h : (t.reply st void c me).2.1 = .receipt e waits) :
    e.place = some (c.round, c.stage, me) := by
  unfold Shelf.reply at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i q; cases h; simp [Entry.place, q]
    · split at h
      · cases h
      · rename_i a _
        cases q : ((members a.owed).mapM fun j => (t.part st void a.post j).toOption) <;> simp [q] at h
    · rename_i q; cases h; simp [Entry.place, q]

theorem honest : Honest := by
  intro P _ hash st R w h₀ E es s honest had run cap one made
  refine bridge P st _ E es s honest had fun k hk e he x hx hon => ?_
  by_cases q : x.2.1 = .heads ∨ x.2.1 = .bundles
  · obtain ⟨i, hi, t, ts, e', waits, ht, r, rp, same⟩ := made k hk e he x hx hon q
    have chain : ∀ m, i + m ≤ k → Relation.ReflTransGen Next (s i) (s (i + m)) := by
      intro m
      induction m with
      | zero => intro _; exact .refl
      | succ m ih => intro h; exact (ih (by omega)).tail (blocks _ _ _ _ _ (run.passes (i + m) (by omega)) (cap _ (by omega)))
    have ch := chain (k - i) (by omega)
    rw [show i + (k - i) = k by omega] at ch
    have pl := reply_place _ _ _ _ _ _ _ rp
    have pl' : e'.place = e.place := by
      rw [← bare_place e', same, bare_place]
    have bs := block_stage _ _ _ _ _ (run.passes k hk) e he x hx (by rcases q with q | q <;> simp [q])
    have ex : x = ((s i).round, (s i).stage, x.2.2) := by
      have : e.place = some x := hx
      rw [← pl', pl] at this; exact (Option.some.inj this).symm
    have b := (receipts P hash st _ _ t ts r).2.2 e' waits rp (s k) ch (by rw [← bs.1, ex]) (by rw [← bs.2, ex])
    refine ⟨t, ht, ?_⟩
    rw [← bare_backs, ← same, bare_backs]; exact b
  · obtain ⟨t, ht⟩ := one x.2.2
    refine ⟨t, ht, ?_⟩
    have : e.place = some x := hx
    cases e <;> simp only [Entry.place, Option.some.injEq, reduceCtorEq] at this <;> first | trivial | (subst this; simp at q)

theorem closes : Closes := by
  intro P _ s e x hx
  simp only [Shelf.close, Shelf.forget, List.mem_filter, hx, true_and, decide_eq_true_eq]
  split_ifs with q <;> simp [q]
  omega

end Refine.ChainDesk.Spec
