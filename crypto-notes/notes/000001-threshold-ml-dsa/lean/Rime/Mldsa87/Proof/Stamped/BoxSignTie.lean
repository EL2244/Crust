import Rime.Mldsa87.Proof.Stamped.BoxCalls
import Rime.Mldsa87.Proof.Stamped.BoxSignFacts
open Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Share.Over
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {g : Table ρ W} {G : Group (Gs ρ W)} {s : State ρ W} {a : Above ρ W} {t : BS ρ W}
theorem each_support {β : Type} {n : ℕ} (law : Fin n → PMF β) : ∀ z ∈ (each n law).support, ∀ k, z k ∈ (law k).support := by
  induction n with
  | zero => exact fun _ _ k => k.elim0
  | succ n ih =>
    intro z hz k
    obtain ⟨x, hx, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
    obtain ⟨v, hv, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz
    cases k using Fin.cases
    exacts [hx, ih _ v hv _]
variable {J : Job ρ W} {x : Tok ρ W} {c : Batch ρ} {e : Content ρ} {u : Coins ρ} {z : Fin ρ.K → Option (Vec 7 Fq)}
theorem other_support {sum} (h : z ∈ (each ρ.K (J.other g a sum u)).support) (k) : (z k).isSome = J.flag u k := by
  have m := each_support _ z h k
  unfold Job.other at m
  split_ifs at m with f
  · obtain ⟨y, -, w⟩ := (PMF.mem_support_map_iff _ _ _).1 m
    rw [← w, f]; rfl
  · rw [(PMF.mem_support_pure_iff _ _).1 m]; simpa using f
abbrev Job.notes (J : Job ρ W) (msg : Bytes) (z : Fin ρ.K → Option (Vec 7 Fq)) : List (Note (Gs ρ W)) :=
  [.bind J.S J.ct msg, .answer J.ct (given J.p z)]
theorem mem_given (hz : ∀ k, (z k).isSome = J.flag u k) {k} (f : J.flag u k) : ∃ y ∈ J.p k, (k.val, y.point) ∈ given J.p z := by
  obtain ⟨z₀, h₀⟩ := Option.isSome_iff_exists.1 ((hz k).trans f)
  cases p : J.p k with
  | none => simp [Job.flag, p] at f
  | some y => exact ⟨y, rfl, List.mem_filterMap.2 ⟨k, List.mem_finRange _, by simp [h₀, p]⟩⟩
variable (r : Fits g G s a t J x c e) (hz : ∀ k, (z k).isSome = J.flag u k)
  (spots : ∀ P ∈ s.kept.book.under e.D, ∀ k, ∀ y ∈ J.p k, y.point = spot g s.base.A P e.mu k)
include r hz spots
theorem Fits.given {P sl} (hP₀ : s.kept.book.under e.D = some P) (hS : sl.S = P.S)
    (mates : ∀ h ∈ P.S.1, sl.mates h = (P.slot h).getLeft?.filter (t.book.toks · = some (h, P.S))) {k}
    (rel : (t.book.note x.n (.inl (P.n, e.mu)) (J.flag u)).Released sl (.inl (P.n, e.mu)) k) :
    Given ((J.notes e.msg z).map (J.i, ·) ++ s.base.log) e.msg (spot g s.base.A P e.mu k) := by
  obtain ⟨f, all⟩ := (r.released hP₀ hS mates _ k).1 rel
  refine ⟨J.S, J.ct, k, ⟨J.i, by simp⟩, fun h m o => ?_⟩
  by_cases q : h = J.i
  · obtain ⟨y, p, w⟩ := mem_given hz f
    exact ⟨_, by simp [q], spots P hP₀ k y p ▸ w⟩
  · have sent := all h (mem_erase.2 ⟨q, mem_sdiff.2 ⟨m, o⟩⟩)
    obtain ⟨y, b, e', m', v, w⟩ := r.books.sent _ _ _ sent
    obtain ⟨f', -, z⟩ := r.said m' w
    obtain ⟨-, -, d, mu⟩ := r.other m' v
    obtain ⟨pts, p, p'⟩ := z.give P (d ▸ hP₀) k ((z.sent k).1 (v ▸ sent))
    exact ⟨pts, List.mem_append_right _ (r.ct ▸ v ▸ p), mu ▸ p'⟩
theorem Fits.answered (l off) {K : Kept ρ W} (book : K.book = s.kept.book) (opened : K.opened = s.kept.opened)
    (sent : K.sent = s.kept.sent) (signed : K.signed = (J.i, x, c, e) :: s.kept.signed) {a' : Above ρ W} (ha : a'.sent = J.noted g a z)
    {b : Box.Book ρ W} {bares} (hb : b.next = t.book.next ∧ b.toks = t.book.toks ∧ b.slots = t.book.slots ∧
      b.asked = insert x.n t.book.asked ∧ b.said = update t.book.said x.n (some (nameOf s.kept.book e, J.flag u)))
    (rest : ∀ m ≠ x.n, bares m = t.bares m) (own : (s.kept.book.under e.D).isSome → bares x.n = J.plain)
    (given : ∀ y ∈ b.given, y ∈ t.book.given ∨
      y.take 64 = e.mu.bytes ∧ Given ((J.notes e.msg z).map (J.i, ·) ++ s.base.log) e.msg y) :
    Books g (after s J.i l ⟨off, none⟩ (J.notes e.msg z) (J.after g z K)) a' { t with book := b, bares := bares } := by
  obtain ⟨bk, op, sg⟩ := J.after_same g z K
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  replace bk := bk.trans book; replace op := op.trans opened; replace sg := sg.trans signed
  have mine (k) : (J.after g z K).sent (e.ct, k) J.i = (z k).map (·, J.v g k) := by
    rw [← r.ct, J.after_here, sent]; cases z k <;> simp [Job.put, r.ct, r.unsent]
  have away {ct h} (n : ¬ (ct = e.ct ∧ h = J.i)) (k) : (J.after g z K).sent (ct, k) h = s.kept.sent (ct, k) h ∧
      a'.sent (ct, k) h = a.sent (ct, k) h := by
    rw [ha, Job.noted, ← r.ct] at *
    by_cases q : ct = J.ct
    · have w : h ≠ J.i := fun v => n ⟨q, v⟩
      subst q; rw [J.after_here, sent]
      cases z k <;> simp [Job.put, update_of_ne w]
    · rw [J.after_away g z K q, sent]; simp [q]
  have new : (J.i, x, c, e) ∈ (J.after g z K).signed := sg ▸ List.mem_cons_self
  have old {y} (m : y ∈ s.kept.signed) : y ∈ (J.after g z K).signed := sg ▸ List.mem_cons_of_mem _ m
  have keep {n} (w : (t.book.said n).isSome) : (b.said n).isSome := by
    rw [h5]; by_cases q : n = x.n
    · subst q; simp
    · rwa [update_of_ne q]
  have said : (b.said x.n).isSome := by simp [h5]
  refine ⟨h1.trans (r.books.next.trans (by simp [after, commits])), fun p y d q => ?_, ?_, ?_, ?_, fun n m => ?_, fun n d f q => ?_,
    fun h S ct msg m => ?_, fun ct k h m => ?_, fun y m => ?_⟩
  · by_cases w : p = (J.i, l)
    · subst w; simp [after] at q
    · simp only [after, update_of_ne w] at q; simp only [h2]; exact r.books.linked _ _ _ q
  · simp only [after, op, h2]; exact r.books.opened
  · simp only [after, bk, h2, h3]; exact r.books.slots
  · simp only [after, bk, h3]; exact r.books.only
  · simp only [after, sg, h4, mem_insert, List.map_cons, List.mem_cons] at m ⊢
    exact m.imp_right (r.books.asked n)
  · simp only [after, bk, h5] at q ⊢
    by_cases w : n = x.n
    · subst w
      simp only [update_self, Option.some.injEq, Prod.mk.injEq] at q
      obtain ⟨rfl, rfl⟩ := q
      refine ⟨_, x, c, e, new, rfl, rfl, by simp [r.S, r.ct], fun k => by simp [mine, hz], fun P hP k f => ?_, fun hP₀ k z₀ v q => ?_⟩
      · obtain ⟨y, p, w⟩ := mem_given hz f
        exact ⟨_, by simp [r.ct], spots P (bk ▸ hP) k y p ▸ w⟩
      · obtain ⟨z₁, h₁, q⟩ := Option.map_eq_some_iff.1 ((mine k).symm.trans q)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
        simp [ha, Job.noted, r.ct, h₁, own (bk ▸ hP₀), Job.v]
    · obtain ⟨h, y, b', e', m, p, q, w⟩ := r.books.said n d f (by rwa [update_of_ne w] at q)
      have n : ¬ (e'.ct = e.ct ∧ h = J.i) := fun v => (r.other m v.1).1 v.2
      exact ⟨h, y, b', e', old m, p, q, w.more (fun _ => List.mem_append_right _) rfl (by simp only [bk])
        (fun k => (away n k).1) (fun k => (away n k).2) (rest _ (r.fresh m))⟩
  · rcases List.mem_append.1 m with m | m
    · simp only [List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq, Note.bind.injEq, reduceCtorEq, and_false,
        List.not_mem_nil, or_false] at m
      obtain ⟨rfl, -, rfl, -⟩ := m
      exact ⟨x, c, e, new, r.ct.symm, said⟩
    · obtain ⟨y, b', e', m, p, q⟩ := r.books.heard _ _ _ _ m; exact ⟨y, b', e', old m, p, keep q⟩
  · by_cases q : ct = e.ct ∧ h = J.i
    · obtain ⟨rfl, rfl⟩ := q; exact ⟨x, c, e, new, rfl, said⟩
    · obtain ⟨y, b', e', m, p, q⟩ := r.books.sent _ _ _ ((away q k).1 ▸ m); exact ⟨y, b', e', old m, p, keep q⟩
  · rcases given y m with m | ⟨p, q⟩
    · obtain ⟨h, w, b', e', m, p, q⟩ := r.books.given y m
      exact ⟨h, w, b', e', old m, p, given_mono (fun _ => List.mem_append_right _) q⟩
    · exact ⟨_, x, c, e, new, p, q⟩
end Rime.Mldsa87.Share.Over
