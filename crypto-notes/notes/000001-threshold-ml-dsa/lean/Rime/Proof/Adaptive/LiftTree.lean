import Common.Hops.Proof.Basic
import Common.Tools.Prog
import Quantum.Proof.BaseLive
import Rime.Proof.Game.LiftTree
open Common.Hop Quantum
noncomputable section
namespace Rime.Model.Adaptive.Lifting
open Classical Shared.GamesRime Common Quantum Rime.Model.Hosted
variable {Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {S : Regs}
  (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (fin : α → β) {o : Q → Bool}

abbrev under (t : Quantum.Tree S Q R α) (s : σ) : Quantum.Tree S Q' R' β := tree h (fun a _ => .ret (fin a)) t s
theorem under_bare {ok ok'} (routine : ∀ f s, ok f → Kept h f s ∧ ok' (Prod.fst <$> f.serve h s)) (t : Quantum.Tree S Q R α) :
    ∀ s q d n, t.Caps o ok q d n → (under h fin t s).Caps (fun _ => false) ok' q d 0 := by
  induction t with
  | ret a => exact fun _ _ _ _ _ => trivial
  | draw p k ih => exact fun s q d n c b hb => ih b s q d n (c b hb)
  | ask x k ih => exact fun s q d n c => caps_after_none fun r => ih _ _ _ _ _ (c.2 r.1)
  | act m op k ih => exact fun s q d n c => ⟨c.1, fun i => ih i s q d n (c.2 i)⟩
  | layer l f k ih =>
    intro s q d n c
    unfold under
    rw [tree, if_pos fun x => (routine _ s (c.1 x)).1]
    exact ⟨fun x => (routine _ s (c.1 x)).2, c.2.1, c.2.2.1, ih _ _ _ _ c.2.2.2⟩
variable {c : Q' → Bool} {a w : ℕ} (ha : ∀ x s, o x → Law.Calls c (h x s) a) (hw : ∀ x s, ¬ o x → Law.Calls c (h x s) w)
include ha hw
theorem under_skel {ok} (kept : ∀ f s, ok f → Kept h f s) (t : Quantum.Tree S Q R α) :
    ∀ s q d n N, t.Caps o ok q d n → Law.Calls (!o ·) t.skel N → Law.Calls c (under h fin t s).skel (a * n + w * N) := by
  induction t with
  | ret b => exact fun _ _ _ _ _ _ _ => trivial
  | draw p k ih => exact fun s q d n N u v b hb => ih b s q d n N (u b hb) (v b hb)
  | ask x k ih =>
    intro s q d n N u v
    unfold under
    rw [tree, skel_after]
    by_cases hx : o x
    · have e : 1 ≤ n := by simpa [hx] using u.1
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' e
      refine calls_le (p := h x s) (ha x s hx) (fun r => ih r.1 r.2 q d n N ?_ ?_) (by rw [Nat.mul_add]; omega)
      · simpa [hx] using u.2 r.1
      · simpa [hx] using v.2 r.1
    · have e : 1 ≤ N := by simpa [hx] using v.1
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' e
      refine calls_le (p := h x s) (hw x s hx) (fun r => ih r.1 r.2 q d n N ?_ ?_) (by rw [Nat.mul_add]; omega)
      · simpa [hx] using u.2 r.1
      · simpa [hx] using v.2 r.1
  | act m op k ih => exact fun s q d n N u v i hi => ih i s q d n N (u.2 i) (v i hi)
  | layer l f k ih =>
    intro s q d n N u v
    unfold under
    rw [tree, if_pos fun x => kept _ s (u.1 x)]
    exact ih s _ _ n N u.2.2.2 v
omit ha hw in
theorem marked_leaves {p : Prog Q R γ} {f : γ → Prog Q R α} {N} (hp : Live.Marked o p) (u : Law.Calls (!o ·) (p.bind f) N) :
    Leaves (fun v => Law.Calls (!o ·) (f v) N) p := by
  induction p with
  | ret b => exact u
  | draw q k ih => exact hp.elim
  | ask x k ih => exact fun r => ih r (hp.2 r) (by simpa [hp.1] using u.2 r)
theorem under_live {j} (kept : ∀ f s, Law.Plain o f j → Kept h (γ := S.V) f s) (t : Quantum.Tree S Q R α) :
    ∀ s q d n N ψ, t.Caps o (Law.Plain o · j) q d n → Law.Calls (!o ·) (t.shadow ψ) N →
      (under h fin t s).Live c ψ (a * n + w * N) := by
  induction t with
  | ret b => exact fun _ _ _ _ _ _ _ _ => trivial
  | draw p k ih => exact fun s q d n N ψ u v b hb => ih b s q d n N ψ (u b hb) (v b hb)
  | ask x k ih =>
    intro s q d n N ψ u v
    unfold under
    rw [tree]
    by_cases hx : o x
    · have e : 1 ≤ n := by simpa [hx] using u.1
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' e
      rw [show a * (n + 1) + w * N = a + (a * n + w * N) by ring]
      refine live_after (Law.spends_of_calls (ha x s hx) le_rfl fun r m _ =>
        (ih r.1 r.2 q d n N ψ ?_ ?_).mono (Nat.le_add_left ..))
      · simpa [hx] using u.2 r.1
      · simpa [hx] using v.2 r.1
    · have e : 1 ≤ N := by simpa [hx] using v.1
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' e
      rw [show a * n + w * (N + 1) = w + (a * n + w * N) by ring]
      refine live_after (Law.spends_of_calls (hw x s hx) le_rfl fun r m _ =>
        (ih r.1 r.2 q d n N ψ ?_ ?_).mono (Nat.le_add_left ..))
      · simpa [hx] using u.2 r.1
      · simpa [hx] using v.2 r.1
  | act m op k ih => exact fun s q d n N ψ u v i hi => ih i s q d n N _ (u.2 i) (v i hi)
  | layer l f k ih =>
    intro s q d n N ψ u v
    have e (x) := kept _ s (u.1 x)
    unfold under
    rw [tree, if_pos e]
    have all : (every f).serve h s = (·, s) <$> every fun x => Prod.fst <$> (f x).serve h s := by
      unfold every
      rw [map_eq_pure_bind, Hosted.serve_bind, Hosted.serve_each h s _ _ (fun n => Prod.fst <$> (f _).serve h s) fun n => e _]
      simp only [map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
      rfl
    have y := Live.serve (Live.imp (marked_leaves (Live.marked_every fun x => Live.of_plain (u.1 x)) v)
      fun b hb => ih s _ _ n N _ u.2.2.2 hb) h s
    rw [all] at y
    exact Live.imp (Live.bind_iff.1 y) fun _ z => z
end Rime.Model.Adaptive.Lifting
