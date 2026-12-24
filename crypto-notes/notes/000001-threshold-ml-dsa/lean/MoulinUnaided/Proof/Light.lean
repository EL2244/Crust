import MoulinUnaided.Statement.Counts
import Common.Tools.Calls
import Common.Tools.Prog
/-! # Counts of calls under a light host -/
noncomputable section
namespace MoulinUnaided
open Common Common.Hop
variable {I Q Q' α α' β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}

theorem law_mono {p : Prog Q R α} {a b : ℕ} (h : Law.Calls o p a) (l : a ≤ b) : Law.Calls o p b := by
  induction p generalizing a b with
  | ret => trivial
  | draw q k ih => exact fun x hx => ih x (h x hx) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem law_bind {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hp : p.Calls o a) (hf : ∀ x, Law.Calls o (f x) b) :
    Law.Calls o (p.bind f) (a + b) := by
  induction p generalizing a with
  | ret x => exact law_mono (hf x) (Nat.le_add_left ..)
  | draw q k ih => exact fun x _ => ih x (hp x)
  | ask x k ih => exact ⟨hp.1.trans (Nat.le_add_right ..), fun r => law_mono (ih r (hp.2 r)) (by have := hp.1; omega)⟩
theorem law_map {p : Prog Q R α} {a : ℕ} (f : α → β) (h : Law.Calls o p a) : Law.Calls o (f <$> p) a := by
  induction p generalizing a with
  | ret => trivial
  | draw q k ih => exact fun x hx => ih x (h x hx)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem law_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {k k' n M : ℕ}
    (hh : ∀ x s, (h x s).Calls o' (if o x then k else k')) {p : Prog Q R α} (hp : Law.Calls o p n)
    (hp' : Law.Calls (!o ·) p M) (s : σ) : Law.Calls o' (p.serve h s) (k * n + k' * M) := by
  induction p generalizing n M s with
  | ret => trivial
  | draw q f ih => exact fun x hx => ih x (hp x hx) (hp' x hx) s
  | ask x f ih =>
    refine law_mono (law_bind (hh x s) fun r => ih r.1 (hp.2 r.1) (hp'.2 r.1) r.2) ?_
    have a := hp.1; have b := hp'.1
    cases e : o x <;> simp only [e, Bool.toNat_true, Bool.toNat_false, Bool.not_true, Bool.not_false, Nat.sub_zero,
      Bool.false_eq_true, if_true, if_false] at a b ⊢
    · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' b; simp only [Nat.add_sub_cancel, Nat.mul_add]; omega
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' a; simp only [Nat.add_sub_cancel, Nat.mul_add]; omega
theorem spends_true {p : Prog Q R α} {a : ℕ} (h : p.Calls o a) : Law.Spends o p a fun _ _ => True := by
  induction p generalizing a with
  | ret => trivial
  | draw q k ih => exact fun x _ => ih x (h x)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem keeps_left (ν : (z : Empty) → PMF (Nothing z)) (p : Prog Q' R' α) (T) :
    (p.via fun y => call (R := Two R' Nothing) (.inl y)).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem calls_left {c : Q' ⊕ Empty → Bool} {p : Prog Q' R' α} {a : ℕ} (h : p.Calls (fun y => c (.inl y)) a) :
    (p.via fun y => call (R := Two R' Nothing) (.inl y)).Calls c a := by
  induction p generalizing a with
  | ret => trivial
  | draw q k ih => exact fun x => ih x (h x)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem lightHosts : LightHosts := by
  intro I Q Q' α α' σ R R' o o' h w m first last l L
  have run (A : I → Prog Q R α) (i : Unit) : L.run A i = last <$> (A first.1).serve h first.2 := by
    have : L.run A i = aside (Z' := Empty) (V' := Nothing) (fun _ => .pure ()) ((last <$> (A first.1).serve h first.2).via fun y => call (R := Two R' Nothing) (.inl y)) := by
      exact (congrArg (aside _) ((via_map (R' := Two R' Nothing) _ _ _).trans (congrArg (last <$> ·) (via_serve _ _ _ _)))).symm
    rw [this]
    refine (congrArg (Prod.fst <$> ·) (keeps_left _ _ _)).trans ?_
    rw [Functor.map_map]; exact id_map _
  refine ⟨fun A => run A (), fun A n M hn hM => ⟨fun i => ?_, fun i => ?_⟩, ?_, ⟨fun _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩,
    ⟨fun _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩⟩
  · rw [run]
    refine law_map _ (law_mono (law_serve (k := 1) (k' := w) (fun x s => ?_) (hn _) (hM _) _) (by omega))
    split_ifs with e
    · obtain ⟨y, f, -, hy⟩ := l.forward x e; rw [hy]; exact (Prog.Calls.call_one y).map
    · exact l.oracles x s
  · rw [run]
    refine law_map _ (law_mono (law_serve (k := 0) (k' := m) (fun x s => ?_) (hn _) (hM _) _) (by omega))
    split_ifs with e
    · obtain ⟨y, f, hy', hy⟩ := l.forward x e; rw [hy]; exact (Prog.Calls.call_zero (by simp [hy']) 0).map
    · exact l.messages x s
  · choose y f hy hh using l.forward
    refine ⟨fun _ x => if e : o x then .ask (.inl (y x e)) fun r => .ret (f x e r) else Prod.fst <$> L.host x first.2,
      fun s x e => ?_, fun _ x k e => ?_⟩
    · rw [dif_pos e]; show (h x s).via _ = _; rw [hh x e s]; rfl
    · rw [dif_pos e]; exact ⟨hy x e, le_rfl, fun _ => trivial⟩
  · exact spends_true (calls_left (l.oracles x s))
  · exact spends_true (calls_left (l.messages x s))
end MoulinUnaided
