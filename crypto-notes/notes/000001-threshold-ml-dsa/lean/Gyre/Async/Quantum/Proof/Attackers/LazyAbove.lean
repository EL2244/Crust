import Gyre.Async.Quantum.Proof.Attackers.Above
import Gyre.Async.Quantum.Proof.Lemmas.Reads
noncomputable section
namespace Quantum
open Classical Function Common
variable {I Q A Z α α' σ : Type} {C : Type*} {R : Q → Type} {RA : A → Type} {V : Z → Type}

def Leafed (f : ((z : Z) → V z) → Prog A RA α) (p : Prog (A ⊕ Z) (Two RA V) α) : Prop :=
  (∀ g, fixSide g p = f g) ∧ ∀ N (T : α → ℕ → Prop),
    (∀ g, Law.Spends Sum.isLeft (up (f g) : Prog (A ⊕ Z) (Two RA V) α) N T) → Law.Spends Sum.isLeft p N T
def Shallow (n : ℕ) (f : ((z : Z) → V z) → Prog A RA α) (p : Prog (A ⊕ Z) (Two RA V) α) : Prop :=
  ∀ N (T : α → ℕ → Prop), n ≤ N → (∀ g m, N - n ≤ m →
    Law.Spends Sum.isRight (up (f g) : Prog (A ⊕ Z) (Two RA V) α) m T) → Law.Spends Sum.isRight p N T
theorem Rd.leafed (g₀ : (z : Z) → V z) : ∀ {n} {f : ((z : Z) → V z) → Prog A RA α}, Rd n f → ∃ p, Leafed f p ∧ Shallow n f p
  | n, f, h => by
    have flat (h : ∀ τ τ', f τ = f τ') : ∃ p, Leafed f p ∧ Shallow n f p :=
      ⟨up (f g₀), ⟨fun g => (fixSide_up g _).trans (h _ _), fun N T t => t g₀⟩, fun N T _ t => t g₀ N (Nat.sub_le _ _)⟩
    match n, h with
    | 0, h => exact flat h
    | n + 1, .inl h => exact flat h
    | n + 1, .inr ⟨i, h⟩ =>
      choose p hp using fun a => leafed g₀ (h a)
      exact ⟨.ask (.inr i) p, ⟨fun g => ((hp (g i)).1.1 g).trans (congrArg f (update_eq_self i g)), fun N T t =>
        ⟨Nat.zero_le _, fun a => (hp a).1.2 _ T fun g => t _⟩⟩, fun N T l t => ⟨by simp; omega, fun a =>
        (hp a).2 _ T (by simp; omega) fun g m hm => t _ m (by simp at hm; omega)⟩⟩
theorem exists_leafed [Fintype Z] (g₀ : (z : Z) → V z) (n : ℕ) (f : ((z : Z) → V z) → Prog A RA α) :
    ∃ p, Leafed f p ∧ (Rd n f → Shallow n f p) := by
  by_cases h : Rd n f
  · obtain ⟨p, hp⟩ := h.leafed g₀; exact ⟨p, hp.1, fun _ => hp.2⟩
  · obtain ⟨p, hp⟩ := (Rd.whole (L := Finset.univ.toList) (by simp) f).leafed g₀; exact ⟨p, hp.1, fun e => absurd e h⟩

variable {K : Keeps R RA} (o : Q → Bool) [Fintype K.Z] (g₀ : (z : K.Z) → K.V z) (i : I) (s₀ : σ)
  (H : ((z : K.Z) → K.V z) → (x : Q) → σ → Prog A RA (R x × σ)) (fin : α → σ → α') (data : σ → K.T) (b : ℕ)
def needful : Wrap K I α α' where
  σ := σ
  first := .ret (i, s₀)
  host x s := if o x then (·, s) <$> K.ans (data s) x else choose (exists_leafed g₀ b fun g => H g x s)
  last a s := .ret (fin a s)
  data := data
variable {o g₀ i s₀ H fin data b}
theorem needful_same {D} (hD : Whole K.ν D) (hH : ∀ g x s, o x → H g x s = (·, s) <$> fixSide g (K.ans (data s) x))
    (p : I → Prog Q R α) : Same (.draw D fun g => (fun r => fin r.1 r.2) <$> (p i).serve (H g) s₀)
      ((needful o g₀ i s₀ H fin data b).run p) := by
  refine .trans (.of_eq (congrArg _ (funext fun g => ?_))) (hD _ _ _ _)
  have e : (fun x s => fixSide g ((needful o g₀ i s₀ H fin data b).host x s)) = H g := by
    funext x s
    by_cases hx : o x
    · simp only [needful, if_pos hx, fixSide_map, hH g x s hx]
    · simp only [needful, if_neg hx]; exact (choose_spec (exists_leafed g₀ b fun g => H g x s)).1.1 g
  refine .symm ((fixSide_bind g _ _).trans ((fixSide_bind g _ _).trans ?_))
  rw [fixSide_serve, e]
  rfl
variable {Inv : σ → ℕ → Prop} {n a : ℕ} {good : Q → Bool}
theorem needful_own (hI : ∀ g x s j, ¬ o x → Inv s j → Bills (H g x s) n fun r => Inv r.2 (j + 1))
    (hf : ∀ s j, Inv s j → j ≤ a → K.fits (data s)) (hr : ∀ x s j, ¬ o x → good x → Inv s j → Rd b fun g => H g x s)
    (p : Prog Q R α) {s j m} (hs : Inv s j) (hp : Law.Calls (!o ·) p m) (hg : Law.Calls (fun x => !o x && !good x) p 0)
    (hm : j + m ≤ a) : (∀ N, n * m ≤ N → (needful o g₀ i s₀ H fin data b).Own o Sum.isLeft p s N) ∧
      ∀ N, b * m ≤ N → (needful o g₀ i s₀ H fin data b).Own o Sum.isRight p s N := by
  induction p generalizing s j m with
  | ret y => exact ⟨fun _ _ => ⟨hf s j hs (by omega), trivial⟩, fun _ _ => ⟨hf s j hs (by omega), trivial⟩⟩
  | draw p k ih =>
    exact ⟨fun N h c hc => (ih c hs (hp c hc) (hg c hc) hm).1 N h, fun N h c hc => (ih c hs (hp c hc) (hg c hc) hm).2 N h⟩
  | ask x k ih =>
    have g0 (r) : Law.Calls (fun x => !o x && !good x) (k r) 0 := by simpa using hg.2 r
    by_cases hx : o x
    · have e (r) : Law.Calls (!o ·) (k r) m := by simpa [hx] using hp.2 r
      exact ⟨fun N h => (if_pos hx).mpr ⟨hf s j hs (by omega), fun r => (ih r hs (e r) (g0 r) hm).1 N h⟩,
        fun N h => (if_pos hx).mpr ⟨hf s j hs (by omega), fun r => (ih r hs (e r) (g0 r) hm).2 N h⟩⟩
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hp.1; simp [hx] at this; omega⟩
      have e (r) : Law.Calls (!o ·) (k r) m := by simpa [hx] using hp.2 r
      have gx : good x := by have := hg.1; simpa [hx] using this
      have t := choose_spec (exists_leafed g₀ b fun g => H g x s)
      refine ⟨fun N hN => (if_neg hx).mpr ?_, fun N hN => (if_neg hx).mpr ?_⟩ <;> simp only [needful, if_neg hx] <;>
        rw [Nat.mul_succ] at hN
      · refine t.1.2 N _ fun g => spends_imp ((hI g x s j hx hs).up.spends _ (X := n * m) (by omega)) ?_
        exact fun r N' v => (ih r.1 v.1 (e r.1) (g0 r.1) (by omega)).1 N' v.2
      · refine t.2 (hr x s j hx gx hs) N _ (by omega) fun g M hM => spends_imp (spends_up_side (hI g x s j hx hs) M) ?_
        exact fun r N' v => (ih r.1 v.1 (e r.1) (g0 r.1) (by omega)).2 N' (by omega)
theorem above_lazily (g₀ : (z : K.Z) → K.V z) {D} {mark : A → Bool} {k : ℕ} {P : C → Prop} {view : C → I → Prog Q R α}
    {S : C → Prog A RA α'} (hD : Whole K.ν D) (hH : ∀ g x s, o x → H g x s = (·, s) <$> fixSide g (K.ans (data s) x))
    (hk : ∀ t x, o x → Law.Plain (Sum.elim mark fun _ => true) (K.ans t x) k)
    (hI : ∀ g x s j, ¬ o x → Inv s j → Bills (H g x s) n fun r => Inv r.2 (j + 1)) (h0 : Inv s₀ 0)
    (hf : ∀ s j, Inv s j → j ≤ a → K.fits (data s)) (hr : ∀ x s j, ¬ o x → good x → Inv s j → Rd b fun g => H g x s)
    (hP : ∀ c, P c → Law.Calls (!o ·) (view c i) a ∧ Law.Calls (fun x => !o x && !good x) (view c i) 0)
    (hS : ∀ c, Same (S c) (.draw D fun g => (fun r => fin r.1 r.2) <$> (view c i).serve (H g) s₀)) :
    Above K o mark k (n * a) (b * a) P view S := by
  refine ⟨needful o g₀ i s₀ H fin data b, fun s x hx => ⟨if_pos hx, hk _ x hx⟩, fun c => ⟨(hS c).trans (needful_same hD hH _), fun h => ?_⟩⟩
  have own := needful_own (g₀ := g₀) (i := i) (s₀ := s₀) (fin := fin) hI hf hr (view c i) h0 (hP c h).1 (hP c h).2 (by omega)
  exact ⟨own.1 _ le_rfl, own.2 _ le_rfl⟩
end Quantum
