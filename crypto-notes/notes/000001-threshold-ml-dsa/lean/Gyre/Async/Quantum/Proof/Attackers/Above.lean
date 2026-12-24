import Gyre.Async.Quantum.Proof.Attackers.Code
import Quantum.Proof.BuiltTableWhole
noncomputable section
namespace Quantum
open Classical Function Common
variable {I Q A Z Z₁ α α' σ : Type} {C : Type*} {R : Q → Type} {RA : A → Type} {V : Z → Type} {V₁ : Z₁ → Type}

def Whole (ν : (z : Z) → PMF (V z)) (D : PMF ((z : Z) → V z)) : Prop :=
  ∀ (G α : Type) (RG : G → Type) (p : Prog (G ⊕ Z) (Two RG V) α), Same (.draw D fun g => fixSide g p) (aside ν p)
theorem whole_unif (Z Y : Type) [Fintype Z] [Fintype Y] [Nonempty Y] {j : Fintype (Z → Y)} {k : Nonempty (Z → Y)} :
    Whole (V := fun _ : Z => Y) (fun _ => unif Y) (@unif (Z → Y) j k) := fun _ _ _ p => by
  convert same_whole (i := inferInstance) (V := fun _ : Z => Y) p
def pair (f : (z : Z₁) → V₁ z) (g : (z : Z) → V z) : (z : Z₁ ⊕ Z) → Two V₁ V z | .inl z => f z | .inr z => g z
theorem fixSide_pair {G : Type} {RG : G → Type} (f : (z : Z₁) → V₁ z) (g : (z : Z) → V z)
    (p : Prog (G ⊕ (Z₁ ⊕ Z)) (Two RG (Two V₁ V)) α) : fixSide g (fixSide f (thru toInner p)) = fixSide (pair f g) p := by
  induction p with
  | ret y => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask c k ih =>
    rcases c with y | z | z
    exacts [congrArg (Prog.ask y) (funext ih), ih _, ih _]
theorem Whole.pair {ν₁ : (z : Z₁) → PMF (V₁ z)} {ν : (z : Z) → PMF (V z)} {D₁ D} (u : Whole ν₁ D₁) (v : Whole ν D) :
    Whole (both ν₁ ν) (D₁.bind fun f => D.map (Quantum.pair f)) := fun G α RG p => by
  refine .trans ?_ (same_of_alike (aside_inner ν₁ ν p))
  refine .trans ?_ ((u _ _ _ (thru toInner p)).aside ν)
  refine .trans (same_of_alike (.split _ _ _)) (.draw _ fun f _ => ?_)
  refine .trans (same_of_alike (Alike.map D (Quantum.pair f) fun g _ => .refl _).symm) ?_
  simp only [← fixSide_pair]
  exact v _ _ _ _

variable {K : Keeps R RA} (o : Q → Bool) [Fintype K.Z] (g₀ : (z : K.Z) → K.V z) (i : I) (s₀ : σ)
  (H : ((z : K.Z) → K.V z) → (x : Q) → σ → Prog A RA (R x × σ)) (fin : α → σ → α') (data : σ → K.T)
def reader : Wrap K I α α' where
  σ := ((z : K.Z) → K.V z) × σ
  first := (fun g => (i, g, s₀)) <$> readOn (fun z => call (R := Two RA K.V) (.inr z)) Finset.univ.toList g₀
  host x s := if o x then (·, s) <$> K.ans (data s.2) x else up ((fun r => (r.1, s.1, r.2)) <$> H s.1 x s.2)
  last a s := .ret (fin a s.2)
  data s := data s.2
variable {o g₀ i s₀ H fin data}
theorem reader_fix (hH : ∀ g x s, o x → H g x s = (·, s) <$> fixSide g (K.ans (data s) x)) (g) (p : Prog Q R α) (s : σ) :
    fixSide g (p.serve (reader o g₀ i s₀ H fin data).host (g, s)) = (fun r => (r.1, g, r.2)) <$> p.serve (H g) s := by
  induction p generalizing s with
  | ret y => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s)
  | ask x k ih =>
    have e : fixSide g ((reader o g₀ i s₀ H fin data).host x (g, s)) = (fun r => (r.1, g, r.2)) <$> H g x s := by
      by_cases hx : o x
      · simp only [reader, if_pos hx, fixSide_map, hH g x s hx, Functor.map_map]
      · simp only [reader, if_neg hx, fixSide_up]
    refine (fixSide_bind g _ _).trans ((congrArg (Prog.bind · _) e).trans ?_)
    refine (bind_map_left (m := Prog A RA) _ _ _).trans (.trans ?_ (_root_.map_bind (m := Prog A RA) _ _ _).symm)
    exact bind_congr fun r => ih r.1 r.2
theorem reader_same {D} (hD : Whole K.ν D) (hH : ∀ g x s, o x → H g x s = (·, s) <$> fixSide g (K.ans (data s) x))
    (p : I → Prog Q R α) : Same (.draw D fun g => (fun r => fin r.1 r.2) <$> (p i).serve (H g) s₀)
      ((reader o g₀ i s₀ H fin data).run p) := by
  refine .trans (.of_eq (congrArg _ (funext fun g => ?_))) (hD _ _ _ _)
  have r : fixSide g (readOn (fun z => call (R := Two RA K.V) (.inr z)) Finset.univ.toList g₀) = .ret g := by
    have := thru_readOn (fix := fixAll (RG := RA) (V := fun _ : Empty => Unit) g) (g := g)
      (tr := fun z => call (R := Two RA K.V) (.inr z)) (fun _ => rfl) Finset.univ.toList g₀
      fun z => .inl (by simp)
    rw [thru_fixAll] at this
    exact (fixSide_up _ _).symm.trans (congrArg (fixSide fun _ => ()) this)
  have f : fixSide g (reader o g₀ i s₀ H fin data).first = .ret (i, g, s₀) := by
    simp only [reader, fixSide_map, r]; rfl
  refine .symm ((fixSide_bind g _ _).trans ((congrArg (Prog.bind · _) f).trans ((fixSide_bind g _ _).trans ?_)))
  exact (congrArg (Prog.bind · _) (reader_fix hH g (p i) s₀)).trans (bind_map_left (m := Prog A RA) _ _ _)
theorem spends_up_side {Z : Type} {V : Z → Type} {β : Type} {p : Prog A RA β} {n : ℕ} {P : β → Prop} (u : Bills p n P) (m : ℕ) :
    Law.Spends Sum.isRight (up p : Prog (A ⊕ Z) (Two RA V) β) m fun b m' => P b ∧ m' = m := by
  induction p generalizing n with
  | ret a => exact ⟨u, rfl⟩
  | draw q k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih => exact ⟨Nat.zero_le _, fun r => ih r (u.2 r)⟩
variable {Inv : σ → ℕ → Prop} {n a : ℕ}
theorem reader_own (hI : ∀ g x s j, ¬ o x → Inv s j → Bills (H g x s) n fun r => Inv r.2 (j + 1))
    (hf : ∀ s j, Inv s j → j ≤ a → K.fits (data s)) (g) (p : Prog Q R α) {s j m} (hs : Inv s j) (hp : Law.Calls (!o ·) p m)
    (hm : j + m ≤ a) : (∀ N, n * m ≤ N → (reader o g₀ i s₀ H fin data).Own o Sum.isLeft p (g, s) N) ∧
      ∀ N, (reader o g₀ i s₀ H fin data).Own o Sum.isRight p (g, s) N := by
  induction p generalizing s j m with
  | ret y => exact ⟨fun _ _ => ⟨hf s j hs (by omega), trivial⟩, fun _ => ⟨hf s j hs (by omega), trivial⟩⟩
  | draw p k ih => exact ⟨fun N h b hb => (ih b hs (hp b hb) hm).1 N h, fun N b hb => (ih b hs (hp b hb) hm).2 N⟩
  | ask x k ih =>
    by_cases hx : o x
    · have e (r) : Law.Calls (!o ·) (k r) m := by simpa [hx] using hp.2 r
      exact ⟨fun N h => (if_pos hx).mpr ⟨hf s j hs (by omega), fun r => (ih r hs (e r) hm).1 N h⟩,
        fun N => (if_pos hx).mpr ⟨hf s j hs (by omega), fun r => (ih r hs (e r) hm).2 N⟩⟩
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hp.1; simp [hx] at this; omega⟩
      have e (r) : Law.Calls (!o ·) (k r) m := by simpa [hx] using hp.2 r
      have h := hI g x s j hx hs
      have q : Bills ((fun r => (r.1, g, r.2)) <$> H g x s) n fun r => r.2.1 = g ∧ Inv r.2.2 (j + 1) :=
        Bills.map.2 (h.mono le_rfl fun _ v => ⟨rfl, v⟩)
      refine ⟨fun N hN => (if_neg hx).mpr ?_, fun N => (if_neg hx).mpr ?_⟩ <;> simp only [reader, if_neg hx]
      · refine spends_imp (q.up.spends _ (X := n * m) (by rw [Nat.mul_succ] at hN; omega)) ?_
        rintro ⟨r, g', s'⟩ N' ⟨⟨rfl, v⟩, w⟩
        exact (ih r v (e r) (by omega)).1 N' w
      · refine spends_imp (spends_up_side q N) ?_
        rintro ⟨r, g', s'⟩ N' ⟨⟨rfl, v⟩, -⟩
        exact (ih r v (e r) (by omega)).2 N'
omit [Fintype K.Z] in
theorem calls_readOn_left (l : List K.Z) (g : (z : K.Z) → K.V z) :
    Law.Spends Sum.isLeft (readOn (fun z => call (R := Two RA K.V) (.inr z)) l g) n fun _ m => m = n := by
  induction l generalizing g with
  | nil => rfl
  | cons z l ih => exact ⟨Nat.zero_le _, fun r => ih _⟩
theorem above_whole {D} {mark : A → Bool} {k : ℕ} {P : C → Prop} {view : C → I → Prog Q R α} {S : C → Prog A RA α'}
    (hD : Whole K.ν D) (hH : ∀ g x s, o x → H g x s = (·, s) <$> fixSide g (K.ans (data s) x))
    (hk : ∀ t x, o x → Law.Plain (Sum.elim mark fun _ => true) (K.ans t x) k)
    (hI : ∀ g x s j, ¬ o x → Inv s j → Bills (H g x s) n fun r => Inv r.2 (j + 1)) (h0 : Inv s₀ 0)
    (hf : ∀ s j, Inv s j → j ≤ a → K.fits (data s)) (hP : ∀ c, P c → Law.Calls (!o ·) (view c i) a)
    (hS : ∀ c, Same (S c) (.draw D fun g => (fun r => fin r.1 r.2) <$> (view c i).serve (H g) s₀)) :
    Above K o mark k (n * a) (Nat.card K.Z) P view S := by
  obtain ⟨g₀, -⟩ := D.support_nonempty
  refine ⟨reader o g₀ i s₀ H fin data, fun s x hx => ⟨if_pos hx, hk _ x hx⟩, fun c => ⟨(hS c).trans (reader_same hD hH _), fun h => ?_⟩⟩
  have own (g) := reader_own (g₀ := g₀) (i := i) (s₀ := s₀) (fin := fin) hI hf g (view c i) h0 (hP c h) (by omega)
  refine ⟨spends_map'.2 (spends_imp (calls_readOn_left _ _) fun g m e => (own g).1 m e.ge), spends_map'.2 ?_⟩
  refine spends_imp (spends_of_calls' ?_) fun g m _ => (own g).2 m
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.length_toList]
  exact calls_readOn (fun z => calls_call _) _ _
end Quantum
