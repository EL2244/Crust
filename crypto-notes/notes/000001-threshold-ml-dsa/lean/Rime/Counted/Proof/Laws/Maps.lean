import Rime.Counted.Proof.Laws.On
import Rime.Counted.Proof.Library.TightSwap
open Cost
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Rime.Counted.Laws
open Classical Function Common Rime.Counted.Library.Programs
open Shared.Games Shared.GamesRime
open Common (Layer)
open Quantum (Same)
variable {I Q α β γ σ I' Q' α' I'' Q'' α'' Z Z' Z'' Z₁ Z₂ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {V' : Z' → Type}
  {V'' : Z'' → Type} {V₁ : Z₁ → Type} {V₂ : Z₂ → Type}

theorem map_eq (f : β → γ) (p : Prog Q R β) : f <$> p = p.bind fun a => .ret (f a) := rfl
theorem seq_eq (p : Prog Q R β) (k : β → Prog Q R γ) : p >>= k = p.bind k := rfl
theorem via_self (p : Prog Q R β) : p.via call = p := by
  induction p with
  | ret => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem via_map (g : (x : Q) → Prog Q' R' (R x)) (f : β → γ) (p : Prog Q R β) : (f <$> p).via g = f <$> p.via g := _root_.Cost.via_bind _ _ _
theorem call_via (g : (x : Q) → Prog Q' R' (R x)) (x : Q) : (call x).via g = g x := Sim.bind_ret _
theorem through_call (p : Prog (Q' ⊕ Z) (Two R' V) β) : p.via (through call) = p :=
  (congrArg (p.via ·) (show through call = call from funext fun | .inl _ => rfl | .inr _ => rfl)).trans (via_self p)
theorem through_through (g : (z : Z) → Prog Z' V' (V z)) (g' : (z : Z') → Prog Z'' V'' (V' z)) (p : Prog (Q' ⊕ Z) (Two R' V) β) :
    (p.via (through g)).via (through g') = p.via (through fun z => (g z).via g') := by
  rw [_root_.Cost.via_via]
  refine congrArg (p.via ·) (funext fun | .inl _ => rfl | .inr z => ?_)
  simp only [through, _root_.Cost.via_via]
  exact congrArg ((g z).via ·) (funext fun y => call_via _ _)
theorem right_eq (p : Prog (Q' ⊕ Z) (Two R' V) β) : right (V₀ := V₁) p = p.via (through fun z => call (R := Two V₁ V) (.inr z)) := by
  induction p with
  | ret => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => cases x <;> exact congrArg (Prog.ask _) (funext ih)
def both (g : (z : Z) → Prog Z' V' (V z)) (g' : (z : Z₁) → Prog Z₂ V₂ (V₁ z)) : (z : Z ⊕ Z₁) → Prog (Z' ⊕ Z₂) (Two V' V₂) (Two V V₁ z)
  | .inl z => (g z).via fun y => call (R := Two V' V₂) (.inl y) | .inr z => (g' z).via fun y => call (R := Two V' V₂) (.inr y)
theorem right_both (g : (z : Z) → Prog Z' V' (V z)) (g' : (z : Z₁) → Prog Z₂ V₂ (V₁ z)) (p : Prog (Q' ⊕ Z₁) (Two R' V₁) β) :
    right (V₀ := V') (p.via (through g')) = (right p).via (through (both g g')) := by
  rw [right_eq, right_eq, through_through, through_through]
  exact congrArg (fun r => p.via (through r)) (funext fun z => (call_via (both g g') (.inr z)).symm)

structure Maps (L L' : Layer I R α I' R' α') (m : L.σ → L'.σ) (g : (z : L.Z) → Prog L'.Z L'.V (L.V z)) : Prop where
  first : ∀ i, L'.first i = (fun y => (y.1, m y.2)) <$> (L.first i).via (through g)
  host : ∀ x s, L'.host x (m s) = (fun y => (y.1, m y.2)) <$> (L.host x s).via (through g)
  last : ∀ a s, L'.last a (m s) = (L.last a s).via (through g)
namespace Maps
variable {L L' L'' : Layer I R α I' R' α'} {m : L.σ → L'.σ} {g : (z : L.Z) → Prog L'.Z L'.V (L.V z)}
theorem serve (h : Maps L L' m g) (p : Prog Q R β) : ∀ s, p.serve L'.host (m s) = (fun y => (y.1, m y.2)) <$> (p.serve L.host s).via (through g) := by
  induction p with
  | ret => exact fun _ => rfl
  | draw l k ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    intro s
    rw [Prog.serve, Prog.serve, h.host, _root_.Cost.via_bind]
    simp only [map_eq, bind_bind, Prog.bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem whole (h : Maps L L' m g) (A i) : Laws.whole L' A i = (Laws.whole L A i).via (through g) := by
  simp only [Laws.whole, h.first, seq_eq, map_eq, _root_.Cost.via_bind, bind_bind, Prog.bind, h.serve, h.last]
theorem same {P uses} (h : Maps L L' m g) (w : Spares L P) (H : Parts P L.ν L'.ν g uses) (A i) : Same (L.run A i) (L'.run A i) := by
  rw [run_eq, run_eq, h.whole]
  exact same_of_mean fun σ h φ s => mean_fresh H (w.whole A i) (fun _ _ _ _ => rfl) s
theorem pair_id (p : Prog Q R (β × γ)) : p = (fun y => (y.1, id y.2)) <$> p := (Sim.bind_ret p).symm
theorem refl (L : Layer I R α I' R' α') : Maps L L id call :=
  ⟨fun _ => by rw [through_call]; exact pair_id _, fun _ _ => by rw [through_call]; exact pair_id _, fun _ _ => (through_call _).symm⟩
theorem split (L : Layer I R α I' R' α') (ν : (z : Z') → PMF (V' z)) (g) : Maps L (Library.Programs.split L ν g) id g :=
  ⟨fun _ => (split_first _).trans (pair_id _), fun _ _ => (split_host _ _).trans (pair_id _), split_last⟩
theorem trans {m' : L'.σ → L''.σ} {g'} (h : Maps L L' m g) (h' : Maps L' L'' m' g') : Maps L L'' (m' ∘ m) fun z => (g z).via g' where
  first i := by simp only [h'.first, h.first, via_map, through_through, map_eq, bind_bind, Prog.bind, _root_.Cost.via_bind, Prog.via, _root_.Function.comp]
  host x s := by simp only [_root_.Function.comp, h'.host, h.host, via_map, through_through, map_eq, bind_bind, Prog.bind, _root_.Cost.via_bind, Prog.via]
  last a s := by simp only [_root_.Function.comp, h'.last, h.last, through_through]
theorem limited (h : Maps L L' m g) (o N d) : Maps (_root_.Cost.limited L o N d) (_root_.Cost.limited L' o N d) (Prod.map id m) g where
  first i := by simp only [h.first, map_eq, bind_bind, Prog.bind, _root_.Cost.via_bind, Prog.via, Prod.map, id]
  host x s := by
    dsimp only [Prod.map, id]
    split_ifs
    · simp only [h.host, map_eq, bind_bind, Prog.bind, _root_.Cost.via_bind, Prog.via]
    · simp only [h.host, map_eq, bind_bind, Prog.bind, _root_.Cost.via_bind, Prog.via]
    · rfl
  last a s := h.last a s.2
variable {M M' : Layer I' R' α' I'' R'' α''} {n : M.σ → M'.σ} {g' : (z : M.Z) → Prog M'.Z M'.V (M.V z)}
theorem side (t : M'.σ) (p : Prog Z V β) : (p.via fun y => call (R := Two R' V) (.inr y)).serve (M'.inner V) t =
    (·, t) <$> p.via fun y => call (R := Two R'' (Two V M'.V)) (.inr (.inl y)) := by
  induction p with
  | ret => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask _) (funext ih)
theorem inner (h : Maps M M' n g') (g : (z : Z) → Prog Z' V' (V z)) (p : Prog (Q' ⊕ Z) (Two R' V) β) : ∀ t,
    (p.via (through g)).serve (M'.inner V') (n t) = (fun y => (y.1, n y.2)) <$> (p.serve (M.inner V) t).via (through (both g g')) := by
  induction p with
  | ret => exact fun _ => rfl
  | draw l k ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    intro t
    rcases x with x | z
    · change (right (M'.host x (n t))).bind _ = _ <$> Prog.via _ ((right (M.host x t)).bind _)
      rw [h.host, ← via_map, right_both g, _root_.Cost.via_bind, right_eq, right_eq, via_map, via_map]
      simp only [map_eq, bind_bind, Prog.bind]
      exact congrArg _ (funext fun r => ih r.1 r.2)
    · change (Prog.bind ((g z).via _) _).serve _ _ = _ <$> Prog.bind (((g z).via _).via _) _
      rw [Tight.serve_bind, side, _root_.Cost.via_via]
      simp only [map_eq, bind_bind, Prog.bind]
      exact congrArg _ (funext fun r => ih r t)
theorem comp (h : Maps L L' m g) (h' : Maps M M' n g') : Maps (L.comp M) (L'.comp M') (Prod.map m n) (both g g') where
  first i := by
    have : (right (V₀ := L'.V) (M'.first i)).bind (fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (L'.first y.1).serve (M'.inner L'.V) y.2) =
        (fun y : I × L.σ × M.σ => (y.1, m y.2.1, n y.2.2)) <$> Prog.via (through (both g g'))
          ((right (M.first i)).bind fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (L.first y.1).serve (M.inner L.V) y.2) := by
      rw [h'.first, ← via_map, right_both g, _root_.Cost.via_bind, right_eq, right_eq, via_map, via_map]
      simp only [map_eq, bind_bind, Prog.bind, h.first, Tight.serve_bind, h'.inner, _root_.Cost.via_bind, Prog.serve, Prog.via]
    exact this
  host x s := by
    have : (fun r => (r.1.1, r.1.2, r.2)) <$> (L'.host x (m s.1)).serve (M'.inner L'.V) (n s.2) =
        (fun y : R x × L.σ × M.σ => (y.1, m y.2.1, n y.2.2)) <$> Prog.via (through (both g g'))
          ((fun r => (r.1.1, r.1.2, r.2)) <$> (L.host x s.1).serve (M.inner L.V) s.2) := by
      simp only [map_eq, bind_bind, Prog.bind, h.host, Tight.serve_bind, h'.inner, _root_.Cost.via_bind, Prog.serve, Prog.via]
    exact this
  last a s := by
    have : ((L'.last a (m s.1)).serve (M'.inner L'.V) (n s.2)).bind (fun r => right (M'.last r.1 r.2)) =
        Prog.via (through (both g g')) (((L.last a s.1).serve (M.inner L.V) s.2).bind fun r => right (M.last r.1 r.2)) := by
      simp only [map_eq, bind_bind, Prog.bind, h.last, h'.inner, _root_.Cost.via_bind, h'.last, right_both g]
    exact this
end Maps
end Rime.Counted.Laws
