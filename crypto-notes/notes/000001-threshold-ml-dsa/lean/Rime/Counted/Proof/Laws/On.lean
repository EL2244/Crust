import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Counted.Proof.Library.Programs.LawPiece
import Rime.Counted.Proof.Library.Programs.LawSplit
open Common Cost Cost.Tight
noncomputable section
namespace Rime.Counted.Laws
open Classical Function Common Rime.Counted.Library.Programs
open Shared.Games Shared.GamesRime
open Common (Layer)
open Quantum (Same)
open scoped ENNReal
variable {I Q α β γ σ I' Q' α' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

def Within (P : Q → Prop) : Prog Q R β → Prop
  | .ret _ => True | .draw l k => ∀ b ∈ l.support, Within P (k b) | .ask x k => P x ∧ ∀ r, Within P (k r)
namespace Within
variable {P P' : Q → Prop} {P₁ : Q' → Prop}
theorem all : ∀ p : Prog Q R β, (∀ x, P x) → Within P p
  | .ret _, _ => trivial | .draw _ k, h => fun b _ => all (k b) h | .ask x k, h => ⟨h x, fun r => all (k r) h⟩
theorem bind {k : β → Prog Q R γ} (u : ∀ a, Within P (k a)) : ∀ {p : Prog Q R β}, Within P p → Within P (p.bind k)
  | .ret a, _ => u a | .draw _ _, h => fun b hb => bind u (h b hb) | .ask _ _, h => ⟨h.1, fun r => bind u (h.2 r)⟩
theorem seq {p : Prog Q R β} {k : β → Prog Q R γ} (h : Within P p) (u : ∀ a, Within P (k a)) : Within P (p >>= k) := bind u h
theorem map (f : β → γ) {p : Prog Q R β} (h : Within P p) : Within P (f <$> p) := bind (k := fun a => .ret (f a)) (fun _ => trivial) h
theorem pure (a : β) : Within P (Pure.pure a : Prog Q R β) := trivial
theorem call {x : Q} (h : P x) : Within P (Common.call (R := R) x) := ⟨h, fun _ => trivial⟩
theorem sample (l : PMF β) : Within P (Common.sample l : Prog Q R β) := fun _ _ => trivial
theorem each : ∀ {n : ℕ} {f : Fin n → Prog Q R β}, (∀ i, Within P (f i)) → Within P (Common.each n f)
  | 0, _, _ => trivial
  | _ + 1, _, h => bind (fun _ => map _ (each fun i => h i.succ)) (h 0)
theorem via {g : (x : Q) → Prog Q' R' (R x)} (u : ∀ x, P x → Within P₁ (g x)) : ∀ {p : Prog Q R β}, Within P p → Within P₁ (p.via g)
  | .ret _, _ => trivial | .draw _ _, h => fun b hb => via u (h b hb) | .ask x _, h => bind (fun r => via u (h.2 r)) (u x h.1)
theorem serve {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (u : ∀ x s, Within P₁ (g x s)) : ∀ (p : Prog Q R β) s, Within P₁ (p.serve g s) := fun p => by
  induction p with
  | ret => exact fun _ => trivial
  | draw l k ih => exact fun s b _ => ih b s
  | ask x k ih => intro s; rw [Prog.serve]; exact bind (fun r : R x × σ => ih r.1 r.2) (u x s)
theorem of_calls {c : Q → Bool} : ∀ {p : Prog Q R β}, Law.Calls c p 0 → Within (c · = false) p
  | .ret _, _ => trivial | .draw _ _, h => fun b hb => of_calls (h b hb)
  | .ask x _, h => ⟨by have := h.1; cases e : c x <;> simp_all, fun r => of_calls (by simpa using h.2 r)⟩
theorem mono (e : ∀ x, P x → P' x) : ∀ {p : Prog Q R β}, Within P p → Within P' p
  | .ret _, _ => trivial | .draw _ _, h => fun b hb => mono e (h b hb) | .ask _ _, h => ⟨e _ h.1, fun r => mono e (h.2 r)⟩
theorem alike {g g' : (x : Q) → Prog Q' R' (R x)} (e : ∀ x, P x → g x = g' x) : ∀ {p : Prog Q R β}, Within P p → Alike (p.via g) (p.via g')
  | .ret _, _ => .refl _ | .draw l _, h => Alike.draw l fun b hb => alike e (h b hb)
  | .ask x _, h => by
    change Alike ((g x).bind _) ((g' x).bind _)
    rw [e x h.1]; exact Alike.bind_right _ fun r => alike e (h.2 r)
end Within
abbrev Side (P : Z → Prop) : Q' ⊕ Z → Prop := Sum.elim (fun _ => True) P
structure Spares (L : Layer I R α I' R' α') (P : L.Z → Prop) : Prop where
  (first : ∀ i, Within (Side P) (L.first i)) (host : ∀ x s, Within (Side P) (L.host x s)) (last : ∀ a s, Within (Side P) (L.last a s))
def whole (L : Layer I R α I' R' α') (A : I → Prog Q R α) (i : I') : Prog (Q' ⊕ L.Z) (Two R' L.V) α' :=
  L.first i >>= fun y => (A y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2
theorem run_eq (L : Layer I R α I' R' α') (A i) : L.run A i = aside L.ν (whole L A i) := rfl
theorem Spares.whole {L : Layer I R α I' R' α'} {P} (h : Spares L P) (A i) : Within (Side P) (Laws.whole L A i) :=
  (h.first i).seq fun _ => (Within.serve h.host _ _).seq fun _ => h.last _ _
theorem whole_split (L : Layer I R α I' R' α') (ν : (z : Z') → PMF (V' z)) (route : (z : L.Z) → Prog Z' V' (L.V z)) (A i) :
    whole (split L ν route) A i = (whole L A i).via (through route) := by
  have e : (split L ν route).host = fun x s => (L.host x s).via (through route) := funext₂ split_host
  have e' : (split L ν route).last = fun x s => (L.last x s).via (through route) := funext₂ split_last
  rw [whole, split_first, e, e']
  refine Eq.symm ((_root_.Cost.via_bind _ _ _).trans (congrArg _ (funext fun y => (_root_.Cost.via_bind _ _ _).trans ?_)))
  rw [Library.Programs.via_serve]; rfl

structure Parts (P : Z → Prop) (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (route : (z : Z) → Prog Z' V' (V z))
    (uses : Z → Z' → Prop) : Prop where
  only : ∀ z, P z → Only (uses z) (route z)
  law : ∀ z, P z → lazy ν' (route z) (fun _ => none) = ν z
  apart : ∀ z z' u, P z → P z' → uses z u → uses z' u → z = z'
variable {P : Z → Prop} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {route : (z : Z) → Prog Z' V' (V z)} {uses : Z → Z' → Prop}
  {h : (x : Q') → σ → PMF (R' x × σ)} {φ : γ × σ → ℝ≥0∞}
theorem mean_parts (H : Parts P ν ν' route uses) (p : Prog (Q' ⊕ Z) (Two R' V) γ) : Within (Side P) p → ∀ (T : Tab V) (T' : Tab V') s,
    (∀ z, P z → (T z = none ∧ ∀ u, uses z u → T' u = none) ∨ ∃ v, T z = some v ∧ ∀ U, Common.Ext T' U → lazyT ν' (route z) U = .pure (v, U)) →
    mean ν h φ p T s = mean ν' h φ (p.via (through route)) T' s := by
  induction p with
  | ret a => exact fun _ T T' s _ => (mean_ret a).trans (mean_ret a).symm
  | draw l k ih => exact fun w T T' s H => (mean_draw ..).trans ((avg_same _ fun b hb => ih b (w b hb) T T' s H).trans (mean_draw ..).symm)
  | ask x k ih =>
    intro w T T' s t
    rcases x with x | z
    · refine Eq.trans ?_ (mean_below (V := V') x fun r => (k r).via (through route)).symm
      rw [mean_below]; exact congrArg _ (funext fun r => ih r.1 (w.2 _) T T' r.2 t)
    have pz : P z := w.1
    refine Eq.trans ?_ (mean_side (fun v => (k v).via (through route)) (route z) T').symm
    rcases t z pz with ⟨a, b⟩ | ⟨v, a, b⟩
    · rw [mean_new a, ← H.law z pz, (H.only z pz).lazy _ T' fun u e => (b u e).symm, lazy_eq_map, avg_map]
      refine avg_same _ fun r hr => ih _ (w.2 _) _ _ s fun y py => ?_
      by_cases c : y = z
      · subst c; exact .inr ⟨r.1, update_self .., fun U e => Common.again (H.only y py).noDraw hr e⟩
      rw [update_of_ne c]
      refine (t y py).imp (fun q => ⟨q.1, fun u e => ?_⟩) fun ⟨v, a, b⟩ => ⟨v, a, fun U e => b U ((grows _ _ r hr).trans e)⟩
      rw [(H.only z pz).off T' r hr u fun e' => c (H.apart _ _ u py pz e e'), q.2 u e]
    · rw [mean_old a, b T' (Ext.refl _), avg_pure]; exact ih _ (w.2 _) T T' s t
theorem mean_fresh (H : Parts P ν ν' route uses) {p : Prog (Q' ⊕ Z) (Two R' V) γ} (w : Within (Side P) p) {T' : Tab V'}
    (e : ∀ z u, P z → uses z u → T' u = none) (s) : mean ν h φ p (fun _ => none) s = mean ν' h φ (p.via (through route)) T' s :=
  mean_parts H p w _ T' s fun z c => .inl ⟨rfl, fun u => e z u c⟩
theorem split_sameOn {L : Layer I R α I' R' α'} {P} {route : (z : L.Z) → Prog Z' V' (L.V z)} {uses} (w : Spares L P)
    (H : Parts P L.ν ν' route uses) (A : I → Prog Q R α) (i : I') : Same (L.run A i) ((split L ν' route).run A i) := by
  rw [run_eq, run_eq, whole_split]
  exact same_of_mean fun σ h φ s => mean_fresh H (w.whole A i) (fun _ _ _ _ => rfl) s
theorem Parts.single {e : Z → Z'} {m : (z : Z) → V' (e z) → V z} (g : ∀ z, P z → route z = m z <$> call (e z))
    (law : ∀ z, P z → (ν' (e z)).map (m z) = ν z) (inj : ∀ z z', P z → P z' → e z = e z' → z = z') :
    Parts P ν ν' route fun z u => u = e z where
  only z c := by rw [g z c]; exact Only.map _ (Only.call rfl)
  law z c := by rw [g z c, lazy_map, lazy_call, law z c]
  apart z z' u a b c d := inj z z' a b (c.symm.trans d)
end Rime.Counted.Laws
