import SeedEngine.Specified.Statement.Cipher
import Common.Tools.Calls
/-! Programs that go on in one way after related answers: general rules. -/
noncomputable section
namespace SeedEngine.Specified
open Finset Function Classical Common
open Keyed (Parts Counter every toKey around fetch)

section General
variable {Q Q' α β σ V : Type} {R : Q → Type} {R' : Q' → Type} {same : (c : Q) → R c → R c → Prop}
  {same' : (c : Q') → R' c → R' c → Prop}

namespace Heeds
theorem bind_leaves {p : Prog Q R α} {f : α → Prog Q R β} {Z : α → Prop} (hp : Heeds same p) (hZ : Common.Leaves Z p)
    (hf : ∀ a, Z a → Heeds same (f a)) : Heeds same (p >>= f) := by
  induction p with
  | ret a => exact hf a hZ
  | draw l k ih => exact fun b => ih b (hp b) (hZ b)
  | ask x k ih => exact ⟨fun r r' e => congrArg (Prog.bind · f) (hp.1 r r' e), fun r => ih r (hp.2 r) (hZ r)⟩

theorem leaves_true (p : Prog Q R α) : Common.Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih

theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Heeds same p) (hf : ∀ a, Heeds same (f a)) : Heeds same (p >>= f) :=
  hp.bind_leaves (leaves_true p) fun a _ => hf a

theorem map {p : Prog Q R α} (f : α → β) (hp : Heeds same p) : Heeds same (f <$> p) := hp.bind fun _ => trivial

/-- A program that makes no call at which the relation is wider than equality. -/
theorem of_calls {o : Q → Bool} (h : ∀ c, o c = false → ∀ r r', same c r r' → r = r') {p : Prog Q R α} (hp : p.Calls o 0) :
    Heeds same p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih =>
    have e : o x = false := by simpa using hp.1
    exact ⟨fun r r' s => congrArg k (h x e r r' s), fun r => ih r (by simpa using hp.2 r)⟩

/-- If related answers are equal, each program meets the condition. -/
theorem of_eq (h : ∀ c r r', same c r r' → r = r') (p : Prog Q R α) : Heeds same p :=
  of_calls (o := fun _ => false) (fun c _ => h c) (Prog.Calls.none p 0)

theorem via {bad : Q → Bool} {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ c, bad c = false → Heeds same' (g c)) {p : Prog Q R α}
    (hp : p.Calls bad 0) : Heeds same' (p.via g) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact (hg x (by simpa using hp.1)).bind fun r => ih r (by simpa using hp.2 r)
end Heeds

/-- A first part whose results are related if the answers to its calls are. -/
def Guards (same : (c : Q) → R c → R c → Prop) (Rel : V → V → Prop) (Z : V → Prop) (q : Prog Q R V) : Prop :=
  ∀ (β : Type) (f : V → Prog Q R β), (∀ v v', Rel v v' → f v = f v') → (∀ v, Z v → Heeds same (f v)) → Heeds same (q >>= f)

namespace Guards
variable {Rel : V → V → Prop} {Z : V → Prop}

theorem of_heeds {q : Prog Q R V} (h : Heeds same q) (hZ : Common.Leaves Z q) : Guards same Rel Z q :=
  fun _ _ _ hf => h.bind_leaves hZ hf

theorem ask (c : Q) (e : R c → V) (h : ∀ r r', same c r r' → Rel (e r) (e r')) (hZ : ∀ r, Z (e r)) :
    Guards same Rel Z (.ask c fun r => .ret (e r)) :=
  fun _ _ h₁ h₂ => ⟨fun r r' s => h₁ _ _ (h r r' s), fun r => h₂ _ (hZ r)⟩

theorem assoc {W : Type} {q : Prog Q R V} (hq : Guards same Rel Z q) (g : V → Prog Q R W) (f : W → Prog Q R β)
    (h₁ : ∀ v v', Rel v v' → g v >>= f = g v' >>= f) (h₂ : ∀ v, Z v → Heeds same (g v >>= f)) : Heeds same ((q >>= g) >>= f) := by
  rw [bind_assoc]; exact hq _ _ h₁ h₂
end Guards

theorem via_map_bind {W : Type} (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R V) (g : V → W) (f : W → Prog Q' R' β) :
    (g <$> p).via h >>= f = p.via h >>= fun v => f (g v) := by rw [via_map, bind_map_left]

theorem Heeds.serve_inv {J : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ c s, J s → Guards same' (fun r r' => same c r.1 r'.1 ∧ r.2 = r'.2) (fun r => J r.2) (h c s))
    {p : Prog Q R α} (hp : Heeds same p) {s : σ} (hs : J s) : Heeds same' (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b) hs
  | ask x k ih =>
    exact hh x s hs _ (fun r => (k r.1).serve h r.2) (fun r r' e => by rw [hp.1 _ _ e.1, e.2]) fun r j => ih r.1 (hp.2 _) j

theorem Heeds.serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ c s, Guards same' (fun r r' => same c r.1 r'.1 ∧ r.2 = r'.2) (fun _ => True) (h c s))
    {p : Prog Q R α} (hp : Heeds same p) (s : σ) : Heeds same' (p.serve h s) :=
  Heeds.serve_inv (J := fun _ => True) (fun c s _ => hh c s) hp trivial
end General

section Layers
variable {O L α : Type} {RO : O → Type} {Y : L → Type}

/-- A relation on the answers for labels, as one on calls. -/
def onLabels (rel : (l : L) → Y l → Y l → Prop) : (c : O ⊕ L) → Two RO Y c → Two RO Y c → Prop
  | .inr l, v, v' => rel l v v'
  | .inl _, _, _ => False

/-- A relation on the answers of the first family. -/
def onLeft (same : (c : O) → RO c → RO c → Prop) : (c : O ⊕ L) → Two RO Y c → Two RO Y c → Prop
  | .inl c, v, v' => same c v v'
  | .inr _, _, _ => False

theorem Heeds.aside {same : (c : O) → RO c → RO c → Prop} (ν : (l : L) → PMF (Y l)) {p : Prog (O ⊕ L) (Two RO Y) α}
    (hp : Heeds (onLeft same) p) : Heeds same (aside ν p) := by
  refine Heeds.map _ (Heeds.serve (fun c t => ?_) hp _)
  rcases c with y | l
  · exact Guards.ask y (fun r => (r, t)) (fun _ _ e => ⟨e, rfl⟩) fun _ => trivial
  · refine Guards.of_heeds ?_ (Heeds.leaves_true _)
    simp only [keeps]
    split
    exacts [trivial, fun _ => trivial]

variable {rel : (l : L) → Y l → Y l → Prop} {D : Prog (O ⊕ L) (Two RO Y) α}

theorem Heeds.noted (hD : Heeds (onLabels rel) D) : Heeds (onLabels rel) (noted D) := by
  refine Heeds.map _ (Heeds.serve (fun c t => ?_) hD _)
  rcases c with y | l
  · refine Guards.of_heeds ?_ (Heeds.leaves_true _)
    simp only [noting]
    split
    exacts [trivial, ⟨fun _ _ => False.elim, fun _ => trivial⟩]
  · exact Guards.ask (R := Two RO Y) (.inr l) (fun r => (r, t)) (fun _ _ e => ⟨e, rfl⟩) fun _ => trivial

theorem Heeds.toKey {N K : Type} [Fintype K] [Nonempty K] [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] [Fintype N]
    (F : K → (l : L) → Y l) (key : L → N) (T S : Finset N) (a : N) {D : Prog (O ⊕ L) (Two RO Y) Prop}
    (hD : Heeds (onLabels rel) D) : Heeds (onLabels rel) (toKey F key T S a D) := by
  refine fun k => Heeds.map _ (Heeds.serve (fun c t => ?_) hD _)
  rcases c with y | l
  · exact Guards.of_heeds ⟨fun _ _ => False.elim, fun _ => trivial⟩ (Heeds.leaves_true _)
  · simp only [around]
    split_ifs
    · exact Guards.ask (R := Two RO Y) (.inr l) (fun r => (r, t)) (fun _ _ e => ⟨e, rfl⟩) fun _ => trivial
    · refine Guards.of_heeds ?_ (Heeds.leaves_true _)
      unfold fetch
      split
      exacts [trivial, fun _ => trivial]
    · exact Guards.of_heeds trivial trivial

theorem guards_every (refl : ∀ l v, rel l v v) (n : ℕ) (b : Fin n → L) :
    Guards (onLabels (RO := RO) rel) (fun v v' => ∀ i, rel (b i) (v i) (v' i)) (fun _ => True)
      (every n fun i => call (R := Two RO Y) (.inr (b i))) := by
  induction n with
  | zero => exact fun _ _ _ h => h _ trivial
  | succ n ih =>
    intro β f h₁ h₂
    simp only [every, bind_assoc, pure_bind]
    refine ⟨fun r r' e => congrArg _ (funext fun v => h₁ _ _ (Fin.cases e fun i => refl _ _)), fun r => ?_⟩
    exact ih (fun i => b i.succ) β _ (fun v v' e => h₁ _ _ (Fin.cases (refl _ _) e)) fun v _ => h₂ _ trivial

/-- From labels to their parts. -/
theorem Heeds.asking (π : Parts L Y) {rel' : (b : π.B) → π.Z b → π.Z b → Prop} (refl : ∀ b v, rel' b v v)
    (hD : Heeds (onLabels fun l a a' => ∀ i, rel' (π.part l i) ((π.join l).symm a i) ((π.join l).symm a' i)) D) :
    Heeds (onLabels rel') (D.via π.asking) := by
  induction D with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hD b)
  | ask x k ih =>
    rcases x with y | l
    · exact ⟨fun _ _ => False.elim, fun r => ih r (hD.2 r)⟩
    · show Heeds _ ((π.join l <$> every _ _) >>= fun r => (k r).via π.asking)
      rw [bind_map_left]
      exact guards_every refl _ _ _ _ (fun v v' e => by rw [hD.1 (π.join l v) (π.join l v') (by simpa [onLabels] using e)])
        fun v _ => ih _ (hD.2 _)

variable {Blk : Type} {long : L → Prop} {C : Counter {l // long l} (fun l => Y l) Blk} (N : Probes C)

theorem Probes.agree_refl (l : L) (v : Y l) : N.Agree l v v := by
  unfold Probes.Agree
  split_ifs
  exacts [fun _ _ => rfl, rfl]

theorem Probes.unseen_eq : N.Unseen (RO := RO) = onLabels N.Agree := by
  funext c; cases c <;> rfl

/-- Under a label whose rule asks for all blocks, streams that agree are equal. -/
theorem Probes.eq_of_agree {l : L} (all : ∀ h : long l, ∀ t, (N.probe ⟨l, h⟩).asked t = univ) {v v' : Y l} (e : N.Agree l v v') :
    v = v' := by
  unfold Probes.Agree at e
  split_ifs at e with h
  · exact (C.join ⟨l, h⟩).symm.injective (funext fun i => (e i (all h _ ▸ mem_univ i)).symm)
  · exact e
end Layers

end SeedEngine.Specified
