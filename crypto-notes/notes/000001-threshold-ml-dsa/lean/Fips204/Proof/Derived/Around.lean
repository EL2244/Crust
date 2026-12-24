import Fips204.Statement.DerivedQuantum
import Common.Tools.Calls
/-! # A quantum program around an adversary: its shadow and its counts -/
noncomputable section
namespace Fips204.Derived
open Common Quantum
variable {I I' Q Q' α α' β : Type} {A : Q → Type} {A' : Q' → Type} {S : Regs} {o : Q → Bool} {o' : Q' → Bool} {c : ℕ}
  (g : (x : Q) → Prog Q' A' (A x)) (out : α → α')

theorem shadow_after (p : Prog Q A β) (k : β → Tree S Q A α) (ψ) :
    (after p k).shadow ψ = p >>= fun x => (k x).shadow ψ := by
  induction p with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
theorem fst_serve (p : Prog Q A β) : Prod.fst <$> p.serve (fun x (u : Unit) => (·, u) <$> g x) () = p.via g := by
  rw [serve_still, Functor.map_map]; exact id_map _
theorem shadow_serve (t : Tree S Q A α) (ψ) :
    (t.serve (fun x (u : Unit) => (·, u) <$> g x) (fun a _ => .ret (out a)) ()).shadow ψ = out <$> (t.shadow ψ).via g := by
  induction t generalizing ψ with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun x => ih x ψ)
  | act m op k ih => exact congrArg (Prog.draw _) (funext fun x => ih x _)
  | ask x k ih =>
    rw [Tree.serve, shadow_after, bind_map_left]
    show _ = out <$> (g x >>= fun r => ((k r).shadow ψ).via g)
    rw [map_bind]
    exact congrArg _ (funext fun r => ih r ψ)
  | layer l f k ih =>
    simp only [Tree.serve, Tree.shadow, fst_serve, via_bind, map_bind, ih, Quantum.every, via_map, via_each]
theorem shadow_around (𝒜 : Attacker I Q A α) (inp : I' → I) :
    (around 𝒜 inp g out).shadow = fun i => out <$> (𝒜.shadow (inp i)).via g := funext fun _ => shadow_serve g out _ _

variable {g}
theorem plain_mono {p : Prog Q A β} {a a' : ℕ} (h : Law.Plain o p a) (le : a ≤ a') : Law.Plain o p a' := by
  induction p generalizing a a' with
  | ret _ => trivial
  | draw => exact h
  | ask x f ih => exact ⟨h.1, h.2.1.trans_le le, fun r => ih r (h.2.2 r) (by omega)⟩
theorem plain_bind {γ : Type} {p : Prog Q A β} {f : β → Prog Q A γ} {a a' : ℕ} (h : Law.Plain o p a)
    (h' : ∀ x, Law.Plain o (f x) a') : Law.Plain o (p >>= f) (a + a') := by
  induction p generalizing a with
  | ret x => exact plain_mono (h' x) (by omega)
  | draw => exact h
  | ask x k ih => exact ⟨h.1, by have := h.2.1; omega, fun r => plain_mono (ih r (h.2.2 r)) (by have := h.2.1; omega)⟩
theorem caps_mono {ok} {t : Tree S Q A α} {q d h h' : ℕ} (u : t.Caps o ok q d h) (le : h ≤ h') : t.Caps o ok q d h' := by
  induction t generalizing q d h h' with
  | ret _ => trivial
  | draw l k ih => exact fun x hx => ih x (u x hx) le
  | ask x k ih => exact ⟨u.1.trans le, fun r => ih r (u.2 r) (by omega)⟩
  | act m op k ih => exact ⟨u.1, fun i => ih i (u.2 i) le⟩
  | layer l f k ih => exact ⟨u.1, u.2.1, u.2.2.1, ih u.2.2.2 le⟩
theorem caps_after {ok} {p : Prog Q A β} {k : β → Tree S Q A α} {q d a h : ℕ} (hp : p.Calls o a)
    (u : ∀ x, (k x).Caps o ok q d h) : (after p k).Caps o ok q d (a + h) := by
  induction p generalizing a with
  | ret x => exact caps_mono (u x) (by omega)
  | draw l f ih => exact fun x _ => ih x (hp x)
  | ask x f ih => exact ⟨hp.1.trans (by omega), fun r => caps_mono (ih r (hp.2 r)) (by have := hp.1; omega)⟩
variable (plain : ∀ x, o x → Law.Plain o' (g x) c) (calls : ∀ x, (g x).Calls o' (c * (o x).toNat))
include plain in
theorem plain_via {p : Prog Q A β} (h : Law.Plain o p 1) : Law.Plain o' (p.via g) c := by
  cases p with
  | ret _ => trivial
  | draw => exact h
  | ask x k =>
    refine plain_bind (a' := 0) (plain x h.1) fun r => ?_
    have := h.2.2 r
    generalize k r = p at this
    cases p with
    | ret _ => trivial
    | draw => exact this
    | ask => exact absurd this.2.1 (by omega)
include plain calls
theorem caps_serve {t : Tree S Q A α} {q d h : ℕ} (u : t.Caps o (Law.Plain o · 1) q d h) :
    (t.serve (fun x (u : Unit) => (·, u) <$> g x) (fun a _ => .ret (out a)) ()).Caps o' (Law.Plain o' · c) q d (c * h) := by
  induction t generalizing q d h with
  | ret _ => trivial
  | draw l k ih => exact fun x hx => ih x (u x hx)
  | act m op k ih => exact ⟨u.1, fun i => ih i (u.2 i)⟩
  | ask x k ih =>
    refine caps_mono (caps_after (calls x).map fun r => ih r.1 (u.2 r.1)) ?_
    rw [← Nat.mul_add, Nat.add_sub_cancel' u.1]
  | layer l f k ih => exact ⟨fun x => by dsimp only; rw [fst_serve]; exact plain_via plain (u.1 x), u.2.1, u.2.2.1, ih u.2.2.2⟩
theorem caps_around {𝒜 : Attacker I Q A α} (inp : I' → I) {q d h : ℕ} (u : 𝒜.Caps o 1 q d h) :
    (around 𝒜 inp g out).Caps o' c q d (c * h) := ⟨u.1, fun i => caps_serve out plain calls (u.2 (inp i))⟩
omit plain calls
theorem law_mono {p : Prog Q A β} {a a' : ℕ} (h : Law.Calls o p a) (le : a ≤ a') : Law.Calls o p a' := by
  induction p generalizing a a' with
  | ret _ => trivial
  | draw l k ih => exact fun x hx => ih x (h x hx) le
  | ask x k ih => exact ⟨h.1.trans le, fun r => ih r (h.2 r) (by omega)⟩
theorem law_bind {γ : Type} {p : Prog Q A β} {f : β → Prog Q A γ} {a a' : ℕ} (h : p.Calls o a)
    (h' : ∀ x, Law.Calls o (f x) a') : Law.Calls o (p >>= f) (a + a') := by
  induction p generalizing a with
  | ret x => exact law_mono (h' x) (by omega)
  | draw l k ih => exact fun x _ => ih x (h x)
  | ask x k ih => exact ⟨h.1.trans (by omega), fun r => law_mono (ih r (h.2 r)) (by have := h.1; omega)⟩
theorem law_via (one : ∀ x, (g x).Calls o' (o x).toNat) {p : Prog Q A α} {n : ℕ} (h : Law.Calls o p n) :
    Law.Calls o' (out <$> p.via g) n := by
  induction p generalizing n with
  | ret _ => trivial
  | draw l k ih => exact fun x hx => ih x (h x hx)
  | ask x k ih =>
    show Law.Calls o' (out <$> (g x >>= fun r => (k r).via g)) n
    rw [map_bind]
    exact law_mono (law_bind (one x) fun r => ih r (h.2 r)) (by have := h.1; omega)
/-- The counts of the program around an adversary. -/
theorem counts_around {A : Q ⊕ Bytes → Type} {A' : Q' ⊕ Bytes → Type} {g : (x : Q ⊕ Bytes) → Prog (Q' ⊕ Bytes) A' (A x)}
    (plain : ∀ x, x.isLeft → Law.Plain Sum.isLeft (g x) c) (calls : ∀ x, (g x).Calls Sum.isLeft (c * x.isLeft.toNat))
    (one : ∀ x, (g x).Calls (!·.isLeft) (!x.isLeft).toNat) {𝒜 : Attacker I (Q ⊕ Bytes) A α} (inp : I' → I) {q d h N : ℕ}
    (u : Counts 𝒜 1 q d h N) : Counts (around 𝒜 inp g out) c q d (c * h) N :=
  ⟨caps_around out plain calls inp u.1, fun i => by rw [shadow_around]; exact law_via out one (u.2 (inp i))⟩
end Fips204.Derived
