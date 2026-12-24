import Rime.Proof.Identity.Carry
import Rime.Proof.Identity.Plan
open Common.Hop
noncomputable section
namespace Rime.Identity.Many
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen
variable {Q Q' Z α σ ι : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem asks_serve {c : Q → Prop} {c' : Q' → Prop} {H : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (h : ∀ x t, c x → Keygen.Asks c' (H x t)) {p : Prog Q R α} (a : Keygen.Asks c p) (t : σ) : Keygen.Asks c' (p.serve H t) := by
  induction p generalizing t with
  | ret b => trivial
  | draw q k ih => exact fun b => ih b (a b) t
  | ask x k ih => exact asks_bind (h x t a.1) fun r => ih r.1 (a.2 _) r.2
theorem asks_true (p : Prog Q R α) : Keygen.Asks (fun _ => True) p := by
  induction p with
  | ret b => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem leaves_served {P : α → Prop} (H : (x : Q) → σ → Prog Q' R' (R x × σ)) {p : Prog Q R α} (l : Leaves P p) (t : σ) :
    Leaves (fun r => P r.1) (p.serve H t) := by
  induction p generalizing t with
  | ret b => exact l
  | draw q k ih => exact fun b => ih b (l b) t
  | ask x k ih => exact leaves_bind (leaves_true _) fun r _ => ih r.1 (l _) r.2
theorem calls_served {c : Q → Bool} {c' : Q' → Bool} {H : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (h : ∀ x t, Law.Calls c' (H x t) (c x).toNat) {p : Prog Q R α} {n : ℕ} (a : Law.Calls c p n) (t : σ) :
    Law.Calls c' (p.serve H t) n := by
  induction p generalizing t n with
  | ret b => trivial
  | draw q k ih => exact fun b hb => ih b (a b hb) t
  | ask x k ih => exact calls_le (h x t) (fun r => ih r.1 (a.2 _) r.2) (by have := a.1; omega)
theorem asks_aside {c : Q → Prop} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α}
    (a : Keygen.Asks (Sum.elim c fun _ => True) p) : Keygen.Asks c (aside ν p) := by
  refine asks_bind (asks_serve (fun x t h => ?_) a _) fun _ => trivial
  rcases x with x | z
  · exact ⟨h, fun _ => trivial⟩
  · simp only [keeps]; split
    · trivial
    · exact fun _ => trivial
theorem leaves_aside {P : α → Prop} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} (l : Leaves P p) :
    Leaves P (aside ν p) := leaves_fmap (leaves_served _ l _)
theorem calls_aside {c : Q → Bool} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} {n : ℕ}
    (a : Law.Calls (onBelow c) p n) : Law.Calls c (aside ν p) n := by
  refine Law.calls_map.2 (calls_served (fun x t => ?_) a _)
  rcases x with x | z
  · exact ⟨le_rfl, fun _ => trivial⟩
  · simp only [keeps]; split
    · trivial
    · exact fun _ _ => trivial
variable {L : Scheme}
def again (x : ι × Signed × Key) : Prog (ι × Signed × Key) (Signing L ι) (Option L.Sig) := do
  call (x.1, x.2.1, ← sample (unif Key))
structure Plain' (L : Scheme) (X : (ι → L.VK) → Prog (ι × Signed × Key) (Signing L ι) (Option (ι × Signed × L.Sig))) (q : ℕ) : Prop where
  (fresh : ∀ vk, Alike (X vk) ((X vk).via again)) (asks : ∀ vk, Keygen.Asks (·.2.1.1.length < 256) (X vk))
  (leaves : ∀ vk, Leaves (∀ y ∈ ·, y.2.1.1.length < 256) (X vk)) (count : ∀ vk, Law.Calls (fun _ => true) (X vk) q)
theorem asks_run {I I' α' : Type} (Λ : Layer I R α I' R' α') {c : Q → Prop} {c' : Q' → Prop}
    (first : ∀ i, Keygen.Asks (Sum.elim c' fun _ => True) (Λ.first i))
    (host : ∀ x s, c x → Keygen.Asks (Sum.elim c' fun _ => True) (Λ.host x s))
    (last : ∀ a s, Keygen.Asks (Sum.elim c' fun _ => True) (Λ.last a s)) {A : I → Prog Q R α} (h : ∀ i, Keygen.Asks c (A i)) (i : I') :
    Keygen.Asks c' (Λ.run A i) :=
  asks_aside _ (asks_bind (first i) fun y => asks_bind (asks_serve host (h y.1) y.2) fun _ => last ..)
theorem leaves_run {I I' α' : Type} (Λ : Layer I R α I' R' α') {P : α → Prop} {P' : α' → Prop}
    (last : ∀ a s, P a → Leaves P' (Λ.last a s)) {A : I → Prog Q R α} (h : ∀ i, Leaves P (A i)) (i : I') : Leaves P' (Λ.run A i) :=
  leaves_aside _ (leaves_bind (leaves_true _) fun y _ => leaves_bind (leaves_served _ (h y.1) y.2) fun _ hr => last _ _ hr)
theorem calls_run {I I' α' : Type} (Λ : Layer I R α I' R' α') {c : Q → Bool} {c' : Q' → Bool}
    (first : ∀ i, Law.Calls (onBelow c') (Λ.first i) 0) (host : ∀ x s, Law.Calls (onBelow c') (Λ.host x s) (c x).toNat)
    (last : ∀ a s, Law.Calls (onBelow c') (Λ.last a s) 0) {A : I → Prog Q R α} {n : ℕ} (h : ∀ i, Law.Calls c (A i) n) (i : I') :
    Law.Calls c' (Λ.run A i) n :=
  calls_aside _ (calls_le (first i) (fun y => calls_add (calls_served host (h y.1) y.2) fun _ => last ..) (by omega))
theorem Plain'.one [Fintype ι] {X} {q : ℕ} (h : Plain' L X q) (i : ι) : Plain L ((toSigner L i).run X) q := by
  refine ⟨carry (toSigner L i) again redraw (fun _ => alike_of_eq rfl) (fun c x => ?_) (fun _ _ => alike_of_eq rfl) h.fresh,
    asks_run (toSigner L i) (fun _ _ => trivial) (fun c t hc => ?_) (fun _ _ => trivial) h.asks,
    leaves_run (toSigner L i) (fun a _ hr => ?_) h.leaves,
    calls_run (toSigner L i) (fun _ _ _ => trivial) (fun c t => ?_) (fun _ _ => trivial) h.count⟩
  · have e : (again c).serve (toSigner L i).host x = .draw (unif Key) fun r => (toSigner L i).host (c.1, c.2.1, r) x :=
      congrArg _ (funext fun r => bind_pure ((toSigner L i).host (c.1, c.2.1, r) x))
    rw [e]
    by_cases e : c.1 = i
    · simp only [toSigner, if_pos e]; exact alike_again ..
    · simp only [toSigner, if_neg e]; exact .refl _
  · simp only [toSigner]; split
    · exact ⟨hc, fun _ => trivial⟩
    · trivial
  · intro y hy
    obtain ⟨z, hz, e⟩ := Option.bind_eq_some_iff.1 hy
    split at e
    · cases e; exact hr z hz
    · cases e
  · simp only [toSigner]; split
    · exact ⟨le_rfl, fun _ => trivial⟩
    · trivial
end Rime.Identity.Many
