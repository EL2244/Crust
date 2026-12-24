import Common.Hops.Proof.Basic
import Graupel.Flat.Statement.Protocol
import Graupel.Proof.WholeCountDown
/-! # Flat Graupel: weighted counts of calls through a layer -/
noncomputable section
namespace Graupel.Flat.Count
open Classical Function Common
open Graupel.Proof
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_add costs_le costs_elim costs_each costs_serve costs_sample
  costs_of_calls costs_via)
variable {I Q I' Q' α α' β γ : Type} {R : Q → Type} {R' : Q' → Type} {w : Q → ℕ} {w' : Q' → ℕ} {a b d n k : ℕ}

/-- The program's calls weigh at most n on each path. -/
abbrev Weighs (w : Q → ℕ) (p : Prog Q R β) (n : ℕ) : Prop := Whole.Costs w p n
/-- A layer's run costs its first step, its caller's calls at their weights, and its last step. -/
theorem run {L : Layer I R α I' R' α'} (h : Pays L w' 0 w a b) {A : I → Prog Q R α} (u : ∀ i, Weighs w (A i) n) (i : I') :
    Weighs w' (L.run A i) (a + (n + b)) := by
  refine costs_map (costs_serve (w := sided w' 0) ?_
    (costs_add (h.first i) fun y => costs_add (costs_serve h.host (u _) _) fun _ => h.last ..) _)
  rintro (z | z) T
  · exact costs_map (costs_call _ le_rfl)
  · rcases e : T z with _ | v <;> simp only [keeps, e]
    exacts [costs_map (costs_sample _), trivial]
theorem two {o : Q → Bool} {p : Prog Q R α} {q M : ℕ} (h : Law.Calls o p q) (h' : Law.Calls (!o ·) p M) :
    Weighs (fun x => if o x then a else b) p (a * q + b * M) :=
  ((costs_of_calls (w := fun x => a * (o x).toNat) h fun _ => le_rfl).plus
    (costs_of_calls (w := fun x => b * (!o x).toNat) h' fun _ => le_rfl)).weaken (fun x => by cases o x <;> simp) le_rfl
theorem free (p : Prog Q R β) : Weighs (fun _ => 0) p 0 := by
  induction p with
  | ret _ => trivial
  | draw _ _ ih => exact fun b _ => ih b
  | ask _ _ ih => exact ⟨le_rfl, ih⟩
theorem free_via {r : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, Weighs w' (r x) 0) (p : Prog Q R β) : Weighs w' (p.via r) 0 :=
  costs_via (w := fun _ => 0) h (free p)
theorem pure {x : β} : Weighs w (Pure.pure x : Prog Q R β) n := trivial
/-- The first part costs n, and the rest is paid from what is left. -/
theorem next {p : Prog Q R β} {f : β → Prog Q R γ} (h : Weighs w p n) (l : n ≤ k) (h' : ∀ x, Weighs w (f x) (k - n)) :
    Weighs w (p >>= f) k := (costs_add h h').mono (by omega)
theorem dite {c : Prop} {_ : Decidable c} {p : c → Prog Q R β} {p' : ¬ c → Prog Q R β} (h : ∀ u, Weighs w (p u) n)
    (h' : ∀ u, Weighs w (p' u) n) : Weighs w (_root_.dite c p p') n := by split_ifs; exacts [h _, h' _]
theorem ite {c : Prop} {_ : Decidable c} {p p' : Prog Q R β} (h : Weighs w p n) (h' : Weighs w p' n) :
    Weighs w (if c then p else p') n := by split_ifs; exacts [h, h']
theorem mapM {ι : Type} {l : List ι} {f : ι → Prog Q R β} (h : ∀ i, Weighs w (f i) n) : Weighs w (l.mapM f) (l.length * n) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [List.mapM_cons]
    exact costs_le (h i) (fun _ => costs_add (m := 0) ih fun _ => trivial) (by simp [Nat.succ_mul]; omega)
theorem forEach {m : ℕ} {L : Fin m → Option β} {f : Fin m → β → Prog Q R γ} (h : ∀ i v, Weighs w (f i v) n) :
    Weighs w (Flat.forEach L f) (m * n) := costs_each fun _ => costs_elim trivial fun _ => costs_map (h ..)
theorem few {m : ℕ} {f : Fin m → Prog Q R β} (l : m ≤ 8) (h : ∀ i, Weighs w (f i) n) : Weighs w (each m f) (8 * n) :=
  (costs_each h).mono (Nat.mul_le_mul_right _ l)

variable {H : Bytes → Prog Q R Out} (h : ∀ y, Weighs w (H y) d)
include h
theorem digest (pk msg) : Weighs w (Common.digest H pk msg) (2 * d) :=
  costs_le (h _) (fun _ => costs_add (m := 0) (h _) fun _ => trivial) (by omega)
theorem verify (pk msg σ) : Weighs w (Common.verify H pk msg σ) (4 * d) :=
  costs_le (n := 3 * d) (costs_le (digest h ..) (fun _ => costs_add (m := 0) (h _) fun _ => trivial) (by omega))
    (fun _ => costs_add (m := 0) (h _) fun _ => trivial) (by omega)
theorem firstPick (o) : Weighs w (Flat.firstPick H o) (16 * d) :=
  costs_add (m := 0) (costs_each fun _ => costs_map (h _)) fun _ => trivial
theorem pick (A μ x) : Weighs w (Flat.pick H A μ x) (32 * d) :=
  costs_le (costs_each fun _ => h _) (fun _ => firstPick h _) (by omega)
omit h
theorem matrices {up : (z : Inner) → Prog Q R z.Ans} (h : ∀ z, Weighs w (up z) d) (τ id c r v) :
    Weighs w (Flat.matrices up τ id c r v) (5 * d) :=
  costs_le (costs_each fun _ => h _) (fun _ => costs_add (m := 0) (h _) fun _ => trivial) (by omega)

/-! ## A budget that the state holds -/
theorem spends {c : Q → Bool} {p : Prog Q R β} {P : β → Prop} {P' : β → ℕ → Prop} (h : Law.Calls c p k) (l : Leaves P p)
    (le : k ≤ n) (i : ∀ x m, P x → n - k ≤ m → P' x m) : Law.Spends c p n P' := by
  induction p generalizing k n with
  | ret x => exact i _ _ l (Nat.sub_le ..)
  | draw p f ih => exact fun x hx => ih x (h x hx) (l x) le i
  | ask x f ih => exact ⟨h.1.trans le, fun r => ih r (h.2 r) (l r) (Nat.sub_le_sub_right le _) fun y m u hm =>
      i y m u (by have := h.1; omega)⟩
/-- From each state s the layer needs at most left s calls below, whatever its caller does. -/
theorem budget (L : Layer I R α I' R' α') {c : Q' → Bool} (left : L.σ → ℕ)
    (first : ∀ i, Law.Spends (onBelow c) (L.first i) n fun y m => left y.2 ≤ m)
    (host : ∀ x s m, left s ≤ m → Law.Spends (onBelow c) (L.host x s) m fun y m => left y.2 ≤ m)
    (last : ∀ y s, Law.Calls (onBelow c) (L.last y s) 0) (A : I → Prog Q R α) (i : I') : Law.Calls c (L.run A i) n := by
  have all (p : Prog Q R α) : ∀ s m, left s ≤ m →
      Law.Calls (onBelow c) ((p.serve L.host s).bind fun r => L.last r.1 r.2) m := by
    induction p with
    | ret x => exact fun s m _ => Law.calls_mono (last x s) m.zero_le
    | draw p f ih => exact fun s m l x _ => ih x s m l
    | ask x f ih =>
      intro s m l
      rw [show (Prog.ask x f : Prog Q R α).serve L.host s = (L.host x s).bind fun r => (f r.1).serve L.host r.2 from rfl,
        Law.bind_assoc, Law.calls_bind]
      exact (host x s m l).imp fun r j u => ih r.1 r.2 j u
  have whole : Weighs (sided (fun x => (c x).toNat) 0)
      (L.first i >>= fun y => (A y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2) n := by
    have := costs_of_calls (d := 1) (w := sided (fun x => (c x).toNat) 0)
      (Law.calls_bind.2 ((first i).imp fun y m u => all (A y.1) y.2 m u)) (by rintro (_ | _) <;> simp)
    rwa [one_mul] at this
  refine (costs_map (costs_serve (w' := fun x => (c x).toNat) ?_ whole _)).calls fun _ => le_rfl
  rintro (z | z) T
  · exact costs_map (costs_call _ le_rfl)
  · rcases e : T z with _ | v <;> simp only [keeps, e]
    exacts [costs_map (costs_sample _), trivial]
end Graupel.Flat.Count
