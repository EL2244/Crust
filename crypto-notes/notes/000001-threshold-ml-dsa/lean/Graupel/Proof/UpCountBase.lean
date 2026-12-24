import Common.Hops.Proof.Basic
import Common.Hops.Proof.PassTop
import Common.Tools.Prog
import Graupel.Statement.Reductions.Sums
open Common.Hop
noncomputable section
namespace Graupel.Proof.Up
open Classical Function Common
open Common (Layer Gains Sends onBelow)
open Graupel.Proof.Sign (Engine Top Caps)
variable {I Q α I' Q' α' Y : Type} {R : Q → Type} {R' : Q' → Type} {E : Engine} {c : Q → Bool} {d : ℕ}

theorem calls_narrow {c' : Q → Bool} (h : ∀ x, c x → c' x) {p : Prog Q R α} {n : ℕ} (u : Law.Calls c' p n) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b m => ih b (u b m)
  | ask x k ih =>
    have l : (c x).toNat ≤ (c' x).toNat := by have := h x; cases a : c x <;> simp_all
    exact ⟨l.trans u.1, fun r => Law.calls_mono (ih r (u.2 r)) (by omega)⟩
theorem unmarked {b : Bool} (h : ¬ b) : b.toNat ≤ 0 := by simpa using h
theorem calls_drawn {β : Type} {p : PMF α} {f : α → Prog Q R β} {n : ℕ} (h : ∀ a, Law.Calls c (f a) n) :
    Law.Calls c (sample p >>= f) n := fun a _ => h a
theorem calls_then {β : Type} {p : Prog Q R α} {f : α → β} {n m : ℕ} (h : Law.Calls c p n) (l : n ≤ m) : Law.Calls c (f <$> p) m :=
  Law.calls_map.2 (Law.calls_mono h l)

section
variable {up : (z : Sign.Top) → Prog Q R (z.Ans E)} (h : ∀ z, Law.Calls c (up z) d)
include h
theorem calls_digest (k m) : Law.Calls c (digest (hashing up) k m) (2 * d) :=
  calls_le (h _) (fun _ => calls_add (m := 0) (h _) fun _ => trivial) (by omega)
theorem calls_verify (k m y) : Law.Calls c (verify (hashing up) k m y) (4 * d) :=
  calls_le (calls_add (calls_digest h k m) fun _ => calls_add (m := 0) (h _) fun _ => trivial)
    (fun ⟨_, _, _⟩ => calls_add (m := 0) (h _) fun _ => trivial) (by omega)
theorem calls_multipliers (τ n l) : Law.Calls c (multipliers up τ n l) (5 * d) := calls_each fun _ => h _
theorem calls_streams (tau nb) : Law.Calls c (streams up tau nb) (16 * d) :=
  Law.calls_mono (calls_each fun _ => calls_add (h _) fun _ => h _) (by have := nb.2; nlinarith)
theorem calls_steer (A mu wt) : Law.Calls c (steer up A mu wt) (32 * d) :=
  calls_le (calls_each fun _ => h _) (fun _ => Law.calls_map.2 (calls_each fun _ => Law.calls_map.2 (h _))) (by omega)
end
theorem calls_serve (k : Code R E Y) {a w : ℕ} (up : ∀ z, Law.Calls c (k.up z) d) (piece : ∀ x, Law.Calls c (k.piece x) a)
    (shown : ∀ x b, Law.Calls c (k.shown x b) a) (told : ∀ h, Law.Calls c (k.told h) w) (closed : ∀ h l, Law.Calls c (k.closed h l) w)
    (room : a + 34 * d ≤ w) (C S T) (x : Sums.Call) (t : Tries Y) (hx : ¬ x.isOra) : Law.Calls c (k.serve C S T x t) w := by
  rcases x with z | x | x | τ | ⟨τ, l⟩ <;> simp only [Code.serve]
  · exact (hx rfl).elim
  · exact calls_ite (calls_le (piece x) (fun _ => calls_add (up _) fun _ => Law.calls_map.2 (calls_streams up ..)) (by omega)) trivial
  · split
    · refine calls_ite (calls_le (m := 34 * d) (shown ..) (fun _ => ?_) room) trivial
      split
      · trivial
      · exact calls_le (calls_digest up ..) (fun _ => calls_add (m := 0) (calls_steer up ..) fun _ => trivial) (by omega)
    · trivial
  · split
    exacts [Law.calls_map.2 (told _), trivial]
  · split
    exacts [Law.calls_map.2 (closed ..), trivial]

structure Counts (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (c : ℕ → ℕ) (w m : ℕ) : Prop where
  (some : Nonempty L.σ) (profile : L.Profile o o' c)
  (calls : L.Steps o (onBelow o') (fun _ => True) w) (sends : L.Steps o (onBelow (!o' ·)) (fun _ => True) m)
theorem steps_of {L : Layer I R α I' R' α'} {o : Q → Bool} {c : Q' ⊕ L.Z → Bool} {w : ℕ} (first : ∀ i, Law.Calls c (L.first i) w)
    (host : ∀ x s, ¬ o x → Law.Calls c (L.host x s) w) (last : ∀ a s, Law.Calls c (L.last a s) w) :
    L.Steps o c (fun _ => True) w :=
  ⟨fun i => Law.calls_iff.1 (first i), fun x s hx _ => Law.calls_iff.1 (host x s hx), fun a s _ => last a s⟩
variable {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool} {k : ℕ → ℕ} {w m N : ℕ} {A : I → Prog Q R α}
theorem Counts.own (h : Counts L o o' k w m) (s : Sends o A N) {n : ℕ} (l : w * (N + 2) ≤ n) : L.Own o (onBelow o') A n :=
  have u := Pass.owns _ _ _ _ _ _ _ _ L o (onBelow o') A N s
  u.2.2 _ _ l (u.1 _ _ h.calls)
theorem Counts.gains (h : Counts L o o' k w m) (s : Sends o A N) {n : ℕ} (l : w * (N + 2) ≤ n) {v : Gains} (b : v.Bounds o A) :
    (v.under k n).Bounds o' (L.run A) := (Pass.passes _ _ _ _ _ _ _ _ L o o' k h.profile).1 h.some A v n (h.own s l) b
theorem Counts.sent (h : Counts L o o' k w m) (s : Sends o A N) : Sends o' (L.run A) (m * (N + 2)) :=
  (Pass.passes _ _ _ _ _ _ _ _ L o o' k h.profile).2.1 A _ ((Pass.owns _ _ _ _ _ _ _ _ L o _ A N s).1 _ _ h.sends)
instance : Nonempty (Table E) := ⟨⟨⟨0, 0, 0, Classical.arbitrary _, Classical.arbitrary _⟩, Classical.arbitrary _,
  Classical.arbitrary _, Classical.arbitrary _⟩⟩
end Graupel.Proof.Up
