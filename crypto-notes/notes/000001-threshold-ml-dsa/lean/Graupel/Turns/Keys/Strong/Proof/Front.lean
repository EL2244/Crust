import Graupel.Proof.Strong.Release.Solvers
import Graupel.Turns.Keys.Strong.Statement.Lists
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms: the calls of the first layers -/
noncomputable section
namespace Graupel.Turns.Keys.Strong
open Classical Finset Function Common Common.Threshold
open Common (Layer Gains Sends)
open Graupel.Proof.Whole (Pays costs_map costs_add costs_via costs_call sided)
open Graupel.Proof.Solver (oracles messages)
variable {Aux Mark O D α β : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO} {o : Origin}
/-- The layer passes each call on, and its last step makes n oracle calls. -/
structure Front (P : Layer (View S) (Reply o (Move.Reply (S := S)) D) α (View S) (Reply o (Move.Reply (S := S)) D) β) (n : ℕ) : Prop where
  pays : ∀ d k e, Pays P (fun x => if isOracle o x then d else k) e (fun x => if isOracle o x then d else k) 0 (d * n)
  profile : P.Profile (isOracle o) (isOracle o) id
  some : Nonempty P.σ
variable {ora : (z : Oracle) → Prog O RO z.Ans} (one : ∀ z, Law.Calls (fun _ => true) (ora z) 1)
include one
theorem front_ending {last : ∀ {Q : Type} {R : Q → Type}, (Bytes → Prog Q R Out) → PK → α → Prog Q R β} {n : ℕ}
    (few : ∀ {Q : Type} {R : Q → Type} {w : Q → ℕ} {hash : Bytes → Prog Q R Out} {d}, (∀ y, Whole.Costs w (hash y) d) →
      ∀ pk a, Whole.Costs w (last hash pk a) (d * n)) : Front (ending D S o ora last) n :=
  ⟨fun d _ _ => ⟨fun _ => trivial, fun x _ => costs_map (costs_call _ le_rfl), fun _ _ => few (fun _ =>
    (costs_via (w := fun _ => d) (fun _ => by exact costs_call _ le_rfl) (Whole.costs_of_calls (one _) fun _ => (mul_one d).ge)).mono
      (mul_one d).le) ..⟩, fun _ _ h => ⟨_, rfl, fun _ => weigh_below h le_rfl⟩, ⟨⟨0, 0, 0⟩⟩⟩
omit one
section
variable {Q γ : Type} {R : Q → Type} {w : Q → ℕ} {hash : Bytes → Prog Q R Out} {d : ℕ} (h : ∀ y, Whole.Costs w (hash y) d)
theorem costs_each {k} {f : Sig → Prog Q R γ} (u : ∀ s, Whole.Costs w (f s) k) (l : List Sig) : Whole.Costs w (l.mapM f) (k * l.length) := by
  induction l with
  | nil => trivial
  | cons s l ih => rw [List.mapM_cons]; exact (costs_add (u s) fun _ => costs_map ih).mono (by rw [List.length_cons]; ring_nf; omega)
include h
theorem costs_recompute (pk m s) : Whole.Costs w (recompute hash pk m s) (d + d + d) :=
  costs_add (costs_add (h _) fun _ => costs_map (h _)) fun _ => costs_map (h _)
theorem costs_accepts (pk m s) : Whole.Costs w (accepts hash 55 pk m s) (d + d + d + d) :=
  costs_map (costs_add (costs_recompute h ..) fun ⟨_, _, _⟩ => costs_map (h _))
theorem costs_marked (n pk) (a : Many Aux Mark) : Whole.Costs w (marked n hash pk a) (d * (7 * n)) :=
  (costs_each (fun _ => costs_add (costs_accepts h ..) fun _ => costs_map (costs_recompute h ..)) _).mono (by
    have := Nat.mul_le_mul_left (7 * d) (List.length_take_le n a.2.2); nlinarith)
end
include one
theorem front_sifting (n) : Front (sifting D S o ora n) (4 * n) := front_ending one fun h pk a => costs_map
  ((costs_each (fun _ => costs_map (costs_accepts h ..)) _).mono (by
    rename_i d; have := Nat.mul_le_mul_left (4 * d) (List.length_take_le n a.2.2); nlinarith))
theorem front_packing (n) : Front (packing D S o ora n) (7 * n) := front_ending one fun h pk a => costs_map (costs_marked h n pk a)
omit one
variable {P : Layer (View S) (Reply o (Move.Reply (S := S)) D) α (View S) (Reply o (Move.Reply (S := S)) D) β} {n : ℕ} (f : Front P n)
include f
theorem Front.comp {γ : Type} {P' : Layer (View S) (Reply o (Move.Reply (S := S)) D) β (View S) (Reply o (Move.Reply (S := S)) D) γ}
    {n'} (f' : Front P' n') : Front (P.comp P') (n + n') :=
  ⟨fun d k e => mul_add d _ _ ▸ (f.pays d k e).comp (f'.pays d k e), Pass.profile_comp f.profile f'.profile,
    f.some.elim fun s => f'.some.elim fun t => ⟨(s, t)⟩⟩
variable {A : Player o S D α} {M : ℕ} (sends : Sends (isOracle o) A M)
include sends
theorem Front.told : P.Own (isOracle o) (messages (isOracle o)) A M := (f.pays 0 1 0).own sends (k := 1) (fun x hx => by simp [hx])
  (by rintro (y | y); exacts [by cases h : isOracle o y <;> simp [h], le_rfl]) (by omega)
theorem Front.sent : Sends (isOracle o) (P.run A) M := Pass.sends_layer f.profile (f.told sends)
theorem Front.own : P.Own (isOracle o) (oracles (isOracle o)) A n := (f.pays 1 0 1).own sends (k := 0) (fun x hx => by simp [hx])
  (by rintro (y | y); exacts [by cases h : isOracle o y <;> simp [h], le_rfl]) (by omega)
theorem Front.below : P.Own (isOracle o) (onBelow (isOracle o)) A n :=
  Solver.own_weaker (by rintro (_ | _) u; exacts [u, rfl]) (f.own sends)
theorem Front.gains {v : Gains} (b : v.Bounds (isOracle o) A) : (v.under id n).Bounds (isOracle o) (P.run A) :=
  (Pass.passes _ _ _ _ _ _ _ _ P _ _ _ f.profile).1 f.some A v n (f.below sends) b
theorem Front.parts {x e} (u : Commit.Parts (isOracle o) A x e) :
    Commit.Parts (isOracle o) (P.run A) (fun k m => x k (m + k * n)) fun k m => e k (m + k * n) :=
  (Commit.parted _ _ _ _ _).2.2 _ _ _ _ P _ _ A _ x e f.some f.profile (f.below sends) u
end Graupel.Turns.Keys.Strong
