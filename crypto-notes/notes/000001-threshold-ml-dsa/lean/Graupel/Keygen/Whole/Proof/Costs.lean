import Graupel.Keygen.Whole.Statement.Claim
import Common.Hops.Proof.Basic
/-! # Key generation: the calls and messages of the reduction -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Threshold Common.Hop
namespace Counting
section
variable {I I' Q Q' Z α α' σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {o : Q → Bool} {c : Q' → Bool}
theorem serve_two {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {k k' : ℕ} (hh : ∀ x s, Law.Calls c (h x s) (if o x then k else k'))
    {p : Prog Q R α} {m m' : ℕ} (u : Law.Calls o p m) (u' : Law.Calls (!o ·) p m') (s : σ) :
    Law.Calls c (p.serve h s) (k * m + k' * m') := by
  induction p generalizing m m' s with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (u b hb) (u' b hb) s
  | ask x f ih =>
    refine calls_le (p := h x s) (hh x s) (fun r => ih r.1 (u.2 r.1) (u'.2 r.1) r.2) ?_
    have a := u.1; have b := u'.1
    cases e : o x <;> simp only [e, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false] at a b ⊢
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' b
      simp [Nat.mul_add]; omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' a
      simp [Nat.mul_add]; omega
theorem serve_one {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Law.Calls c (h x s) (o x).toNat)
    {p : Prog Q R α} {m : ℕ} (u : Law.Calls o p m) (s : σ) : Law.Calls c (p.serve h s) m := by
  induction p generalizing m s with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (u b hb) s
  | ask x f ih => exact calls_le (p := h x s) (hh x s) (fun r => ih r.1 (u.2 r.1) r.2) (Nat.add_sub_cancel' u.1).le
theorem dite_calls {b : Prop} [Decidable b] {p : b → Prog Q R α} {p' : ¬ b → Prog Q R α} {n : ℕ} (h : ∀ e, Law.Calls o (p e) n)
    (h' : ∀ e, Law.Calls o (p' e) n) : Law.Calls o (dite b p p') n := by split; exacts [h _, h' _]
theorem calls_aside (ν : (z : Z) → PMF (V z)) {p : Prog (Q' ⊕ Z) (Two R' V) α} {n : ℕ} (u : Law.Calls (onBelow c) p n) :
    Law.Calls c (aside ν p) n := by
  refine Law.calls_map.2 (serve_one (fun x T => ?_) u _)
  rcases x with x | z
  · exact ⟨le_rfl, fun _ => trivial⟩
  · unfold keeps; dsimp only; split; exacts [trivial, fun _ _ => trivial]
/-- A layer with j marked calls at its start, k for an oracle call, k' for a message and none at its end. -/
theorem calls_run (L : Layer I R α I' R' α') {j k k' m m' : ℕ} (first : ∀ i, Law.Calls (onBelow c) (L.first i) j)
    (host : ∀ x s, Law.Calls (onBelow c) (L.host x s) (if o x then k else k')) (last : ∀ a s, Law.Calls (onBelow c) (L.last a s) 0)
    {A : I → Prog Q R α} (u : ∀ i, Law.Calls o (A i) m) (u' : ∀ i, Law.Calls (!o ·) (A i) m') (i : I') :
    Law.Calls c (L.run A i) (j + (k * m + k' * m')) :=
  calls_aside _ (calls_add (first i) fun _ => calls_add (m := 0) (serve_two host (u _) (u' _) _) fun _ => last ..)
end
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
theorem take_calls (v : View) (ι : ℕ) (r : Reply) : ∀ p ∈ v.take ι r, Law.Calls (fun _ => true) p 3 := by
  intro p hp
  unfold View.take at hp
  split at hp <;> cases hp
  all_goals first
    | trivial
    | exact ⟨show 1 ≤ 3 by decide, fun _ => trivial⟩
    | exact ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem step_calls (s : Run) (i : Party) (r : Reply) : Law.Calls (fun _ => true) (s.step T N C loads i r) 3 := by
  unfold Run.step
  dsimp only
  split
  · trivial
  · next p hp =>
    exact calls_add (m := 0) (take_calls _ _ _ p hp) fun _ => calls_ite trivial (calls_ite trivial fun _ _ => trivial)
variable {c : IdealKeygen.Call F T N → Bool} {k : ℕ} (oracle : ∀ z, (c (.inl (.inl (.oracle z)))).toNat ≤ k)
include oracle in
theorem relay_calls (P : Public) (z : Oracle ⊕ Stream) : Law.Calls (onBelow c) (relay T N F P z) k := by
  rcases z with z | (ω | ω | ω)
  · exact calls_call _ (oracle z)
  all_goals exact calls_ite trivial (calls_call _ (Nat.zero_le _))
theorem first_calls {j : ℕ} (choice : ∀ x, (c (.inr x)).toNat ≤ j) (y) : Law.Calls (onBelow c) ((toIdeal T N C loads F).first y) j := by
  intro _ _ _ _ _ _ _ _ _ _ _ _
  exact dite_calls (fun _ => ⟨choice _, fun _ _ _ => trivial⟩) fun _ _ _ => trivial
include oracle in
theorem host_calls {k' j : ℕ} (change : ∀ x, (c (.inl (.inr x))).toNat ≤ j) (step : k * 3 + j ≤ k')
    (move : ∀ x, (c (.inl (.inl x))).toNat ≤ if x.isOracle then k else k') (x s) :
    Law.Calls (onBelow c) ((toIdeal T N C loads F).host x s) (if isOracle T N F x then k else k') := by
  obtain ⟨K, named, s⟩ := s
  rcases x with (x | z | ⟨i, r⟩) | σ
  · exact Law.calls_map.2 (calls_ite (calls_call _ (move x)) trivial)
  · exact Law.calls_map.2 (relay_calls T N F oracle _ _)
  · refine calls_ite trivial (calls_le (calls_via (k := k) (step_calls T N C loads s i r) fun z => ?_) (fun y => ?_) step)
    · exact Law.calls_mono (relay_calls T N F oracle _ z) (Nat.mul_one k).ge
    · exact calls_ite ⟨change _, fun _ => trivial⟩ trivial
  · trivial
theorem reseeded_calls (seeds) (same : ∀ s t x b, Law.Calls c (IdealKeygen.exchange F T N s t x b) (c x).toNat)
    {B : IdealKeygen.Adversary F T N} {n : ℕ} (u : ∀ y, Law.Calls c (B y) n) (y) : Law.Calls c (IdealKeygen.reseeded seeds F T N B y) n :=
  fun _ _ => Law.calls_map.2 (serve_one (same _ _) (u _) _)
end Counting
open Counting
theorem costs : Costs := fun T N C loads E F A qH M ⟨u, u'⟩ => by
  have a (y) : Law.Calls (IdealKeygen.isOracle F T N) (tied T N C loads F A y) (qH + 3 * M) := by
    have := calls_run (toIdeal T N C loads F) (first_calls T N C loads F (c := IdealKeygen.isOracle F T N) (j := 0) fun _ => le_rfl)
      (host_calls T N C loads F (k := 1) (k' := 3) (j := 0) (fun _ => le_rfl) (fun _ => le_rfl) le_rfl fun x => by
        cases x <;> simp [Move.isOracle]) (fun _ _ => trivial) (fun _ => u) (fun _ => u') y
    rwa [zero_add, one_mul] at this
  have b (y) : Law.Calls (!IdealKeygen.isOracle F T N ·) (tied T N C loads F A y) (M + 1) := by
    have := calls_run (toIdeal T N C loads F) (first_calls T N C loads F (c := (!IdealKeygen.isOracle F T N ·)) (j := 1) fun _ => le_rfl)
      (host_calls T N C loads F (k := 0) (k' := 1) (j := 1) (fun _ => le_rfl) (fun _ => le_rfl) le_rfl fun x => by
        cases x <;> simp [Move.isOracle]) (fun _ _ => trivial) (fun _ => u) (fun _ => u') y
    rwa [zero_mul, zero_add, one_mul, add_comm] at this
  intro B hB y
  rcases List.mem_pair.1 hB with rfl | rfl
  · exact ⟨a y, b y⟩
  · refine ⟨reseeded_calls T N F _ (fun s t x b => ?_) a y, reseeded_calls T N F _ (fun s t x b => ?_) b y⟩ <;>
      rcases x with ((z | _ | _ | _) | _) | _ <;> (try cases z) <;> exact ⟨le_rfl, fun _ => trivial⟩
end Graupel.Keygen.Whole
