import MoulinMajority.Sealed.Adaptive.Moves.Tables.Order
import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.Counts
/-! # The calls of the relay -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

variable (T : Site) {K : MoulinMajority.Kem} (pk : Party G → Bytes) (cx : ℕ → Bytes)
/-- At most one call below, if u holds, and b private calls, in any order. -/
def Slim : Broads G β → Bool → ℕ → Prop
  | .ret _, _, _ => True | .draw .., _, _ => False
  | .ask (.inl _) k, u, b => u = true ∧ ∀ y, Slim (k y) false b | .ask (.inr _) k, u, b => 0 < b ∧ ∀ y, Slim (k y) u (b - 1)
theorem slim_answer (f : Fun) (a : Atom G) : Slim (a.answer f) true 1 := by
  rcases a with _ | _ | _ | (_ | _ | _ | _ | _ | _) | _ | _
  all_goals first | exact ⟨rfl, fun _ => trivial⟩ | exact ⟨rfl, fun _ => ⟨one_pos, fun _ => trivial⟩⟩
theorem slim_ite {c : Prop} {_ : Decidable c} {p q : Broads G β} {u b} (h : Slim p u b) (h' : Slim q u b) : Slim (if c then p else q) u b := by
  split_ifs; exacts [h, h']
set_option maxRecDepth 20000 in
theorem slim_back (z : Octet G) : Slim (back T pk cx z) true 1 := by
  rcases z with z | f | x | x
  · exact ⟨rfl, fun _ => trivial⟩
  · show Slim (if h : ∃ a : Atom G, a.input T pk cx = some f then h.choose.answer f else string f) true 1
    by_cases h : ∃ a : Atom G, a.input T pk cx = some f
    · rw [dif_pos h]; exact slim_answer f _
    · rw [dif_neg h]; exact ⟨one_pos, fun _ => trivial⟩
  · cases x with
    | streams => exact ⟨rfl, fun _ => ⟨one_pos, fun _ => trivial⟩⟩
    | dither seed rid salt n c =>
      refine slim_ite ?_ ?_
      · exact ⟨one_pos, fun _ => trivial⟩
      · exact ⟨rfl, fun _ => True.intro⟩
    | _ => exact slim_ite ⟨one_pos, fun _ => trivial⟩ ⟨rfl, fun _ => trivial⟩
  · exact slim_ite ⟨one_pos, fun _ => trivial⟩ ⟨rfl, fun _ => trivial⟩
abbrev marked : Threshold.Move (layered (gear K G)) → Bool := Threshold.Move.isOracle
variable {T pk cx}
theorem Slim.weigh {p : Broads G β} {u b} (h : Slim p u b) (k n : ℕ) (e : u.toNat * k + b ≤ n) : Weigh (marked (K := K)) k (p.via (asMove K)) n := by
  induction p generalizing u b n with
  | ret => trivial
  | draw => exact h.elim
  | ask z f ih =>
    cases z with
    | inl z => obtain ⟨rfl, h⟩ := h; exact ⟨rfl, by simp at e; omega, fun y => ih y (h y) _ (by simp at e ⊢; omega)⟩
    | inr c => have := h.1; exact ⟨by omega, fun y => ih y (h.2 y) _ (by omega)⟩
theorem Slim.plain {p : Broads G β} {u b} (h : Slim p u b) (n : ℕ) (e : u.toNat + b ≤ n) : Law.Plain (Sum.elim (marked (K := K)) fun _ => true) (p.via (asMove K)) n := by
  induction p generalizing u b n with
  | ret => trivial
  | draw => exact h.elim
  | ask z f ih =>
    cases z with
    | inl z => obtain ⟨rfl, h⟩ := h; exact ⟨rfl, by simp at e; omega, fun y => ih y (h y) _ (by simp at e ⊢; omega)⟩
    | inr c => have := h.1; exact ⟨rfl, by omega, fun y => ih y (h.2 y) _ (by omega)⟩
theorem Slim.calls {p : Broads G β} {u b} (h : Slim p u b) : Law.Calls (onBelow (marked (K := K))) (p.via (asMove K)) u.toNat := by
  induction p generalizing u b with
  | ret => trivial
  | draw => exact h.elim
  | ask z f ih =>
    cases z with
    | inl z => obtain ⟨rfl, h⟩ := h; exact ⟨le_rfl, fun y => ih y (h y)⟩
    | inr c => exact ⟨Nat.zero_le _, fun y => ih y (h.2 y)⟩
theorem Slim.none {p : Broads G β} {u b} (h : Slim p u b) {c : Threshold.Move (layered (gear K G)) → Bool} (e : ∀ z, c (.oracle z) = false) :
    Law.Calls (onBelow c) (p.via (asMove K)) 0 := by
  induction p generalizing u b with
  | ret => trivial
  | draw => exact h.elim
  | ask z f ih =>
    cases z with
    | inl z => exact ⟨(congrArg Bool.toNat (e z)).le, fun y => Law.calls_mono (ih y (h.2 y)) (Nat.zero_le _)⟩
    | inr c => exact ⟨le_rfl, fun y => ih y (h.2 y)⟩
theorem order_starts (j l i run) (b : Bid) : Leaves (fun o => Moves.keyStart (W := gear K G) j (.step i run (.inr o)) →
    keyStart (T := T) (K := K) (G := G) j (.step i run (.inr b))) (order pk cx i l b) :=
  Hop.leaves_imp (order_leaves i l b) fun o h => by
    obtain ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, t, _, _, _, _, _, _, rfl, rfl, -, -, u⟩ := h
    exacts [nofun, nofun, fun e => Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 e).1, decide_eq_true (u fun v => by
      have := (Bool.and_eq_true_iff.1 e).2; cases t <;> first | (cases this; done) | (cases v; done))⟩]
theorem not_mate (i : Party G) (t : Task G) : i ∉ mates i t := by
  cases t <;> simp only [mates]
  case reshare => split_ifs with u; exacts [by simp, u]
  all_goals simp
/-- Each key is made for two machines that differ. -/
theorem outside_pairs (x : Threshold.Move (layered (gear K G))) : outside (pairs G) x = false := by
  unfold outside; split
  · exact decide_eq_false fun ⟨j, m, n⟩ => n (mem_offDiag.2 ⟨mem_univ _, mem_univ _, fun e => by cases e; exact not_mate _ _ m⟩)
  · rfl
theorem calls_never {Q : Type} {R : Q → Type} {c : Q → Bool} (h : ∀ x, c x = false) (p : Prog Q R β) : Law.Calls c p 0 := by
  induction p with
  | ret => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨(congrArg Bool.toNat (h x)).le, fun r => Law.calls_mono (ih r) (Nat.zero_le _)⟩
theorem calls_then {Q : Type} {R : Q → Type} {c : Q → Bool} {P : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {n m} (h : Law.Calls c p n) (l : Leaves P p)
    (k : ∀ a, P a → Law.Calls c (f a) m) : Law.Calls c (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact Law.calls_mono (k a l) (Nat.le_add_left ..)
  | draw q g ih => exact fun b u => ih b (h b u) (l b)
  | ask x g ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => Law.calls_mono (ih r (h.2 r) (l r)) (by have := h.1; omega)⟩
theorem ordered_calls (s : (relay T K G α).σ) (i) (x : Command (types G Unit) ⊕ Bid) (c) (k) (h : ∀ z, Law.Calls c ((back T s.1 s.2.1 z).via (asMove K)) (k * 1)) :
    Law.Calls c (x.elim (pure ∘ .inl) fun b => .inr <$> ((order s.1 s.2.1 i (s.2.2 i) b).via (back T s.1 s.2.1)).via (asMove K) :
      Prog _ _ (Command (types G Unit) ⊕ Order G)) (k * 4) := by
  cases x with
  | inl => trivial
  | inr b => exact Law.calls_map.2 (via_both .. ▸ calls_via (order_calls _ _ b) h)
theorem host_calls (x : Threshold.Move (onBytes T K G)) (s) : Law.Calls (onBelow (marked)) ((relay T K G α).host x s) (if x.isOracle then 1 else 4) ∧
    Law.Calls (onBelow (!marked ·)) ((relay T K G α).host x s) (!x.isOracle).toNat ∧
    ∀ j, Law.Calls (onBelow (Moves.keyStart j)) ((relay T K G α).host x s) (keyStart j x).toNat := by
  cases x with
  | oracle z => exact ⟨Law.calls_map.2 (slim_back ..).calls, Law.calls_map.2 ((slim_back ..).none fun _ => rfl), fun _ => Law.calls_map.2 ((slim_back ..).none fun _ => rfl)⟩
  | corrupt i => exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | ideal c j => exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | step i run x =>
    refine ⟨calls_le (m := 0) (ordered_calls s i x _ 1 fun z => (slim_back ..).calls) (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl,
      calls_le (m := 1) (ordered_calls s i x _ 0 fun z => (slim_back ..).none fun _ => rfl) (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl, fun j =>
      Law.calls_mono (calls_then (P := fun o => Moves.keyStart (W := gear K G) j (.step i run o) → keyStart (T := T) (K := K) j (.step i run x))
        (m := (keyStart (T := T) (K := K) j (.step i run x)).toNat) (ordered_calls s i x _ 0 fun z => (slim_back ..).none fun _ => rfl) ?_
        fun o u => ⟨Bool.toNat_le_toNat (Bool.le_iff_imp.2 u), fun _ => trivial⟩) (by omega)⟩
    cases x with
    | inl c => exact nofun
    | inr b => exact Rule.leaves_bind (leaves_via (leaves_via (order_starts j _ i run b) _) _) fun _ u => u
theorem calls_each {Q : Type} {R : Q → Type} {c : Q → Bool} {n k : ℕ} {f : Fin n → Prog Q R β} (h : ∀ j, Law.Calls c (f j) k) : Law.Calls c (each n f) (k * n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact calls_le (m := k * n) (h 0) (fun _ => calls_le (m := 0) (ih fun j => h j.succ) (fun _ => trivial) le_rfl) (by rw [Nat.mul_succ]; omega)
theorem first_calls (i) {c : Threshold.Move (layered (gear K G)) → Bool} {k k'} (h : ∀ j, (c (.ideal none j)).toNat ≤ k) (h' : ∀ z, (c (.oracle z)).toNat ≤ k') :
    Law.Calls (onBelow c) ((relay T K G α).first i) (k * G.n + k' * G.n) :=
  calls_le (m := k' * G.n) (calls_each fun j => ⟨h j, fun _ => trivial⟩)
    (fun _ => calls_le (m := 0) (calls_each fun j => ⟨h' _, fun _ => trivial⟩) (fun _ => trivial) le_rfl) le_rfl
theorem relay_profile : (relay T K G α).Profile Threshold.Move.isOracle Threshold.Move.isOracle (· + 1) := fun x s u => by
  cases x with
  | oracle z => exact ⟨_, rfl, fun k => (slim_back ..).weigh k _ (by simp)⟩
  | _ => cases u
section Served
variable {c : Threshold.Move (onBytes T K G) → Bool} {c' : Threshold.Move (layered (gear K G)) → Bool}
theorem serve_like (h : ∀ x s, Law.Calls (onBelow c') ((relay T K G α).host x s) (c x).toNat) (p : Prog (Threshold.Move (onBytes T K G)) Threshold.Move.Reply β) :
    ∀ s n, Law.Calls c p n → Law.Calls (onBelow c') (p.serve (relay T K G α).host s) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun s n u b m => ih b s n (u b m)
  | ask x k ih => exact fun s n u => calls_le (p := (relay T K G α).host x s) (h x s) (fun r => ih r.1 r.2 _ (u.2 _)) (by have := u.1; omega)
theorem run_calls {A : Threshold.Adversary (onBytes T K G) α} {i k n} (f : Law.Calls (onBelow c') ((relay T K G α).first i) k)
    (h : ∀ j s, Law.Calls (onBelow c') ((A j).serve (relay T K G α).host s) n) : Law.Calls c' ((relay T K G α).run A i) (n + k) :=
  Law.calls_map.2 (aside_calls _ _ _ _ (calls_le f (fun r => calls_le (m := 0) (h r.1 r.2) (fun _ => trivial) le_rfl) (by omega)))
end Served
theorem serve_calls (p : Prog (Threshold.Move (onBytes T K G)) Threshold.Move.Reply β) : ∀ s n M, Law.Calls Threshold.Move.isOracle p n →
    Law.Calls (!Threshold.Move.isOracle ·) p M → Law.Calls (onBelow (marked)) (p.serve (relay T K G α).host s) (n + 4 * M) := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => trivial
  | draw q k ih => exact fun s n M h h' b m => ih b s n M (h b m) (h' b m)
  | ask x k ih =>
    intro s n M h h'
    refine calls_le (p := (relay T K G α).host x s) (host_calls x s).1 (fun r => ih r.1 r.2 _ _ (h.2 _) (h'.2 _)) ?_
    have a := h.1; have b := h'.1
    cases e : x.isOracle <;> simp only [e, Bool.toNat_true, Bool.toNat_false, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false] at a b ⊢ <;> omega
theorem relay_own {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : (relay T K G α).Own Threshold.Move.isOracle (onBelow (marked)) A (4 * M + G.n) :=
  (owns _ _ _ _ _ _ _ _ _ _ _ A M hM).2.1 (fun _ m => 4 * m) _ ⟨fun i => Law.spends_of_calls (first_calls (k := 0) (k' := 1) i (fun _ => le_rfl) fun _ => le_rfl) (by omega) fun _ _ l => by omega,
    fun x s m u => Law.spends_of_calls (k := 4) (by simpa only [if_neg u] using (host_calls x s).1) (by omega) fun _ _ l => by omega, fun _ _ _ => trivial⟩
theorem relays : Relays := fun G T K α => by
  refine ⟨fun x s u => ?_, relay_profile, fun n M r A hA => ⟨relay_own hA.1, ⟨fun i => ?_, fun i => ⟨fun j => ?_, calls_never outside_pairs _⟩⟩, fun h i => ?_⟩⟩
  · cases x with
    | oracle z => exact ⟨_, (slim_back ..).plain _ (by simp), rfl⟩
    | _ => cases u
  · simpa only [one_mul, zero_mul, add_zero] using run_calls (first_calls (k := 1) (k' := 0) i (fun _ => le_rfl) fun _ => le_rfl) fun j s => serve_like (fun x s => (host_calls x s).2.1) _ s M (hA.1 j)
  · simpa only [zero_mul, add_zero] using run_calls (first_calls (k := 0) (k' := 0) i (fun _ => le_rfl) fun _ => le_rfl) fun y s => serve_like (fun x s => (host_calls x s).2.2 j) _ s r (hA.2 y j)
  · simpa only [zero_mul, zero_add, one_mul] using run_calls (first_calls (k := 0) (k' := 1) i (fun _ => le_rfl) fun _ => le_rfl) fun j s => serve_calls (α := α) _ s n M (h j) (hA.1 j)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
