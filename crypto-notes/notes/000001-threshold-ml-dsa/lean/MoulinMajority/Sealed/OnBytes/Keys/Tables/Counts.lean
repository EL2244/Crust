import MoulinMajority.Sealed.OnBytes.Keys.Tables.Plan
import MoulinMajority.Sealed.OnBytes.Keys.Statement
import MoulinMajority.Sealed.OnBytes.Tables.Counts
import MoulinMajority.Sealed.OnBytes.Tables.Games
/-! # The calls of the relay -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Keys.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

variable (T : Site) {K : MoulinMajority.Kem} (pk : Party G → Bytes) (cx : Bytes)
/-- One call below, one private call, or one of each in this order. -/
inductive Short : Wides G β → Prop
  | below z (f : Wide.Ans G (.inl z) → β) : Short (.ask (.inl z) fun y => .ret (f y))
  | side c (f : Wide.Ans G (.inr c) → β) : Short (.ask (.inr c) fun y => .ret (f y))
  | both z c (f : Wide.Ans G (.inl z) → Wide.Ans G (.inr c) → β) : Short (.ask (.inl z) fun y => .ask (.inr c) fun w => .ret (f y w))
theorem short_widened {p : Broads G β} (h : OnBytes.Twice p) : Short (p.via widened) := by
  cases h with
  | below z f => exact .below (.inl z) f
  | side c f => exact .side (.inl c) f
  | both z c f => exact .both (.inl z) (.inl c) f
theorem short_back (z : Octet G) : Short (back T pk cx z) := by
  rcases z with (z | f | x) | x
  · exact short_widened (twice_back _ _)
  · rw [back]; split
    · generalize Exists.choose _ = a
      cases a
      exacts [.both .., .below .., .both ..]
    · exact short_widened (twice_back _ _)
  · exact short_widened (twice_back _ _)
  · rw [back]; split
    exacts [.side _ id, .below _ id]
abbrev marked : Threshold.Move (RealKem.real K (T.wire (G := G))) → Bool := Threshold.Move.isOracle
variable {T pk cx}
theorem Short.weigh {p : Wides G β} (h : Short p) (k : ℕ) : Weigh (marked T (K := K)) k (p.via (asMove T K)) (k + 1) := by
  cases h with
  | below => exact ⟨rfl, Nat.le_succ _, fun _ => trivial⟩
  | side => exact ⟨Nat.le_add_left .., fun _ => trivial⟩
  | both => exact ⟨rfl, Nat.le_succ _, fun _ => ⟨by omega, fun _ => trivial⟩⟩
theorem Short.plain {p : Wides G β} (h : Short p) : Law.Plain (Sum.elim (marked T (K := K)) fun _ => true) (p.via (asMove T K)) 2 := by
  cases h with
  | below => exact ⟨rfl, two_pos, fun _ => trivial⟩
  | side => exact ⟨rfl, two_pos, fun _ => trivial⟩
  | both => exact ⟨rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩
theorem Short.calls {p : Wides G β} (h : Short p) : Law.Calls (onBelow (marked T (K := K))) (p.via (asMove T K)) 1 := by
  cases h with
  | below => exact ⟨le_rfl, fun _ => trivial⟩
  | side => exact ⟨Nat.zero_le _, fun _ => trivial⟩
  | both => exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem Short.none {p : Wides G β} (h : Short p) {c : Threshold.Move (RealKem.real K (T.wire (G := G))) → Bool} (u : ∀ z, c (.oracle z) = false) :
    Law.Calls (onBelow c) (p.via (asMove T K)) 0 := by
  cases h with
  | below z => exact ⟨(congrArg Bool.toNat (u z)).le, fun _ => trivial⟩
  | side => exact ⟨le_rfl, fun _ => trivial⟩
  | both z => exact ⟨(congrArg Bool.toNat (u z)).le, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
theorem order_calls (l) (b : Bid) : Law.Calls (fun _ => true) (lifted (T.order (G := G) pk cx l b)) 4 := by
  cases b with
  | «open» p task period seed =>
    rw [Site.order]; split
    · split
      · split
        · trivial
        · exact ⟨(by decide : 1 ≤ 4), fun _ => ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => trivial⟩⟩⟩
        · trivial
      · trivial
    · trivial
  | _ => trivial
/-- A task of key generation has the kind 1. -/
theorem shape_kind {parts : List Bytes} {ρ name} (h : T.shape (G := G) parts = some (.keygen ρ, name)) : parts.getD 1 [] = [1] := by
  unfold Site.shape at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · rename_i e; exact congrArg (fun k : Fin 256 => [k]) (Fin.ext e)
      all_goals first | cases h | (split at h <;> cases h)
    · cases h
  · cases h
theorem order_starts (l i run) (b : Bid) : Leaves (fun o => RealKem.keyStart (K := K) (W := T.wire) (.step i run (.inr o)) →
    keyStart (T := T) (K := K) (G := G) (.step i run (.inr b))) (T.order pk cx l b) := by
  cases b with
  | «open» p task period seed =>
    rw [Site.order]; split
    · rename_i parts t name e
      split
      · split
        · obtain ⟨y, a, e⟩ := Option.bind_eq_some_iff.1 e
          obtain ⟨z, b, e⟩ := Option.map_eq_some_iff.1 e
          cases e
          exact fun _ => decide_eq_true (by rw [a]; exact shape_kind b)
        · refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_
          show _ → _
          beta_reduce
          split <;> exact nofun
        · exact nofun
      · exact nofun
    · exact nofun
  | _ => exact nofun
theorem calls_then {Q : Type} {R : Q → Type} {c : Q → Bool} {P : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {n m} (h : Law.Calls c p n) (l : Leaves P p)
    (k : ∀ a, P a → Law.Calls c (f a) m) : Law.Calls c (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact Law.calls_mono (k a l) (Nat.le_add_left ..)
  | draw q g ih => exact fun b u => ih b (h b u) (l b)
  | ask x g ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => Law.calls_mono (ih r (h.2 r) (l r)) (by have := h.1; omega)⟩
theorem ordered_calls (s : (relay T K G α).σ) (i) (x : Command (types G Unit) ⊕ Bid) (c) (k) (h : ∀ z, Law.Calls c ((back T s.1 s.2.1 z).via (asMove T K)) (k * 1)) :
    Law.Calls c (x.elim (pure ∘ .inl) fun b => .inr <$> ((lifted (T.order s.1 s.2.1 (s.2.2 i) b)).via (back T s.1 s.2.1)).via (asMove T K) :
      Prog _ _ (Command (types G Unit) ⊕ Order G)) (k * 4) := by
  cases x with
  | inl => trivial
  | inr b => exact Law.calls_map.2 (via_both .. ▸ calls_via (order_calls _ b) h)
theorem host_calls (x : Threshold.Move (onBytes T K G)) (s) : Law.Calls (onBelow (marked T)) ((relay T K G α).host x s) (if x.isOracle then 1 else 4) ∧
    Law.Calls (onBelow (!marked T ·)) ((relay T K G α).host x s) (!x.isOracle).toNat ∧
    Law.Calls (onBelow RealKem.keyStart) ((relay T K G α).host x s) (keyStart x).toNat := by
  cases x with
  | oracle z => exact ⟨Law.calls_map.2 (short_back ..).calls, Law.calls_map.2 ((short_back ..).none fun _ => rfl), Law.calls_map.2 ((short_back ..).none fun _ => rfl)⟩
  | corrupt i => exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  | ideal c j => exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  | step i run x =>
    refine ⟨calls_le (m := 0) (ordered_calls s i x _ 1 fun z => (short_back ..).calls) (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl,
      calls_le (m := 1) (ordered_calls s i x _ 0 fun z => (short_back ..).none fun _ => rfl) (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl,
      Law.calls_mono (calls_then (P := fun o => RealKem.keyStart (K := K) (W := T.wire) (.step i run o) → keyStart (T := T) (K := K) (.step i run x))
        (m := (keyStart (T := T) (K := K) (.step i run x)).toNat) (ordered_calls s i x _ 0 fun z => (short_back ..).none fun _ => rfl) ?_
        fun o u => ⟨Bool.toNat_le_toNat (Bool.le_iff_imp.2 u), fun _ => trivial⟩) (by omega)⟩
    cases x with
    | inl c => exact nofun
    | inr b => exact Rule.leaves_bind (leaves_via (leaves_via (leaves_via (order_starts _ i run b) _) _) _) fun _ u => u
theorem calls_each {Q : Type} {R : Q → Type} {c : Q → Bool} {n k : ℕ} {f : Fin n → Prog Q R β} (h : ∀ j, Law.Calls c (f j) k) : Law.Calls c (each n f) (k * n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact calls_le (m := k * n) (h 0) (fun _ => calls_le (m := 0) (ih fun j => h j.succ) (fun _ => trivial) le_rfl) (by rw [Nat.mul_succ]; omega)
theorem first_calls (i) {c : Threshold.Move (RealKem.real K (T.wire (G := G))) → Bool} {k} (h : ∀ j, (c (.ideal none j)).toNat ≤ k) :
    Law.Calls (onBelow c) ((relay T K G α).first i) (k * G.n) :=
  calls_le (m := 0) (calls_each fun j => ⟨h j, fun _ => trivial⟩) (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl
theorem relay_profile : (relay T K G α).Profile Threshold.Move.isOracle Threshold.Move.isOracle (· + 1) := fun x s u => by
  cases x with
  | oracle z => exact ⟨_, rfl, (short_back ..).weigh⟩
  | _ => cases u
section Served
variable {c : Threshold.Move (onBytes T K G) → Bool} {c' : Threshold.Move (RealKem.real K (T.wire (G := G))) → Bool}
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
    Law.Calls (!Threshold.Move.isOracle ·) p M → Law.Calls (onBelow (marked T)) (p.serve (relay T K G α).host s) (n + 4 * M) := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => trivial
  | draw q k ih => exact fun s n M h h' b m => ih b s n M (h b m) (h' b m)
  | ask x k ih =>
    intro s n M h h'
    refine calls_le (p := (relay T K G α).host x s) (host_calls x s).1 (fun r => ih r.1 r.2 _ _ (h.2 _) (h'.2 _)) ?_
    have a := h.1; have b := h'.1
    cases e : x.isOracle <;> simp only [e, Bool.toNat_true, Bool.toNat_false, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false] at a b ⊢ <;> omega
theorem relay_own {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : (relay T K G α).Own Threshold.Move.isOracle (onBelow (marked T)) A (4 * M) :=
  (owns _ _ _ _ _ _ _ _ _ _ _ A M hM).2.1 (fun _ m => 4 * m) _ ⟨fun i => Law.spends_of_calls (first_calls (k := 0) i fun _ => le_rfl) (by omega) fun _ _ l => by omega,
    fun x s m u => Law.spends_of_calls (k := 4) (by simpa only [if_neg u] using (host_calls x s).1) (by omega) fun _ _ l => by omega, fun _ _ _ => trivial⟩
theorem relays : Relays := fun G T K α => by
  refine ⟨fun x s u => ?_, relay_profile, fun n M S A hA => ⟨relay_own hA.1, ⟨fun i => ?_, fun i => ?_⟩, fun h i => ?_⟩⟩
  · cases x with
    | oracle z => exact ⟨_, (short_back ..).plain, rfl⟩
    | _ => cases u
  · simpa only [one_mul] using run_calls (first_calls (k := 1) i fun _ => le_rfl) fun j s => serve_like (fun x s => (host_calls x s).2.1) _ s M (hA.1 j)
  · simpa only [zero_mul, add_zero] using run_calls (first_calls (k := 0) i fun _ => le_rfl) fun j s => serve_like (fun x s => (host_calls x s).2.2) _ s S (hA.2 j)
  · simpa only [zero_mul, add_zero] using run_calls (first_calls (k := 0) i fun _ => le_rfl) fun j s => serve_calls (α := α) _ s n M (h j) (hA.1 j)
end MoulinMajority.Sealed.OnBytes.Keys.Making
