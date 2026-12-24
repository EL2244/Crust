import MoulinMajority.Sealed.OnBytes.Tables.Plan
import Common.Hops.Main
/-! # The calls of the relay -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type}
variable (N : Setting G V)
/-- One call below, one private call, or one of each in this order. -/
inductive Twice : Broads G β → Prop
  | below z (f : Broad.Ans G (.inl z) → β) : Twice (.ask (.inl z) fun y => .ret (f y))
  | side c (f : Broad.Ans G (.inr c) → β) : Twice (.ask (.inr c) fun y => .ret (f y))
  | both z c (f : Broad.Ans G (.inl z) → Broad.Ans G (.inr c) → β) : Twice (.ask (.inl z) fun y => .ask (.inr c) fun w => .ret (f y w))
theorem twice_ite {c : Prop} {_ : Decidable c} {p q : Broads G β} (h : Twice p) (h' : Twice q) : Twice (if c then p else q) := by split <;> assumption
theorem twice_back (z : Octet G) : Twice (back N z) := by
  rcases z with z | f | x
  · exact .below _ id
  · rw [back]; split
    · generalize Exists.choose _ = a
      cases a
      exacts [.both .., .both .., .below ..]
    · exact .side _ id
  · cases x
    case streams => exact twice_ite (.both ..) (.below _ id)
    all_goals exact twice_ite (.side _ id) (.below _ id)
abbrev marked : Threshold.Move (layered N.form) → Bool := Threshold.Move.isOracle
variable {N}
theorem Twice.weigh {p : Broads G β} (h : Twice p) (k : ℕ) : Weigh (marked N) k (p.via (asMove N)) (k + 1) := by
  cases h with
  | below => exact ⟨rfl, Nat.le_succ _, fun _ => trivial⟩
  | side => exact ⟨Nat.le_add_left .., fun _ => trivial⟩
  | both => exact ⟨rfl, Nat.le_succ _, fun _ => ⟨by omega, fun _ => trivial⟩⟩
theorem Twice.plain {p : Broads G β} (h : Twice p) : Law.Plain (Sum.elim (marked N) fun _ => true) (p.via (asMove N)) 2 := by
  cases h with
  | below => exact ⟨rfl, two_pos, fun _ => trivial⟩
  | side => exact ⟨rfl, two_pos, fun _ => trivial⟩
  | both => exact ⟨rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩
theorem Twice.calls {p : Broads G β} (h : Twice p) : Law.Calls (onBelow (marked N)) (p.via (asMove N)) 1 ∧ Law.Calls (onBelow (!marked N ·)) (p.via (asMove N)) 0 := by
  cases h with
  | below => exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  | side => exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  | both => exact ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem order_calls (s : List KeyInfo) (b : Bid) : Law.Calls (fun _ => true) (N.order s b) 4 := by
  cases b with
  | «open» p task period seed =>
    rw [Setting.order]; split
    · exact ⟨(by decide : 1 ≤ 4), fun _ => ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩⟩
    · trivial
  | _ => trivial
theorem via_both {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (p : Prog Q R β) (r : (x : Q) → Prog Q' R' (R x))
    (r' : (x : Q') → Prog Q'' R'' (R' x)) : (p.via r).via r' = p.via fun x => (r x).via r' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact (Hop.via_bind ..).trans (congrArg (r x |>.via r').bind (funext ih))
theorem host_calls (x : Threshold.Move (onBytes N)) (s) : Law.Calls (onBelow (marked N)) ((relay N α).host x s) (if x.isOracle then 1 else 4) ∧
    Law.Calls (onBelow (!marked N ·)) ((relay N α).host x s) (if x.isOracle then 0 else 1) := by
  cases x with
  | oracle z => exact ⟨Law.calls_map.2 (twice_back N z).calls.1, Law.calls_map.2 (twice_back N z).calls.2⟩
  | corrupt i => exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  | ideal _ x => exact x.elim
  | step i run x =>
    have o (c) (k) (h : ∀ z, Law.Calls c ((back N z).via (asMove N)) (k * 1)) :
        Law.Calls c (x.elim (pure ∘ .inl) fun b => .inr <$> ((N.order s b).via (back N)).via (asMove N) : Prog _ _ (Command (types G V) ⊕ Order G V)) (k * 4) := by
      cases x with
      | inl => trivial
      | inr b => exact Law.calls_map.2 (via_both .. ▸ calls_via (order_calls s b) h)
    exact ⟨calls_le (m := 0) (o _ 1 fun z => (twice_back N z).calls.1) (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl,
      calls_le (m := 1) (o _ 0 fun z => (twice_back N z).calls.2) (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl⟩
theorem relay_profile : (relay N α).Profile Threshold.Move.isOracle Threshold.Move.isOracle (· + 1) := fun x s u => by
  cases x with
  | oracle z => exact ⟨_, rfl, (twice_back N z).weigh⟩
  | _ => cases u
theorem relay_own {c w} (h : ∀ x s, ¬ Threshold.Move.isOracle x → Law.Calls c ((relay N α).host x s) w) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) :
    (relay N α).Own Threshold.Move.isOracle c A (w * M) :=
  (owns _ _ _ _ _ _ _ _ _ _ c A M hM).2.1 (fun _ m => w * m) _ ⟨fun _ => le_rfl,
    fun x s m u => Law.spends_of_calls (h x s u) (by rw [Nat.mul_succ]; omega) fun _ _ l => by rw [Nat.mul_succ] at l; omega, fun _ _ _ => trivial⟩
theorem serve_calls (p : Prog (Threshold.Move (onBytes N)) Threshold.Move.Reply β) : ∀ s n M, Law.Calls Threshold.Move.isOracle p n →
    Law.Calls (!Threshold.Move.isOracle ·) p M → Law.Calls (onBelow (marked N)) (p.serve (relay N α).host s) (n + 4 * M) := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => trivial
  | draw q k ih => exact fun s n M h h' b m => ih b s n M (h b m) (h' b m)
  | ask x k ih =>
    intro s n M h h'
    refine calls_le (p := (relay N α).host x s) (host_calls x s).1 (fun r => ih r.1 r.2 _ _ (h.2 _) (h'.2 _)) ?_
    have a := h.1; have b := h'.1
    cases e : x.isOracle <;> simp only [e, Bool.toNat_true, Bool.toNat_false, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false] at a b ⊢ <;> omega
theorem aside_calls {Q Z : Type} {R : Q → Type} {W : Z → Type} (ν : (z : Z) → PMF (W z)) {c : Q → Bool} (p : Prog (Q ⊕ Z) (Two R W) β) :
    ∀ T n, Law.Calls (onBelow c) p n → Law.Calls c (p.serve (keeps ν) T) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun T n h b m => ih b T n (h b m)
  | ask x k ih =>
    intro T n h
    rcases x with x | z
    · exact ⟨h.1, fun r => ih r T _ (h.2 r)⟩
    · show Law.Calls c ((keeps ν (.inr z) T).bind _) n
      simp only [keeps]
      cases T z with
      | some v => exact ih v T n (h.2 v)
      | none => exact fun v _ => ih v _ n (h.2 v)
theorem relays : Relays := fun _ _ N α => by
  refine ⟨fun x s u => ?_, relay_profile, fun n M A hM => ⟨relay_own (fun x s u => ?_) hM, ?_, fun hA i => ?_⟩⟩
  · cases x with
    | oracle z => exact ⟨_, (twice_back N z).plain, rfl⟩
    | _ => cases u
  · simpa only [if_neg u] using (host_calls x s).1
  · refine (passes _ _ _ _ _ _ _ _ _ _ _ _ relay_profile).2.1 A M ?_
    simpa only [one_mul] using relay_own (w := 1) (fun x s u => by simpa only [if_neg u] using (host_calls x s).2) hM
  · exact Law.calls_map.2 (aside_calls _ _ _ _ (Law.calls_map (f := Prod.fst) |>.2 (serve_calls (α := α) (A i) i.1.1 n M (hA i) (hM i))))
end MoulinMajority.Sealed.OnBytes
