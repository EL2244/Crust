import Graupel.Adaptive.Whole.Proof.Natural
import Graupel.Moves.Proof.StorePlan
/-! # Across resharing under adaptive corruption: the stores open no more capsules than they made -/
noncomputable section
namespace Graupel.Reshare.Moves.Capsules
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof
open Graupel.Proof.Whole (sided costs_call costs_map costs_add costs_le costs_serve costs_elim costs_ite costs_each)
variable {E : Evaluator} {L : Line} {kem : Kem} {Z α : Type} {R : Z → Type} (F : Prims E L kem.CT)

/-- The price c for a call that opens a capsule. -/
def opens (c : ℕ) (g : Ring kem) : KeyCall L kem.CT → ℕ | .link r _ k .. => (g.sent r k).elim 0 fun _ => c | _ => 0
def price (c : ℕ) (v : Vault L kem) : Door L kem → ℕ | .key s _ x => opens c (v.ring s) x | _ => 0
def weight (c : ℕ) : Need L kem.CT → ℕ | .unwrap _ => c | _ => 0
theorem costs_store (c : ℕ) (i : Party) (x : KeyCall L kem.CT) (g : Ring kem) : Whole.Costs (weight c) (store F i x g) (opens c g x) := by
  rcases x with _ | _ | _ | ⟨r, me, k, tid, got⟩ | _ | ⟨_ | _, _⟩ | ⟨_ | _, _⟩ | _ <;> simp only [store, opens]
  case link => cases g.sent r k; exacts [trivial, ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩]
  case keep =>
    exact costs_add (n := 128 * 0) (m := 0) (costs_each fun _ => costs_ite (fun _ => trivial) (costs_call _ le_rfl))
      fun _ => costs_map (costs_call _ le_rfl)
  case send => split_ifs <;> exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  case draw => split_ifs <;> exact ⟨le_rfl, fun _ => trivial⟩
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
/-- A capsule waits in the store after the call only if the call made it, or if it waited before and the call did not open it. -/
def Waits (g g' : Ring kem) (x : KeyCall L kem.CT) : Prop := ∀ r k, (g'.sent r k).isSome →
  (∃ me fresh tid d, x = .send r me fresh k tid d) ∨ (g.sent r k).isSome ∧ ∀ me tid got, x ≠ .link r me k tid got
theorem put_apply {β : Type} (f : ℕ → Number → β) (r k v r' k') : put f r k v r' k' = if r' = r ∧ k' = k then v else f r' k' := by
  by_cases a : r' = r <;> by_cases b : k' = k <;> simp [put, a, b]
theorem leaves_store (i : Party) (x : KeyCall L kem.CT) (g : Ring kem) : Leaves (fun y => Waits g y.2 x) (store F i x g) := by
  rcases x with _ | _ | ⟨r, me, fresh, k, tid, d⟩ | ⟨r, me, k, tid, got⟩ | _ | _ | _ | _ <;> simp only [store]
  case link =>
    cases e : g.sent r k
    · exact fun r' k' h => .inr ⟨h, fun _ _ _ c => by cases c; simp [e] at h⟩
    · refine fun _ _ _ r' k' h => .inr ?_
      dsimp only at h
      rw [put_apply] at h
      split_ifs at h with c
      · cases h
      · exact ⟨h, fun _ _ _ u => by cases u; exact c ⟨rfl, rfl⟩⟩
  case send =>
    refine leaves_bind (leaves_true _) fun _ _ _ r' k' h => ?_
    dsimp only at h
    rw [put_apply] at h
    split_ifs at h with c
    exacts [.inl ⟨me, fresh, tid, d, by rw [c.1, c.2]⟩, .inr ⟨h, nofun⟩]
  case keep => exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ _ _ h => .inr ⟨h, nofun⟩
  all_goals exact leaves_map _ fun _ _ _ h => .inr ⟨h, nofun⟩
variable {w : Z → ℕ} {m : Means L kem R}
/-- Only the opening of a capsule costs, and it costs at most c. -/
def Cheap (w : Z → ℕ) (m : Means L kem R) (c : ℕ) : Prop :=
  (∀ k x, Whole.Costs w (m.pub k x) 0) ∧ (∀ v h k x, Whole.Costs w (m.secret v h k x) 0) ∧ ∀ v s x, Whole.Costs w (m.unwrap v s x) c
theorem costs_ask {c} (h : Cheap w m c) (v : Vault L kem) (k x) : Whole.Costs w (v.ask m k x) 0 :=
  costs_map (costs_elim (h.1 ..) fun _ => h.2.1 ..)
theorem costs_stores {c} (h : Cheap w m c) (x v) : Whole.Costs w (stores F m x v) (price c v x) := by
  rcases x with ⟨s, ek, x⟩ | _ | _ | _ | _
  case ask => exact costs_ask h ..
  any_goals trivial
  refine costs_map (costs_serve ?_ (costs_store F c ..) _)
  rintro (⟨u, k, y⟩ | _ | _) v
  · simp only [supply, Vault.read]
    split
    exacts [costs_ite (fun _ => costs_map (h.2.1 ..)) (costs_map (costs_ask h ..)), costs_map (costs_ask h ..)]
  · trivial
  · exact costs_map (h.2.2 ..)
theorem leaves_supply (s ek x) (v : Vault L kem) : Leaves (fun y => y.2.ring = v.ring ∧ y.2.start = v.start) (supply m s ek x v) := by
  rcases x with ⟨u, k, y⟩ | _ | _
  · simp only [supply, Vault.read, Vault.ask]
    split
    · split_ifs
      any_goals exact leaves_map _ fun _ => ⟨rfl, rfl⟩
      exact leaves_bind (leaves_map _ fun _ => ⟨rfl, rfl⟩) fun _ => id
    · exact leaves_bind (leaves_map _ fun _ => ⟨rfl, rfl⟩) fun _ => id
  · exact ⟨rfl, rfl⟩
  · exact leaves_map _ fun _ => ⟨rfl, rfl⟩
theorem leaves_both {Q σ : Type} {R' : Q → Type} {h : (x : Q) → σ → Prog Z R (R' x × σ)} {P : α → Prop} {I : σ → Prop}
    (step : ∀ x s, I s → Leaves (fun r => I r.2) (h x s)) {p : Prog Q R' α} (l : Leaves P p) (s : σ) (i : I s) :
    Leaves (fun r => P r.1 ∧ I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact ⟨l, i⟩
  | draw q k ih => exact fun b => ih b (l b) s i
  | ask x k ih => exact leaves_bind (step x s i) fun r u => ih r.1 (l r.1) r.2 u
theorem after_ring (v v' : Vault L kem) (s g x) : (v.after v' s g x).ring = update v'.ring s g ∧ (v.after v' s g x).start = v'.start := by
  cases x <;> simp only [Vault.after]
  case link => split <;> exact ⟨rfl, rfl⟩
  all_goals first | exact ⟨rfl, rfl⟩ | trivial
/-- T holds the places of all capsules that wait to be paired. -/
def Open (v : Vault L kem) (T : Finset (Seat L × ℕ × Number)) : Prop :=
  (∀ s r k, ((v.ring s).sent r k).isSome → (s, r, k) ∈ T) ∧ ∀ s r k, (v.start s).sent r k = none
theorem leaves_stores (x v T) (h : Open v T) :
    Leaves (fun y => ∃ T', Open y.2 T' ∧ #T' + price 1 v x ≤ #T + x.sends.toNat) (stores F m x v) := by
  rcases x with ⟨s, ek, x⟩ | _ | ⟨s, _⟩ | _ | _
  case ask => exact leaves_map _ fun _ => ⟨T, h, le_rfl⟩
  case join => exact ⟨T, h, le_rfl⟩
  case pick => exact ⟨T, ⟨fun s r k u => by simp [picked, h.2] at u, h.2⟩, le_rfl⟩
  case fall => refine ⟨T, ?_, le_rfl⟩; cases v.origin s <;> exact h
  refine leaves_bind (leaves_both (I := fun v' : Vault L kem => v'.ring = v.ring ∧ v'.start = v.start)
    (fun x v' i => i.1 ▸ i.2 ▸ leaves_supply s ek x v') (leaves_store F ..) v ⟨rfl, rfl⟩) fun y ⟨a, b, c⟩ => ?_
  have e := after_ring v y.2 s y.1.2 x
  have all (T') (mine : ∀ r k, (y.1.2.sent r k).isSome → (s, r, k) ∈ T') (rest : ∀ z ∈ T, z.1 ≠ s → z ∈ T') :
      Open (v.after y.2 s y.1.2 x) T' := by
    refine ⟨fun d r k u => ?_, fun d r k => by rw [e.2, c, h.2]⟩
    rw [e.1, b] at u
    by_cases o : d = s
    · subst o; rw [update_self] at u; exact mine r k u
    · rw [update_of_ne o] at u; exact rest _ (h.1 d r k u) o
  rcases x with _ | _ | ⟨r, me, fresh, k, tid, d⟩ | ⟨r, me, k, tid, got⟩ | _ | _ | _ | _
  case send =>
    refine ⟨insert (s, r, k) T, all _ (fun r' k' u => (a r' k' u).elim ?_ fun u => mem_insert_of_mem (h.1 _ _ _ u.1))
      fun _ u _ => mem_insert_of_mem u, card_insert_le ..⟩
    rintro ⟨_, _, _, _, ⟨⟩⟩; exact mem_insert_self ..
  case link =>
    refine ⟨T.erase (s, r, k), all _ (fun r' k' u => (a r' k' u).elim nofun fun u => mem_erase.2 ⟨?_, h.1 _ _ _ u.1⟩)
      fun z u o => mem_erase.2 ⟨fun c => o (c ▸ rfl), u⟩, ?_⟩
    · rintro ⟨⟩; exact u.2 _ _ _ rfl
    · simp only [price, opens]
      cases o : (v.ring s).sent r k
      exacts [card_erase_le, (card_erase_add_one (h.1 s r k (o ▸ rfl))).le]
  all_goals exact ⟨T, all _ (fun r k u => (a r k u).elim nofun fun u => h.1 _ _ _ u.1) fun _ u _ => u, le_rfl⟩
theorem price_le (x) {v : Vault L kem} {T} (h : Open v T) : price 1 v x ≤ #T := by
  rcases x with ⟨s, _, _ | _ | _ | ⟨r, _, k, _⟩ | _ | _ | _ | _⟩ | _ | _ | _ | _
  any_goals exact Nat.zero_le _
  simp only [price, opens]
  cases o : (v.ring s).sent r k
  exacts [Nat.zero_le _, card_pos.2 ⟨_, h.1 s r k (o ▸ rfl)⟩]
theorem price_zero (v : Vault L kem) (x) : price 0 v x = 0 := by
  rcases x with ⟨s, _, _ | _ | _ | ⟨r, _, k, _⟩ | _ | _ | _ | _⟩ | _ | _ | _ | _
  any_goals rfl
  simp only [price, opens]; cases (v.ring s).sent r k <;> rfl
theorem costs_secret {base deal own} (hb : ∀ c x, Whole.Costs w (base c x) 0) (hd : ∀ z, Whole.Costs w (deal z) 0)
    (ho : ∀ z, Whole.Costs w (own z) 0) (v : Vault L kem) (h k x) : Whole.Costs w (secret (R := R) base deal own v h k x) 0 := by
  rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> cases x
  all_goals first
    | exact ho _ | exact costs_ite (fun _ => hb ..) (ho _) | exact costs_ite (fun _ => hd _) (ho _)
    | (rename_i d _; cases d <;> first | exact ho _ | exact costs_ite (fun _ => hd _) (ho _))
theorem cheap_tabled {read : (z : Spot L kem.CT) → Prog Z R z.Ans} (h : ∀ z, Whole.Costs w (read z) 0) : Cheap w (tabled read) 0 := by
  refine ⟨fun _ _ => h _, fun v a k x => ?_, fun _ _ _ => trivial⟩
  simp only [tabled, means]
  refine costs_secret (fun _ x => ?_) (fun _ => h _) (fun _ => h _) v a k x
  cases x; exacts [costs_map (h _), h _, h _]
theorem spent_closed {p : Closed α} {P : α → Prop} (h : Leaves P p) (n) : Spent w (closed (V := R) p) n fun a m => m = n ∧ P a := by
  induction p with
  | ret a => exact ⟨rfl, h⟩
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x => exact x.elim
attribute [local irreducible] Law.Calls Whole.Costs Spent Leaves in
/-- The solver asks its problem to open at most as many capsules as its caller sends. -/
theorem asks_cca {B : (Seat L → kem.EK) → Prog (Door L kem) Door.Reply α} {k : ℕ} (h : ∀ i, Law.Calls Door.sends (B i) k) (s j x) :
    Asks ((toCca F s j).run B x) k := by
  have cheap : Cheap (sided (fun _ : kem.CT => 1) 0)
      (tabled (L := L) (kem := kem) (R := Two (fun _ => Option Key) Spot.Ans) fun z => call (Sum.inr z)) 0 :=
    cheap_tabled fun _ => costs_call _ le_rfl
  refine Whole.Costs.calls (w := fun _ => 1) ?_ fun _ => le_rfl
  refine costs_run (toCca F s j) (w := fun x => x.sends.toNat) (fun k z n => z.2.1 = true ∨ ∃ T, Open z.2.2 T ∧ #T + k ≤ n)
    (K := k) (b := 0) (fun _ _ _ _ l => .imp_right fun ⟨T, a, b⟩ => ⟨T, a, by omega⟩) ?_ ?_
    (fun i => (Whole.costs_of_calls (d := 1) (h i) fun _ => (one_mul _).ge).mono (one_mul _).le) x ?_
  · rintro x k ⟨y, done, v⟩ n u
    simp only [toCca]
    split_ifs with stop
    · exact spent_of (costs_map ((costs_stores F cheap x v).mono (price_zero v x).le)) (leaves_map (P := fun r => r.2.2.1 = true) _ fun _ => rfl)
        (Nat.zero_le _) fun r m e l => .inl e
    · obtain ⟨T, a, b⟩ := u.resolve_left fun e => stop (.inl e)
      refine Spent.bind (spent_of (costs_stores F (c := 1) ?_ x v) (leaves_stores F x v T a)
        ((price_le x a).trans (by omega)) fun r m e l => And.intro e l) fun r m ⟨⟨T', c, d⟩, l⟩ => ?_
      · exact ⟨cheap.1, cheap.2.1, fun v d c =>
          costs_ite (fun _ => costs_map (costs_call (Sum.inl c) le_rfl)) ((cheap.2.2 v d c).mono zero_le_one)⟩
      simp only [comp_apply, Spent]
      split_ifs
      exacts [.inl rfl, .inr ⟨T', c, by omega⟩]
  · intro _ _ _ _; unfold Whole.Costs; trivial
  · refine (spent_closed (P := fun k => ∀ s r j, (k.2 s).sent r j = none) (leaves_bind (leaves_true _) fun _ _ =>
      leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ _ _ _ => rfl) k).bind fun y m ⟨a, b⟩ => ?_
    have : Open (.first (update y.1 s x.1) y.2) ∅ ∧ #(∅ : Finset (Seat L × ℕ × Number)) + (0 + k) ≤ m :=
      ⟨⟨fun s r j u => by simp [Vault.first, b] at u, b⟩, by simp [a]⟩
    with_unfolding_all exact Or.inr ⟨∅, this⟩
end Graupel.Reshare.Moves.Capsules
