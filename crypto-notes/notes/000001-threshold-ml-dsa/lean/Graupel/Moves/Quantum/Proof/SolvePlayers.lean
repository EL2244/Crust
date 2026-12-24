import Graupel.Adaptive.Quantum.Proof.After.CountBase
import Graupel.Moves.Proof.CountPlay
import Graupel.Moves.Quantum.Statement.Solvers
/-! # Across resharing with calls in superposition: the weight of the players' calls -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Solve
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof Graupel.Reshare.Moves.Count
open Graupel.Proof.Whole (sided costs_call costs_map costs_add costs_le costs_ite costs_via costs_serve costs_drawn)
open Graupel.Adaptive.After (rate spent_via)
open Graupel.Adaptive.After.Steady.Count (funded_staged)
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {I Q I' Q' α α' β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- A host that keeps a graded invariant: J k s n says that n pays for k more of the caller's weight. -/
theorem spent_serve {w : Q → ℕ} {w' : Q' → ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (J : ℕ → σ → ℕ → Prop)
    (less : ∀ k k' s n, k ≤ k' → J k' s n → J k s n) (host : ∀ x k s n, J (k + w x) s n → Spent w' (h x s) n fun r m => J k r.2 m)
    {b : ℕ} (p : Prog Q R α) : ∀ K s n, Whole.Costs w p K → J (b + K) s n → Spent w' (p.serve h s) n fun r m => J b r.2 m := by
  induction p with
  | ret a => exact fun K s n _ v => less _ _ _ _ (Nat.le_add_right ..) v
  | draw d f ih => exact fun K s n c v y hy => ih y K s n (c y hy) v
  | ask x f ih =>
    exact fun K s n c v => (host x (b + (K - w x)) s n (less _ _ _ _ (by have := c.1; omega) v)).bind fun r m u => ih r.1 _ r.2 m (c.2 r.1) u
/-- The weight of a whole run, with the private oracles left open. -/
theorem costs_open {P : Layer I R α I' R' α'} {w w' Inv φ a b K} (h : Funded P w w' Inv φ a b) {A : I → Prog Q R α}
    (c : ∀ i, Whole.Costs w (A i) K) (i) :
    Whole.Costs w' (P.first i >>= fun y => (A y.1).serve P.host y.2 >>= fun r => P.last r.1 r.2) (a + (b + K)) :=
  Spent.costs (P := fun _ _ => True) ((h.first i _).bind fun y m v => (spent_serve (fun k s n => Inv s ∧ φ s + k ≤ n)
    (fun _ _ _ _ l u => ⟨u.1, by have := u.2; omega⟩) (fun x k s n u => h.host x s k n u.1 (by have := u.2; omega)) _ K _ m (c y.1) v).bind
    fun r _ u => spent_of (h.last r.1 r.2 u.1) (leaves_true _) (by have := u.2; omega) fun _ _ _ _ => trivial)

variable (F : Prims E L kem.CT) (S : Source) (test : Test E) (pass : Keys → Bool)
  (fin : Bytes × Sig → Players F → Prog Oracles Oracles.Ans β) (lost : β)
/-- A call of the PRF weighs d, and a call of a machine weighs d for each of its reads, or u s for a capsule for s. -/
def dues (E : Evaluator) (d : ℕ) (u : Seat L → ℕ) : Door L kem → ℕ | .key _ _ x => toll (E := E) d d (3 * d) u (.key x) | .ask .. => d | _ => 0
/-- The price of a move, where a private call weighs e, a call of the PRF l, and a step on the input x weighs n x. -/
def price (e l d : ℕ) (n : Input' L kem → ℕ) : Move (scheme F) → ℕ
  | .oracle (.inl _) => e | .oracle (.inr _) => l | .step _ _ x => n x + 27000 * d | _ => 0
variable {d e b : ℕ} {u : Seat L → ℕ} {n : Input' L kem → ℕ} (le : e ≤ d)
  (step : ∀ (c : Core E L) r x s, Tolled d d (3 * d) u (fed s (c.step r x)) (n x)) (last : ∀ f g, Whole.Costs (fun _ => e) (fin f g) b)
include le
theorem costs_serving (h s ek mark x l) : Whole.Costs (sided (dues E d u) e) (serving F h s ek mark x l) (toll d d (3 * d) u x) := by
  rcases x with z | x | x
  · exact costs_map (costs_call _ le)
  · trivial
  · refine costs_map (costs_ite (fun _ => ?_) trivial)
    cases x <;> first | exact costs_call _ le_rfl | exact costs_le (costs_call (n := 0) _ le_rfl) (fun _ => costs_call _ le_rfl) (zero_add _).le
include step last
theorem funded_old : ∃ Inv φ, Funded (Moves.players F S test pass fin lost) (rate (price F e d d n) 0) (sided (dues E d u) e) Inv φ (3 * e) b := by
  let Φ (g : Players F) := due (fun s => 27000 * d * (g.past s).length) g.log.Corrupt
  have ora (z : Query kem.CT) : Whole.Costs (sided (dues E d u) e) (oracles (L := L) z) (price F e d d n (.oracle z)) := by
    rcases z with z | z <;> exact costs_call _ le_rfl
  have ora' (z : Query kem.CT) : Whole.Costs (sided (dues E d u) e) (oracles (L := L) z) d := by
    rcases z with z | z; exacts [costs_call _ le, costs_call _ le_rfl]
  have late (x g) : Moves.Count.Within (sided (dues E d u) e) (playing F test x g) Φ (Φ g + price F e d d n x) := by
    rcases x with z | ⟨i, run, x⟩ | i | _
    · exact within_of (costs_map (ora z)) (leaves_map _ fun _ => (add_comm ..).le) (Nat.le_add_left ..)
    all_goals simp only [playing, price]
    · split_ifs
      swap; · exact within_of (c := 0) trivial (show 0 + Φ g ≤ _ by omega) (Nat.zero_le _)
      refine within_of (c := n x) (costs_drawn fun s => costs_add (m := 0) (costs_serve (costs_serving F le _ _ _ _) (step ..) _) fun _ => trivial)
        (leaves_bind (leaves_true _) fun s _ => leaves_bind (leaves_true _) fun y _ => ?_) (by omega)
      refine (Nat.add_le_add_left (due_grow (fun s => 27000 * d * (g.past s).length) (fun s => 27000 * d * if s = i then 1 else 0) (corrupt_step ..)
        fun j => (congrArg (27000 * d * ·) (length_update g.past i _ j)).trans_le (Nat.mul_add ..).le) _).trans ?_
      simp only [Φ, ← mul_sum, sum_ite_eq', mem_univ, if_true]; omega
    · split_ifs with c
      · exact within_of (c := 0) trivial (show 0 + Φ g ≤ _ by omega) (Nat.zero_le _)
      have := due_fall (fun s => 27000 * d * (g.past s).length) c
      exact within_of (costs_add (costs_call (n := 0) _ le_rfl) fun _ => costs_map (costs_via ora' (costs_history F _ _)))
        (leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => by simp only [Φ, corrupt_fall]; omega) (by simp only [Φ]; omega)
    · exact within_of (c := 0) trivial (show 0 + Φ g ≤ _ by omega) (Nat.zero_le _)
  have early (x g) : Whole.Costs (sided (dues E d u) e) (waiting F x g) (price F e d d n x) := by
    rcases x with z | _ | i | _
    exacts [costs_map (ora z), trivial, costs_ite (fun _ => costs_map (costs_call _ le_rfl)) trivial, trivial]
  refine ⟨_, _, funded_staged (Inv := fun _ => True) (φ := Φ) (φ₀ := fun _ => 0)
    (fun _ j => spent_of (c := 3 * e) (costs_map (costs_via (w := fun _ => e) (fun _ => costs_call _ le_rfl) ?_)) (leaves_true _) (by omega)
      fun _ _ _ _ => by omega)
    (fun x g j m _ l => (late x g j m (by omega)).mono fun _ _ v => ⟨trivial, v⟩)
    (fun x g j m l => spent_of (early x g) (leaves_true _) (by omega) fun _ _ _ _ => by omega)
    (fun _ _ j m l _ _ => show 0 + j ≤ m by omega)
    (fun _ _ j m l => ⟨Nat.zero_le _, fun _ => ⟨trivial, show Φ _ + j ≤ m by simpa [Φ, due] using l⟩⟩)
    fun f g _ => costs_via (fun _ => costs_call _ le_rfl) (last f g)⟩
  refine (Whole.costs_of_calls (c := fun _ => true) (d := e) (n := 3) ?_ fun _ => by simp).mono (by omega)
  exact fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
/-- The same for the players whose calls of the PRF are looks, which weigh l. -/
theorem funded_players (l : ℕ) : ∃ Inv φ, Funded (players F S test pass fin lost) (rate (price F e l d n) 0)
    (sided (Sum.elim (dues E d u) fun _ => l) e) Inv φ (3 * e) b := by
  obtain ⟨Inv, φ, h⟩ := funded_old F S test pass fin lost le step last
  refine ⟨Inv, φ, fun i k => spent_via ?_ (h.first i k), ?_, fun y s v => costs_via ?_ (h.last y s v)⟩
  · rintro (_ | _) _ v <;> exact ⟨v, fun _ => rfl⟩
  · rintro ((((_ | z) | _ | _ | _) | _) | _) s k m v c
    case inl.inl.oracle.inr => exact ⟨(Nat.le_add_left ..).trans c, fun _ => ⟨v, Nat.le_sub_of_add_le c⟩⟩
    all_goals exact spent_via (by rintro (_ | _) _ v <;> exact ⟨v, fun _ => rfl⟩) (h.host _ s k m v c)
  · rintro (_ | _) <;> exact costs_call _ le_rfl
omit le step last
theorem price_le {l c : ℕ} (x : Call F S) :
    rate (price F e l d fun _ => c) 0 x ≤ if isOracle F x then max e l else c + 27000 * d := by
  rcases x with (((_ | _) | _ | _ | _) | _) | _
  exacts [le_max_left .., le_max_right .., le_rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _]
theorem profile_players : (players F S test pass fin lost).Profile (isOracle F) Sum.isRight (max · 1) := by
  rintro ((((z | z) | _ | _ | _) | _) | _) s hx <;> try cases hx
  · rcases s with s | s <;> exact ⟨call (Sum.inr z), rfl, fun _ => ⟨le_max_right .., fun _ => trivial⟩⟩
  · exact ⟨_, rfl, fun _ => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
end Graupel.Reshare.Moves.Steady.Solve
