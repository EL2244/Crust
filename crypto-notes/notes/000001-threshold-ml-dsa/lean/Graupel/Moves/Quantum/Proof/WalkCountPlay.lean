import Graupel.Moves.Quantum.Proof.EdgeBase
import Graupel.Moves.Quantum.Proof.WalkCountStep
/-! # Across resharing, with calls in superposition: the players' reads on capsules -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk.Count
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Proof Graupel.Reshare.Moves.Count
open Graupel.Proof.Whole (sided costs_call costs_map costs_add costs_ite costs_via costs_serve)
open Graupel.Falls (Spent spent_of)
open Graupel.Adaptive.After (spent_map)
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {ι Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- The reads on capsules in a call to the stores, and in a look. -/
def doors : Door L kem → ℕ | .ask _ x => paired x | .key _ _ (.link ..) => 2 | _ => 0
def hatches : Hatch L kem → ℕ | .inl x => doors x | .inr z => paired z.2
theorem paired_le (x : PrfIn kem.CT) : paired x ≤ 1 := by cases x <;> simp [paired]
theorem due_step [Fintype ι] {f f' : ι → ℕ} {bad : ι → Prop} {i : ι} (h : ¬ bad i) {a b} (e : ∀ s ≠ i, f' s = f s) (u : f' i + a ≤ f i + b) :
    due f' bad + a ≤ due f bad + b := by
  unfold due
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun s => if bad s then 0 else f s) (mem_univ i), if_neg h, if_neg h,
    sum_congr rfl fun s m => by rw [e s (ne_of_mem_erase m)]]
  omega
theorem costs_oracles (z : Query kem.CT) : Whole.Costs (sided doors 0) (oracles (L := L) z) (Sum.elim (fun _ => 0) (paired ·.2) z) := by
  rcases z with z | z <;> exact costs_call _ le_rfl
theorem costs_oracle (z : Query kem.CT) : Whole.Costs (sided doors 0) (oracles (L := L) z) 1 :=
  (costs_oracles z).mono (by rcases z with z | z; exacts [Nat.zero_le _, paired_le _])
variable (F : Prims E L kem.CT) (S : Source) (test : Test E) (pass : Keys → Bool)
  (fin : Bytes × Sig → Players F → Prog Oracles Oracles.Ans β) (lost : β)
/-- An oracle call pays 1, and a request 1024 for each committee that it names. -/
def fee (x : Call F S) : ℕ := (isOracle F x).toNat + ∑ r, 1024 * (isRequest F r x).toNat
/-- The amount m pays for k, for the pair keys of the runs that wait, and for the histories of the honest machines. -/
def Held (k : ℕ) (g : Players F) (m : ℕ) : Prop := ∃ j : Seat L → ℕ, (∀ s, Owes (g.core s) (j s)) ∧ (∀ s, Owes (g.start s) 0) ∧
  due (fun s => 512 * (j s + requested (g.past s))) g.log.Corrupt + k ≤ m
def Paid (k : ℕ) : Bool × Waiting F ⊕ Bool × Players F → ℕ → Prop | .inl _, m => k ≤ m | .inr s, m => Held F k s.2 m
variable {F S}
theorem Held.less {k k' m m' g} (h : Held F k' g m') (l : k + m' ≤ k' + m) : Held F k g m := h.imp fun _ a => ⟨a.1, a.2.1, by omega⟩
theorem Paid.less {k k' m m' s} (h : Paid F k' s m') (l : k + m' ≤ k' + m) : Paid F k s m := by
  rcases s with s | s; exacts [by unfold Paid at *; omega, Held.less h l]
theorem Paid.le {k m s} (h : Paid F k s m) : k ≤ m := by
  rcases s with s | s; exacts [h, let ⟨_, _, _, u⟩ := h; by omega]
theorem spent_playing (x k g m) (h : Held F (k + fee F S (.inl (.inl x))) g m) :
    Spent (sided doors 0) (playing F test x g) m fun r m' => Held F k r.2 m' := by
  have h' := h.less (k := k) (m := m) (by omega)
  obtain ⟨j, a, b, c⟩ := id h
  rcases x with z | ⟨i, run, x⟩ | i | _
  · have : 1 ≤ fee F S (.inl (.inl (.oracle z))) := Nat.le_add_right ..
    exact spent_of (costs_map (costs_oracle z)) (leaves_map (P := fun r => r.2 = g) _ fun _ => rfl) (by omega) fun _ _ e l => e ▸ h.less (by omega)
  · simp only [playing]; split_ifs with ok
    swap; · exact h'
    have pay : 1024 * asked x ≤ fee F S (.inl (.inl (.step i run x))) := by
      unfold asked; split_ifs with u
      · obtain ⟨r, u⟩ := u
        exact le_add_left (le_trans (by simp [u]) (single_le_sum (f := fun r => 1024 * (isRequest F r (.inl (.inl (.step i run x)))).toNat)
          (fun _ _ => Nat.zero_le _) (mem_univ r)))
      · exact Nat.zero_le _
    refine Spent.bind (P := fun _ m' => m' = m) (fun _ _ => rfl) fun string _ e => e ▸ ?_
    obtain ⟨n, j', d, w, v⟩ := step_owes (c := knowing F (g.roll.after g.log.Corrupt (.inr (told x))).1 (g.core i)) (a i) run x string
    have q := due_step (f := fun s => 512 * (j s + requested (g.past s))) ok.1 (a := 512 * n) (b := 1024 * asked x)
      (f' := fun s => 512 * (update j i j' s + requested (update g.past i ((run, x, string, (g.roll.after g.log.Corrupt (.inr (told x))).1) :: g.past i) s)))
      (fun s e => by simp only [update_of_ne e]) (by simp only [update_self, requested, List.map_cons, List.sum_cons]; omega)
    refine Spent.bind (spent_of (costs_serve (costs_serving F (w := doors) (fun _ _ _ _ _ _ _ _ _ => le_rfl) (fun _ _ x => by cases x <;> exact le_rfl) _ _ _ _) w _)
      (Quantum.Live.serve v _ _) (by omega) fun _ _ => And.intro) fun y m' ⟨o, l⟩ => ⟨update j i j', fun s => ?_, b, ?_⟩
    · by_cases e : s = i
      · subst e; simpa only [update_self] using o
      · simpa only [update_of_ne e] using a s
    · dsimp only; erw [corrupt_step]; omega
  · simp only [playing]; split_ifs with ok
    · exact h'
    have := due_fall (fun s => 512 * (j s + requested (g.past s))) ok
    exact spent_of (L := fun r : _ × Players F => r.2 = { g with log := g.log.add (.corrupt i) })
      (costs_add (costs_call (n := 0) _ le_rfl) fun ring => costs_map (costs_via costs_oracles
        (spent_history F (m := (g.start i, ring)) (b i) (g.past i) _ le_rfl).costs))
      (leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl) (by omega)
      fun _ _ e l => e ▸ ⟨j, a, b, by simp only [corrupt_fall]; omega⟩
  · exact h'
theorem spent_players (x k s m) (h : Paid F (k + fee F S x) s m) :
    Spent (sided doors 0) ((Moves.players F S test pass fin lost).host x s) m fun r m' => Paid F k r.2 m' := by
  have h' := h.less (k := k) (m := m) (by omega)
  have wait (x b g) (h : Paid F (k + fee F S (.inl (.inl x))) (.inl (b, g)) m) : Spent (sided doors 0) (waiting F x g) m fun _ m' => k ≤ m' := by
    have l := h.le
    rcases x with z | _ | i | _
    · have : 1 ≤ fee F S (.inl (.inl (.oracle z))) := Nat.le_add_right ..
      exact spent_of (costs_map (costs_oracle z)) (leaves_true _) (by omega) fun _ _ _ _ => by omega
    · exact le_of_add_le_left l
    · exact spent_of (c := 0) (costs_ite (fun _ => costs_map (costs_call _ le_rfl)) trivial) (leaves_true _) (by omega) fun _ _ _ _ => by omega
    · exact le_of_add_le_left l
  rcases x with (x | d) | c <;> rcases s with ⟨_ | _, g⟩ | s
  exacts [spent_map (wait x _ g h) fun _ _ => id, spent_map (wait x _ g h) fun _ _ => id, spent_map (spent_playing test x k s.2 m h) fun _ _ => id,
    h', ⟨Nat.zero_le _, fun _ => ⟨0, fun _ => ⟨∅, le_rfl, fun _ => False.elim⟩, fun _ => ⟨∅, le_rfl, fun _ => False.elim⟩,
      le_of_eq_of_le (by simp [due, requested]) h'.le⟩⟩,
    h', fun _ _ => h', h', h']
theorem spent_up {p : Over L kem α} {m P} (h : Spent (sided doors 0) p m P) : Spent (sided hatches 0) (p.via Edge.up) m P := by
  induction p generalizing m with
  | ret => exact h
  | draw q k ih => exact fun b u => ih b (h b u)
  | ask x k ih => rcases x with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- A host that keeps a graded invariant. -/
theorem spent_serve {w : Q → ℕ} {w' : Q' → ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (Inv : ℕ → σ → ℕ → Prop)
    (less : ∀ k k' s n, k ≤ k' → Inv k' s n → Inv k s n) (host : ∀ x k s n, Inv (k + w x) s n → Spent w' (h x s) n fun r m => Inv k r.2 m)
    (p : Prog Q R α) : ∀ K s n, Whole.Costs w p K → Inv K s n → Spent w' (p.serve h s) n fun _ _ => True := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => trivial
  | draw d f ih => exact fun K s n c v y hy => ih y K s n (c y hy) v
  | ask x f ih =>
    exact fun K s n c v => (host x (K - w x) s n (less _ _ _ _ (by have := c.1; omega) v)).bind fun r m u => ih r.1 _ r.2 m (c.2 r.1) u
/-- The players around a program, on any answers of the stores and of their own oracles. -/
theorem costs_players {A : Adversary F S} {h : ℕ} {n : L.Place → ℕ} (a : ∀ i, Law.Calls (isOracle F) (A i) h)
    (b : ∀ i r, Law.Calls (isRequest F r) (A i) (n r)) (i) : let P := players F S test pass fin lost
    Whole.Costs (sided hatches 0) (P.first i >>= fun y => (A y.1).serve P.host y.2 >>= fun r => P.last r.1 r.2) (h + 2 ^ 10 * ∑ r, n r) := by
  intro P
  obtain ⟨e₁, e₂, e₃⟩ := Edge.players_eq F S test pass fin lost
  have fees (i) : Whole.Costs (fee F S) (A i) (h + 2 ^ 10 * ∑ r, n r) :=
    ((Whole.costs_of_calls (d := 1) (a i) fun _ => (one_mul _).ge).plus (costs_of_many (fun _ => 1024) (b i))).mono
      (by rw [← mul_sum]; omega)
  refine Spent.costs (P := fun _ _ => True) (Spent.bind (P := fun y m => Paid F (h + 2 ^ 10 * ∑ r, n r) y.2 m) ?_ fun y m u => ?_)
  · exact e₁ i ▸ spent_up (spent_map (spent_of (c := 0) (costs_map (costs_side _ _ fun _ => costs_call _ le_rfl)) (leaves_true _)
      (Nat.zero_le _) fun _ _ _ l => l) fun _ _ => id)
  refine (spent_serve (Paid F) (fun _ _ _ _ l v => v.less (by omega)) (fun x k s m v => ?_) _ _ _ m (fees y.1) u).bind fun r m _ => ?_
  · by_cases o : ∃ z, x = .inl (.inl (.oracle (.inr z)))
    · obtain ⟨z, rfl⟩ := o
      have : 1 ≤ fee F S (.inl (.inl (.oracle (.inr z)))) := Nat.le_add_right ..
      have p := paired_le z.2
      have l := v.le
      exact ⟨p.trans (by omega), fun _ => v.less (show k + m ≤ _ + (m - paired z.2) by omega)⟩
    · exact e₃ x s (not_exists.1 o) ▸ spent_up (spent_players test pass fin lost x k s m v)
  · refine e₂ r.1 r.2 ▸ spent_up (spent_of (c := 0) ?_ (leaves_true _) (Nat.zero_le _) fun _ _ _ _ => trivial)
    rcases r with ⟨_, _ | ⟨_ | _, s⟩⟩
    exacts [trivial, trivial, costs_side _ _ fun _ => costs_call _ le_rfl]
end Graupel.Reshare.Moves.Steady.Walk.Count
