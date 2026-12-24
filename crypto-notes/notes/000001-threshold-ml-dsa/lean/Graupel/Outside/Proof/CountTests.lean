import Graupel.Outside.Proof.CountLift
import Graupel.Outside.Proof.CountMoves
/-! The tests of the forger of vouchers, by the caps on blocks and attempts -/
noncomputable section
namespace Graupel.Outside.Counts
open Classical Finset Function Common Common.Threshold Common.Hop Form
variable {Λ : Form} {D : Finset Member}

def given {β : Type} : Command types ⊕ β → ℕ | .inl (.other (.inl t)) => t.extra + 1 | _ => 0
theorem started_add (w : Log (Λ.scheme D)) (i r x o n) : Λ.started D (w.add (.step i r x o n)) = given x + Λ.started D w := by
  simp only [started, Log.add, List.map_cons, List.sum_cons]
  congr 1
  rcases x with (_ | _ | _ | _ | (_ | _)) | _ <;> rfl
theorem begun_add {w : Log (Λ.scheme D)} {i r x o n j run c} :
    (w.add (.step i r x o n)).Started j run c ↔ w.Started j run c ∨ (j = i ∧ run = r ∧ x = .inl c) := by
  constructor
  · rintro ⟨o', n', e⟩
    rcases List.mem_cons.1 e with e | e
    · cases e; exact .inr ⟨rfl, rfl, rfl⟩
    · exact .inl ⟨o', n', e⟩
  · rintro (⟨o', n', e⟩ | ⟨rfl, rfl, rfl⟩)
    exacts [⟨o', n', .tail _ e⟩, ⟨o, n, .head _⟩]
theorem attempts_add (w : Log (Λ.scheme D)) (i r x o n o' n') :
    Λ.attempts D (w.add (.step i r x o n)) = Λ.attempts D (w.add (.step i r x o' n')) := by
  simp only [Form.attempts, begun_add]
theorem attempts_finite (w : Log (Λ.scheme D)) : (Λ.attempts D w).Finite := by
  let f : Event (Λ.scheme D) × Attempt → Digest × Attempt := fun y => (match y.1 with
    | .step _ _ (.inl (.sign ⟨_, _, _, .inr b⟩)) .. => b.1 | _ => 0, y.2)
  refine (finite_toSet ((w.events.toFinset ×ˢ univ).image f)).subset ?_
  rintro ⟨rid, a⟩ ⟨i, run, ⟨h, s, m, _⟩, I, ⟨o, n, e⟩, rfl, -⟩
  exact mem_coe.2 (mem_image.2 ⟨(_, a), mem_product.2 ⟨List.mem_toFinset.2 e, mem_univ _⟩, rfl⟩)
/-- What a move of the game does to the state of its party. -/
def Moved (s : Graupel.State Λ.E) (r : ℕ) (x : Command types ⊕ Input × Λ.Added) (c : ℕ) (s' : Graupel.State Λ.E) : Prop :=
  (∀ r' ≠ r, s'.run r' = s.run r') ∧ (∀ y, Used s y → Used s' y) ∧ ∃ V : Finset (Digest × Attempt),
    (∀ y ∈ V, ¬ Used s y ∧ Used s' y ∧ ∃ q I, x = .inl (.sign q) ∧ q.aux = .inr (y.1, I) ∧ y.2 ∈ I) ∧
    weight (s'.run r) + c ≤ weight (s.run r) + given x + 2 * #V
theorem moved_of {s s' : Graupel.State Λ.E} {r x x' c} (e : input s.secrets (x.map id Prod.fst) = some x')
    (h : Moves s r x' c s') : Moved s r x c s' := by
  obtain ⟨a, b, V, hV, le⟩ := h
  refine ⟨a, b, V, fun y m => ⟨(hV y m).1, (hV y m).2.1, ?_⟩, le.trans (by
    have : gain x' ≤ given x := by
      rcases x with (_ | _ | ⟨_, _, _, _ | ⟨_, _⟩⟩ | _ | (_ | _)) | ⟨y, _⟩
      all_goals try (simp only [Sum.map_inl, Sum.map_inr, id, input] at e; cases e; done)
      · simp only [Sum.map_inl, id, input] at e; split_ifs at e; cases e; rfl
      · simp only [Sum.map_inl, id, input] at e; cases e; rfl
      · cases y <;> simp only [Sum.map_inr, input] at e <;> cases e <;> rfl
    omega)⟩
  obtain ⟨S, I, msg, rfl, u⟩ := (hV y m).2.2
  rcases x with (_ | _ | ⟨_, _, _, _ | ⟨_, _⟩⟩ | _ | (_ | _)) | ⟨z, _⟩
  all_goals try (simp only [Sum.map_inl, Sum.map_inr, id, input] at e; cases e)
  · simp only [Sum.map_inl, id, input] at e; split_ifs at e; cases e; exact ⟨_, I, rfl, rfl, u⟩
  · cases z <;> simp only [Sum.map_inr, input] at e <;> cases e
theorem move_pays (i r x) (u : Λ.State) : ∃ c, Law.Calls tests (Λ.move i r x u) (c * #Λ.lists.members) ∧
    c ≤ weight (u.base.run r) ∧ Leaves (fun z => Moved u.base r x c z.2.base) (Λ.move i r x u) := by
  unfold move
  cases e : input u.base.secrets (x.map id Prod.fst) with
  | none => exact ⟨0, trivial, Nat.zero_le _, fun _ _ => rfl, fun _ v => v, ∅, by simp, by simp⟩
  | some x' =>
    have pays {p} (h : Pays u r x' p) : ∃ c, Law.Calls tests p (c * #Λ.lists.members) ∧
        c ≤ weight (u.base.run r) ∧ Leaves (fun z => Moved u.base r x c z.2.base) p :=
      h.imp fun c v => ⟨v.1, v.2.1, leaves_mono v.2.2 fun _ => moved_of e⟩
    rcases x with x | ⟨x, y⟩
    · exact pays asBase_pays
    · simp only [Option.elim]
      split_ifs
      exacts [pays step_pays, pays asBase_pays]
/-- The budget m covers what runs under way may test and what the caps leave open. -/
def Budget (g : Log (Λ.scheme D) × (Party → Λ.State) × List (Hashed Λ.V Λ.W.Entries)) (m : ℕ) : Prop :=
  ∃ (Rs : Finset (Party × ℕ)) (U : Party → Finset (Digest × Attempt)),
    (∀ y ∉ Rs, weight ((g.2.1 y.1).base.run y.2) = 0) ∧
    (∀ i, ∀ y ∈ U i, y ∈ Λ.attempts D g.1 ∧ Used (g.2.1 i).base y) ∧
    Λ.started D g.1 ≤ 2 ^ 64 ∧ (Λ.attempts D g.1).ncard ≤ 2 ^ 60 ∧
    #Λ.lists.members * (∑ y ∈ Rs, weight ((g.2.1 y.1).base.run y.2) + (2 ^ 64 + 2 ^ 68)) ≤
      m + #Λ.lists.members * (Λ.started D g.1 + 2 * ∑ i, #(U i))
theorem Budget.mono {g m m'} (h : Budget (Λ := Λ) (D := D) g m) (l : m ≤ m') : Budget g m' := by
  obtain ⟨Rs, U, a, b, c, d, e⟩ := h
  exact ⟨Rs, U, a, b, c, d, by omega⟩
theorem arith {N m m' c A old new K S g U V : ℕ} (h : N * (A + old + K) ≤ m + N * (S + 2 * U)) (w : new + c ≤ old + g + 2 * V)
    (l : m - c * N ≤ m') : N * (A + new + K) ≤ m' + N * (g + S + 2 * (U + V)) := by
  have := Nat.mul_le_mul_left N w
  simp only [Nat.mul_add, Nat.mul_comm c N] at *
  omega
theorem arith' {N m c A old K S U : ℕ} (h : N * (A + old + K) ≤ m + N * (S + 2 * U)) (w : c ≤ old) (l : S + 2 * U ≤ K) :
    c * N ≤ m := by
  have := Nat.mul_le_mul_left N w; have := Nat.mul_le_mul_left N l
  simp only [Nat.mul_add, Nat.mul_comm c N] at *
  omega
theorem budget_step {w : Log (Λ.scheme D)} {s : Party → Λ.State} {l m i r x c} (h : Budget (w, s, l) m)
    (ok : (Λ.model D).allows w i r x) (le : c ≤ weight ((s i).base.run r)) : c * #Λ.lists.members ≤ m ∧
    ∀ (u : Λ.State) o n m', Moved (s i).base r x c u.base → m - c * #Λ.lists.members ≤ m' →
      Budget (w.add (.step i r x o n), update s i u, l) m' := by
  obtain ⟨Rs, U, out, used, caps, caps', sum⟩ := h
  dsimp only at out used caps caps' sum
  have split (f : Party × ℕ → ℕ) : ∑ y ∈ insert (i, r) Rs, f y = ∑ y ∈ Rs.erase (i, r), f y + f (i, r) := by
    rw [← sum_erase_add _ _ (mem_insert_self (i, r) Rs), erase_insert_eq_erase]
  rw [← sum_insert_of_eq_zero_if_notMem (a := (i, r)) (out _), split] at sum
  have few (j) : #(U j) ≤ 2 ^ 60 := by
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard (fun y m => (used j y m).1) (attempts_finite w)).trans caps'
  have all : ∑ j, #(U j) ≤ 128 * 2 ^ 60 := (sum_le_card_nsmul _ _ _ fun j _ => few j).trans (by simp)
  refine ⟨arith' sum le (by omega), fun u o n m' ⟨frame, keeps, V, hV, pay⟩ l' => ?_⟩
  have grows {y} (m : y ∈ Λ.attempts D w) : y ∈ Λ.attempts D (w.add (.step i r x o n)) := by
    obtain ⟨j, run, q, I, a, b⟩ := m
    exact ⟨j, run, q, I, begun_add.2 (.inl a), b⟩
  have same (y : Party × ℕ) (ne : y ≠ (i, r)) : (update s i u y.1).base.run y.2 = (s y.1).base.run y.2 := by
    obtain ⟨j, r'⟩ := y
    by_cases e : j = i
    · subst e; rw [update_self]; exact frame r' fun e => ne (by rw [e])
    · rw [update_of_ne e]
  refine ⟨insert (i, r) Rs, update U i (U i ∪ V), fun y m => ?_, fun j y m => ?_, ?_, ?_, ?_⟩
  · rw [mem_insert, not_or] at m
    exact (congrArg weight (same y m.1)).trans (out y m.2)
  · by_cases e : j = i
    · subst e
      simp only [update_self] at m ⊢
      rcases mem_union.1 m with m | m
      · exact ⟨grows (used j y m).1, keeps y (used j y m).2⟩
      · obtain ⟨-, b, q, I, e, a⟩ := hV y m
        exact ⟨⟨j, r, q, I, begun_add.2 (.inr ⟨rfl, rfl, e⟩), a⟩, b⟩
    · simp only [update_of_ne e] at m ⊢
      exact ⟨grows (used j y m).1, (used j y m).2⟩
  · exact (started_add w i r x o n).trans_le ((started_add w i r x _ _).symm.trans_le ok.1)
  · exact (congrArg Set.ncard (attempts_add w i r x o n _ _)).trans_le ok.2
  · have apart : Disjoint (U i) V := disjoint_left.2 fun y a b => (hV y b).1 (used i y a).2
    have more : ∑ j, #(update U i (U i ∪ V) j) = ∑ j, #(U j) + #V := by
      rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => #(U j)) (mem_univ i), update_self, card_union_of_disjoint apart,
        sum_congr rfl fun j m => by rw [update_of_ne (ne_of_mem_erase m)], add_assoc]
    dsimp only
    rw [split, more, started_add, sum_congr rfl fun y m => congrArg weight (same y (ne_of_mem_erase m)), update_self]
    exact arith sum pay l'
theorem hosting_tests (seen x g m) (h : Budget g m) : Law.Spends (Sum.elim Vouchers.Use.isTest fun _ => false)
    (Λ.hosting D down boxed seen x g) m fun r m' => Budget r.2 m' := by
  obtain ⟨w, s, l⟩ := g
  have still {β : Type} {p : Under Λ β} (q : Law.Calls (Sum.elim Vouchers.Use.isTest fun _ => false) p 0) :
      Law.Spends (Sum.elim Vouchers.Use.isTest fun _ => false) p m fun _ m' => ∀ l', Budget (w, s, l') m' :=
    Law.spends_of_calls q (Nat.zero_le _) fun _ _ u _ => Budget.mono h (by simpa using u)
  rcases x with (z | z) | ⟨i, r, x⟩ | i | ⟨i, x⟩
  · exact Law.spends_map.2 ((still (down_quiet z)).imp fun _ _ u => u l)
  · exact Law.spends_map.2 ((still (boxed_calls _)).imp fun _ _ u => u l)
  · simp only [Form.hosting]
    split_ifs with ok
    swap
    · exact h
    obtain ⟨c, calls, le, leaves⟩ := move_pays i r x (s i)
    obtain ⟨fits, next⟩ := budget_step h ok.2.1 le
    refine Law.spends_map.2 (spends_of_both (calls_via_one calls fun v => calls_no down_quiet _ _ v ?_) (leaves_via _ leaves) fits
      fun z m' u v => next _ _ _ _ u v)
    rintro _ rfl
    exact boxed_calls _
  · exact h
  · simp only [Form.hosting]
    split_ifs with ok
    swap
    · exact h
    exact Law.spends_map.2 ((still (calls_resource (k := 0) (a := 0) down_quiet (fun _ _ => boxed_calls _)
      (fun j m b => (b (ok j m)).elim) ..)).imp fun _ _ u => u _)
theorem budget_start (table) (C : Finset Party) (s : Party → Λ.State) (h : ∀ i r, (s i).base.run r = .idle) :
    Budget (D := D) (⟨table, C.toList.map .corrupt⟩, s, []) (#Λ.lists.members * (2 ^ 64 + 2 ^ 68)) := by
  have none : Λ.attempts D ⟨table, C.toList.map .corrupt⟩ = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun y ⟨_, _, _, _, ⟨_, _, e⟩, _⟩ => ?_
    simp at e
  have zero : Λ.started D ⟨table, C.toList.map .corrupt⟩ = 0 := by
    simp [started, Function.comp_def]
  exact ⟨∅, fun _ => ∅, fun y _ => by dsimp only; rw [h]; rfl, by simp, by dsimp only; omega, by dsimp only; simp [none], by simp⟩
end Graupel.Outside.Counts
namespace Graupel.Outside
open Finset Common Common.Threshold Counts
theorem trueBytes_counts : ∀ (Λ : Form) D C (A : Λ.Adversary D) qH M Qe x, Bounded Λ D A qH M Qe → let X := Λ.toVouchers D C A x
    Law.Calls Vouchers.Use.isLabel X qH ∧ Law.Calls Vouchers.Use.isVouch X Qe ∧
    Law.Calls Vouchers.Use.isTest X (#Λ.lists.members * (2 ^ 64 + 2 ^ 68)) := fun _ _ C A _ _ _ x b =>
  ⟨toVouchers_calls C A x fun _ _ _ => calls_serve_one (hosting_labels x) (b _).1 _,
    toVouchers_calls C A x fun _ _ _ => calls_serve_one (hosting_vouches x) (b _).2.2 _,
    toVouchers_calls C A x fun _ h _ => calls_serve_budget (hosting_tests x) _ (budget_start _ C _ fun i => (h i).1)⟩
end Graupel.Outside
