import Common.Channels.Proof.Apart.Plan
import Common.Channels.Proof.SameCalls
import Common.Channels.Proof.GlueBudget
import Common.Channels.Proof.LayerBase
/-! # The calls of the simulator and of the program around the channels, with cut sides -/
noncomputable section
namespace Common.Channels.Apart
open Classical Finset Function Common.Threshold Suite Prog
variable {τ : Types} [LinearOrder τ.Id] {O Q α β : Type} {RO : O → Type} {R : Q → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ}
  {Γ : Suite ρ} (bad : τ.Id → Prop)

theorem none_lookup {X Y : Type} [Fintype Y] [Nonempty Y] (T : X → Option Y) (x) : Only (fun _ => False) (lookup T x : Prog Q R _) := by
  unfold lookup; split; exacts [trivial, fun _ => trivial]
theorem none_afresh (c : Cut Γ) (i a T ts) : Only (fun _ => False) (afresh bad c i a T ts : Prog Q R _) :=
  Only.mapM fun y _ => by split_ifs; exacts [fun _ => trivial, trivial]
theorem none_again (i a r) : ∀ l (w : Extra Γ), Only (fun _ => False) (again bad i a r l w : Prog Q R _)
  | [], _ => trivial
  | y :: l, w => by
    rw [again]
    split_ifs
    exacts [(none_lookup ..).bind fun _ => (none_again i a r l _).map _, (none_again i a r l _).map _]
theorem none_remake (i e) (w : Extra Γ) (x m) : Only (fun _ => False) (remake bad i e w x m : Prog Q R _) := by
  unfold remake
  split
  · split_ifs; exacts [fun _ => trivial, trivial]
  · exact (none_afresh ..).map _
  · exact (none_afresh ..).map _
  · exact (none_again ..).map _
  · trivial
theorem emitAll_calls (i n e) : ∀ (l : List (Act ρ Unit Unit)) (s : Sim Γ × Extra Γ),
    (emitAll (emit bad i n e) l s).Calls (fun _ => true) l.length
  | [], _ => trivial
  | x :: l, s => ((emit_one bad i n e s.1 x).bind_le (b := 0) (fun _ => (calls_of_only (none_remake ..)).map) le_rfl).bind_le
      (fun r => (emitAll_calls i n e l r.2).bind_le (fun _ => .pure _ 0) le_rfl) (by simp [add_comm])
theorem sameCalls : SameCalls := fun τ _ O α RO ρ P Γ A b m => by
  refine ⟨fun o step a hA w => ?_, fun hA w => .map (.serve (fun x s => ?_) (hA _) _)⟩
  · have look {β : Type} (p : Looks ρ β) : (looking (P := P) p).Calls (marks o step a) 0 := by
      induction p with
      | ret a => trivial
      | draw p k ih => exact ih
      | ask x k ih => exact ⟨le_rfl, fun _ => ih _⟩
    refine .map ((Prog.Calls.serve (k := 1) (fun x s => ?_) (hA _) _).mono (one_mul m).le)
    rw [one_mul]
    rcases x with (x | ⟨i, n, x⟩ | i | ⟨c, y | y⟩) | p
    · exact ⟨le_rfl, fun _ => trivial⟩
    · refine (look _).bind_le (fun r => ⟨le_rfl, fun o => ?_⟩) (zero_add _).le
      cases o with
      | none => trivial
      | some o => exact (look _).bind_le (fun _ => Prog.Calls.pure _ 0) (Nat.zero_le _)
    · trivial
    · exact ⟨le_rfl, fun _ => trivial⟩
    · rw [answer, Sim.answer]
      split_ifs
      exacts [(look _).map.map, trivial]
    · trivial
  · rcases x with (x | ⟨i, n, x⟩ | i | ⟨c, y | y⟩) | p
    · exact ⟨le_rfl, fun _ => trivial⟩
    · refine (looking_calls (k := 1) (m := 1) (fun _ => le_rfl) ((run_free ..).bind_le (b := 1) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) le_rfl)).bind_le
        (b := b + 2) (fun r => ⟨by simp, fun o => ?_⟩) (by simp; omega)
      cases o with
      | none => trivial
      | some o =>
        refine (looking_calls (k := 1) (m := 1 + b) (fun _ => le_rfl) ((Prog.Calls.call_one _).bind fun h =>
          (emitAll_calls ..).mono (List.length_take_le _ _))).bind_le (fun _ => .pure _ 0) (by simp; omega)
    · trivial
    · exact ⟨le_rfl, fun _ => trivial⟩
    · rw [answer, Sim.answer]
      split_ifs
      exacts [((looking_calls (k := 1) (fun _ => le_rfl) (run_free ..)).mono (by simp)).map.map, trivial]
    · trivial

/-! ## Budgets -/
theorem spent_none {c : Q → ℕ} {p : Prog Q R β} (h : Only (fun _ => False) p) : p.Spent c 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact h.1.elim
theorem spent_serve {Q' σ : Type} {R' : Q' → Type} {c : Q → ℕ} {c' : Q' → ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, (h x s).Spent c' (c x)) {p : Prog Q R α} {n : ℕ} (hp : p.Spent c n) (s : σ) : (p.serve h s).Spent c' n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact spent_mono (spent_bind (hh x s) fun r => ih _ (hp.2 _) _) (by have := hp.1; omega)
theorem spent_via {Q' : Type} {R' : Q' → Type} {c : Q → ℕ} {c' : Q' → ℕ} {h : (x : Q) → Prog Q' R' (R x)}
    (hh : ∀ x, (h x).Spent c' (c x)) {p : Prog Q R α} {n : ℕ} (hp : p.Spent c n) : (p.via h).Spent c' n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact spent_mono (spent_bind (hh x) fun r => ih _ (hp.2 _)) (by have := hp.1; omega)
/-- A weight on the calls of the channels, where cuts weigh nothing. -/
def raised (c : O ⊕ Core Γ → ℕ) : O ⊕ Call Γ → ℕ | .inl y => c (.inl y) | .inr (.inl y) => c (.inr y) | .inr (.inr _) => 0
variable {c : O ⊕ Core Γ → ℕ} (c0 : ∀ x, c (.inl x) = 0) {h k g : ℕ} (ch : ∀ i e, c (.inr (.hear i e)) = h)
  (ce : ∀ i n x, c (.inr (.emit i n x)) = k) (cg : ∀ a y, c (.inr (.prim a y)) ≤ g * (y matches .G ..).toNat)
theorem spent_raise {p : Channels.Around O RO Γ β} {n} (hp : p.Spent c n) : (raise p).Spent (raised c) n :=
  spent_via (fun x => by rcases x with x | x <;> exact ⟨le_rfl, fun _ => trivial⟩) hp
include ch ce in
theorem spent_wrapped (fresh) {Z : Around O RO Γ Prop} {n} (hZ : Z.Spent (raised c) n) : (wrapped bad fresh Z).Spent c n := by
  refine spent_bind (n := 0) (spent_serve (fun x w => ?_) hZ _) fun _ => trivial
  rcases x with x | (⟨i, e⟩ | ⟨i, n, x⟩ | _) | x
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨((ch ..).trans (ch ..).symm).le, fun _ => trivial⟩
  · refine spent_free (spent_none ?_) fun x' => ⟨((ce ..).trans (ce ..).symm).le, fun m =>
      spent_mono (spent_none ((none_remake ..).map _)) (Nat.zero_le _)⟩
    unfold veil; split
    · split_ifs; exacts [fun _ => trivial, trivial]
    · trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
include c0 ch ce cg in
theorem around_spent {M : Model P.onBoard} {C : Finset τ.Id} {win : LogGoal P α} {A : Cutter P Γ α} {n q b : ℕ} (B : Budget A n q b) :
    (around M C win A).Spent (raised c) ((h + k * b) * n + g * q) := by
  refine spent_free (spent_raise (lift_free c0 _)) fun r => spent_bind (n := 0) (spent_serve_two (fun x s => ?_) (B.steps _) (B.hashes _) _)
    fun _ => spent_raise (lift_free c0 _)
  rcases x with x | x
  swap; · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  refine spent_raise ?_
  rcases x with x | ⟨i, m, x⟩ | i | ⟨a, x | x⟩
  · exact ⟨(c0 x).trans_le (Nat.zero_le _), fun _ => trivial⟩
  · rw [Channels.outer]
    split_ifs
    · intro u
      refine spent_mono (m := h + k * b) ⟨(ch _ _).trans_le (Nat.le_add_right _ _), fun ok => ?_⟩ (by simp)
      refine spent_mono (m := 0 + k * b) ?_ (by have := ch i (x.elim (fun _ => .none) (·.2)); omega)
      show Spent c (Prog.bind (Prog.serve _ _ _) _) _
      refine spent_bind_leaves (inner_free c0 _ i ok _ _ _) (inner_length _ i ok _ (B.acts _ _ _ _ _) _) fun r l => ?_
      refine spent_mono (m := k * r.2.1.length + 0) (spent_bind (emits_spent (fun _ _ _ => (ce ..).le) i m r.2.1) fun _ => trivial) ?_
      exact Nat.mul_le_mul_left k (by simpa using l)
    · trivial
  · trivial
  · rw [Channels.outer]
    split_ifs
    · exact spent_free (lift_free c0 _) fun _ => trivial
    · trivial
  · rw [Channels.outer]
    split_ifs
    · exact ⟨(cg a x).trans (by cases x <;> simp), fun _ => trivial⟩
    · trivial
theorem glueBudget (M : Model P.onBoard) (C : Finset τ.Id) (win : LogGoal P α) (A : Cutter P Γ α) : GlueBudget M C win A := fun n q b B => by
  have one := spent_mono (around_spent (c := fun x => (isHear x).toNat) (fun _ => rfl) (h := 1) (k := 0) (g := 0) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ => Nat.zero_le _) B (M := M) (C := C) (win := win)) (show _ ≤ n by simp)
  refine ⟨calls_of_spent ?_, spent_wrapped _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ (spent_mono (around_spent (fun _ => rfl) (h := ρ.N) (k := 1) (g := 1)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ y => by cases y <;> simp [weight]) B) (le_of_eq (by ring))),
    calls_of_spent (spent_wrapped _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ one)⟩
  convert one using 2 with x
  rcases x with x | (_ | _ | _) | x <;> rfl
end Common.Channels.Apart
