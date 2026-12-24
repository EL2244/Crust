import Graupel.Adaptive.Whole.Proof.HopCount
import Graupel.Resets.Proof.HopTools
import Graupel.Resets.Proof.Plan
/-! # Graupel under copies: the calls below the layer imitate -/
noncomputable section
namespace Graupel.Resets.Wide
open Graupel.Falls.Wide (pay_less spent_and)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls Judge
variable {α : Type} {E : Evaluator} (P : Setting E) (d s g : ℕ)

/-- The weights below, and a count with φ set aside. -/
abbrev weights : Sums.Call ⊕ Cell → ℕ := Whole.sided (Sums.Call.rate d s g) 0
abbrev Pay (φ c : ℕ) (p : Below α) : Prop := (countJudge (weights d s g)).Still (fun k n => φ + k ≤ n) c p p
variable {d s g} {φ : ℕ}
theorem pay_below (x : Sums.Call) : Pay d s g φ (x.rate d s g) (below x) :=
  still_count (Whole.costs_call (R := Two Sums.Call.Reply Cell.Ans) (w := weights d s g) (Sum.inl x) le_rfl)
theorem pay_cell (z : Cell) : Pay d s g φ 0 (cell z) :=
  still_count (Whole.costs_call (R := Two Sums.Call.Reply Cell.Ans) (w := weights d s g) (Sum.inr z) le_rfl)
theorem pay_top (z) : Pay d s g φ d (top z) := pay_below (.ora z)
variable (t : Store E) (m : Memory E)
theorem pay_total (x) : Pay d s g φ g (total P m x) := by
  cases x
  exacts [.pure pay_less _, (pay_below (.tell ..)).map _, (pay_below (.lock ..)).map _, (pay_below (.seal ..)).map _]
theorem pay_send (x j) : Pay d s g φ g (t.send P m x j) ∧ Leaves (·.2.tossed = t.tossed) (t.send P m x j) :=
  ⟨.map _ (.ite ((pay_total P m x).map _) (.sample pay_less _)), leaves_map _ fun _ => rfl⟩
theorem pay_settle (W a) : Pay d s g φ g (t.settle P m W a) ∧ Leaves (·.tossed = t.tossed) (t.settle P m W a) :=
  ⟨Still.mono pay_less (c := 0 + g + 0 + 0) ((Still.sample pay_less _).bind fun _ =>
    (Still.each0 pay_less fun _ => .ite (.behind pay_less (fun _ => pay_cell _) _ _ _) (.pure pay_less _)).bind fun _ =>
    (pay_below (.moment _)).bind fun _ => .pure pay_less _) (by omega),
  leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl⟩
/-- The lists whose coin has not come from below. -/
def waiting' (l : List (Task × ByParty Digest)) (t : Store E) : ℕ := #{y ∈ l.toFinset | t.tossed y = none}
theorem due_new {Z : Type} {R : Z → Type} (c stream kept tid L pieces) :
    Leaves (fun r => ∀ y, r = some (.inr y) → y ∈ m.listed ∧ kept y = none) (m.due (R := R) P c stream kept tid L pieces) := by
  unfold Memory.due
  split; · exact nofun
  rename_i y e
  split; · show ∀ _, _ → _; split_ifs <;> nofun
  rename_i k
  split_ifs; swap; · exact nofun
  refine leaves_map _ fun f z u => ?_
  split_ifs at u
  cases u; exact ⟨List.mem_of_find?_eq_some e, k⟩
/-- What is left pays for k more, and for the coins that may still come. -/
abbrev Left (g k : ℕ) (v : View) (t _ : Store E) (n : ℕ) : Prop := g * waiting' v t + k ≤ n
attribute [local irreducible] Gate.State.send in
theorem imitating_follows : Follows (countJudge (weights d s g)) (imitating P) (imitating P) (Left g) ⟨d, d, 0, 0, 2 * g, 0, g, 0⟩ := by
  have still {α : Type} {v : View} {t t' : Store E} {c c'} {p p' : Below α} (h : Pay d s g (g * waiting' v t) c p) (l : c ≤ c') :
      (countJudge (weights d s g)).Still (Left g · v t t') c' p p' :=
    fun k n r => Spent.mono (h.mono pay_less l k n r) fun a _ e => ⟨a, rfl, e.choose_spec.2⟩
  have moves {α : Type} {v : View} {c c'} {p : Store E → Below (α × Store E)} (h : ∀ t, Pay d s g (g * waiting' v t) c (p t) ∧
      Leaves (·.2.tossed = t.tossed) (p t)) (l : c ≤ c') : Moves (countJudge (weights d s g)) (Left g) v c' p p :=
    fun k t _ n r => Spent.mono (spent_and ((h t).1.mono pay_less l k n r) (h t).2) fun a _ e =>
      ⟨a, rfl, by simpa only [Left, waiting', e.2] using e.1.choose_spec.2⟩
  have goes {v : View} {c c'} {p : Store E → Below (Store E)} (h : ∀ t, Pay d s g (g * waiting' v t) c (p t) ∧
      Leaves (·.tossed = t.tossed) (p t)) (l : c ≤ c') : Goes (countJudge (weights d s g)) (Left g) v c' p p :=
    fun k t _ n r => Spent.mono (spent_and ((h t).1.mono pay_less l k n r) (h t).2) fun a _ e =>
      ⟨a, by simpa only [Left, waiting', e.2] using e.1.choose_spec.2⟩
  have sealed' {φ} (z) : Pay d s g φ 0 (sealed z) := .via pay_less (fun z => pay_cell (.seal z)) _
  have z {n : ℕ} : 0 ≤ n := Nat.zero_le n
  refine {
    less := fun _ _ _ _ _ _ => pay_less _ _ _, low := le_rfl, low' := z, low'' := z, up := fun _ _ _ _ => still (pay_top _) le_rfl
    commit := fun _ _ _ _ _ => still (.read pay_less _ sealed' _ _) z
    gate := fun _ t _ a b c e => still (Still.ask pay_less (fun y => pay_cell (.gate y)) t.gate a b c e) z
    lot := fun _ _ _ _ => moves (fun _ => ⟨(Still.lot pay_less _ _ _ _ _).map _, leaves_map _ fun _ => rfl⟩) z
    fix := fun _ _ _ => moves (fun _ => ⟨(Still.lot pay_less _ _ _ _ _).map _, leaves_map _ fun _ => rfl⟩) z
    bare := fun _ _ _ _ => moves (fun _ => ⟨(Still.sample (c := 0) pay_less _).bind fun _ => (Still.opens pay_less _ _ _).map _,
      leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl⟩) z
    «unseal» := fun _ _ _ => moves (fun _ => ⟨(Still.opens pay_less _ _ _).map _, leaves_map _ fun _ => rfl⟩) z
    test := fun _ _ _ _ => moves (fun _ => ⟨(Still.test pay_less _ sealed' _ _ _ _).map _, leaves_map _ fun _ => rfl⟩) z
    settle := fun m _ _ => goes (fun t => pay_settle P t m _ _) (by dsimp only; omega)
    free := fun _ _ _ _ _ => goes (c := 0) (fun _ => ⟨.pure pay_less _, rfl⟩) z
    emit := fun _ _ _ _ => moves (fun _ => ⟨(Still.send pay_less (fun y => pay_cell (.gate y)) _ _ _ _ _).map _, leaves_map _ fun _ => rfl⟩) z
    tell := fun m y => moves (c := g) (fun t => ⟨(pay_send P t m (y.onValue P) _).1.map _,
      leaves_bind (pay_send (d := d) (s := s) (g := g) (φ := 0) P t m _ _).2 fun _ e => e⟩) (by dsimp only; omega)
    close := fun m y v' l' => moves (c := 0 + g + g) (fun t => ⟨(pay_send P t _ (y.onResponse P v') _).1.bind fun r =>
      (pay_send P r.2 _ (y.onLock P v' l') _).1.bind fun _ => .pure pay_less _,
      leaves_bind (pay_send (d := d) (s := s) (g := g) (φ := 0) P t _ _ _).2 fun r e =>
        leaves_bind (pay_send (d := d) (s := s) (g := g) (φ := 0) P r.2 _ _ _).2 fun _ e' => e'.trans e⟩) (by dsimp only; omega)
    grow := fun k v y t _ n r => ?_, frees := rfl, coin := fun m tid L pieces k t _ n r => ?_ }
  · refine Spent.bind (spent_and (still_due (j := countJudge (weights d s g)) (T := fun k n => g * waiting' m.listed t + k ≤ n) pay_less P
      (fun z => pay_cell (.seal (.inr z))) _ m _ tid L pieces k n r) (due_new P m _ _ _ tid L pieces)) ?_
    rintro (_ | c | y) n ⟨⟨_, -, r⟩, new⟩
    · exact Spent.bind (pay_cell (.coin _) k n r) fun a _ e => ⟨(a, t), rfl, e.choose_spec.2⟩
    · exact ⟨(c, t), rfl, r⟩
    · obtain ⟨mem, un⟩ := new y rfl
      have un : t.tossed y = none := Option.map_eq_none_iff.1 un
      have drop (t' : Store E) (u) (e : t'.tossed = update t.tossed y (some u)) : waiting' m.listed t' + 1 ≤ waiting' m.listed t := by
        refine card_lt_card ⟨fun x h => ?_, fun h => ?_⟩
        · simp only [mem_filter, e] at h ⊢
          by_cases c : x = y
          · exact ⟨h.1, c ▸ un⟩
          · exact ⟨h.1, (update_of_ne c ..).symm.trans h.2⟩
        · have := h (mem_filter.2 ⟨List.mem_toFinset.2 mem, un⟩)
          simp [e] at this
      have one : 1 ≤ waiting' m.listed t := (Nat.le_add_left ..).trans (drop { t with tossed := update t.tossed y (some ([], 0, 0)) } _ rfl)
      have pay : g ≤ n := le_trans (by nlinarith) r
      refine ⟨pay, fun a => ⟨(a.getD 0, t), rfl, ?_⟩⟩
      have := Nat.mul_le_mul_left g (drop { t with
        tossed := update t.tossed y (some (pieces, a.getD 0, t.made)), made := t.made + y.1.extra + 1 } _ rfl)
      rw [Nat.mul_add, Nat.mul_one] at this
      exact Nat.le_sub_of_add_le (le_trans ((Nat.add_right_comm ..).trans_le (Nat.add_le_add_right this k)) r)
  · have : waiting' (y :: v) t ≤ waiting' v t + 1 := by
      unfold waiting'; rw [List.toFinset_cons, filter_insert]; split_ifs
      exacts [card_insert_le .., Nat.le_succ _]
    have := Nat.mul_le_mul_left g this
    simp only [Left] at r ⊢; rw [Nat.mul_add] at this; omega
attribute [local irreducible] Common.each in
/-- The start reads three oracles and asks for at most 128 shares. -/
theorem first_spent (F : Primitives E) (n N C i K) : Spent (weights d s g) ((imitate F n N C).first i) (K + (3 * d + 128 * g))
    fun y l => g * waiting' y.2.2.1.listed y.2.2.2 + (0 + K) ≤ l := by
  have shares : Pay d s g 0 (128 * g) (each 128 fun k => if k ∈ C then below (.fall k) else pure none) :=
    .each pay_less fun k => .ite (pay_below (.fall k)) (.pure pay_less _)
  refine Spent.bind (pay_top (φ := 0) _ (K + 128 * g + d + d) _ (by omega)) fun _ _ ⟨_, _, r⟩ => ?_
  refine Spent.bind (pay_top (φ := 0) _ (K + 128 * g + d) _ r) fun _ _ ⟨_, _, r⟩ => ?_
  refine Spent.bind (pay_top (φ := 0) _ (K + 128 * g) _ r) fun _ _ ⟨_, _, r⟩ => ?_
  refine Spent.bind (shares K _ r) fun _ l ⟨_, _, r⟩ _ _ => ?_
  show g * 0 + (0 + K) ≤ l
  exact (Nat.zero_add _).trans_le r
end Graupel.Resets.Wide
namespace Graupel.Resets
open Common Common.Hop Graupel.Proof Graupel.Falls Graupel.Resets.Wide
theorem imitated : Imitated := fun E F n N C B q m d s g h h' i => by
  let ρ : Rates := ⟨d, d, 0, 0, 2 * g, 0, g, 0⟩
  refine (costs_run (imitate F n N C) (w := ρ.of) (fun k y n => g * waiting' y.2.1.listed y.2.2 + k ≤ n) (b := 0)
    (K := d * q + (32 * d + 3 * g) * m) (N := d * q + (32 * d + 3 * g) * m + (3 * d + 128 * g))
    (fun _ _ _ _ => Falls.Wide.pay_less _ _ _) (fun x k y l r => ?_) (fun _ _ _ _ => trivial) (fun i => (costs_of_two (h i) (h' i)).weaken
      (fun x => by unfold Rates.of; split_ifs <;> dsimp only [ρ] <;> omega) le_rfl) i (first_spent F n N C i _)).mono (by nlinarith)
  exact Spent.bind ((imitating_follows ⟨⟨F, n, N, y.1.1⟩, C, y.1.2⟩).serve x y.2.1 k y.2.2 y.2.2 l r) fun _ _ e => e.choose_spec.2.2
end Graupel.Resets
