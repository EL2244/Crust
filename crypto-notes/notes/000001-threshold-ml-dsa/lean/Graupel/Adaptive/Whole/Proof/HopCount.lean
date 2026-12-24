import Graupel.Adaptive.Whole.Proof.HopTools
import Graupel.Adaptive.Whole.Proof.Plan
/-! # The calls below the layer imitate -/
noncomputable section
namespace Graupel.Falls.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge
variable {α : Type} {E : Evaluator} (P : Setting E) (d s g : ℕ)

/-- The weights below, and a count with φ set aside. -/
abbrev weights : Sums.Call ⊕ Cell → ℕ := Whole.sided (Sums.Call.rate d s g) 0
abbrev Pay (φ c : ℕ) (p : Below α) : Prop := (countJudge (weights d s g)).Still (fun k n => φ + k ≤ n) c p p
variable {d s g} {φ : ℕ}
theorem pay_less : ∀ k k' n : ℕ, k ≤ k' → φ + k' ≤ n → φ + k ≤ n := fun _ _ _ _ _ => by omega
theorem pay_below (x : Sums.Call) : Pay d s g φ (x.rate d s g) (below x) :=
  still_count (Whole.costs_call (R := Two Sums.Call.Reply Cell.Ans) (w := weights d s g) (Sum.inl x) le_rfl)
theorem pay_cell (z : Cell) : Pay d s g φ 0 (cell z) :=
  still_count (Whole.costs_call (R := Two Sums.Call.Reply Cell.Ans) (w := weights d s g) (Sum.inr z) le_rfl)
theorem pay_top (z) : Pay d s g φ d (top z) := pay_below (.ora z)
theorem pay_looked (z) : Pay d s g φ s (looked z) := (pay_below (.look z)).map _
variable (t : Store E) (m : Memory E)
theorem pay_pad (z) : Pay d s g φ 0 (t.pad z) := .elim (pay_cell (.pad z)) fun _ => .pure pay_less _
theorem pay_toward (x D j) : Pay d s g φ 0 (t.toward P x D j) := .among pay_less (pay_pad t) _ _ _
/-- The price of a sum from below. -/
def Input.price (s g : ℕ) : Input E → ℕ | .response .. => g + 256 * s | _ => g
theorem price_le (x : Input E) : x.price s g ≤ g + 256 * s := by cases x <;> simp [Input.price]
theorem pay_total (x H) : Pay d s g φ (x.price s g) (t.total P m x H) := by
  cases x
  · exact .pure pay_less _
  · exact (pay_below (.tell ..)).map _
  · exact (pay_below (.lock ..)).map _
  · refine Still.mono pay_less (c := 0 + 128 * (2 * s) + g) ((pay_below (.seal ..)).bind fun _ =>
      (Still.each pay_less fun _ => ?_).bind fun _ => .pure pay_less _) (by simp only [Input.price]; omega)
    split
    exacts [.ite ((Still.nonce pay_less P pay_looked _ _).map _) (.pure pay_less _), .pure pay_less _]
theorem pay_send (x j) : Pay d s g φ (x.price s g) (t.send P m x j) ∧ Leaves (·.2.tossed = t.tossed) (t.send P m x j) := by
  unfold Store.send; dsimp only
  split_ifs
  · exact ⟨Still.mono pay_less (c := 0 + _) (((pay_total P t m x _).map _).bind fun _ => (pay_toward P t _ _ _).map _) (by omega),
      leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl⟩
  · exact ⟨Still.mono pay_less (c := 0 + 0) ((Still.sample pay_less _).bind fun _ => (pay_toward P t _ _ _).map _) (by omega),
      leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl⟩
theorem pay_settle (W a) : Pay d s g φ g (t.settle P m W a) ∧ Leaves (·.tossed = t.tossed) (t.settle P m W a) :=
  ⟨Still.mono pay_less (c := 0 + g + 0 + 0 + 0) ((Still.sample pay_less _).bind fun _ =>
    (Still.each0 pay_less fun _ => .ite (pay_toward P t _ _ _) (.pure pay_less _)).bind fun _ =>
    (Still.each0 pay_less fun _ => .ite (.behind pay_less (fun _ => pay_cell _) _ _ _) (.pure pay_less _)).bind fun _ =>
    (pay_below (.moment _)).bind fun _ => .pure pay_less _) (by omega),
  leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
    leaves_bind (leaves_true _) fun _ _ => rfl⟩
theorem pay_unseal (h u) : Pay d s g φ (2 * s) (t.unseal P h u) ∧ Leaves (·.2.tossed = t.tossed) (t.unseal P h u) :=
  ⟨Still.mono pay_less (c := 0 + (0 + 0 + 2 * s)) (Still.bind (.elim ((Still.nonce pay_less P pay_looked _ _).bind fun _ =>
    (pay_toward P t _ _ _).bind fun _ => .pure pay_less _) fun _ => .pure pay_less _) fun _ => (Still.opens pay_less _ _ _).map _) (by omega),
  leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl⟩
theorem pay_sync (x i) : Pay d s g φ (5 * d + 256 * s + g) (t.sync P m x i) ∧ Leaves (·.tossed = t.tossed) (t.sync P m x i) := by
  have := price_le (s := s) (g := g) x
  unfold Store.sync; dsimp only
  split_ifs <;> refine ⟨?_, leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl⟩
  · exact Still.mono pay_less (c := 0 + _) (((Still.worth pay_less P pay_looked pay_top _ _ _ _).map _).bind fun _ =>
      (Still.sample pay_less _).map _) (by omega)
  · exact Still.mono pay_less (c := 0 + _) (((pay_total P t m x _).map _).bind fun _ => (Still.sample pay_less _).map _) (by omega)
  · exact Still.mono pay_less (c := 0 + 0) ((Still.sample pay_less _).bind fun _ => (Still.sample pay_less _).map _) (by omega)
theorem spent_and {Q : Type} {R : Q → Type} {w : Q → ℕ} {p : Prog Q R α} {n A} {L : α → Prop} (h : Spent w p n A) (l : Leaves L p) :
    Spent w p n fun a m => A a m ∧ L a := by
  induction p generalizing n with
  | ret a => exact ⟨h, l⟩
  | draw q f ih => exact fun b hb => ih b (h b hb) (l b)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r) (l r)⟩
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
abbrev Left (g k : ℕ) (v : View) (t _ : Store E) (n : ℕ) : Prop := g * waiting' v.2 t + k ≤ n
attribute [local irreducible] Gate.State.send in
theorem imitating_follows : Follows (countJudge (weights d s g)) (imitating P) (imitating P) (Left g)
    ⟨d, max d s, 0, 0, 5 * d + 256 * s + 2 * g, 0, g⟩ := by
  have still {α : Type} {v : View} {t t' : Store E} {c c'} {p p' : Below α} (h : Pay d s g (g * waiting' v.2 t) c p) (l : c ≤ c') :
      (countJudge (weights d s g)).Still (Left g · v t t') c' p p' :=
    fun k n r => Spent.mono (h.mono pay_less l k n r) fun a _ e => ⟨a, rfl, e.choose_spec.2⟩
  have moves {α : Type} {v : View} {c c'} {p : Store E → Below (α × Store E)} (h : ∀ t, Pay d s g (g * waiting' v.2 t) c (p t) ∧
      Leaves (·.2.tossed = t.tossed) (p t)) (l : c ≤ c') : Moves (countJudge (weights d s g)) (Left g) v c' p p :=
    fun k t _ n r => Spent.mono (spent_and ((h t).1.mono pay_less l k n r) (h t).2) fun a _ e =>
      ⟨a, rfl, by simpa only [Left, waiting', e.2] using e.1.choose_spec.2⟩
  have goes {v : View} {c c'} {p : Store E → Below (Store E)} (h : ∀ t, Pay d s g (g * waiting' v.2 t) c (p t) ∧
      Leaves (·.tossed = t.tossed) (p t)) (l : c ≤ c') : Goes (countJudge (weights d s g)) (Left g) v c' p p :=
    fun k t _ n r => Spent.mono (spent_and ((h t).1.mono pay_less l k n r) (h t).2) fun a _ e =>
      ⟨a, by simpa only [Left, waiting', e.2] using e.1.choose_spec.2⟩
  have sealed' {φ} (z) : Pay d s g φ 0 (sealed z) := .via pay_less (fun z => pay_cell (.seal z)) _
  have z {n : ℕ} : 0 ≤ n := Nat.zero_le n
  refine {
    less := fun _ _ _ _ _ _ => pay_less _ _ _, low := le_max_left .., low' := z, up := fun _ _ _ _ => still (pay_top _) le_rfl
    commit := fun _ _ _ _ _ => still (.read pay_less _ sealed' _ _) z
    gate := fun _ t _ a b c e => still (Still.ask pay_less (fun y => pay_cell (.gate y)) t.gate a b c e) z
    other := fun _ _ _ k x _ => still (pay_cell (.prf k x)) z
    edge := fun _ _ _ _ _ => moves (fun t => ⟨(pay_pad t _).map _, leaves_map _ fun _ => rfl⟩) z
    value := fun _ _ => moves (fun _ => ⟨(Still.sample (c := 0) pay_less _).map _, leaves_map _ fun _ => rfl⟩) z
    look := fun _ _ _ _ => still (pay_looked _) (le_max_right ..)
    lot := fun _ _ _ _ _ => moves (fun _ => ⟨(Still.lot pay_less _ _ _ _ _).map _, leaves_map _ fun _ => rfl⟩) z
    fix := fun _ _ _ => moves (fun _ => ⟨(Still.lot pay_less _ _ _ _ _).map _, leaves_map _ fun _ => rfl⟩) z
    bare := fun _ _ _ _ _ => moves (fun _ => ⟨(Still.sample (c := 0) pay_less _).bind fun _ => (Still.opens pay_less _ _ _).map _,
      leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl⟩) z
    «unseal» := fun _ _ _ => moves (fun t => pay_unseal P t _ _) (by dsimp only; omega)
    test := fun _ _ _ _ => moves (fun _ => ⟨(Still.test pay_less _ sealed' _ _ _ _).map _, leaves_map _ fun _ => rfl⟩) z
    settle := fun m _ _ => goes (fun t => pay_settle P t m _ _) (by dsimp only; omega)
    free := fun _ _ _ _ _ => goes (c := 0) (fun _ => ⟨.pure pay_less _, rfl⟩) z
    emit := fun _ _ _ _ => moves (fun _ => ⟨(Still.send pay_less (fun y => pay_cell (.gate y)) _ _ _ _ _).map _, leaves_map _ fun _ => rfl⟩) z
    tell := fun m y => moves (c := g) (fun t => ⟨(pay_send P t m (y.onValue P) _).1.map _,
      leaves_bind (pay_send (d := d) (s := s) (g := g) (φ := 0) P t m _ _).2 fun _ e => e⟩) (by dsimp only; omega)
    close := fun m y v' l' => moves (c := 0 + g + (g + 256 * s)) (fun t => ⟨(pay_send P t _ (y.onResponse P v') _).1.bind fun r =>
      (pay_send P r.2 _ (y.onLock P v' l') _).1.bind fun _ => .pure pay_less _,
      leaves_bind (pay_send (d := d) (s := s) (g := g) (φ := 0) P t _ _ _).2 fun r e =>
        leaves_bind (pay_send (d := d) (s := s) (g := g) (φ := 0) P r.2 _ _ _).2 fun _ e' => e'.trans e⟩) (by dsimp only; omega)
    mark := fun _ i => moves (fun _ => ⟨(pay_below (.fall i)).map _, leaves_map _ fun _ => rfl⟩) (by dsimp only [Sums.Call.rate]; omega)
    sync := fun m _ _ => goes (fun t => pay_sync P t m _ _) (by dsimp only; omega)
    finish := fun v _ k t t' n r => still (v := v) (t := t) (t' := t') (Still.each0 pay_less fun _ =>
      .elim (.sample pay_less _) fun _ => .pure pay_less _) z k n r
    grow := fun k v y t _ n r => ?_, frees := rfl, coin := fun m tid L pieces k t _ n r => ?_ }
  · refine Spent.bind (spent_and (Still.due (j := countJudge (weights d s g)) (T := fun k n => g * waiting' m.listed t + k ≤ n) pay_less P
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
  · have : waiting' (y :: v.2) t ≤ waiting' v.2 t + 1 := by
      unfold waiting'; rw [List.toFinset_cons, filter_insert]; split_ifs
      exacts [card_insert_le .., Nat.le_succ _]
    have := Nat.mul_le_mul_left g this
    simp only [Left] at r ⊢; rw [Nat.mul_add] at this; omega
end Graupel.Falls.Wide
namespace Graupel.Falls
open Common Common.Hop Graupel.Proof Wide
theorem imitated : Imitated := fun E F n N B q m d s g h h' i => by
  let ρ : Rates := ⟨d, max d s, 0, 0, 5 * d + 256 * s + 2 * g, 0, g⟩
  refine (costs_run (imitate F n N) (w := ρ.of) (fun k y n => g * waiting' y.2.1.listed y.2.2 + k ≤ n) (b := 0)
    (K := max d s * q + (37 * d + 256 * s + 3 * g) * m) (N := max d s * q + (37 * d + 256 * s + 3 * g) * m + 3 * d)
    (fun _ _ _ _ => pay_less _ _ _) (fun x k y l r => ?_) (fun _ _ _ _ => trivial) (fun i => (costs_of_two (h i) (h' i)).weaken
      (fun x => by unfold Rates.of; split_ifs <;> dsimp only [ρ] <;> omega) le_rfl) i ?_).mono (by nlinarith)
  · exact Spent.bind ((imitating_follows ⟨F, n, N, y.1⟩).serve x y.2.1 k y.2.2 y.2.2 l r) fun _ _ e => e.choose_spec.2.2
  · generalize max d s * q + (37 * d + 256 * s + 3 * g) * m = K
    refine ⟨by show d ≤ _; omega, fun _ => ⟨by show d ≤ _ - d; omega, fun _ => ⟨by show d ≤ _ - d - d; omega, fun _ => ?_⟩⟩⟩
    show g * 0 + (0 + K) ≤ K + 3 * d - d - d - d
    omega
end Graupel.Falls
