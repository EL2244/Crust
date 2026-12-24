import Graupel.Adaptive.Keys.Proof.Imitated
import Graupel.Moves.Proof.NatVault
import Graupel.Moves.Proof.PadWait
import Graupel.Moves.Proof.Plan
/-! # Across resharing: the calls below the layer imitate -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Judge
open Graupel.Falls.Wide (pay_less spent_and)
variable {α : Type} {E : Evaluator} {L : Line} (P : Setting E) (d s g : ℕ)

/-- The weights below, and a count with φ set aside. -/
abbrev weights : Sums.Call L ⊕ Cell L → ℕ := Whole.sided (Sums.Call.rate d s g) 0
abbrev Pay (φ c : ℕ) (p : Below L α) : Prop := (countJudge (weights d s g)).Still (fun k n => φ + k ≤ n) c p p
variable {d s g} {φ : ℕ}
theorem pay_below (x : Sums.Call L) : Pay d s g φ (x.rate d s g) (below x) :=
  still_count (Whole.costs_call (R := Two Sums.Call.Reply Cell.Ans) (w := weights d s g) (Sum.inl x) le_rfl)
theorem pay_cell (z : Cell L) : Pay d s g φ 0 (cell z) :=
  still_count (Whole.costs_call (R := Two Sums.Call.Reply Cell.Ans) (w := weights d s g) (Sum.inr z) le_rfl)
theorem pay_top (z) : Pay d s g φ d (top (L := L) z) := pay_below (.ora z)
theorem pay_looked (z : Place L) : Pay d s g φ s (looked z) := (pay_below (.look z)).map _
variable (t : Store E L) (m : Memory E L)
theorem pay_pad (c z) : Pay d s g φ 0 (t.pad c z) := .elim (pay_cell (.pad c z)) fun _ => .pure pay_less _
theorem pay_toward (x D j) : Pay d s g φ 0 (t.toward P x D j) := .among pay_less (pay_pad t _) _ _ _
/-- The price of a sum from below. -/
def Input.price (s g : ℕ) : Input E L → ℕ | .response .. => g + 256 * s | _ => g
theorem price_le (x : Input E L) : x.price s g ≤ g + 256 * s := by cases x <;> simp [Input.price]
theorem pay_total (x H) : Pay d s g φ (x.price s g) (t.total P m x H) := by
  cases x
  · exact .pure pay_less _
  · exact (pay_below (.tell ..)).map _
  · exact (pay_below (.lock ..)).map _
  · refine Still.mono pay_less (c := 0 + 128 * (2 * s) + g) ((pay_below (.seal ..)).bind fun _ =>
      (Still.each pay_less fun _ => ?_).bind fun _ => .pure pay_less _) (by simp only [Input.price]; omega)
    split
    exacts [.ite ((still_nonce pay_less P pay_looked _ _).map _) (.pure pay_less _), .pure pay_less _]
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
  ⟨Still.mono pay_less (c := 0 + (0 + 0 + 2 * s)) (Still.bind (.elim ((still_nonce pay_less P pay_looked _ _).bind fun _ =>
    (pay_toward P t _ _ _).bind fun _ => .pure pay_less _) fun _ => .pure pay_less _) fun _ => (Still.opens pay_less _ _ _).map _) (by omega),
  leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl⟩
theorem pay_sync (x i) : Pay d s g φ (5 * d + 256 * s + g) (t.sync P m x i) ∧ Leaves (·.tossed = t.tossed) (t.sync P m x i) := by
  have := price_le (s := s) (g := g) x
  unfold Store.sync; dsimp only
  split_ifs <;> refine ⟨?_, leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl⟩
  · exact Still.mono pay_less (c := 0 + _) (((still_worth pay_less P pay_looked pay_top _ _ _ _).map _).bind fun _ =>
      (Still.sample pay_less _).map _) (by omega)
  · exact Still.mono pay_less (c := 0 + _) (((pay_total P t m x _).map _).bind fun _ => (Still.sample pay_less _).map _) (by omega)
  · exact Still.mono pay_less (c := 0 + 0) ((Still.sample pay_less _).bind fun _ => (Still.sample pay_less _).map _) (by omega)
/-- The lists whose coin has not come from below. -/
def waiting' (l : View L) (t : Store E L) : ℕ := #{y ∈ l.toFinset | t.tossed y = none}
theorem due_new {Z : Type} {R : Z → Type} (c stream kept tid l pieces) :
    Leaves (fun r => ∀ y, r = some (.inr y) → y ∈ m.listed ∧ kept y = none) (m.due (R := R) P c stream kept tid l pieces) := by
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
abbrev Left (g k : ℕ) (v : View L) (t _ : Store E L) (n : ℕ) : Prop := g * waiting' v t + k ≤ n
attribute [local irreducible] Falls.Gate.State.send in
theorem imitating_follows : Follows (countJudge (weights (L := L) d s g)) (imitating P) (imitating P) (Left g)
    ⟨d, max d s, 0, 0, 5 * d + 256 * s + 2 * g, 0, g⟩ := by
  have still {α : Type} {v : View L} {t t' : Store E L} {c c'} {p p' : Below L α} (h : Pay d s g (g * waiting' v t) c p) (l : c ≤ c') :
      (countJudge (weights d s g)).Still (Left g · v t t') c' p p' :=
    fun k n r => Spent.mono (h.mono pay_less l k n r) fun a _ e => ⟨a, rfl, e.choose_spec.2⟩
  have moves {α : Type} {v : View L} {c c'} {p : Store E L → Below L (α × Store E L)} (h : ∀ t, Pay d s g (g * waiting' v t) c (p t) ∧
      Leaves (·.2.tossed = t.tossed) (p t)) (l : c ≤ c') : Turns (countJudge (weights d s g)) (Left g) v c' p p :=
    fun k t _ n r => Spent.mono (spent_and ((h t).1.mono pay_less l k n r) (h t).2) fun a _ e =>
      ⟨a, rfl, by simpa only [Left, waiting', e.2] using e.1.choose_spec.2⟩
  have goes {v : View L} {c c'} {p : Store E L → Below L (Store E L)} (h : ∀ t, Pay d s g (g * waiting' v t) c (p t) ∧
      Leaves (·.tossed = t.tossed) (p t)) (l : c ≤ c') : Goes (countJudge (weights d s g)) (Left g) v c' p p :=
    fun k t _ n r => Spent.mono (spent_and ((h t).1.mono pay_less l k n r) (h t).2) fun a _ e =>
      ⟨a, by simpa only [Left, waiting', e.2] using e.1.choose_spec.2⟩
  have sealed' {φ} (z) : Pay d s g φ 0 (sealed (L := L) z) := .via pay_less (fun z => pay_cell (.seal z)) _
  have z {n : ℕ} : 0 ≤ n := Nat.zero_le n
  refine {
    less := fun _ _ _ _ _ _ => pay_less _ _ _, low := le_max_left .., low' := z, up := fun _ _ _ _ => still (pay_top _) le_rfl
    commit := fun _ _ _ _ _ => still (.read pay_less _ sealed' _ _) z
    gate := fun _ t _ a b c e => still (Still.ask pay_less (fun y => pay_cell (.gate y)) t.gate a b c e) z
    edge := fun _ _ _ _ _ _ => moves (fun t => ⟨(pay_pad t _ _).map _, leaves_map _ fun _ => rfl⟩) z
    value := fun _ _ => moves (fun _ => ⟨(Still.sample (c := 0) pay_less _).map _, leaves_map _ fun _ => rfl⟩) z
    look := fun _ _ _ _ => still (pay_looked _) (le_max_right ..)
    give := fun _ _ _ _ => goes (c := 0) (fun _ => ⟨.pure pay_less _, rfl⟩) z
    enter := fun _ _ _ => goes (c := 0) (fun _ => ⟨.pure pay_less _, rfl⟩) z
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
    grow := fun k v y t _ n r => ?_, frees := rfl, coin := fun m tid l pieces k t _ n r => ?_ }
  · refine Spent.bind (spent_and (still_due (j := countJudge (weights d s g)) (T := fun k n => g * waiting' m.listed t + k ≤ n) pay_less P
      (fun z => pay_cell (.seal (.inr z))) _ m _ tid l pieces k n r) (due_new P m _ _ _ tid l pieces)) ?_
    rintro (_ | c | y) n ⟨⟨_, -, r⟩, new⟩
    · exact Spent.bind (pay_cell (.coin _) k n r) fun a _ e => ⟨(a, t), rfl, e.choose_spec.2⟩
    · exact ⟨(c, t), rfl, r⟩
    · obtain ⟨mem, un⟩ := new y rfl
      have un : t.tossed y = none := Option.map_eq_none_iff.1 un
      have drop (t' : Store E L) (u) (e : t'.tossed = update t.tossed y (some u)) : waiting' m.listed t' + 1 ≤ waiting' m.listed t := by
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
open Graupel.Adaptive.After (rate spent_map spent_widen) in
theorem _root_.Graupel.Reshare.Moves.imitated : Imitated := fun S E L F B q m d s g h h' i => by
  let ρ : Rates := ⟨d, max d s, 0, 0, 5 * d + 256 * s + 2 * g, 0, g⟩
  have host (x : Both E L) (k T) (μ : Memory E L) (t l) (r : g * waiting' μ.listed t + (k + priced ρ.of x) ≤ l) : Spent (weights d s g) (match x with
      | .inl x => (fun r => (r.1, T, r.2)) <$> (imitating ⟨F, T⟩).serve ⟨F, T⟩ x (μ, t)
      | .inr y => (fun r => (r, T, μ.stored y r, t)) <$> below (.deal y) : Below L (x.Reply × Table × Memory E L × Store E L)) l
      fun a l => g * waiting' a.2.2.1.listed a.2.2.2 + k ≤ l := by
    rcases x with x | y
    · exact spent_map ((imitating_follows ⟨F, T⟩).serve (P := ⟨F, T⟩) x μ k t t l r) fun _ _ e => e.choose_spec.2.2
    · refine ⟨Nat.zero_le _, fun a => ?_⟩
      obtain ⟨_, e⟩ := stored_held μ y a
      show g * waiting' (μ.stored y a).listed t + k ≤ l
      rw [e]; exact r
  refine (costs_run (imitate L S F) (w := rate (priced ρ.of) g) (fun k y l => match y with
      | .inl t => g * waiting' t.2.2.1.listed t.2.2.2 + k ≤ l | .inr t => g * waiting' t.2.2.1.listed t.2.2.2 + k ≤ l) (b := 0)
    (K := max d s * q + (37 * d + 256 * s + 3 * g) * m) (N := max d s * q + (37 * d + 256 * s + 3 * g) * m + 3 * d)
    ?_ ?_ ?_ (fun i => (costs_of_two (h i) (h' i)).weaken ?_ le_rfl) i ?_).mono (by nlinarith)
  · rintro _ _ (_ | _) _ <;> exact pay_less _ _ _
  · rintro ((x | c) | c) k (⟨b, T, μ, t⟩ | ⟨b, T, μ, t⟩) l r
    · refine spent_map (spent_widen (P := fun a l => g * waiting' a.2.2.1.listed a.2.2.2 + k ≤ l) ?_) fun _ _ u => u
      dsimp only; split_ifs
      · rcases x with x | x; exacts [host (.inl x) k T μ t l r, host (.inr x) k T μ t l r]
      · exact pay_less _ _ _ (Nat.le_add_right ..) r
    · refine spent_map (spent_widen (P := fun a l => g * waiting' a.2.2.1.listed a.2.2.2 + k ≤ l) ?_) fun _ _ u => u
      rcases x with x | x; exacts [host (.inl x) k T μ t l r, host (.inr x) k T μ t l r]
    · have r : g * waiting' μ.listed t + (k + g) ≤ l := r
      cases b
      · exact pay_less _ _ _ (Nat.le_add_right ..) r
      · exact ⟨show g ≤ l by omega, fun _ => show g * waiting' μ.listed t + k ≤ l - g by omega⟩
    · exact pay_less _ _ _ (Nat.le_add_right ..) r
    · have r : g * waiting' μ.listed t + (k + g) ≤ l := r
      cases b
      · exact ⟨show g ≤ l by omega, fun _ => show g * waiting' μ.listed t + k ≤ l - g by omega⟩
      · exact pay_less _ _ _ (Nat.le_add_right ..) r
    · exact pay_less _ _ _ (Nat.le_add_right ..) r
  · rintro _ (_ | ⟨_ | _, _⟩) _ _ <;> trivial
  · rintro (((x | _) | _) | _)
    · show ρ.of x ≤ if Both.isOra (.inl x) then _ else _
      unfold Rates.of; split_ifs <;> dsimp only [ρ] <;> omega
    · exact Nat.zero_le _
    all_goals show g ≤ 37 * d + 256 * s + 3 * g; omega
  · generalize max d s * q + (37 * d + 256 * s + 3 * g) * m = K
    refine ⟨by show d ≤ _; omega, fun _ => ⟨by show d ≤ _ - d; omega, fun _ => ⟨by show d ≤ _ - d - d; omega, fun _ => ?_⟩⟩⟩
    show g * 0 + (0 + K) ≤ K + 3 * d - d - d - d
    omega
end Graupel.Reshare.Moves.Wide
