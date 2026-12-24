import Pingo.Statement.Inner
import Pingo.Lasting.Proof.Lines

/-! # Pingo: seats, turns, teams and keepers

Facts on the places of a block, and on the two fixed hidden sets `star` and `kept`. -/
noncomputable section
namespace Pingo.Game
open Finset Function
open Common Coin
variable {Γ : Family}

/-- The sizes of sets on a row. -/
structure Sized (r : Row) : Prop where
  two : 2 ≤ r.f
  half : 2 * r.f + 1 ≤ r.T
  parties : r.T ≤ r.N
  most : r.T ≤ 17
  keepers : r.f + 1 ≤ r.active
  active : r.active ≤ r.T
theorem sized {r : Row} (h : Lasting.OnLine r) : Sized r :=
  let ⟨a, b, c, d, e, f, _⟩ := h.small; ⟨a, b, c, d, e, f⟩
theorem active_pos (r : Lasting.OnLine Γ.row) : 0 < Γ.row.active := by have := (sized r).keepers; omega
theorem nonempty_place (r : Lasting.OnLine Γ.row) : Nonempty (Place Γ) := ⟨⟨0, by have := (sized r).half; omega⟩⟩
theorem nonempty_slot (r : Lasting.OnLine Γ.row) : Nonempty (Slot Γ) := ⟨⟨0, active_pos r⟩⟩
open Classical

/-! ## Turns and seats -/
theorem turns_pos (j : Place Γ) : 0 < Γ.turns := by have := j.pos; unfold Family.turns; split_ifs <;> omega
theorem turns_le (j : Place Γ) : Γ.turns ≤ Γ.row.T := by have := j.pos; unfold Family.turns; split_ifs <;> omega
theorem turnOf_val (j : Place Γ) (b : Serial) : (turnOf j b).val = b % Γ.turns :=
  Nat.mod_eq_of_lt ((Nat.mod_lt _ (turns_pos j)).trans_le (turns_le j))
/-- The place that shows that there are places does not matter. -/
theorem turnOf_indep (j j' : Place Γ) (b : Serial) : turnOf j b = turnOf j' b := rfl
theorem seat_indep (j j' : Place Γ) (n : ℕ) (a : Slot Γ) : Γ.seat j n a = Γ.seat j' n a := rfl
theorem seat_turnOf (i j : Place Γ) (b : Serial) (a : Slot Γ) : Γ.seat i (turnOf j b) a = Γ.seat i b a := by
  simp only [Family.seat, turnOf_val, Nat.mod_mod]
theorem active_turnOf (i j : Place Γ) (b : Serial) : Γ.Active (turnOf j b) i ↔ Γ.Active b i := by
  simp only [Family.Active, seat_turnOf]
theorem actives_turnOf (j : Place Γ) (b : Serial) : Γ.actives (turnOf j b) = Γ.actives b := by
  simp only [Family.actives, active_turnOf]
theorem keepers_turnOf (j : Place Γ) (b : Serial) : Γ.keepers (turnOf j b) = Γ.keepers b := by
  simp only [Family.keepers, seat_turnOf]
theorem team_turnOf (L : Layout Γ) (j : Place Γ) (b : Serial) : L.team (turnOf j b) = L.team b := by
  simp only [Layout.team, actives_turnOf]
theorem uses_turnOf {L : Layout Γ} (j : Place Γ) {b : Serial} (h : b < L.blocks) : L.Uses (turnOf j b) := by
  rw [Layout.Uses, turnOf_val]; exact ⟨Nat.mod_lt _ (turns_pos j), (Nat.mod_le _ _).trans_lt h⟩
theorem seat_injective (r : Lasting.OnLine Γ.row) (j : Place Γ) (n : ℕ) : Injective (Γ.seat j n) := fun a a' e => by
  have h := (sized r).active
  have e' : n % Γ.turns + a ≡ n % Γ.turns + a' [MOD Γ.row.T] := congrArg Fin.val e
  exact Fin.ext ((Nat.ModEq.add_left_cancel' _ e').eq_of_lt_of_lt (a.2.trans_le h) (a'.2.trans_le h))
theorem seat_inj (r : Lasting.OnLine Γ.row) {j j' : Place Γ} {n : ℕ} {a a' : Slot Γ} : Γ.seat j n a = Γ.seat j' n a' ↔ a = a' :=
  (seat_injective r j n).eq_iff
theorem active_seat (j : Place Γ) (n : ℕ) (a : Slot Γ) : Γ.Active n (Γ.seat j n a) := ⟨a, rfl⟩
theorem active_iff (j : Place Γ) {n : ℕ} {i : Place Γ} : Γ.Active n i ↔ ∃ a, Γ.seat j n a = i := Iff.rfl
@[simp] theorem mem_actives {n : ℕ} {j : Place Γ} : j ∈ Γ.actives n ↔ Γ.Active n j := by simp [Family.actives]
theorem mem_keepers (j : Place Γ) {n : ℕ} {i : Place Γ} : i ∈ Γ.keepers n ↔ ∃ a, Keeps a ∧ Γ.seat j n a = i := by
  simp only [Family.keepers, mem_filter, mem_univ, true_and]; rfl
theorem seat_mem_keepers (r : Lasting.OnLine Γ.row) {j : Place Γ} {n : ℕ} {a : Slot Γ} : Γ.seat j n a ∈ Γ.keepers n ↔ Keeps a := by
  rw [mem_keepers j]; exact ⟨fun ⟨_, k, e⟩ => (seat_inj r).1 e ▸ k, fun k => ⟨a, k, rfl⟩⟩
theorem active_of_keeper {n : ℕ} {i : Place Γ} (h : i ∈ Γ.keepers n) : Γ.Active n i :=
  let ⟨a, _, e⟩ := (mem_keepers i).1 h; ⟨a, e⟩
theorem keepers_subset (n : ℕ) : Γ.keepers n ⊆ Γ.actives n := fun _ h => mem_actives.2 (active_of_keeper h)
theorem actives_eq (r : Lasting.OnLine Γ.row) (j : Place Γ) (n : ℕ) : Γ.actives n = univ.map ⟨_, seat_injective r j n⟩ := by
  ext i; simp [active_iff j]
theorem keepers_eq (r : Lasting.OnLine Γ.row) (j : Place Γ) (n : ℕ) :
    Γ.keepers n = (univ.filter Keeps).map ⟨_, seat_injective r j n⟩ := by
  ext i; simp [mem_keepers j]
theorem card_actives (r : Lasting.OnLine Γ.row) (n : ℕ) : #(Γ.actives n) = Γ.row.active := by
  obtain ⟨j⟩ := nonempty_place r; simp [actives_eq r j]
theorem card_keepers (r : Lasting.OnLine Γ.row) (n : ℕ) : #(Γ.keepers n) = Γ.row.f + 1 := by
  obtain ⟨j⟩ := nonempty_place r
  have h := (sized r).keepers
  have : (univ.filter Keeps : Finset (Slot Γ)) = Iic ⟨Γ.row.f, h⟩ := by ext a; simp [Keeps, Fin.le_def]
  rw [keepers_eq r j, card_map, this, Fin.card_Iic]
/-- A sum over the active places is a sum over the slots. -/
theorem sum_actives {M : Type} [AddCommMonoid M] (r : Lasting.OnLine Γ.row) (j : Place Γ) (n : ℕ) (g : Place Γ → M) :
    ∑ p ∈ Γ.actives n, g p = ∑ a, g (Γ.seat j n a) := by rw [actives_eq r j, sum_map]; rfl
theorem sum_actives_filter {M : Type} [AddCommMonoid M] (r : Lasting.OnLine Γ.row) (j : Place Γ) (n : ℕ) (P : Place Γ → Prop)
    (g : Place Γ → M) : ∑ p ∈ Γ.actives n with P p, g p = ∑ a with P (Γ.seat j n a), g (Γ.seat j n a) := by
  simp only [sum_filter, sum_actives r j]

/-! ## Teams -/
section Teams
variable {L : Layout Γ} {C : Finset (Party Γ)}
theorem mem_team {n : ℕ} {i : Party Γ} : i ∈ L.team n ↔ ∃ p, Γ.Active n p ∧ L.S p = i := by simp [Layout.team]
@[simp] theorem place_mem_team {n : ℕ} {p : Place Γ} : L.S p ∈ L.team n ↔ Γ.Active n p := by simp [mem_team]
theorem card_team (r : Lasting.OnLine Γ.row) (L : Layout Γ) (n : ℕ) : #(L.team n) = Γ.row.active := by
  rw [Layout.team, card_map, card_actives r]
theorem team_sdiff (L : Layout Γ) (C : Finset (Party Γ)) (n : ℕ) :
    L.team n \ C = ((Γ.actives n).filter (L.S · ∉ C)).map L.S.toEmbedding := by
  ext i; simp only [mem_sdiff, mem_team, mem_map, mem_filter, mem_actives]
  exact ⟨fun ⟨⟨p, a, e⟩, h⟩ => ⟨p, ⟨a, e ▸ h⟩, e⟩, fun ⟨p, ⟨a, h⟩, e⟩ => ⟨⟨p, a, e⟩, e ▸ h⟩⟩
theorem team_inter (L : Layout Γ) (C : Finset (Party Γ)) (n : ℕ) :
    L.team n ∩ C = ((Γ.actives n).filter (L.S · ∈ C)).map L.S.toEmbedding := by
  ext i; simp only [mem_inter, mem_team, mem_map, mem_filter, mem_actives]
  exact ⟨fun ⟨⟨p, a, e⟩, h⟩ => ⟨p, ⟨a, e ▸ h⟩, e⟩, fun ⟨p, ⟨a, h⟩, e⟩ => ⟨⟨p, a, e⟩, e ▸ h⟩⟩
theorem sum_team_sdiff {M : Type} [AddCommMonoid M] (L : Layout Γ) (C : Finset (Party Γ)) (n : ℕ) (g : Party Γ → M) :
    ∑ i ∈ L.team n \ C, g i = ∑ p ∈ Γ.actives n with L.S p ∉ C, g (L.S p) := by rw [team_sdiff, sum_map]; rfl
theorem sum_team_inter {M : Type} [AddCommMonoid M] (L : Layout Γ) (C : Finset (Party Γ)) (n : ℕ) (g : Party Γ → M) :
    ∑ i ∈ L.team n ∩ C, g i = ∑ p ∈ Γ.actives n with L.S p ∈ C, g (L.S p) := by rw [team_inter, sum_map]; rfl

/-! ## Honest places -/
@[simp] theorem mem_within {p : Place Γ} : p ∈ Seeds.within L.S.toEmbedding C ↔ L.S p ∈ C := by simp [Seeds.within]
theorem card_within (L : Layout Γ) (C : Finset (Party Γ)) : #(Seeds.within L.S.toEmbedding C) ≤ #C :=
  card_le_card_of_injOn L.S (fun _ h => mem_within.1 h) L.S.injective.injOn
/-- More than `f` places hold an honest one. -/
theorem exists_honest (few : #C ≤ Γ.row.f) (L : Layout Γ) {A : Finset (Place Γ)} (h : Γ.row.f < #A) : ∃ p ∈ A, L.S p ∉ C := by
  obtain ⟨p, a, b⟩ := exists_mem_notMem_of_card_lt_card (((card_within L C).trans few).trans_lt h)
  exact ⟨p, a, fun c => b (mem_within.2 c)⟩
theorem exists_honest_keeper (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (L : Layout Γ) (n : ℕ) : ∃ p ∈ Γ.keepers n, L.S p ∉ C :=
  exists_honest few L (by rw [card_keepers r]; omega)
theorem exists_honest_active (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (L : Layout Γ) (n : ℕ) : ∃ p, Γ.Active n p ∧ L.S p ∉ C :=
  let ⟨p, a, b⟩ := exists_honest_keeper r few L n; ⟨p, active_of_keeper a, b⟩
theorem honest_keepers_nonempty (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (L : Layout Γ) (n : ℕ) :
    ((Γ.keepers n).filter (L.S · ∉ C)).Nonempty := let ⟨p, a, b⟩ := exists_honest_keeper r few L n; ⟨p, mem_filter.2 ⟨a, b⟩⟩
theorem honest_actives_nonempty (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (L : Layout Γ) (n : ℕ) :
    ((Γ.actives n).filter (L.S · ∉ C)).Nonempty :=
  let ⟨p, a, b⟩ := exists_honest_active r few L n; ⟨p, mem_filter.2 ⟨mem_actives.2 a, b⟩⟩
/-- The least honest keeper. -/
theorem exists_min_keeper (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (L : Layout Γ) (n : ℕ) :
    ∃ i ∈ Γ.keepers n, L.S i ∉ C ∧ ∀ p : Place Γ, ((Γ.keepers n).filter (L.S · ∉ C)).min = p ↔ p = i := by
  have h := honest_keepers_nonempty r few L n
  have m := mem_filter.1 (min'_mem _ h)
  exact ⟨_, m.1, m.2, fun p => by rw [← coe_min' h, WithTop.coe_eq_coe, eq_comm]⟩

/-! ## The fixed hidden sets -/
theorem hidden_iff {U : Sets Γ.row.T Γ.row.f} : Hidden (Seeds.within L.S.toEmbedding C) U ↔ ∀ p, L.S p ∈ C → p ∈ U.1 :=
  ⟨fun h _ c => h (mem_within.2 c), fun h _ c => h _ (mem_within.1 c)⟩
theorem honest_of_hidden {U : Sets Γ.row.T Γ.row.f} (h : Hidden (Seeds.within L.S.toEmbedding C) U) {p : Place Γ}
    (hp : p ∉ U.1) : L.S p ∉ C := fun c => hp (hidden_iff.1 h p c)
theorem not_hidden {U : Sets Γ.row.T Γ.row.f} {p : Place Γ} (c : L.S p ∈ C) (hp : p ∉ U.1) :
    ¬ Hidden (Seeds.within L.S.toEmbedding C) U := fun h => honest_of_hidden h hp c
theorem nonempty_sets (r : Lasting.OnLine Γ.row) : Nonempty (Sets Γ.row.T Γ.row.f) := by
  have := (sized r).half
  obtain ⟨U, -, h⟩ := exists_subset_card_eq (s := (univ : Finset (Place Γ))) (n := Γ.row.f) (by simp; omega)
  exact ⟨U, h⟩
theorem star_spec (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (L : Layout Γ) :
    #(L.star C) = Γ.row.f ∧ Seeds.within L.S.toEmbedding C ⊆ L.star C := by
  have := (sized r).half
  obtain ⟨U, a, -, b⟩ := exists_subsuperset_card_eq (subset_univ (Seeds.within L.S.toEmbedding C)) ((card_within L C).trans few)
    (by simp; omega)
  exact epsilon_spec (p := fun U => #U = Γ.row.f ∧ Seeds.within L.S.toEmbedding C ⊆ U) ⟨U, b, a⟩
theorem honest_of_not_mem_star (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) {p : Place Γ} (h : p ∉ L.star C) : L.S p ∉ C :=
  fun c => h ((star_spec r few L).2 (mem_within.2 c))
theorem exists_not_mem_star (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (L : Layout Γ) : ∃ p, p ∉ L.star C ∧ L.S p ∉ C := by
  have := (sized r).half
  obtain ⟨p, -, b⟩ := exists_mem_notMem_of_card_lt_card (s := L.star C) (t := univ) (by rw [(star_spec r few L).1]; simp; omega)
  exact ⟨p, b, honest_of_not_mem_star r few b⟩
/-- The set `U*` as a set of `f` places. -/
def starSet (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (L : Layout Γ) : Sets Γ.row.T Γ.row.f := ⟨L.star C, (star_spec r few L).1⟩
theorem hidden_starSet (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (L : Layout Γ) :
    Hidden (Seeds.within L.S.toEmbedding C) (starSet r few L) := (star_spec r few L).2
theorem kept_unique {j : Place Γ} {U V : Sets Γ.row.T Γ.row.f} (h : L.kept C j U) (h' : L.kept C j V) : U = V :=
  Subtype.ext (h.trans h'.symm)
theorem exists_kept (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) {j : Place Γ} (hj : L.S j ∉ C) :
    ∃ U, L.kept C j U ∧ Hidden (Seeds.within L.S.toEmbedding C) U ∧ j ∉ U.1 := by
  have := (sized r).half
  obtain ⟨U, a, c, b⟩ := exists_subsuperset_card_eq (s := Seeds.within L.S.toEmbedding C) (t := univ.erase j)
    (fun p hp => mem_erase.2 ⟨fun e => hj (e ▸ mem_within.1 hp), mem_univ _⟩) ((card_within L C).trans few) (by simp; omega)
  have s := epsilon_spec (p := fun V => #V = Γ.row.f ∧ Seeds.within L.S.toEmbedding C ⊆ V ∧ j ∉ V)
    ⟨U, b, a, fun h => (mem_erase.1 (c h)).1 rfl⟩
  exact ⟨⟨_, s.1⟩, rfl, s.2.1, s.2.2⟩
/-- The set whose piece is kept in each mask of `j`. -/
def keptSet (r : Lasting.OnLine Γ.row) (C : Finset (Party Γ)) (L : Layout Γ) (j : Place Γ) : Sets Γ.row.T Γ.row.f :=
  @epsilon _ (nonempty_sets r) (L.kept C j)
variable (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) {j : Place Γ} (hj : L.S j ∉ C)
include few hj
theorem kept_keptSet : L.kept C j (keptSet r C L j) := epsilon_spec ((exists_kept r few hj).imp fun _ h => h.1)
theorem kept_iff {U : Sets Γ.row.T Γ.row.f} : L.kept C j U ↔ U = keptSet r C L j :=
  ⟨fun h => kept_unique h (kept_keptSet r few hj), fun e => e ▸ kept_keptSet r few hj⟩
theorem hidden_keptSet : Hidden (Seeds.within L.S.toEmbedding C) (keptSet r C L j) :=
  let ⟨_, a, b, _⟩ := exists_kept r few hj; (kept_iff r few hj).1 a ▸ b
theorem not_mem_keptSet : j ∉ (keptSet r C L j).1 :=
  let ⟨_, a, _, b⟩ := exists_kept r few hj; (kept_iff r few hj).1 a ▸ b
end Teams
end Pingo.Game
