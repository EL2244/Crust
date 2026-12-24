import ExactSeeds.SlotBatch.Witness.Orders
import ExactSeeds.SlotBatch.Proof.Prep.Passes
import ExactSeeds.SlotBatch.Proof.Prep.Stocked
/-! # Witness: batches of 36 attempts among 25 holders on nine slots -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Full
open Classical Finset Prep Prep.Design
open Batch
open Common hiding shown
open SeedEngine.Setting (Counts Call real bound sampler)
open SeedEngine.Witness (Digest)
open ExactSeeds.Prep.Design (counted)
open ExactSeeds.Witness (layouts)
open scoped ENNReal BigOperators

variable (κ : Eight) (A : Mat) (lever : Bool)
theorem pattern_drops : (pattern κ A).Drops := let h := drops κ A; ⟨h.nonces, h.digits, h.rounds, h.masks⟩
/-- **The premises of the claims on the engine hold on nine slots,** among 25 holders, for each matrix and each corrupt set within a set of
eight. Drops go by slot, gates keep to slots, and a slot has at most 1,803,711 nodes and 5,279,619 products. Each request of the profile
has an order of Table 1 with 36 attempts, four in each slot, a link, all holders as preparers and targets, a check with no fold, and 142 rounds
before Verdict. All lines of digits lie in one stock. -/
theorem realized_met : let D := design κ A; let X := profile κ A lever; let Λ := ruled κ A lever; let node := (circuit κ A).node
    D.Ok ∧ D.Sound ∧ (picker κ A lever).Serves X ∧ (∀ c ∈ X.used, q ^ 11 ≤ SeedEngine.residues (D.setting.ring c).Λ) ∧
    D.setting.Paired 256 ∧ D.setting.Rings 256 X.used ∧ X.width = 26 ∧ Fintype.card D.base.H = 25 ∧ D.base.f = 8 ∧
    D.base.corrupt = κ.C ∧ Fintype.card D.base.σ = 9 ∧ D.A = A ∧ D.batch.slots = ExactSeeds.design ∧
    (Λ.Drops ∧ Λ.Steady ∧ Λ.Keeps (fun _ => node) ∧ Λ.top ≠ none ∧ (Λ.spread ≠ none ↔ lever)) ∧
    (∀ r u, u ≠ (.low, false) → D.digits r u = 0) ∧
    (∀ s, #{x | node x = s} ≤ 1803711 ∧ ∀ r, ∑ x with node x = s, (D.prods r x).length ≤ 5279619) ∧
    Fintype.card D.setting.Place ≤ 2 ^ 30 ∧
    ∀ x z, X.parse x = some z → ∃ y ∈ (picker κ A lever).get z.prog, y.Table Λ node ∧ y.r.attempts.length = 36 ∧
      (∀ s : Fin 9, #{a : Fin 55575 | a.val < 36 ∧ y.slots.carried a = s} = 4) ∧ z.prog.Linked ∧ z.prog.preparers = univ ∧
      z.prog.targets = univ ∧ (∀ c, ¬ z.prog.Folds c) ∧ z.prog.last = 142 := by
  let d := drops κ A
  let k := (circuit κ A).keeps
  refine ⟨design_ok κ A, Proof.deals _ _ (design_ok κ A), serves κ A lever, least κ A lever, setting_paired κ A, rings κ A lever, rfl,
    Fintype.card_fin 25, rfl, rfl, Fintype.card_fin 9, rfl, rfl,
    ⟨⟨d.1, d.2, d.3, d.4⟩, fun _ _ => ⟨rfl, rfl, rfl⟩, ⟨k.1, k.2, k.3, k.4⟩, nofun, by cases lever <;> simp⟩,
    fun r u h => by simp [paired, h], (circuit κ A).small, places_le κ A,
    fun x z h => ?_⟩
  obtain ⟨b, rid, e, get⟩ := get_parse κ A lever h
  refine ⟨_, get, table .., rfl, fun s => Eq.trans ?_ (card_slot 4 s), e ▸ linked .., e ▸ rfl, e ▸ rfl, e ▸ fun _ f => f rfl,
    e ▸ last_eq ..⟩
  refine card_bij (fun a _ => a.val) (fun a h => ?_) (fun _ _ _ _ => Fin.ext) fun a h => ?_
  · exact mem_filter.2 ⟨mem_range.2 (mem_filter.1 h).2.1, (mem_filter.1 h).2.2⟩
  · have := mem_range.1 (mem_filter.1 h).1
    exact ⟨⟨a, by omega⟩, mem_filter.2 ⟨mem_univ _, this, (mem_filter.1 h).2⟩, rfl⟩
theorem framed_round {N : ℕ} {D : Design N} (R : Room D) (y : D.Order) (p) : (program (R.framed y)).round p = D.when y.r p := rfl
/-- **Bundles are filled slot by slot.** All kept and open places are packed, eight bits or one residue to a slot of a bundle. The bundles of
a ring and round are numbered from 0. A place stands in bundle `i` only if more than `8 i` bits, or more than `i` residues, share its ring,
round and slot. -/
theorem bundles_met (b rid) : let P := program (order κ A lever b rid 0)
    (∀ p, P.Checked p → P.bundle p ≠ none) ∧ ∀ p i, P.bundle p = some i → i.2.1.val = P.round p ∧
      i.2.2.val * (if p.ring = .bit then 8 else 1) < #(Lanes.mates P p) := by
  refine ⟨(table κ A lever b rid 0).packed, fun p i h => ?_⟩
  obtain ⟨-, n, e, lt⟩ := (room κ A).framed_back p i h
  obtain ⟨-, r, rfl⟩ := bundleName_some e
  have same := (room κ A).framed_mates (plain κ A lever b rid 0) p
  have lanes (s : Ring) : (room κ A).lanes.lanes s = if s = .bit then 8 else 1 := by cases s <;> simp [room, lanes]
  exact ⟨by rw [order, framed_round]; exact r, by rw [order, same, ← lanes]; exact lt⟩

/-- **Powers are kept for places only.** The first request has 4,176 places of digits, and these keep 146,592 powers. -/
theorem powers_met : (seats (request false) fun P => (layouts P).slots).length = 4176 ∧
    #{x : Use × Fin 55575 × Fin 64 | (program (order κ A lever false 0 0)).Checked (.power x.1 x.2.1 x.2.2)} = 146592 := by
  refine ⟨by decide +kernel, ?_⟩
  have each (u : Use) : #{y : Fin 55575 × Fin 64 | y.1.val < (layouts u.1).slots * 36 ∧ 2 ≤ y.2.val ∧ y.2.val < 2 ^ u.bits} =
      (layouts u.1).slots * 36 * (2 ^ u.bits - 2) := by
    rw [← univ_product_univ, filter_product (fun l : Fin 55575 => l.val < (layouts u.1).slots * 36)
      (fun e : Fin 64 => 2 ≤ e.val ∧ e.val < 2 ^ u.bits), card_product, Fin.card_filter_val_lt]
    rcases u with ⟨_ | _ | _, _ | _⟩ <;> decide
  have made (P) : made (order κ A lever false 0 0).r P = 36 := by cases P <;> rfl
  simp only [checked_iff, Active, Design.count, made]
  rw [card_filter, Fintype.sum_prod_type]
  simp only [← card_filter]
  refine (sum_congr rfl fun u _ => ?_).trans (show ∑ u : Use, (layouts u.1).slots * 36 * (2 ^ u.bits - 2) = _ by decide)
  convert each u

/-- **Only openings in use are sent.** The first request opens 222,561 places of bits. -/
theorem opens_met : #{x : Opening 55575 | (program (order κ A lever false 0 0)).Checked (.opens x)} = 222561 := by
  have two (a b : ℕ) {k : ℕ} (p : Fin k → Prop) [DecidablePred p] (h : #{e | p e} = b) (ha : a ≤ 55575) :
      ∑ l : Fin 55575, ∑ e : Fin k, (if l.val < a ∧ p e then 1 else 0) = a * b := by
    rw [← Fintype.sum_prod_type', ← card_filter, ← univ_product_univ, filter_product (fun l : Fin 55575 => l.val < a) p, card_product,
      Fin.card_filter_val_lt, h, min_eq_right ha]
  have made (P) : made (order κ A lever false 0 0).r P = 36 := by cases P <;> rfl
  simp only [checked_iff, Active]
  rw [card_filter, ← (proxy_equiv% ExactSeeds.Prep.Opening 55575).sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
  refine (congrArg₂ (· + ·) (x' := 55575 * 3) ?_ (congrArg₂ (· + ·) (x' := ∑ u : Use, 81 * paired u * 4) ?_
    (congrArg₂ (· + ·) (x' := ∑ u : Use, (layouts u.1).slots * 36 * (6 - u.bits))
      (y' := ∑ u : Use, (layouts u.1).slots * 36 * u.bits) ?_ ?_))).trans (by decide)
  · refine Eq.trans (sum_congr rfl fun l _ => sum_congr rfl fun e _ => if_congr ?_ rfl rfl) (two _ 3 (fun _ : Fin 3 => True) (by simp) le_rfl)
    exact (and_iff_left trivial).symm
  · refine sum_congr rfl fun u _ => Eq.trans (sum_congr rfl fun l _ => sum_congr rfl fun e _ => if_congr ?_ rfl rfl)
      (two _ 4 (fun _ : Fin 4 => True) (by simp) (by unfold paired; split_ifs <;> decide))
    exact (and_iff_left trivial).symm
  · refine sum_congr rfl fun u _ => Eq.trans (sum_congr rfl fun l _ => sum_congr rfl fun e _ => if_congr ?_ rfl rfl)
      (two _ _ (fun e : Fin 2 => e.val < 6 - u.bits) ?_ ?_)
    · exact and_congr_left' (by rw [← made u.1]; rfl)
    all_goals rcases u with ⟨_ | _ | _, _ | _⟩ <;> decide
  · refine sum_congr rfl fun u _ => Eq.trans (sum_congr rfl fun l _ => sum_congr rfl fun e _ => if_congr ?_ rfl rfl)
      (two _ _ (fun e : Fin 6 => e.val < u.bits) ?_ ?_)
    · exact and_congr_left' (by rw [← made u.1]; rfl)
    all_goals rcases u with ⟨_ | _ | _, _ | _⟩ <;> decide

/-- The request that carries its kept parts opens 110,538 places of bits. -/
theorem opens_carried (rid) : #{x : Opening 55575 | (program (order κ A lever true rid 0)).Checked (.opens x)} = 110538 := by
  have two (a b : ℕ) {k : ℕ} (p : Fin k → Prop) [DecidablePred p] (h : #{e | p e} = b) (ha : a ≤ 55575) :
      ∑ l : Fin 55575, ∑ e : Fin k, (if l.val < a ∧ p e then 1 else 0) = a * b := by
    rw [← Fintype.sum_prod_type', ← card_filter, ← univ_product_univ, filter_product (fun l : Fin 55575 => l.val < a) p, card_product,
      Fin.card_filter_val_lt, h, min_eq_right ha]
  have made (P) : made (order κ A lever true rid 0).r P = if P = .kept then 0 else 36 := by cases P <;> rfl
  simp only [checked_iff, Active]
  rw [card_filter, ← (proxy_equiv% ExactSeeds.Prep.Opening 55575).sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
  refine (congrArg₂ (· + ·) (x' := 22950 * 3) ?_ (congrArg₂ (· + ·) (x' := ∑ u : Use, 81 * min 74 (paired u) * 4) ?_
    (congrArg₂ (· + ·) (x' := ∑ u : Use, (layouts u.1).slots * (if u.1 = .kept then 0 else 36) * (6 - u.bits))
      (y' := ∑ u : Use, (layouts u.1).slots * (if u.1 = .kept then 0 else 36) * u.bits) ?_ ?_))).trans (by decide)
  · refine Eq.trans (sum_congr rfl fun l _ => sum_congr rfl fun e _ => if_congr ?_ rfl rfl) (two _ 3 (fun _ : Fin 3 => True) (by simp) (by decide))
    exact (and_iff_left trivial).symm
  · refine sum_congr rfl fun u _ => Eq.trans (sum_congr rfl fun l _ => sum_congr rfl fun e _ => if_congr ?_ rfl rfl)
      (two _ 4 (fun _ : Fin 4 => True) (by simp) (by unfold paired; split_ifs <;> decide))
    exact (and_iff_left trivial).symm
  · refine sum_congr rfl fun u _ => Eq.trans (sum_congr rfl fun l _ => sum_congr rfl fun e _ => if_congr ?_ rfl rfl)
      (two _ _ (fun e : Fin 2 => e.val < 6 - u.bits) ?_ ?_)
    · exact and_congr_left' (by rw [← made u.1]; rfl)
    all_goals rcases u with ⟨_ | _ | _, _ | _⟩ <;> decide
  · refine sum_congr rfl fun u _ => Eq.trans (sum_congr rfl fun l _ => sum_congr rfl fun e _ => if_congr ?_ rfl rfl)
      (two _ _ (fun e : Fin 6 => e.val < u.bits) ?_ ?_)
    · exact and_congr_left' (by rw [← made u.1]; rfl)
    all_goals rcases u with ⟨_ | _ | _, _ | _⟩ <;> decide

theorem opens_le (b rid) : #{o : Opening 55575 | (program (order κ A lever b rid 0)).Checked (.opens o)} ≤ 222561 := by
  cases b
  · exact le_of_eq ((congrArg card (filter_congr fun o _ => (checked_iff (order κ A lever false rid 0) (.opens o)).trans
      (checked_iff (order κ A lever false 0 0) (.opens o)).symm)).trans (opens_met κ A lever))
  · exact (opens_carried κ A lever rid).le.trans (by decide)

/-! ## Carried parts -/

/-- The addresses that a party holds after it has passed the first request under the name `rid`. -/
def addresses (rid : Digest) (_ : Digest) (s : Ring) (o : Out 55575 × Fin 9) : Option (design κ A).setting.Address :=
  ((program (order κ A lever false 0 0)).out s o).bind fun u => u.tag.map (⟨rid, ·, u.wire.slot, u.knows⟩)
/-- **A request carries kept parts from the slot of their address.** A party that holds the outputs of the first request takes the second,
whose attempt `a` carries kept part `a` from slot `a % 9`. -/
theorem carries_met (salt : Fin 25 → Digest) (rid g : Digest) (i : Fin 25) : ∃ z y, (profile κ A lever).parse (salt, some (rid, g)) = some z ∧
    (picker κ A lever).get z.prog = some y ∧ y.r.attempts = (List.range 36).map (fun a => ((1, a), (0, a))) ∧
    (∀ a : Fin 55575, (y.slots.carried a).val = a.val % 9) ∧ z.Fits i (some (salt i)) () (addresses κ A lever rid) fun _ _ => none := by
  have comes {s c a} (h : (program (order κ A lever true rid 0)).reads s c = some a) :
      origin κ A (order κ A lever true rid 0) c = (a.tag, a.slot) := by
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [origin, (Option.ite_none_right_eq_some.1 hv).2]
    rfl
  refine ⟨_, _, rfl, get_order κ A lever true rid nofun, rfl, fun _ => rfl, mem_univ _, rfl, trivial, fun _ l => l.elim, fun s c a h => ?_,
    fun s c c' h h' e => ?_⟩
  · have o := comes h
    obtain ⟨rfl, hi, ht, rfl⟩ := (reads_iff κ A lever rid 0).1 h
    refine (congrArg (addresses κ A lever rid g .large) o).trans ?_
    have made : Makes (order κ A lever false 0 0).r (.part false c.1 ⟨c.2, ht⟩) := hi
    rw [addresses, Proof.out_of (y := order κ A lever false 0 0) (s := .large) (x := .part false c.1 ⟨c.2, ht⟩) (Or.inl rfl) (if_pos made)]
    rfl
  · obtain ⟨a, h⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨a', h'⟩ := Option.isSome_iff_exists.1 h'
    have k := (comes h).symm.trans ((congrArg Prod.snd e).trans (comes h'))
    obtain ⟨-, -, _, rfl⟩ := (reads_iff κ A lever rid 0).1 h
    obtain ⟨-, -, _, rfl⟩ := (reads_iff κ A lever rid 0).1 h'
    simp only [Prod.mk.injEq, Out.part.injEq, Fin.mk.injEq, true_and] at k
    exact Prod.ext k.1.1 (Fin.ext k.1.2)
/-- **Control: a part that is named in another slot is refused.** Move the residues of each attempt of the second request to the next slot. The
order still keeps to Table 1 and has the shape that the engine asks for. But a party that holds the outputs of the first request refuses it,
whatever outputs it names as sources. -/
theorem other_slot (salt : Fin 25 → Digest) (rid : Digest) (source i ν t) : let y := order κ A lever true rid 1
    y.Ok ∧ y.Table (ruled κ A lever) (circuit κ A).node ∧ (program y).Shape (profile κ A lever) ∧
    ¬ SeedEngine.Setting.Request.Fits ⟨program y, salt, source⟩ i ν () (addresses κ A lever rid) t := by
  refine ⟨order_ok .., table .., shape .., fun fits => ?_⟩
  have := (Proof.carriedMade _ _ (order κ A lever false 0 0) _ _ _ _ _ _ .large (⟨0, Nat.succ_pos _⟩, 0) _ fits
    ((reads_iff κ A lever rid 1).2 ⟨rfl, Nat.succ_pos _, Nat.succ_pos _, rfl⟩) fun o b h => by
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨u, hu, hx, rfl⟩).2
  have ne : slot 1 ≠ slot 0 := by decide
  exact this.elim ne fun e => ne (e.2.trans (by simp))
end ExactSeeds.SlotBatch.Witness.Full
