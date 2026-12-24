import Refine.Pingo.Proof.Steps.Read
/-! # Facts on seats, sizes and the key -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
variable {Γ : Family} {α β γ δ : Type}

/-! ## Facts on seats and sizes -/

theorem seat_mod (j : Place Γ) (b : ℕ) (a : Slot Γ) : Γ.seat j (b % Γ.turns) a = Γ.seat j b a := by
  simp only [Family.seat, Nat.mod_mod]
theorem index_inj : Function.Injective Relation.Entry.index := by decide +kernel
theorem index_lt (e : Relation.Entry) : e.index < 311 := by revert e; decide +kernel
theorem index_onto (i : ℕ) (h : i < 311) : ∃ e : Relation.Entry, e.index = i := by
  have : (Finset.univ.image Relation.Entry.index) = Finset.range 311 :=
    Finset.eq_of_subset_of_card_le (fun i h => by obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 h; simpa using index_lt e)
      (by rw [Finset.card_image_of_injective _ index_inj]; decide +kernel)
  simpa using (this ▸ Finset.mem_range.2 h : i ∈ Finset.univ.image Relation.Entry.index)
theorem order_length {R : Type} (x : Relation.Entry → R) : (order x).length = 311 := by simp [order]
theorem order_get {R : Type} [Inhabited R] (x : Relation.Entry → R) (e : Relation.Entry) : (order x)[e.index]! = x e := by
  rw [getElem!_pos _ _ (by rw [order_length]; exact index_lt e)]
  simp [order, Function.leftInverse_invFun index_inj e]
theorem order_ext {R : Type} [Inhabited R] (x : Relation.Entry → R) (l : List R) (h : l.length = 311) (he : ∀ e, l[e.index]! = x e) :
    l = order x := by
  refine List.ext_getElem (by rw [h, order_length]) fun i h1 h2 => ?_
  obtain ⟨e, rfl⟩ := index_onto i (h ▸ h1)
  rw [← getElem!_pos l _ h1, he, ← order_get x e, getElem!_pos]
theorem sizes_eq : params.SIZES ⦃ a => nats a.val = sizes ⦄ := by
  refine spec_mono tabled.1 fun a h => order_ext _ _ (by simp) fun e => ?_
  have := index_lt e
  rw [← h e, getElem!_pos _ _ (by simpa using this), getElem!_pos _ _ (by simpa using this)]
  simp [nats]
theorem sizes_small : ∀ k ∈ sizes, k ≤ 63 := fun k h => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
  exact Nm.entry_size _
theorem sizes_length : sizes.length = 311 := order_length _
theorem row_facts {d r} (h : OnRow d r) : r.f + 1 ≤ r.active ∧ r.active ≤ r.T ∧ 5 ≤ r.T ∧ r.T ≤ 17 ∧ r.N ≤ 25 :=
  (by decide : ∀ r ∈ Coin.rows.take 10, r.f + 1 ≤ r.active ∧ r.active ≤ r.T ∧ 5 ≤ r.T ∧ r.T ≤ 17 ∧ r.N ≤ 25) r h.2
theorem get_of_map {A B : Type} {n : ℕ} {f : A → B} {l : List A} {g : Fin n → B} (h : l.map f = List.ofFn g) :
    l.length = n ∧ ∀ (p : Fin n) (hp : p.val < l.length), f l[p.val] = g p := by
  refine ⟨by simpa using congrArg List.length h, fun p hp => ?_⟩
  have := List.getElem_of_eq h (i := p.val) (by simpa using hp)
  simpa using this
theorem named' (l : String) (h : l ∈ ["pingo/kappa", "pingo/early", "pingo/late", "pingo/toss", "pingo/gate", "pingo/mask", "pingo/pad",
    "pingo/draw", "pingo/fresh"]) : Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem two_length (n : ℕ) : (two n).length = 2 := le_length ..
theorem input_length (d : Bytes) (n : List ℕ) : (input d n).length = d.length + 2 * n.length := by
  induction n with
  | nil => simp [input]
  | cons a n ih => simp only [input, List.flatMap_cons, List.length_append, two_length, List.length_cons] at ih ⊢; omega

variable [Ext] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c

theorem Ctx.row : OnRow key.group.val.d Γ.row := c.isKey.row.1
theorem Ctx.facts : Γ.row.f + 1 ≤ Γ.row.active ∧ Γ.row.active ≤ Γ.row.T ∧ 5 ≤ Γ.row.T ∧ Γ.row.T ≤ 17 ∧ Γ.row.N ≤ 25 := row_facts c.row
theorem Ctx.turns : 0 < Γ.turns ∧ Γ.turns ≤ 17 := by have := c.facts; unfold Family.turns; split <;> omega
theorem Ctx.set : key.set.val.length = Γ.row.T ∧ ∀ (p : Place Γ) (hp : p.val < key.set.val.length), key.set.val[p.val].val = K.party p :=
  get_of_map c.isKey.set.1
theorem Ctx.pairs : key.pairs.val.length = Γ.row.T ∧ ∀ (p : Place Γ) (hp : p.val < key.pairs.val.length),
    bytes key.pairs.val[p.val].val = K.pair p := get_of_map c.isKey.pairs
theorem Ctx.party_lt (p : Place Γ) : K.party p < 25 := (K.S p).2.trans_le c.facts.2.2.2.2
theorem Ctx.set_spec (p : Place Γ) (x : Usize) (h : x.val = p) :
    key.set.index_usize x ⦃ y => y.val = K.party p ⦄ := by
  have := c.set.1; have := p.2
  step as ⟨y, hy⟩
  rw [hy, ← c.set.2 p (by omega)]; simp [h]
theorem Ctx.pairs_spec (p : Place Γ) (x : Usize) (h : x.val = p) :
    key.pairs.index_usize x ⦃ y => bytes y.val = K.pair p ⦄ := by
  have := c.pairs.1; have := p.2
  step as ⟨y, hy⟩
  rw [hy, ← c.pairs.2 p (by omega)]; simp [h]
theorem Ctx.turns_spec : params.Row.turns key.group.val.d.row ⦃ n => n.val = Γ.turns ⦄ := (seats Γ K.j _ c.row).1
theorem Ctx.seat_inj (b : ℕ) : Function.Injective (Γ.seat K.j b) := by
  intro a a' h
  have := c.facts; have := a.2; have := a'.2
  have e : (b % Γ.turns + a.val) % Γ.row.T = (b % Γ.turns + a'.val) % Γ.row.T := congrArg Fin.val h
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ e) (by omega) (by omega))
theorem Ctx.slot_iff (b : ℕ) (a : Slot Γ) : K.slot b = some a ↔ Γ.seat K.j b a = K.j := by
  constructor
  · intro h; simpa using List.find?_some h
  · intro h
    obtain ⟨a', e⟩ := Option.isSome_iff_exists.1 (show (K.slot b).isSome from List.find?_isSome.2 ⟨a, List.mem_finRange a, by simpa using h⟩)
    rw [e, c.seat_inj b ((by simpa using List.find?_some e : Γ.seat K.j b a' = K.j).trans h.symm)]
theorem Ctx.slot_some (b : ℕ) : (K.slot b).isSome ↔ Γ.Active b K.j := by
  rw [Option.isSome_iff_exists]
  exact exists_congr fun a => c.slot_iff b a
/-- The slot of the signer itself, as the code finds it. -/
theorem Ctx.own_slot (b : ℕ) (n : Usize) (hn : n.val = b % Γ.turns) :
    names.slot key.group.val.d.row n key.place ⦃ o => o.map (·.val) = (K.slot b).map (·.val) ⦄ := by
  refine spec_mono (((seats Γ K.j _ c.row).2.1 n (hn ▸ Nat.mod_lt _ c.turns.1)).2 K.j key.place c.isKey.set.2) ?_
  rintro (_ | a) ⟨h1, h2⟩
  · rw [hn, Nm.active_mod, ← c.slot_some] at h1
    cases e : K.slot b <;> simp_all
  · obtain ⟨h, e⟩ := h2 a rfl
    rw [hn, seat_mod, ← c.slot_iff] at e
    rw [e]; rfl

end Refine.Pingo
