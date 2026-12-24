import GyreHelped.Engine.Statement.Circuit
/-! # General facts on circuits

Maps of held values pass through binds, through circuits side by side and through rounds of named shows, and counts of shows
add up along them. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common

theorem Show.map_id {S : Type} (x : Show S) : x.map id = x := by
  cases x
  simp [Show.map]

theorem Show.map_map {S S' S'' : Type} (f : S → S') (g : S' → S'') (x : Show S) : (x.map f).map g = x.map (g ∘ f) := by
  cases x
  simp [Show.map, Function.comp_def, Prod.map]

namespace Circ
variable {κ : ℕ} {S S' S'' α α' α'' β β' : Type}

theorem bind_eq (c : Circ κ S α) (k : α → Circ κ S β) : c >>= k = c.bind k := rfl
theorem pure_eq (a : α) : (pure a : Circ κ S α) = .ret a := rfl

/-! ## Maps -/

theorem map_id (c : Circ κ S α) : c.map id id = c := by
  induction c with
  | ret a => rfl
  | ask v k ih =>
    have hv : v.map (Show.map id) = v := by
      rw [show (Show.map id : Show S → Show S) = id from funext Show.map_id, List.map_id]
    simp only [map, hv, ih]

theorem map_map (f : S → S') (f' : S' → S'') (g : α → α') (g' : α' → α'') (c : Circ κ S α) :
    (c.map f g).map f' g' = c.map (f' ∘ f) (g' ∘ g) := by
  induction c with
  | ret a => rfl
  | ask v k ih =>
    simp only [map, ih, List.map_map]
    congr 1
    exact List.map_congr_left fun x _ => Show.map_map f f' x

/-- A map passes through a bind. -/
theorem map_bind (f : S → S') (g : α → α') (h : β → β') (c : Circ κ S α) (k : α → Circ κ S β) (k' : α' → Circ κ S' β')
    (hk : ∀ a, (k a).map f h = k' (g a)) : (c.bind k).map f h = (c.map f g).bind k' := by
  induction c with
  | ret a => exact hk a
  | ask v c ih => simp only [bind, map, ih]

/-- A map passes through two circuits side by side. -/
theorem map_pair (f : S → S') (g : α → α') (h : β → β') (c : Circ κ S α) (d : Circ κ S β) :
    (c.pair d).map f (Prod.map g h) = (c.map f g).pair (d.map f h) := by
  induction c generalizing d with
  | ret a =>
    simp only [pair, map, map_map]
    rfl
  | ask v k ih =>
    cases d with
    | ret b =>
      simp only [pair, map, map_map, List.map_map]
      congr 1
      exact List.map_congr_left fun x _ => by simp only [Function.comp, Show.map_id]
    | ask w k' => simp only [pair, map, List.map_append, List.length_map, ih]

/-- A map passes through `B` circuits side by side. -/
theorem map_all (f : S → S') (g : α → α') (B : ℕ) (c : Fin B → Circ κ S α) :
    (all B c).map f (fun o b => g (o b)) = all B fun b => (c b).map f g := by
  induction B with
  | zero =>
    simp only [all, map]
    congr 1
    funext b
    exact b.elim0
  | succ B ih =>
    simp only [all]
    rw [← ih, ← map_pair, map_map, map_map]
    congr 1
    funext p b
    refine Fin.cases ?_ (fun b => ?_) b <;> simp

/-! ## Counts of shows -/

theorem asks_ret (a : α) : (Circ.ret a : Circ κ S α).Asks 0 := rfl
theorem asks_pure (a : α) : (pure a : Circ κ S α).Asks 0 := rfl

theorem Asks.of_eq {c : Circ κ S α} {m n : ℕ} (h : c.Asks m) (e : m = n) : c.Asks n := e ▸ h

theorem Asks.map (f : S → S') (g : α → α') {c : Circ κ S α} {n : ℕ} (h : c.Asks n) : (c.map f g).Asks n := by
  induction c generalizing n with
  | ret a => exact h
  | ask v k ih =>
    refine ⟨by simpa using h.1, fun o ho => ?_⟩
    rw [List.length_map] at ho ⊢
    exact ih o (h.2 o ho)

/-- Counts add up along a bind. -/
theorem Asks.bind {c : Circ κ S α} {k : α → Circ κ S β} {m n : ℕ} (h : c.Asks m) (hk : ∀ a, (k a).Asks n) :
    (c.bind k).Asks (m + n) := by
  induction c generalizing m with
  | ret a =>
    obtain rfl : m = 0 := h
    rw [Nat.zero_add]
    exact hk a
  | ask v c ih =>
    have h1 := h.1
    exact ⟨by omega, fun o ho => (ih o (h.2 o ho)).of_eq (by omega)⟩

/-- Counts add up for two circuits side by side. -/
theorem Asks.pair {c : Circ κ S α} {d : Circ κ S β} {m n : ℕ} (hc : c.Asks m) (hd : d.Asks n) :
    (c.pair d).Asks (m + n) := by
  induction c generalizing d m n with
  | ret a =>
    obtain rfl : m = 0 := hc
    rw [Nat.zero_add]
    exact hd.map _ _
  | ask v k ih =>
    cases d with
    | ret b =>
      obtain rfl : n = 0 := hd
      exact hc.map _ _
    | ask w k' =>
      have h1 := hc.1
      have h2 := hd.1
      refine ⟨by rw [List.length_append]; omega, fun o ho => ?_⟩
      rw [List.length_append] at ho ⊢
      refine (ih _ (hc.2 _ ?_) (hd.2 _ ?_)).of_eq (by omega)
      · rw [List.length_take]; omega
      · rw [List.length_drop]; omega

/-- Counts add up for `B` circuits side by side. -/
theorem Asks.all {B : ℕ} {c : Fin B → Circ κ S α} {n : ℕ} (h : ∀ b, (c b).Asks n) : (all B c).Asks (B * n) := by
  induction B with
  | zero => rw [Nat.zero_mul]; exact asks_ret _
  | succ B ih => exact (((h 0).pair (ih fun b => h b.succ)).map _ _).of_eq (by ring)
end Circ

/-! ## Rounds of named shows -/

namespace Circuit
variable {κ : ℕ} {S S' β β' : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup S'] [Module Fq S'] {P : Type}
  [DecidableEq P]

/-- A map passes through a round of named shows and what follows it. Only the names of the round count. -/
theorem map_opens (f : S → S') (h : β → β') (l : List P) (sh : P → Show S) (sh' : P → Show S')
    (k : (P → Fin κ → Fq) → Circ κ S β) (k' : (P → Fin κ → Fq) → Circ κ S' β')
    (hs : ∀ p ∈ l, (sh p).map f = sh' p) (hk : ∀ o, (k o).map f h = k' o) :
    (opens l sh >>= k).map f h = opens l sh' >>= k' := by
  unfold opens
  split_ifs with hl
  · exact hk _
  · simp only [Circ.bind_eq, Circ.bind, Circ.map, List.map_map, hk]
    congr 1
    exact List.map_congr_left hs

/-- A round asks one show for each of its names. -/
theorem asks_opens {l : List P} {sh : P → Show S} {k : (P → Fin κ → Fq) → Circ κ S β} {n : ℕ}
    (hk : ∀ o, (k o).Asks n) : (opens l sh >>= k).Asks (l.length + n) := by
  refine Circ.Asks.bind ?_ hk
  unfold opens
  split_ifs with hl
  · rw [hl]; exact Circ.asks_ret _
  · exact ⟨by simp, fun o _ => by simp [Circ.Asks]⟩
end Circuit
end GyreHelped.Engine
