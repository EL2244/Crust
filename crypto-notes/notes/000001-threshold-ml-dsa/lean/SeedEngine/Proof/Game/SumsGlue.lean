import SeedEngine.Proof.Game.SumsKnown
/-! Families of worlds that share values: gluing, extension to all holders, and own rows and values against shared values. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}
variable {P : G.Program} {W W' : G.World} {D D' : G.H → G.World} {S S' : Set G.H} {j : G.H}

/-- Two sharings of one value that agree on as many holders as the degree lie on one polynomial. -/
theorem shares_glue {H R : Type} [CommRing R] {π : Points H R} {a : R} (hs : π.Slot a) {S S' : Set H} {B : Finset H}
    {y y' : H → R} {v : R} (h : π.Shares a S #B y v) (h' : π.Shares a S' #B y' v) (hB : ↑B ⊆ S) (hB' : ↑B ⊆ S')
    (hy : ∀ l ∈ B, y l = y' l) : π.Shares a (S ∪ S') #B (fun j => if j ∈ S then y j else y' j) v := by
  refine (Points.shares_fill hs (S ∪ S') B v y).congr (fun j hj => ?_) rfl
  split_ifs with hS
  · exact (h.eq_fill hs hB hS).symm
  · rw [Points.fill_congr π a v hy]
    exact (h'.eq_fill hs hB' (hj.resolve_left hS)).symm

/-- A sharing on some holders extends to all. -/
theorem shares_extend {H R : Type} [CommRing R] {π : Points H R} {a : R} {S : Set H} {d : ℕ} {y : H → R} {v : R}
    (h : π.Shares a S d y v) : ∃ y', π.Shares a Set.univ d y' v ∧ ∀ j ∈ S, y' j = y j := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨fun j => g.eval (π.x j), ⟨g, h1, h2, fun _ _ => rfl⟩, h3⟩

namespace Spread

/-- Two families that agree on the carried points of `f` holders. -/
theorem glue (h : Spread P W D S) (h' : Spread P W D' S') (B : G.Sets) (hB : ↑B.1 ⊆ S) (hB' : ↑B.1 ⊆ S')
    (hc : ∀ l ∈ B.1, ∀ s c, (P.reads s c).isSome → (D l).car s c = (D' l).car s c) :
    Spread P W (fun j => if j ∈ S then D j else D' j) (S ∪ S') := by
  have hs : ∀ j ∈ S ∪ S', Sees P j (if j ∈ S then D j else D' j) W := fun j hj => by
    split_ifs with hS
    exacts [h.sees hS, h'.sees (hj.resolve_left hS)]
  refine ⟨h.values, fun j hj => (hs j hj).t, fun j hj => (hs j hj).vals, fun s c a ha => ?_⟩
  have h1 := h.car s c a ha
  have h2 := h'.car s c a ha
  rw [← B.2] at h1 h2 ⊢
  refine (shares_glue ((G.kind s).isSlot a.slot) h1 h2 hB hB' fun l hl => hc l hl s c (by rw [ha]; rfl)).congr
    (fun j _ => ?_) rfl
  split_ifs <;> rfl

/-- The carried points of all holders follow from the values and the points of `f` holders. -/
theorem car_fill (h : Spread P W D S) (B : G.Sets) (hB : ↑B.1 ⊆ S) (hj : j ∈ S) {s : G.S} {c : G.Car s} {a : G.Address}
    (ha : P.reads s c = some a) :
    (D j).car s c = (G.kind s).pts.fill ((G.kind s).slot a.slot) B.1 (W.car s c) (fun l => (D l).car s c) j := by
  have h1 := h.car s c a ha
  rw [← B.2] at h1
  exact h1.eq_fill ((G.kind s).isSlot a.slot) hB hj

/-- Carried points that are filled from the points of `f` holders. -/
theorem of_fill (hv : P.Values W.toHand) (B : G.Sets) (y : G.H → G.Cars) (hs : ∀ j ∈ S, Sees P j (D j) W)
    (hc : ∀ j ∈ S, ∀ s c a, P.reads s c = some a →
      (D j).car s c = (G.kind s).pts.fill ((G.kind s).slot a.slot) B.1 (W.car s c) (fun l => y l s c) j) :
    Spread P W D S := by
  refine ⟨hv, fun j hj => (hs j hj).t, fun j hj => (hs j hj).vals, fun s c a ha => ?_⟩
  have h1 := Points.shares_fill ((G.kind s).isSlot a.slot) S B.1 (W.car s c) fun l => y l s c
  rw [B.2] at h1
  exact h1.congr (fun j hj => (hc j hj s c a ha).symm) rfl

/-- On at most `f` holders any carried points are shared. -/
theorem of_small (hv : P.Values W.toHand) (B : G.Sets) (hS : S ⊆ ↑B.1) (hs : ∀ j ∈ S, Sees P j (D j) W) : Spread P W D S :=
  of_fill hv B (fun l => (D l).car) hs fun _ hj s c a _ =>
    (Points.fill_mem ((G.kind s).isSlot a.slot) _ (fun l => (D l).car s c) (hS hj)).symm

/-- A family extends to all holders, with its lasting points if they are shared. -/
theorem extend (h : Spread P W D S) :
    ∃ D', Spread P W D' Set.univ ∧ (∀ j ∈ S, D' j = D j) ∧ (Lasts P W D S → Lasts P W D' Set.univ) := by
  have hc : ∀ s c, ∃ y : G.H → (G.kind s).P, ∀ a, P.reads s c = some a →
      (G.kind s).pts.Shares ((G.kind s).slot a.slot) Set.univ G.f y (W.car s c) ∧ ∀ j ∈ S, y j = (D j).car s c := by
    intro s c
    cases ha : P.reads s c with
    | none => exact ⟨0, nofun⟩
    | some a =>
      obtain ⟨y, hy⟩ := shares_extend (h.car s c a ha)
      exact ⟨y, fun a' ha' => Option.some.inj ha' ▸ hy⟩
  have hl : ∀ s l, ∃ y : G.H → (G.kind s).P, Lasts P W D S → P.needs s l →
      (G.kind s).pts.Shares ((G.kind s).slot (G.lasSlot s l)) Set.univ G.f y (W.las s l) ∧ ∀ j ∈ S, y j = (D j).las s l := by
    intro s l
    by_cases hL : Lasts P W D S ∧ P.needs s l
    · obtain ⟨y, hy⟩ := shares_extend (hL.1 s l hL.2)
      exact ⟨y, fun _ _ => hy⟩
    · exact ⟨0, fun h1 h2 => (hL ⟨h1, h2⟩).elim⟩
  choose y hy using hc
  choose y' hy' using hl
  let E (j : G.H) : G.World := ⟨⟨W.t, W.vals, fun s c => y s c j, fun s l => y' s l j⟩, W.side⟩
  have hs : ∀ j, Sees P j (if j ∈ S then D j else E j) W := fun j => by
    split_ifs with hS
    exacts [h.sees hS, ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩]
  refine ⟨fun j => if j ∈ S then D j else E j,
    ⟨h.values, fun j _ => (hs j).t, fun j _ => (hs j).vals, fun s c a ha => (hy s c a ha).1.congr (fun j _ => ?_) rfl⟩,
    fun j hj => if_pos hj, fun hL s l hn => (hy' s l hL hn).1.congr (fun j _ => ?_) rfl⟩
  · by_cases hS : j ∈ S
    · simp only [if_pos hS, (hy s c a ha).2 j hS]
    · simp only [if_neg hS, E]
  · by_cases hS : j ∈ S
    · simp only [if_pos hS, (hy' s l hL hn).2 j hS]
    · simp only [if_neg hS, E]

/-- Values that agree with the shared ones on streams and carried wires. -/
theorem right (h : Spread P W D S) (hv : P.Values W'.toHand) (hs : ∀ j ∈ S, Sees P j W W')
    (hc : ∀ s c, (P.reads s c).isSome → W.car s c = W'.car s c) : Spread P W' D S :=
  ⟨hv, fun j hj => ((h.sees hj).trans (hs j hj)).t, fun j hj => ((h.sees hj).trans (hs j hj)).vals,
    fun s c a ha => (h.car s c a ha).congr (fun _ _ => rfl) (hc s c (by rw [ha]; rfl))⟩

theorem num (hP : P.Shape X) (h : Spread P W D S) (hj : j ∈ S) (hd : j ∈ P.dealers) {l : G.Num} (hl : l ∈ P.numbers j)
    (e : G.Replies) : P.num (P.mine j (D j).toHand) e j l = P.num W.toHand e j l := (h.knows hj).num hP hd hl e

theorem total (hP : P.Shape X) (h : Spread P W D S) (hj : j ∈ S) (hd : j ∈ P.dealers) (v : G.Seen) (t : G.Sums) :
    P.total j (D j) v t = ∑ l ∈ P.numbers j, P.hatted v j t l * P.num W.toHand (P.replies v) j l :=
  ((h.sees hj).total hP hd v t).trans (total_values hP h.values hd v t)

theorem nu (h : Spread P W D S) (hj : j ∈ S) (t : G.Sums) (o : Option G.H) : Program.nu j t o (D j) = Program.nu j t o W :=
  (h.sees hj).nu t o

theorem leaves (hP : P.Shape X) (h : Spread P W D S) (hj : j ∈ S) (hd : j ∈ P.dealers) (v : G.Seen) :
    P.leaves j none (P.inside j (D j)) v = P.leaves j none W v := (h.knows hj).leaves hP hd none v

theorem stage (h : Spread P W D S) (hj : j ∈ S) (v : G.Seen) (i : ℕ) :
    P.stage j none (P.inside j (D j)) v i = P.stage j none W v i := (h.knows hj).toSees.stage none v i

theorem row_claim (hP : P.Shape X) (h : Spread P W D S) (hj : j ∈ S) (c : G.Rg) (v : G.Seen) {n : G.Claim} {φ}
    (hn : P.claim n = some (j, φ)) : P.row c none (P.inside j (D j)) v (.claim n) = P.row c none W v (.claim n) :=
  (h.knows hj).row_claim hP c none v hn

theorem row_layer (h : Spread P W D S) (hj : j ∈ S) (c : G.Rg) (v : G.Seen) (i : Fin (parts G.deep)) :
    P.row c none (P.inside j (D j)) v (.layer j i) = P.row c none W v (.layer j i) :=
  Knows.row_layer (h.knows hj).toSees c none v i

theorem row_leaves (hP : P.Shape X) (h : Spread P W D S) (hj : j ∈ S) (c : G.Rg) (v : G.Seen) :
    P.row c none (P.inside j (D j)) v (.leaves j) = P.row c none W v (.leaves j) := (h.knows hj).row_leaves hP c none v

theorem privately (h : Spread P W D S) (hj : j ∈ S) (x : G.Priv) (e : G.Replies) (y : G.Entry) :
    P.privately j (P.own j (D j).toHand x) e y = P.privately j (P.own j W.toHand x) e y := (h.sees hj).privately x e y

/-- The list of an owner is the true reply, notes of the program aside. -/
theorem listed_actual (hP : P.Shape X) (h : Spread P W D S) (hj : j ∈ S) {y : G.Spot} (hy : P.when y ≠ 0)
    (ho : P.owner y = some j) (hn : ∀ p l a, y = .prog p → P.role p ≠ .note l a) (x : G.H → G.Priv) (v : G.Seen)
    (d : G.Replies) (z : ℕ → G.K.Λ) : P.listed (D j) (x j) v d z y = actual P W x v z y := by
  rw [actual_some ho, listed_eq hP h hj hy ho, listed_no_terms hn]

end Spread

namespace Lasts

theorem refl (P : G.Program) (W : G.World) (S : Set G.H) : Lasts P W (fun _ => W) S :=
  fun _ _ _ => Points.Shares.const _ _ _ _ _

theorem mono (h : Lasts P W D S) (hS : S' ⊆ S) : Lasts P W D S' := fun s l hn => (h s l hn).subset hS

theorem congr (h : Lasts P W D S) (hD : ∀ j ∈ S, ∀ s l, P.needs s l → (D' j).las s l = (D j).las s l)
    (hW : ∀ s l, P.needs s l → W'.las s l = W.las s l) : Lasts P W' D' S :=
  fun s l hn => (h s l hn).congr (fun j hj => (hD j hj s l hn).symm) (hW s l hn).symm

end Lasts

/-- A member of `C⁺` does not see the hidden streams. -/
theorem sees_pick (hj : j ∈ G.plus.1) (ht : ∀ U, U ≠ G.plus → W.t U = W'.t U ∧ W.side U = W'.side U)
    (hv : ∀ s c, j ∈ P.knows s c → W.vals s c = W'.vals s c) : Sees P j W W' :=
  ⟨fun U hU => ht U fun e => hU (e ▸ hj), hv⟩

theorem actual_coins {y : G.Spot} {z z' : ℕ → G.K.Λ} (h : ∀ j i, y = .part j i → ∀ k < i.val, z k = z' k) (x : G.H → G.Priv)
    (v : G.Seen) : actual P W x v z y = actual P W x v z' y := by
  cases y with
  | part j i => exact listed_coins (h j i rfl) (x j) v 0
  | _ => unfold actual; split <;> rfl

theorem actual_priv {y : G.Spot} (hy : ∀ p, y ≠ .prog p) (x x' : G.H → G.Priv) (v : G.Seen) (z : ℕ → G.K.Λ) :
    actual P W x v z y = actual P W x' v z y := by
  unfold actual
  split
  exacts [listed_no_priv hy _ _ _ _ _ _, rfl]

theorem actual_priv_congr {y : G.Spot} {x x' : G.H → G.Priv} (h : ∀ j, P.owner y = some j → x j = x' j) (v : G.Seen)
    (z : ℕ → G.K.Λ) : actual P W x v z y = actual P W x' v z y := by
  cases ho : P.owner y with
  | none => rw [actual_none ho, actual_none ho]
  | some j => rw [actual_some ho, actual_some ho, h j ho]

theorem owner_prog {p : G.Place} : P.owner (.prog p) = some j ↔ (∃ a, P.role p = .input j a) ∨ ∃ a, P.role p = .note j a := by
  unfold Program.owner
  cases hp : P.role p <;> simp [hp]

theorem senders_of_owner {y : G.Spot} (ho : P.owner y = some j) : P.senders y = ∅ := by
  cases y with
  | prog p => rcases owner_prog.1 ho with ⟨a, hp⟩ | ⟨a, hp⟩ <;> simp only [Program.senders, hp]
  | coin b | level c i m | opened c s | bundle b => cases ho
  | _ => rfl

theorem owner_preparer (hP : P.Shape X) {y : G.Spot} (hy : P.when y ≠ 0) (ho : P.owner y = some j) : j ∈ P.preparers := by
  by_cases hp : ∃ p, y = .prog p
  · obtain ⟨p, rfl⟩ := hp
    have hf := (hP.places p).1
    unfold Program.Fitted at hf
    rcases owner_prog.1 ho with ⟨a, hp⟩ | ⟨a, hp⟩ <;> simp only [hp] at hf <;> exact hf.2
  · exact (hP.dealers j (dealer_of_when hy ho fun p e => hp ⟨p, e⟩)).1

theorem senders_preparers (hP : P.Shape X) (y : G.Spot) : P.senders y ⊆ P.preparers := by
  cases y with
  | prog p =>
    have hf := (hP.places p).1
    unfold Program.Fitted at hf
    unfold Program.senders
    cases hp : P.role p <;> simp only [hp] at hf ⊢
    exacts [empty_subset _, empty_subset _, empty_subset _, by split_ifs; exacts [empty_subset _, hf.2.1.1],
      by split_ifs; exacts [empty_subset _, hf.2.1.1], hf.2.1.1, hf.2.1]
  | coin b | opened c s => exact hP.narrow.1
  | level c i m => exact hP.wide.1
  | bundle b => exact Subset.rfl
  | _ => exact empty_subset _

end SeedEngine.Proof.Game
