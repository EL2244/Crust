import PackedAdder.Statement
import Packed.Proof
import Mathlib.Algebra.CharP.Two

/-! # Step (E2): fibres of additive maps, pads and mask pairs -/

namespace PackedAdder

open Polynomial Finset Packed

/-- All fibres of an additive map on a subgroup that are not empty have one size. -/
theorem fibre {D E : Type} [AddCommGroup D] [Fintype D] [AddCommGroup E] (S : D → Prop) (Φ : D → E)
    (h0 : S 0) (hadd : ∀ a b, S a → S b → S (a + b)) (hneg : ∀ a, S a → S (-a))
    (hΦ : ∀ a b, Φ (a + b) = Φ a + Φ b) :
    ∃ N, 0 < N ∧ ∀ (e : E) (p : D → Prop) [DecidablePred p] (c : Prop) [Decidable c],
      (∀ d, p d ↔ S d ∧ Φ d = e) → (c ↔ ∃ d, p d) → (univ.filter p).card = if c then N else 0 := by
  classical
  have hz : Φ 0 = 0 := by
    have := hΦ 0 0
    rw [add_zero] at this
    exact left_eq_add.1 this
  refine ⟨(univ.filter fun d => S d ∧ Φ d = 0).card, card_pos.2 ⟨0, by simp [h0, hz]⟩, ?_⟩
  intro e p _ c _ hp hc
  split_ifs with h
  · obtain ⟨d₀, hd₀⟩ := hc.1 h
    obtain ⟨hS, he⟩ := (hp d₀).1 hd₀
    symm
    refine Finset.card_equiv (Equiv.addRight d₀) fun d => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight, hp, hΦ, he, add_eq_right]
    refine and_congr_left fun _ => ⟨fun hd => hadd _ _ hd hS, fun hd => ?_⟩
    simpa using hadd _ _ hd (hneg _ hS)
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun d _ hd => h (hc.2 ⟨d, hd⟩)

section Pads

variable {V W : Type} [Fintype V] [AddCommGroup W] {A B : Finset V}

theorem mem_members {Γ : (joins A B).ConnectedComponent} {h : V} :
    h ∈ members Γ ↔ (joins A B).connectedComponentMk h = Γ := by
  simp [members]

theorem joins_adj {V : Type} {A B : Finset V} {i j : V} :
    (joins A B).Adj i j ↔ i ≠ j ∧ (i ∈ A ∧ j ∈ B ∨ j ∈ A ∧ i ∈ B) := by
  simp [joins, SimpleGraph.fromRel_adj]

omit [Fintype V] in
theorem isPads_zero : IsPads A B (0 : V → V → W) := fun _ _ _ => rfl

omit [Fintype V] in
theorem IsPads.add {π π' : V → V → W} (h : IsPads A B π) (h' : IsPads A B π') :
    IsPads A B (π + π') := fun i j hn => by simp [h i j hn, h' i j hn]

omit [Fintype V] in
theorem IsPads.neg {π : V → V → W} (h : IsPads A B π) : IsPads A B (-π) :=
  fun i j hn => by simp [h i j hn]

theorem padSum_add (π π' : V → V → W) : padSum (π + π') = padSum π + padSum π' := by
  funext h
  simp only [padSum, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by abel

theorem padSum_zero : padSum (0 : V → V → W) = 0 := by
  funext h
  simp [padSum]

/-- The pads cancel in a sum over a component. -/
theorem sum_padSum (two : ∀ w : W, w + w = 0) {π : V → V → W} (hπ : IsPads A B π)
    (Γ : (joins A B).ConnectedComponent) : ∑ h ∈ members Γ, padSum π h = 0 := by
  classical
  have key : ∀ h ∈ members Γ, padSum π h = ∑ h' ∈ members Γ, (π h h' + π h' h) := by
    intro h hh
    refine (sum_subset (subset_univ _) fun h' _ hh' => ?_).symm
    have hn : ¬ (joins A B).Adj h h' := fun ha => hh' (by
      rw [mem_members] at hh ⊢
      rw [← hh]
      exact SimpleGraph.ConnectedComponent.sound ha.symm.reachable)
    rw [joins_adj] at hn
    rw [hπ h h' fun e => hn ⟨e.2.2, Or.inl ⟨e.1, e.2.1⟩⟩,
      hπ h' h fun e => hn ⟨e.2.2.symm, Or.inr ⟨e.1, e.2.1⟩⟩, add_zero]
  rw [sum_congr rfl key]
  simp only [sum_add_distrib]
  rw [sum_comm (s := members Γ) (t := members Γ) (f := fun h h' => π h' h)]
  exact two _

/-- The tuples that pads reach. -/
def Reached (A B : Finset V) (y : V → W) : Prop := ∃ π, IsPads A B π ∧ padSum π = y

theorem Reached.add {y y' : V → W} (h : Reached A B y) (h' : Reached A B y') :
    Reached A B (y + y') := by
  obtain ⟨π, h1, rfl⟩ := h
  obtain ⟨π', h2, rfl⟩ := h'
  exact ⟨π + π', h1.add h2, padSum_add _ _⟩

theorem reached_zero : Reached A B (0 : V → W) := ⟨0, isPads_zero, padSum_zero⟩

theorem reached_sum {ι : Type} (s : Finset ι) (y : ι → V → W) (h : ∀ i ∈ s, Reached A B (y i)) :
    Reached A B (∑ i ∈ s, y i) :=
  sum_induction y (Reached A B) (fun _ _ => Reached.add) reached_zero h

theorem reached_edge [DecidableEq V] {i j : V} (hi : i ∈ A) (hj : j ∈ B) (hij : i ≠ j) (w : W) :
    Reached A B (Pi.single i w + Pi.single j w : V → W) := by
  refine ⟨fun a b => if a = i ∧ b = j then w else 0, fun a b hn => ?_, ?_⟩
  · exact if_neg fun e => hn (by rw [e.1, e.2]; exact ⟨hi, hj, hij⟩)
  · funext h
    simp only [padSum, sum_add_distrib, Pi.add_apply, Pi.single_apply]
    congr 1
    · by_cases e : h = i <;> simp [e]
    · by_cases e : h = j <;> simp [e]

theorem reached_reachable [DecidableEq V] (two : ∀ w : W, w + w = 0) {i j : V}
    (h : (joins A B).Reachable i j) (w : W) : Reached A B (Pi.single i w + Pi.single j w : V → W) := by
  have two' : ∀ y : V → W, y + y = 0 := fun y => funext fun _ => two _
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rw [two']; exact reached_zero
  | @tail b c _ hbc ih =>
    have e : Reached A B (Pi.single b w + Pi.single c w : V → W) := by
      obtain ⟨hne, h | h⟩ := joins_adj.1 hbc
      · exact reached_edge h.1 h.2 hne w
      · rw [add_comm]
        exact reached_edge h.1 h.2 hne.symm w
    have := ih.add e
    rwa [add_assoc, ← add_assoc (Pi.single b w : V → W), two', zero_add] at this

/-- One member of each component. -/
noncomputable def rep (Γ : (joins A B).ConnectedComponent) : V := Γ.out

omit [Fintype V] in
theorem mk_rep (Γ : (joins A B).ConnectedComponent) :
    (joins A B).connectedComponentMk (rep Γ) = Γ := Γ.out_eq

theorem reached_iff (two : ∀ w : W, w + w = 0) (y : V → W) :
    Reached A B y ↔ ∀ Γ : (joins A B).ConnectedComponent, ∑ h ∈ members Γ, y h = 0 := by
  classical
  constructor
  · rintro ⟨π, hπ, rfl⟩ Γ
    exact sum_padSum two hπ Γ
  · intro hy
    have : Fintype (joins A B).ConnectedComponent := Fintype.ofFinite _
    have h1 : Reached A B (∑ h, (Pi.single h (y h)
        + Pi.single (rep ((joins A B).connectedComponentMk h)) (y h) : V → W)) :=
      reached_sum _ _ fun h _ => reached_reachable two
        (SimpleGraph.ConnectedComponent.exact (mk_rep _).symm) _
    have h2 : (∑ h, Pi.single (rep ((joins A B).connectedComponentMk h)) (y h) : V → W) = 0 := by
      rw [← sum_fiberwise univ (joins A B).connectedComponentMk]
      refine sum_eq_zero fun Γ _ => ?_
      have e : (univ.filter fun h => (joins A B).connectedComponentMk h = Γ) = members Γ := by
        ext h
        simp [mem_members]
      rw [e, sum_congr rfl (g := fun h => (Pi.single (rep Γ) (y h) : V → W))
        fun h hh => by rw [mem_members.1 hh]]
      funext a
      by_cases ha : a = rep Γ
      · simp [Finset.sum_apply, ha, hy Γ]
      · simp [Finset.sum_apply, ha]
    rwa [sum_add_distrib, h2, add_zero, univ_sum_single] at h1

open Classical in
/-- A value for each component, put on one member of it. -/
noncomputable def spread {W : Type} [Zero W] (e : (joins A B).ConnectedComponent → W) (h : V) : W :=
  if h = rep ((joins A B).connectedComponentMk h) then e ((joins A B).connectedComponentMk h) else 0

theorem sum_spread (e : (joins A B).ConnectedComponent → W) (Γ : (joins A B).ConnectedComponent) :
    ∑ h ∈ members Γ, spread e h = e Γ := by
  rw [sum_eq_single_of_mem (rep Γ) (mem_members.2 (mk_rep Γ))]
  · simp [spread, mk_rep]
  · intro h hh hne
    simp [spread, mem_members.1 hh, hne]

omit [Fintype V] in
theorem spread_cases {W : Type} [Zero W] (e : (joins A B).ConnectedComponent → W) (h : V) :
    spread e h = 0 ∨ ∃ Γ, spread e h = e Γ := by
  unfold spread
  split_ifs
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

end Pads

theorem two_vec {F ι : Type} [Field F] [CharP F 2] (w : ι → F) : w + w = 0 :=
  funext fun _ => CharTwo.add_self_eq_zero _

theorem padsReach : PadsReach := by
  intro F V _ _ _ _ M A B
  classical
  obtain ⟨N, hN, h⟩ := fibre (D := V → V → Fin M → F) (IsPads A B) padSum isPads_zero
    (fun _ _ => IsPads.add) (fun _ => IsPads.neg) padSum_add
  exact ⟨N, hN, fun y => h y _ _ (fun _ => Iff.rfl) (reached_iff two_vec y).symm⟩

end PackedAdder
