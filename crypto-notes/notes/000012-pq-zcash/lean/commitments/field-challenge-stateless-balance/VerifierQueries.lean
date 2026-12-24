import Mathlib
import Assets
import TiedForms
/-! Ver as an oracle algorithm: in each form its queries are made by a short decision tree, so every attacker,
followed by Ver, meets the conditions of the balance games. -/
open Finset Function

namespace FieldChallenge
section algorithms
variable {I : Type*} {O : I → Type*} {α β : Type*}

/-- run T, then U on its output -/
def Alg.bind : Alg I O α → (α → Alg I O β) → Alg I O β
  | ret a, U => U a
  | ask ξ k, U => ask ξ fun y => (k y).bind U
theorem run_bind (H) (U : α → Alg I O β) : ∀ T : Alg I O α, (T.bind U).run H = (U (T.run H)).run H
  | .ret _ => rfl
  | .ask ξ k => run_bind H U (k (H ξ))
theorem asked_bind (H) (U : α → Alg I O β) :
    ∀ T : Alg I O α, (T.bind U).asked H = T.asked H ++ (U (T.run H)).asked H
  | .ret _ => rfl
  | .ask ξ k => congrArg (ξ :: ·) (asked_bind H U (k (H ξ)))

/-- some algorithm with at most n queries makes all the queries R H -/
def Asks (R : (∀ ξ, O ξ) → I → Prop) (n : ℕ) : Prop :=
  ∃ U : Alg I O Unit, ∀ H, (U.asked H).length ≤ n ∧ ∀ ξ, R H ξ → ξ ∈ U.asked H

/-- queries in n stages, each fixed by the answers to the earlier stages -/
theorem asks_stages {J : Type*} [Fintype J] (n : ℕ) (q : ℕ → J → (∀ ξ, O ξ) → I) {R : (∀ ξ, O ξ) → I → Prop}
    (hR : ∀ H ξ, R H ξ → ∃ t < n, ∃ j, ξ = q t j H)
    (dep : ∀ t < n, ∀ j H H', (∀ s < t, ∀ j, HEq (H (q s j H)) (H' (q s j H'))) → q t j H = q t j H') :
    Asks R (n * Fintype.card J) := by
  classical
  let tr := fun (p : Fin n × J) (H : ∀ ξ, O ξ) => (⟨q p.1 p.2 H, H _⟩ : Σ ξ, O ξ)
  have key : ∀ l : List (Fin n × J), l.Pairwise (·.1 ≤ ·.1) → ∀ h, ∃ T : Alg I O Unit,
      ∀ H, (∀ p ∉ l, tr p H = tr p h) → T.asked H = l.map fun p => q p.1 p.2 H := by
    intro l
    induction l with
    | nil => exact fun _ _ => ⟨.ret (), fun _ _ => rfl⟩
    | cons i l ih =>
      intro hl h
      obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
      have e : ∀ H, (∀ p ∉ i :: l, tr p H = tr p h) → q i.1 i.2 H = q i.1 i.2 h := fun H a =>
        dep _ i.1.2 _ _ _ fun s hs j => (Sigma.mk.inj (a (⟨s, hs.trans i.1.2⟩, j) fun m =>
          (List.mem_cons.1 m).elim (fun m => hs.ne (congrArg (·.1.1) m)) fun m => hs.not_ge (h1 _ m))).2
      have : ∀ y, ∃ g, ∀ H, (∀ p ∉ i :: l, tr p H = tr p h) → H (q i.1 i.2 h) = y → ∀ p ∉ l, tr p H = tr p g := by
        intro y
        by_cases c : ∃ g, (∀ p ∉ i :: l, tr p g = tr p h) ∧ g (q i.1 i.2 h) = y
        · obtain ⟨g, a, b⟩ := c
          refine ⟨g, fun H a' b' p hp => ?_⟩
          by_cases x : p = i
          · subst x
            refine (congrArg (fun ξ => (⟨ξ, H ξ⟩ : Σ ξ, O ξ)) (e H a')).trans
              (.trans ?_ (congrArg (fun ξ => (⟨ξ, g ξ⟩ : Σ ξ, O ξ)) (e g a)).symm)
            simp only [b, b']
          · rw [a' p (by simp [x, hp]), a p (by simp [x, hp])]
        · exact ⟨h, fun H a b => (c ⟨H, a, b⟩).elim⟩
      choose g hg using this
      choose T hT using ih h2
      exact ⟨.ask (q i.1 i.2 h) fun y => T (g y), fun H a => by
        rw [Alg.asked, hT _ H (hg _ H a rfl), List.map_cons, e H a]⟩
  by_cases c : Nonempty (∀ ξ, O ξ)
  · obtain ⟨T, hT⟩ := key ((univ : Finset (Fin n × J)).toList.mergeSort fun a b => a.1 ≤ b.1)
      ((List.pairwise_mergeSort (by simpa using fun _ _ _ _ _ _ => le_trans) (by simpa using fun _ _ _ _ => le_total _ _)
        _).imp of_decide_eq_true) c.some
    refine ⟨T, fun H => ?_⟩
    rw [hT H (by simp)]
    exact ⟨by simp, fun ξ a => by obtain ⟨t, ht, j, rfl⟩ := hR H ξ a; exact List.mem_map.2 ⟨(⟨t, ht⟩, j), by simp, rfl⟩⟩
  · exact ⟨.ret (), fun H => (c ⟨H⟩).elim⟩

/-- Alg.Within loses nothing: attackers with Q queries, followed by a verifier with n queries, have the same
outputs and meet it with Q + n, on a domain that holds any given finite set. -/
theorem within_bind [∀ ξ, Finite (O ξ)] {S : Type*} [Finite S] (T : S → Alg I O α) (Q n : ℕ)
    (hQ : ∀ s H, ((T s).asked H).length ≤ Q) (Reads : S → (∀ ξ, O ξ) → α → I → Prop)
    (hV : ∀ s H, Asks (Reads s · ((T s).run H)) n) (D : Finset I) :
    ∃ Dom ⊇ D, ∃ T' : S → Alg I O α, ∀ s, (∀ H, (T' s).run H = (T s).run H) ∧ (T' s).Within Dom (Q + n) (Reads s) := by
  classical
  have fin : ∀ T : Alg I O α, {ξ | ∃ H, ξ ∈ T.asked H}.Finite := fun T => by
    induction T with
    | ret => simp [Alg.asked]
    | ask ξ k ih =>
      refine ((Set.finite_iUnion ih).insert ξ).subset ?_
      rintro η ⟨H, h⟩
      exact (List.mem_cons.1 h).imp id fun h => Set.mem_iUnion.2 ⟨_, H, h⟩
  have : ∀ s a, ∃ U : Alg I O Unit, ∀ H, (T s).run H = a →
      (U.asked H).length ≤ n ∧ ∀ ξ, Reads s H a ξ → ξ ∈ U.asked H := fun s a => by
    by_cases c : ∃ H, (T s).run H = a
    · obtain ⟨H, rfl⟩ := c; exact (hV s H).imp fun _ h H' _ => h H'
    · exact ⟨.ret (), fun H h => (c ⟨H, h⟩).elim⟩
  choose U hU using this
  let T' := fun s => (T s).bind fun a => (U s a).bind fun _ => .ret a
  have r : ∀ s H, (T' s).run H = (T s).run H := fun s H => by rw [run_bind, run_bind]; rfl
  have a : ∀ s H, (T' s).asked H = (T s).asked H ++ (U s ((T s).run H)).asked H := fun s H => by
    rw [asked_bind, asked_bind]; simp [Alg.asked]
  refine ⟨D ∪ (Set.finite_iUnion fun s => fin (T' s)).toFinset, subset_union_left, T', fun s => ⟨r s, fun H => ?_,
    fun H ξ h => mem_union_right _ ((Set.Finite.mem_toFinset _).2 (Set.mem_iUnion.2 ⟨s, H, h⟩)), fun H ξ h => ?_⟩⟩
  · rw [a, List.length_append]; exact add_le_add (hQ s H) (hU s _ H rfl).1
  · rw [a]; exact List.mem_append_right _ ((hU s _ H rfl).2 ξ (r s H ▸ h))

/-- an output that wins for one setup and one oracle gives an attacker within the budget of Ver alone -/
theorem can_win [∀ ξ, Finite (O ξ)] {S : Type*} [Finite S] (Reads : S → (∀ ξ, O ξ) → α → I → Prop)
    (Wins : S → (∀ ξ, O ξ) → α → Prop) {s H0 a} (h : Wins s H0 a) {n} (hV : ∀ s, Asks (Reads s · a) n) :
    ∃ Dom, ∃ T : S → Alg I O α, (∀ s, (T s).Within Dom n (Reads s)) ∧
      0 < dens {p : S × Oracles H0 Dom | Wins p.1 p.2.1 ((T p.1).run p.2.1)} := by
  obtain ⟨Dom, -, T, hT⟩ := within_bind (fun _ : S => .ret a) 0 n (fun _ _ => le_rfl) Reads (fun s _ => hV s) ∅
  have : Nonempty S := ⟨s⟩
  exact ⟨Dom, T, fun s => zero_add n ▸ (hT s).2, div_pos (Nat.cast_pos.2 ((Set.ncard_pos (Set.toFinite _)).2
    ⟨(s, ⟨H0, fun _ _ => rfl⟩), by simpa only [Set.mem_setOf_eq, (hT s).1, Alg.run] using h⟩)) (Nat.cast_pos.2 Nat.card_pos)⟩
end algorithms

open OneWordPerRow SlopeRowCount RingModQ
variable {d : ℕ} [NeZero d] {K : Type} [CommRing K] [Algebra ℝ K] {P : Neg d K} {F : Type} [Field F]
  {sp : Scheme P F} {CW Dg Msg : Type} (A : Fin sp.M → sp.Vec)

theorem fill_congr (ξ : CInput sp CW Dg) {h h' : Vectors sp CW Dg} (π)
    (a : h.row ξ.adv.t1 ξ.adv.cw = h'.row ξ.adv.t1 ξ.adv.cw)
    (b : ∀ r, h.vec ξ.adv (ξ.rows r).2.1 (ξ.rows r).2.2.1 = h'.vec ξ.adv (ξ.rows r).2.1 (ξ.rows r).2.2.1) :
    ξ.stmt A h = ξ.stmt A h' ∧ ξ.fill A h π = ξ.fill A h' π := by
  have : ξ.stmt A h = ξ.stmt A h' := by
    unfold CInput.stmt Advert.row Advert.extra; simp only [a, b]
  exact ⟨this, by unfold CInput.fill; rw [this]⟩

theorem Close.ver (cl : Close sp CW Dg Msg) : Asks (cl.Reads A) (9 * cl.k ^ 2) := by
  have := asks_stages (J := Fin cl.k × Fin cl.k) (R := cl.Reads A) 9 (fun t ⟨i, j⟩ H => match t with
    | 0 => .id (cl.adv i)
    | 1 => .lab none (List.ofFn fun i => H (.id (cl.adv i)))
    | 2 => .x (cl.X H i j)
    | 3 => .row (cl.adv i).t1 (cl.adv i).cw
    | 4 => .x0 (cl.adv i)
    | 5 => .ctx (cl.lab H) cl.V cl.msg
    | 6 => .vec (H (.id (cl.adv i))) (cl.lab H) (.pad j)
    | 7 => .vec (H (.id (cl.adv i))) (cl.lab H) (.blinder j)
    | _ => .c (cl.input A H i)) ?_ ?_
  · simpa [sq] using this
  · rintro H _ ⟨i, rfl | rfl | rfl | ⟨j, -, rfl⟩⟩
    exacts [⟨3, by omega, (i, i), rfl⟩, ⟨4, by omega, (i, i), rfl⟩, ⟨8, by omega, (i, i), rfl⟩, ⟨2, by omega, (i, j), rfl⟩]
  rintro t ht ⟨i, j⟩ H H' h
  have e0 : 0 < t → ∀ i, H (.id (cl.adv i)) = H' (.id (cl.adv i)) := fun c i => eq_of_heq (h 0 c (i, i))
  have e1 : 1 < t → cl.lab H = cl.lab H' := fun c => eq_of_heq (h 1 c (i, i))
  interval_cases t <;> try simp [Close.X, e0, e1]
  have e2 : cl.x H = cl.x H' := funext₂ fun i j => eq_of_heq (h 2 (by omega) (i, j))
  have e4 : H (.x0 (cl.adv i)) = H' (.x0 (cl.adv i)) := eq_of_heq (h 4 (by omega) (i, i))
  have e5 : H (.ctx (cl.lab H) cl.V cl.msg) = H' (.ctx (cl.lab H') cl.V cl.msg) := eq_of_heq (h 5 (by omega) (i, i))
  refine (fill_congr A _ _ (h' := Oracle.vectors H') (eq_of_heq (h 3 (by omega) (i, i))) ?_).2.trans ?_
  · rintro ⟨j, _ | _⟩
    · exact (eq_of_heq (h 6 (by omega) (i, j))).trans (by rw [e1 (by omega)]; rfl)
    · exact (eq_of_heq (h 7 (by omega) (i, j))).trans (by rw [e1 (by omega)]; rfl)
  · clear h; unfold Close.input Close.Y'
    congr 2 <;> first | exact e5 | exact LinearMap.ext fun _ => by simp [e2, e4] | simp [e1, e2, e4]

theorem Close2.ver (cl : Close2 sp CW Dg Msg) : Asks (cl.Reads A) 16 := by
  refine asks_stages (J := Fin 2) 8 (fun t i H => match t with
    | 0 => .id (cl.adv i)
    | 1 => .lab cl.V (List.ofFn fun i => H (.id (cl.adv i)))
    | 2 => .x (cl.X H)
    | 3 => .row (cl.adv i).t1 (cl.adv i).cw
    | 4 => .x0 (cl.adv i)
    | 5 => .ctx (cl.lab H) cl.V cl.msg
    | 6 => .vec (H (.id (cl.adv i))) (cl.lab H) (.blinder i.rev)
    | _ => .c (cl.input A H i)) ?_ fun t ht i H H' h => ?_
  · rintro H _ (rfl | ⟨i, rfl | rfl | rfl⟩)
    exacts [⟨2, by omega, 0, rfl⟩, ⟨3, by omega, i, rfl⟩, ⟨4, by omega, i, rfl⟩, ⟨7, by omega, i, rfl⟩]
  have e0 : 0 < t → ∀ i, H (.id (cl.adv i)) = H' (.id (cl.adv i)) := fun c i => eq_of_heq (h 0 c i)
  have e1 : 1 < t → cl.lab H = cl.lab H' := fun c => eq_of_heq (h 1 c i)
  interval_cases t <;> try simp [Close2.X, e0, e1]
  have e2 : cl.x H = cl.x H' := eq_of_heq (h 2 (by omega) i)
  have e4 : H (.x0 (cl.adv i)) = H' (.x0 (cl.adv i)) := eq_of_heq (h 4 (by omega) i)
  refine (fill_congr A _ _ (h' := Oracle.vectors H') (eq_of_heq (h 3 (by omega) i)) fun _ =>
    (eq_of_heq (h 6 (by omega) i)).trans (by rw [e1 (by omega)]; rfl)).2.trans ?_
  unfold Close2.input Close2.Y'
  congr 2 <;> first | exact eq_of_heq (h 5 (by omega) i) | exact LinearMap.ext fun _ => by simp [e2, e4] | simp [e1, e2, e4]

section assets
open Assets
variable {sp : AScheme P F} (A : Fin sp.M → sp.Vec)
theorem Assets.fill_congr (ξ : CInputA sp CW Dg) {h h' : Vectors sp.toScheme CW Dg} (π)
    (a : h.row ξ.adv.t1 ξ.adv.cw = h'.row ξ.adv.t1 ξ.adv.cw)
    (b : ∀ r, h.vec ξ.adv (ξ.rows r).2.1 (ξ.rows r).2.2.1 = h'.vec ξ.adv (ξ.rows r).2.1 (ξ.rows r).2.2.1) :
    ξ.fill A h π = ξ.fill A h' π := by
  unfold CInputA.fill CInput.fill; rw [(FieldChallenge.fill_congr A _ π a b).1]

theorem Assets.CloseA.ver (cl : CloseA sp CW Dg Msg) (i0 : Fin cl.k) : Asks (cl.Reads A) (11 * cl.k ^ 2) := by
  have := asks_stages (J := Fin cl.k × Fin cl.k) (R := cl.Reads A) 11 (fun t ⟨i, j⟩ H => match t with
    | 0 => .base (.id (cl.adv i))
    | 1 => .lab cl.V (List.ofFn fun i => H (.base (.id (cl.adv i))))
    | 2 => .base (.x (cl.X H i j))
    | 3 => .base (.row (cl.adv i).t1 (cl.adv i).cw)
    | 4 => .base (.x0 (cl.adv i))
    | 5 => .ctx (cl.lab H) cl.V cl.msg
    | 6 => .base (.vec (H (.base (.id (cl.adv i)))) (cl.lab H) (.pad j))
    | 7 => .base (.vec (H (.base (.id (cl.adv i)))) (cl.lab H) (.blinder j))
    | 8 => .base (.vec (H (.base (.id (cl.adv i)))) (cl.st i) (.late 0))
    | 9 => .γ cl.k cl.adv cl.V
    | _ => .c (cl.input A H i)) ?_ ?_
  · simpa [sq] using this
  · rintro H _ (rfl | ⟨i, rfl | rfl | rfl | ⟨j, -, rfl⟩⟩)
    exacts [⟨9, by omega, (i0, i0), rfl⟩, ⟨3, by omega, (i, i), rfl⟩, ⟨4, by omega, (i, i), rfl⟩,
      ⟨10, by omega, (i, i), rfl⟩, ⟨2, by omega, (i, j), rfl⟩]
  rintro t ht ⟨i, j⟩ H H' h
  have e0 : 0 < t → ∀ i, H (.base (.id (cl.adv i))) = H' (.base (.id (cl.adv i))) := fun c i => eq_of_heq (h 0 c (i, i))
  have e1 : 1 < t → cl.lab H = cl.lab H' := fun c => eq_of_heq (h 1 c (i, i))
  interval_cases t <;> try simp [CloseA.X, e0, e1]
  have e2 : cl.x H = cl.x H' := funext₂ fun i j => eq_of_heq (h 2 (by omega) (i, j))
  have e4 : H (.base (.x0 (cl.adv i))) = H' (.base (.x0 (cl.adv i))) := eq_of_heq (h 4 (by omega) (i, i))
  have e5 : H (.ctx (cl.lab H) cl.V cl.msg) = H' (.ctx (cl.lab H') cl.V cl.msg) := eq_of_heq (h 5 (by omega) (i, i))
  have e9 : cl.γ H = cl.γ H' := eq_of_heq (h 9 (by omega) (i, i))
  refine (Assets.fill_congr A _ _ (h' := OracleA.vectors H') (eq_of_heq (h 3 (by omega) (i, i))) ?_).trans ?_
  · rintro (_ | ⟨j, _ | _⟩)
    · exact eq_of_heq (h 8 (by omega) (i, i))
    · exact (eq_of_heq (h 6 (by omega) (i, j))).trans (by rw [e1 (by omega)]; rfl)
    · exact (eq_of_heq (h 7 (by omega) (i, j))).trans (by rw [e1 (by omega)]; rfl)
  · unfold CloseA.input CloseA.Y'
    rw [e5, e1 (by omega), e2, e4, e9]

theorem Assets.CloseA2.ver (cl : CloseA2 sp CW Dg Msg) : Asks (cl.Reads A) 20 := by
  refine asks_stages (J := Fin 2) 10 (fun t i H => match t with
    | 0 => .base (.id (cl.adv i))
    | 1 => .lab cl.V (List.ofFn fun i => H (.base (.id (cl.adv i))))
    | 2 => .γ 2 cl.adv cl.V
    | 3 => .x (cl.X H) cl.V (cl.γ H)
    | 4 => .base (.row (cl.adv i).t1 (cl.adv i).cw)
    | 5 => .base (.x0 (cl.adv i))
    | 6 => .ctx (cl.lab H) cl.V cl.msg
    | 7 => .base (.vec (H (.base (.id (cl.adv i)))) (cl.lab H) (.blinder i.rev))
    | 8 => .base (.vec (H (.base (.id (cl.adv i)))) (cl.st i) (.late 0))
    | _ => .c (cl.input A H i)) ?_ fun t ht i H H' h => ?_
  · rintro H _ (rfl | rfl | ⟨i, rfl | rfl | rfl⟩)
    exacts [⟨2, by omega, 0, rfl⟩, ⟨3, by omega, 0, rfl⟩, ⟨4, by omega, i, rfl⟩, ⟨5, by omega, i, rfl⟩,
      ⟨9, by omega, i, rfl⟩]
  have e0 : 0 < t → ∀ i, H (.base (.id (cl.adv i))) = H' (.base (.id (cl.adv i))) := fun c i => eq_of_heq (h 0 c i)
  have e1 : 1 < t → cl.lab H = cl.lab H' := fun c => eq_of_heq (h 1 c i)
  have e2 : 2 < t → cl.γ H = cl.γ H' := fun c => eq_of_heq (h 2 c i)
  interval_cases t <;> try simp [CloseA2.X, e0, e1, e2]
  have e3 : cl.x H = cl.x H' := eq_of_heq (h 3 (by omega) i)
  have e5 : H (.base (.x0 (cl.adv i))) = H' (.base (.x0 (cl.adv i))) := eq_of_heq (h 5 (by omega) i)
  have e6 : H (.ctx (cl.lab H) cl.V cl.msg) = H' (.ctx (cl.lab H') cl.V cl.msg) := eq_of_heq (h 6 (by omega) i)
  refine (Assets.fill_congr A _ _ (h' := OracleA.vectors H') (eq_of_heq (h 4 (by omega) i)) ?_).trans ?_
  · rintro (_ | _)
    · exact eq_of_heq (h 8 (by omega) i)
    · exact (eq_of_heq (h 7 (by omega) i)).trans (by rw [e1 (by omega)]; rfl)
  · unfold CloseA2.input CloseA2.Y'
    rw [e6, e1 (by omega), e2 (by omega), e3, e5]
end assets

section tied
open Tied
variable {k0 : Type} [Field k0] [Algebra k0 F] {sp : TScheme P F k0}
/-- the queries that the forms with ties share, in nine stages -/
def Tied.Core.stage (cl : Core sp CW Dg Msg) (H : OracleT sp CW Dg Msg) (i j : Fin cl.k) : ℕ → QueryT sp CW Dg Msg
  | 0 => .base (.id (cl.adv i))
  | 1 => .base (.lab none (List.ofFn fun i => H (.base (.id (cl.adv i)))))
  | 2 => .dg (cl.Φ H i)
  | 3 => .x (cl.X H i j)
  | 4 => .χ (cl.Φ H i).toLists
  | 5 => .χ' (cl.Φ H i).toTies
  | 6 => .base (.x0 (cl.adv i))
  | 7 => .base (.row (cl.adv i).t1 (cl.adv i).cw)
  | _ => .base (.ctx (cl.lab H) cl.V cl.msg)

theorem Tied.Core.stage_reads (cl : Core sp CW Dg Msg) {H ξ} : cl.Reads H ξ → ∃ t < 9, ∃ i j, ξ = cl.stage H i j t := by
  rintro ⟨i, rfl | rfl | rfl | rfl | rfl | ⟨j, -, rfl⟩⟩
  exacts [⟨7, by omega, i, i, rfl⟩, ⟨6, by omega, i, i, rfl⟩, ⟨4, by omega, i, i, rfl⟩, ⟨5, by omega, i, i, rfl⟩,
    ⟨2, by omega, i, i, rfl⟩, ⟨3, by omega, i, j, rfl⟩]

theorem Tied.Core.stage_congr (cl : Core sp CW Dg Msg) {H H' : OracleT sp CW Dg Msg} {t}
    (h : ∀ s < t, s < 9 → ∀ i j, HEq (H (cl.stage H i j s)) (H' (cl.stage H' i j s))) (i j : Fin cl.k) :
    (t < 9 → cl.stage H i j t = cl.stage H' i j t) ∧ (9 ≤ t → H (.base (.id (cl.adv i))) = H' (.base (.id (cl.adv i))) ∧
      cl.lab H = cl.lab H' ∧ ((cl.Φ H i).rows : cl.Rows → _) = (cl.Φ H' i).rows ∧ cl.x H = cl.x H' ∧ cl.Y' H = cl.Y' H' ∧ cl.L H i = cl.L H' i ∧
      cl.U H i = cl.U H' i) := by
  have e0 : 0 < t → ∀ i, H (.base (.id (cl.adv i))) = H' (.base (.id (cl.adv i))) :=
    fun c i => eq_of_heq (h 0 c (by omega) i i)
  have e1 : 1 < t → cl.lab H = cl.lab H' := fun c => eq_of_heq (h 1 c (by omega) i i)
  have e2 : 2 < t → ∀ i, H (.dg (cl.Φ H i)) = H' (.dg (cl.Φ H' i)) := fun c i => eq_of_heq (h 2 c (by omega) i i)
  refine ⟨fun c => ?_, fun c => ?_⟩
  · interval_cases t <;> simp [Core.stage, Core.X, e0, e1, e2] <;> simp [Core.Φ, e1]
  have e3 : cl.x H = cl.x H' := funext₂ fun i j => eq_of_heq (h 3 (by omega) (by omega) i j)
  have e4 : (cl.Φ H i).ties H = (cl.Φ H' i).ties H' :=
    congrArg₂ allTies (eq_of_heq (h 4 (by omega) (by omega) i i)) (eq_of_heq (h 5 (by omega) (by omega) i i))
  have e6 : cl.x0 H i = cl.x0 H' i := eq_of_heq (h 6 (by omega) (by omega) i i)
  exact ⟨e0 (by omega) i, e1 (by omega), by unfold Core.Φ; rw [e1 (by omega)], e3, by unfold Core.Y'; rw [e3],
    LinearMap.ext fun μ => Prod.ext (congrArg (μ _ + · * μ _) e6) (funext fun t => congrArg (μ _ - ·) (congrFun (LinearMap.congr_fun e4 _) t)),
    by unfold Core.U; rw [e6]⟩

theorem Tied.CloseT.ver {sp : TScheme P F F} (A) (cl : CloseT sp CW Dg Msg) :
    Asks (cl.Reads A ·) (11 * (cl.k * (cl.k + (sp.rows cl.k + (sp.T0 + 1))))) := by
  have := asks_stages (J := Fin cl.k × (Fin cl.k ⊕ cl.Rows)) (R := (cl.Reads A ·)) 11 (fun t ⟨i, j⟩ H =>
    if t < 9 then cl.stage H i (j.elim id fun _ => i) t else if t = 9 then j.elim (fun _ => .base (.id (cl.adv i)))
      fun r => .base (.vec (H (.base (.id (cl.adv i)))) ((cl.Φ H i).rows r).2.1 ((cl.Φ H i).rows r).2.2.1)
    else .base (.c (cl.input A H i))) ?_ ?_
  · simpa using this
  · rintro H _ (h | ⟨i, rfl⟩)
    · obtain ⟨t, c, i, j, rfl⟩ := cl.stage_reads h
      exact ⟨t, by omega, (i, .inl j), (if_pos c).symm⟩
    · exact ⟨10, by omega, (i, .inl i), rfl⟩
  rintro t ht ⟨i, j⟩ H H' h
  obtain ⟨a, b⟩ := cl.stage_congr (H := H) (H' := H') (t := t) (fun s c c' i j => by
    have := h s c (i, .inl j); simp only [] at this; rwa [if_pos c', if_pos c'] at this) i (j.elim id fun _ => i)
  rcases lt_or_ge t 9 with c | c
  · simp only [c, if_true, a c]
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := b c
  interval_cases t
  · simp only [e0, e2]; rfl
  refine congrArg (QueryT.base <| .c ·) ((fill_congr A _ _ (h' := (OracleT.base H').vectors)
    (eq_of_heq (h 7 (by omega) (i, .inl i))) fun r => (eq_of_heq (h 9 (by omega) (i, .inr r))).trans ?_).2.trans ?_)
  · rw [e2]; rfl
  · have e8 : H (.base (.ctx (cl.lab H) cl.V cl.msg)) = H' (.base (.ctx (cl.lab H') cl.V cl.msg)) :=
      eq_of_heq (h 8 (by omega) (i, .inl i))
    unfold CloseT.input
    rw [e8, e1, e2, e3, e4, e5, e6]

theorem Tied.CloseD.ver [Finite F] (b : Module.Basis (Fin 2) k0 F) (A) (cl : CloseD sp CW Dg Msg) :
    Asks (cl.Reads b A ·) (12 * (cl.k * (cl.k + (sp.rows cl.k + (sp.T0 + 1) + 2)))) := by
  have := asks_stages (J := Fin cl.k × (Fin cl.k ⊕ cl.Rows ⊕ Fin 2)) (R := (cl.Reads b A ·)) 12 (fun t ⟨i, j⟩ H =>
    if t < 9 then cl.stage H i (j.elim id fun _ => i) t else if t = 9 then j.elim (fun _ => .base (.id (cl.adv i)))
      (Sum.elim (fun r => .base (.vec (H (.base (.id (cl.adv i)))) ((cl.Φ H i).rows r).2.1 ((cl.Φ H i).rows r).2.2.1))
        fun r : Fin 2 => .base (.vec (H (.base (.id (cl.adv i)))) (cl.st i) (.late r)))
    else if t = 10 then .γ (cl.G b H i) else .base (.c (cl.input b A H i))) ?_ ?_
  · simpa using this
  · rintro H _ (h | ⟨i, rfl | rfl⟩)
    · obtain ⟨t, c, i, j, rfl⟩ := cl.stage_reads h
      exact ⟨t, by omega, (i, .inl j), (if_pos c).symm⟩
    exacts [⟨11, by omega, (i, .inl i), rfl⟩, ⟨10, by omega, (i, .inl i), rfl⟩]
  rintro t ht ⟨i, j⟩ H H' h
  obtain ⟨a, e⟩ := cl.stage_congr (H := H) (H' := H') (t := t) (fun s c c' i j => by
    have := h s c (i, .inl j); simp only [] at this; rwa [if_pos c', if_pos c'] at this) i (j.elim id fun _ => i)
  rcases lt_or_ge t 9 with c | c
  · simp only [c, if_true, a c]
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := e c
  have e7 : cl.rel b H i = cl.rel b H' i := by unfold CloseD.rel; rw [e3]
  interval_cases t
  · simp only [e0, e2]; rfl
  · refine congrArg QueryT.γ ?_
    unfold CloseD.G CloseD.val Core.Φ; rw [e1, e7, e4]
  refine congrArg (QueryT.base <| .c ·) ((fill_congr A _ _ (h' := (OracleT.base H').vectors)
    (eq_of_heq (h 7 (by omega) (i, .inl i))) fun r => (eq_of_heq ?_)).2.trans ?_)
  · rcases r with r | r
    · exact (h 9 (by omega) (i, .inr (.inl r))).trans (by rw [e2]; rfl)
    · exact h 9 (by omega) (i, .inr (.inr r))
  · have e8 : H (.base (.ctx (cl.lab H) cl.V cl.msg)) = H' (.base (.ctx (cl.lab H') cl.V cl.msg)) :=
      eq_of_heq (h 8 (by omega) (i, .inl i))
    have e9 : cl.γ b H i = cl.γ b H' i := eq_of_heq (h 10 (by omega) (i, .inl i))
    unfold CloseD.input
    rw [e8, e1, e2, e5, e6, e7, e9]

/-- the forms of Section C.2 in a scheme with ties -/
theorem Asks.base {R : Oracle sp.toScheme CW Dg Msg → _ → Prop} {n} : Asks R n →
    Asks (fun (H : OracleT sp CW Dg Msg) ξ => ∃ η, ξ = .base η ∧ R H.base η) n := by
  rintro ⟨U, h⟩
  have : ∀ U : Alg _ Query.Out Unit, ∃ U' : Alg (QueryT sp CW Dg Msg) QueryT.Out Unit,
      ∀ H, U'.asked H = (U.asked (OracleT.base H)).map .base := fun U => by
    induction U with
    | ret => exact ⟨.ret (), fun _ => rfl⟩
    | ask ξ k ih => choose k' e using ih; exact ⟨.ask (.base ξ) k', fun H => congrArg (_ :: ·) (e _ H)⟩
  obtain ⟨U', e⟩ := this U
  exact ⟨U', fun H => ⟨by simpa [e] using (h _).1, by rintro _ ⟨η, rfl, r⟩; simpa [e] using (h _).2 η r⟩⟩
end tied

#print axioms within_bind
#print axioms can_win
#print axioms Close.ver
#print axioms Close2.ver
#print axioms Assets.CloseA.ver
#print axioms Assets.CloseA2.ver
#print axioms Tied.CloseT.ver
#print axioms Tied.CloseD.ver
end FieldChallenge
