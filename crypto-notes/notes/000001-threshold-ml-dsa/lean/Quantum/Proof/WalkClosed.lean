import Quantum.Proof.WalkCall
import Quantum.Proof.WalkRun
import Quantum.Proof.WalkEdges
import Quantum.Proof.WalkClosedCount
import Common.Prog
/-! # HashChain with a closed part on a finite run

The set of databases holds a clash, or a witness whose last cell is recorded. Layers reach open cells alone. A first
call in the part is a fresh draw, and a first call outside it meets a head of the database or a head that a recorded
cell names. -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Compressed
variable {C V B B' B'' : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B] [Fintype B'] [Fintype B'']
variable {op : C → Prop} {r r' k : ℕ}

namespace Closed
variable {T : Type} {Γ : HashChain.Game Unit C V T} {ν n m : ℕ} {γ ε : ℝ}
/-- A clash, or a witness whose last cell the record holds. -/
def Bad (Γ : HashChain.Game Unit C V T) (Rc D : DB C V) : Prop :=
  HashChain.Clash Γ.head (entries D) ∨ ∃ W ⊆ entries D, ∃ x, Γ.wit () W x ∧ Rc x ≠ none
theorem Bad.grow {Rc D D' : DB C V} (h : Bad Γ Rc D) (hD : entries D ⊆ entries D') : Bad Γ Rc D' := by
  rcases h with ⟨a, ha, b, hb, h⟩ | ⟨W, hW, h⟩
  · exact .inl ⟨a, hD ha, b, hD hb, h⟩
  · exact .inr ⟨W, hW.trans hD, h⟩
/-- bil_count, with the cells of a column inside a named set. -/
theorem bil_sets (Ed : DB C V → C → V → Prop) (x : ℝ) (y : ℕ) (hx : 0 ≤ x) (h0 : ∀ E j u, Ed E j u → E j = none)
    (hr : ∀ E j, (chance {u | Ed E j u} : ℝ) ≤ x)
    (hc : ∀ D : DB C V, ∃ S : Finset C, S.card ≤ y ∧ ∀ j u, D j = some u → Ed (D.drop j) j u → j ∈ S) : Bil Ed √(x * y) :=
  bil_count Ed x y hx h0 hr fun D => by
    obtain ⟨S, hS, h⟩ := hc D
    refine le_trans (card_le_card fun j hj => ?_) hS
    obtain ⟨u, hu, he⟩ := (mem_filter.1 hj).2
    exact h j u hu he
variable (hΓ : Γ.Ok ⟨1, ν, ν, γ, fun _ => ε⟩)
include hΓ
theorem gamma_pos : 0 < γ := by
  have u : V := Classical.arbitrary V
  by_contra h
  have h0 := chance_of_unif (S := {y | Γ.head y = Γ.head u}) le_rfl
    ((hΓ.spread (Γ.head u)).trans (ENNReal.ofReal_le_ofReal (not_lt.1 h)))
  rw [chance_eq] at h0
  have : (0 : ℝ) < ∑ y : V, if y ∈ {y | Γ.head y = Γ.head u} then 1 else 0 :=
    sum_pos' (fun y _ => by split_ifs <;> norm_num) ⟨u, mem_univ _, by simp⟩
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  exact absurd h0 (not_le.2 (div_pos this hV))
theorem spread (t : T) : (chance {y | Γ.head y = t} : ℝ) ≤ γ := chance_of_unif (gamma_pos hΓ).le (hΓ.spread t)
/-- An entry of a witness in the part is its last entry. -/
theorem last_of_part {W : Finset (C × V)} {x : C} (h : Γ.wit () W x) {a : C × V} (ha : a ∈ W)
    (hp : (Γ.part () a.1).isSome) : a.1 = x := by
  obtain ⟨⟨y, hy⟩, hx⟩ := hΓ.last () W x h
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hp
  obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.1 hx
  have h1 : i < 1 := hΓ.parts () _ _ hi
  have h2 : i' < 1 := hΓ.parts () _ _ hi'
  have e : Γ.part () a.1 = Γ.part () (x, y).1 := by rw [hi, hi']; congr 1; omega
  rw [hΓ.one () W x h a ha _ hy hp e]
/-- The last cell names the head of each other entry. -/
theorem named (hn : ∀ x, Γ.part () x = none → Γ.names () x = ∅) {W : Finset (C × V)} {x : C} (h : Γ.wit () W x)
    {a : C × V} (ha : a ∈ W) (hx : a.1 ≠ x) : Γ.head a.2 ∈ Γ.names () x := by
  obtain ⟨b, hb, _, hab⟩ := hΓ.linked () W x h a ha hx
  have : (Γ.part () b.1).isSome := by
    by_contra hp
    rw [hn b.1 (by simpa using hp)] at hab
    simp at hab
  rwa [last_of_part hΓ h hb this] at hab
/-- A value at an open cell that makes a witness has a head that a recorded cell of the part names. -/
theorem new_witness (hn : ∀ x, Γ.part () x = none → Γ.names () x = ∅) {Rc E : DB C V} {j : C} {u : V} (hj : E j = none)
    (ho : Γ.part () j = none) (h0 : ¬ Bad Γ Rc E) (h1 : Bad Γ Rc (E.put j u))
    (hc : ¬ HashChain.Clash Γ.head (entries (E.put j u))) :
    ∃ x, (Rc x ≠ none ∧ (Γ.part () x).isSome) ∧ Γ.head u ∈ Γ.names () x := by
  obtain ⟨W, hW, x, hw, hx⟩ := h1.resolve_left hc
  have hp := (hΓ.last () W x hw).2
  have hin : (j, u) ∈ W := by
    by_contra hin
    exact h0 (.inr ⟨W, fun a ha => ((mem_put hj).1 (hW ha)).resolve_left fun e => hin (e ▸ ha), x, hw, hx⟩)
  exact ⟨x, ⟨hx, hp⟩, named hΓ hn hw hin fun e => by rw [← e, ho] at hp; simp at hp⟩
omit hΓ in
theorem open_of_block {Rc : DB C V} {j : C} (h : block (fun x => (Γ.part () x).isNone) Rc j = none) : Γ.part () j = none := by
  by_contra hp
  have : ¬ ((Γ.part () j).isNone = true) := by simpa using hp
  simp only [block, this, if_false] at h
  exact absurd h (Option.some_ne_none _)
theorem rate (hn : ∀ x, Γ.part () x = none → Γ.names () x = ∅) (s : ℕ) (Rc : DB C V)
    (hR : Small (fun x => (Γ.part () x).isSome) n m Rc) :
    Rate (ind (Bad Γ Rc)) (block (fun x => (Γ.part () x).isNone) Rc) s √((2 * s + ν ^ 2 * m) * γ) 0 := by
  have hγ := (gamma_pos hΓ).le
  set Rb := block (fun x => (Γ.part () x).isNone) Rc
  refine rate_mono _ _ _ _ ?_ fun E j u _ hj h => h.grow (entries_put u hj)
  have b1 : Bil (fun E j u => Cre (Bad Γ Rc) Rb s E j u ∧ HashChain.Clash Γ.head (entries (E.put j u))) √(s * γ * (2 : ℕ)) := by
    refine bil_sets _ _ _ (by positivity) (fun E j u h => h.1.2.1) (fun E j => ?_) fun D => ?_
    · by_cases h : ∃ u, Cre (Bad Γ Rc) Rb s E j u
      · obtain ⟨u, _, hj, hs, h0, _⟩ := h
        exact (chance_mono fun u hu => hu.2).trans
          (chance_clash Γ.head hγ (spread hΓ) hj (atMost_of_put hj hs) fun h => h0 (.inl h))
      · exact (chance_mono (S' := ∅) fun u hu => h ⟨u, hu.1⟩).trans (by rw [chance_empty]; positivity)
    · by_cases h : HashChain.Clash Γ.head (entries D)
      · obtain ⟨a, ha, b, hb, hab⟩ := h
        refine ⟨{a.1, b.1}, card_le_two, fun j u _ ⟨⟨_, _, _, h0, _⟩, _⟩ => ?_⟩
        by_contra hne
        simp only [mem_insert, mem_singleton, not_or] at hne
        exact h0 (.inl ⟨a, mem_drop ha (Ne.symm hne.1), b, mem_drop hb (Ne.symm hne.2), hab⟩)
      · refine ⟨∅, by simp, fun j u hu ⟨_, hc⟩ => ?_⟩
        rw [put_drop hu] at hc
        exact (h hc).elim
  have b2 : Bil (fun E j u => Cre (Bad Γ Rc) Rb s E j u ∧ ¬ HashChain.Clash Γ.head (entries (E.put j u)))
      √(ν * m * γ * (ν : ℕ)) := by
    refine bil_sets _ _ _ (by positivity) (fun E j u h => h.1.2.1) (fun E j => ?_) fun D => ?_
    · refine le_trans (chance_mono ?_) (chance_named Γ.head (Γ.names ()) hγ (spread hΓ) (hΓ.few ()) hR.2)
      rintro u ⟨⟨hb, hj, _, h0, h1⟩, hc⟩
      exact new_witness hΓ hn hj (open_of_block hb) h0 h1 hc
    · by_cases h : ∃ W ⊆ entries D, ∃ x, Γ.wit () W x ∧ Rc x ≠ none
      · obtain ⟨W, hW, x, hw, hx⟩ := h
        refine ⟨(W.filter fun a => Γ.part () a.1 = none).image Prod.fst,
          card_image_le.trans (by convert hΓ.rest () W x hw), fun j u _ ⟨⟨hb, _, _, h0, _⟩, _⟩ => ?_⟩
        by_contra hne
        refine h0 (.inr ⟨W, fun a ha => mem_drop (hW ha) fun e => hne ?_, x, hw, hx⟩)
        exact mem_image.2 ⟨a, mem_filter.2 ⟨ha, e ▸ open_of_block hb⟩, e⟩
      · refine ⟨∅, by simp, fun j u hu ⟨⟨_, _, _, _, h1⟩, hc⟩ => ?_⟩
        rw [put_drop hu] at hc h1
        exact (h (h1.resolve_left hc)).elim
  refine (Bil.union (fun D => HashChain.Clash Γ.head (entries D)) b1 b2 (by positivity) (by positivity) (fun _ _ _ h => h.2)
    fun _ _ _ h => h.2).mono (fun E j u h => ?_) (le_of_eq (by congr 1; push_cast; ring))
  by_cases hc : HashChain.Clash Γ.head (entries (E.put j u))
  · exact .inl ⟨h, hc⟩
  · exact .inr ⟨h, hc⟩
omit hΓ in
theorem small_of_put {pt : C → Bool} {Rc : DB C V} {j : C} {v : V} (hj : Rc j = none) (h : Small pt n m (Rc.put j v)) :
    Small pt n m Rc := by
  refine ⟨atMost_of_put hj h.1, le_trans (Set.encard_le_encard fun c hc => ?_) h.2⟩
  have : c ≠ j := fun e => hc.1 (e ▸ hj)
  exact ⟨by simpa [DB.put, Function.update_of_ne this] using hc.1, hc.2⟩
/-- A first call in the part makes a clash or ends a witness. -/
theorem chance_part (hε : 0 ≤ ε) {Rc E : DB C V} {j : C} {s : ℕ} (hj : E j = none) (hp : (Γ.part () j).isSome)
    (hE : E.AtMost s) (h0 : ¬ Bad Γ Rc E) : (chance {u | Bad Γ (Rc.put j u) (E.put j u)} : ℝ) ≤ ε + s * γ := by
  have hc : ¬ HashChain.Clash Γ.head (entries E) := fun h => h0 (.inl h)
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hp
  have rare := chance_of_unif hε (hΓ.rare () (entries E) j i (entries_one E) hc
    (fun y hy => by simp [mem_entries, hj] at hy) hi)
  refine le_trans (chance_mono ?_) ((chance_union _ _).trans
    (add_le_add rare (chance_clash Γ.head (gamma_pos hΓ).le (spread hΓ) hj hE hc)))
  rintro u (h | ⟨W, hW, x, hw, hx⟩)
  · exact .inr h
  · by_cases e : x = j
    · subst e
      refine .inl ⟨W, fun a ha => ?_, hw⟩
      rcases (mem_put hj).1 (hW ha) with rfl | h
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem h
    · refine (h0 (.inr ⟨W, fun a ha => ((mem_put hj).1 (hW ha)).resolve_left fun e' => e ?_, x, hw, ?_⟩)).elim
      · exact (last_of_part hΓ hw (e' ▸ ha) hp).symm
      · simpa [DB.put, Function.update_of_ne e] using hx
/-- Recording an open cell does not change the set. -/
theorem bad_open {Rc D : DB C V} {j : C} {v : V} (ho : Γ.part () j = none) (h : Bad Γ (Rc.put j v) D) : Bad Γ Rc D := by
  rcases h with h | ⟨W, hW, x, hw, hx⟩
  · exact .inl h
  · have e : x ≠ j := fun e => by have := (hΓ.last () W x hw).2; rw [e, ho] at this; simp at this
    exact .inr ⟨W, hW, x, hw, by simpa [DB.put, Function.update_of_ne e] using hx⟩
theorem chance_open (hn : ∀ x, Γ.part () x = none → Γ.names () x = ∅) {Rc E : DB C V} {j : C} {s : ℕ} (hj : E j = none)
    (ho : Γ.part () j = none) (hR : Small (fun x => (Γ.part () x).isSome) n m Rc) (hE : E.AtMost s) (h0 : ¬ Bad Γ Rc E) :
    (chance {u | Bad Γ Rc (E.put j u)} : ℝ) ≤ (s + ν * m) * γ := by
  have hγ := (gamma_pos hΓ).le
  refine le_trans (chance_mono ?_) ((chance_union _ _).trans (le_of_le_of_eq
    (add_le_add (chance_clash Γ.head hγ (spread hΓ) hj hE fun h => h0 (.inl h))
      (chance_named Γ.head (Γ.names ()) hγ (spread hΓ) (hΓ.few ()) hR.2)) (by ring)))
  intro u h
  by_cases hc : HashChain.Clash Γ.head (entries (E.put j u))
  · exact .inl hc
  · exact .inr (new_witness hΓ hn hj ho h0 h hc)
theorem plan (hε : 0 ≤ ε) (hn : ∀ x, Γ.part () x = none → Γ.names () x = ∅) (c : ℕ) :
    Plan (B := B) (fun x => (Γ.part () x).isNone) (fun x => (Γ.part () x).isSome) (fun D => Γ.Wins () (entries D)) c n m
      (Bad Γ) √((2 * (c + n : ℕ) + ν ^ 2 * m) * γ) √(((c + n : ℕ) + ν * m) * γ)
      (fun _ j Ψ => (ε + (c + n : ℕ) * γ) * if (Γ.part () j).isSome then nrm Ψ else 0) fun _ _ _ => 0 := by
  have hγ := (gamma_pos hΓ).le
  refine ⟨⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, fun _ j Ψ => ⟨?_, le_rfl⟩, fun _ _ => rfl⟩, ?_, ?_,
    fun Rc hR => rate hΓ hn _ Rc hR, fun Rc j Ψ hj hS hA hT hF => ?_⟩
  · have := nrm_nonneg Ψ
    split_ifs <;> positivity
  · rintro (⟨a, ha, _⟩ | ⟨W, _, x, _, hx⟩)
    · simp [mem_entries] at ha
    · exact hx rfl
  · rintro Rc D (h | ⟨W, hW, x, hw⟩) hD
    · exact Bad.grow (Rc := Rc) (.inl h) (entries_within hD)
    · obtain ⟨y, hy⟩ := (hΓ.last () W x hw).1
      exact .inr ⟨W, hW.trans (entries_within hD), x, hw, by simp [mem_entries.1 (hW hy)]⟩
  have hR := small_of_put hj (hS (Classical.arbitrary V))
  have hN := nrm_nonneg Ψ
  by_cases hp : (Γ.part () j).isSome
  · have key := call_flat (Bad Γ Rc) (fun v => Bad Γ (Rc.put j v)) Rc j c (ε + (c + n : ℕ) * γ) hj (by positivity)
      (fun E hE _ hL => or_iff_not_imp_left.2 (chance_part hΓ hε hE hp (atMost_of_loose hR.1 hL))) Ψ hA hT
      (hF j (by simpa [Option.isSome_iff_ne_none] using hp) hj)
    simp only [hp, if_true, add_zero]
    exact (Real.sqrt_le_sqrt key).trans (le_add_of_nonneg_right (by positivity))
  · have ho : Γ.part () j = none := by simpa using hp
    have key := call_three (Bad Γ Rc) (fun v => Bad Γ (Rc.put j v)) Rc j c (fun E => {u | Bad Γ Rc (E.put j u)})
      (fun _ => ∅) (fun _ => ∅) (((c + n : ℕ) + ν * m) * γ) 0 hj (by positivity) le_rfl (fun E hE _ hL => by
        by_cases h0 : Bad Γ Rc E
        · exact .inl ⟨h0, fun u => h0.grow (entries_put u hE), rfl, rfl⟩
        · exact .inr ⟨by simp, by simp, by simp, fun u hu => by simpa using hu, fun u hu => .inl (bad_open hΓ ho hu),
            chance_open hΓ hn hE ho hR (atMost_of_loose hR.1 hL) h0, chance_empty.le⟩) Ψ hA hT
    simpa [hp, weight] using key
omit hΓ
theorem total_mul (a : ℝ) (φ : DB C V → C → St B C V → ℝ) (t : Run B C V) (Ψ : St B C V) (Rc : DB C V) :
    t.total (fun Rc j Ψ => a * φ Rc j Ψ) Ψ Rc = a * t.total φ Ψ Rc := by
  induction t generalizing Ψ Rc with
  | stop => simp [Run.total]
  | call j next ih => simp only [Run.total, ih, mul_add, mul_sum, mul_ite, mul_zero]
  | step r k m f next ih => simp only [Run.total, ih, mul_sum]
theorem total_none (t : Run B C V) (Ψ : St B C V) (Rc : DB C V) : t.total (fun _ _ _ => 0) Ψ Rc = 0 := by
  simpa using total_mul 0 (fun _ _ _ => 0) t Ψ Rc
end Closed

variable {T : Type} {c d n m : ℕ} (t : Run B C V) (ψ : B → ℂ)
theorem closed_run (Γ : HashChain.Game Unit C V T) (ν : ℕ) (γ ε : ℝ) (hΓ : Γ.Ok ⟨1, ν, ν, γ, fun _ => ε⟩) (hε : 0 ≤ ε)
    (hn : ∀ x, Γ.part () x = none → Γ.names () x = ∅) (hψ : ∑ b, ‖ψ b‖ ^ 2 ≤ 1)
    (hs : t.Sound fun x => (Γ.part () x).isNone) (hc : t.Fit (fun x => (Γ.part () x).isSome) (start ψ) c d n m) :
    t.chance ψ (fun D => Γ.Wins () (entries D)) ≤ closedRoot c d ν n m γ ε ^ 2 := by
  have hγ := (Closed.gamma_pos hΓ).le
  have key := walk (Closed.plan (B := B) (n := n) (m := m) hΓ hε hn c) t ψ hs hc
  have tot := (total_marked t (start ψ) (fun _ => none) hs hc (fun _ _ _ => 0) fun _ _ _ => le_rfl).1
  rw [Closed.total_none, add_zero, Closed.total_mul] at key
  have hM : (0 : ℝ) < Fintype.card (C → V) := by exact_mod_cast Fintype.card_pos
  have hN : nrm (start ψ : St B C V) ≤ Fintype.card (C → V) := by
    simp only [nrm, start, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    exact mul_le_of_le_one_right hM.le hψ
  have e1 : √(d * c * (2 * (c + n) + ν ^ 2 * m) * γ : ℝ) = √((2 * (c + n : ℕ) + ν ^ 2 * m) * γ) * √(d * c) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; push_cast; ring
  have e2 : √((ε + (c + n : ℕ) * γ) * Run.total (fun _ j Ψ => if (Γ.part () j).isSome then nrm Ψ else 0) t (start ψ)
      fun _ => none) ≤ √(m * (ε + (c + n) * γ)) * √(Fintype.card (C → V)) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_left (tot.trans (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg m)))
      (show 0 ≤ ε + (c + n : ℕ) * γ by positivity)
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  have e3 : √(t.win (fun D => Γ.Wins () (entries D)) (start ψ) fun _ => none) ≤
      closedRoot c d ν n m γ ε * √(Fintype.card (C → V)) := by
    refine key.trans ((add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN) (by positivity)) e2).trans (le_of_eq ?_))
    rw [closedRoot, e1]; push_cast; ring
  rw [Run.chance, div_le_iff₀ hM, ← Real.sq_sqrt hM.le, ← mul_pow]
  exact (Real.sqrt_le_iff.1 e3).2
end Common.Walk
