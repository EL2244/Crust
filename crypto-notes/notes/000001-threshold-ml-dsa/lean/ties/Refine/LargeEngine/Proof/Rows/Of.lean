import Refine.LargeEngine.Proof.Rows.Sizes
/-! # All rows of a ring -/
noncomputable section
namespace Refine.LargeEngine.Sides
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof

theorem step_small {P : Plan} (h : Formed P) {s : Step} (hs : s ∈ P.steps.val) : s.count.val < 2 ^ 35 := by
  have a := h.mass
  have b := List.single_le_sum (l := P.steps.val.map fun s => (s.form.products.val.length + 2) * (s.count.val + 1) + starred s.form s.count.val)
    (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hs)
  have c := Nat.le_mul_of_pos_left (s.count.val + 1) (show 0 < s.form.products.val.length + 2 by omega)
  unfold mass at a
  omega
theorem read_ok {P : Plan} (h : Shaped P) {ρ : Ring} {i : ℕ} (hi : i < P.nodes.val.length) (b : Bound ρ (nodeAt P i)) (ne : ρ ≠ .Huge) :
    ReadOk ρ (.Off (nodeAt P i).shape) := by
  obtain ⟨-, -, a, -⟩ := h.nodes i hi
  obtain ⟨e, -, free⟩ := b
  have v := h.terms.slots
  have v' := h.terms.apart
  simp only [e, Admits, if_neg ne] at a
  refine ⟨fun k s => ?_, fun q => ⟨fun s => free (.inr (.inr ⟨q, .inl s⟩)), fun s => free (.inr (.inr ⟨q, .inr (.inl s)⟩)), fun s => ?_⟩⟩ <;>
    simp only [s, reduceCtorEq, false_and, or_false] at a
  · exact ⟨a.1, by omega⟩
  · exact a q
theorem few_prefix {ρ : Ring} {A : Rowed ρ} {l m : List (Rowed ρ)} (h : Few (A ++ .all m)) (p : l <+: m) : Few (A ++ .all l) := by
  obtain ⟨r, rfl⟩ := p
  rw [all_append, ← join_assoc] at h
  exact h.left

variable {Self L T S G U R : Type} {ty : UScalarTy} {ρ : Ring} (C : check.ring.Check Self L T S G U R (UScalar ty)) {I : Sight ρ L T S G U R}
  [K : CheckLaws C ρ I] {val : List (Chk ρ)} {width : ℕ} {x : check.rows.Rows Self L T S G U R (UScalar ty)} {A : Rowed ρ} {s : Source}
include K

theorem draws_spec (n : Usize) (hn : n.val < 2 ^ 62) (st : mldsa.keccak.Stream) (hst : From st s) {s' : Source}
    (e : draws ρ n.val s = some (val, s')) :
    check.rows.Rows.of_loop0 C ⟨0#usize, n⟩ st (alloc.vec.Vec.new L) ⦃ st' v => From st' s' ∧ List.Forall₂ I.one v.val val ⦄ := by
  have W := w64 C
  unfold check.rows.Rows.of_loop0
  refine coins_loop _ _ _ (fun old c (y : _ × alloc.vec.Vec L) => From y.1 c ∧ List.Forall₂ I.one y.2.val old) _ n (by simp) _ e ⟨hst, .nil⟩ ?_ ?_
  · rintro j it it' ⟨y, o⟩ old b c₁ c₂ hj nx - hl eb ⟨hy, ho⟩
    have : o.val.length = old.length := ho.length_eq
    rw [List.length_range] at hj
    simp only [check.rows.Rows.of_loop0.body, nx, bind_tc_ok]
    step with Check.draw_one_spec C y c₁ b c₂ hy eb as ⟨t, st, ht, hst⟩
    step with push64 o t (by omega) as ⟨o', ho'⟩
    exact ⟨_, rfl, hst, ho' ▸ forall_snoc ho ht⟩
  · rintro it it' ⟨y, o⟩ nx p
    simp only [check.rows.Rows.of_loop0.body, nx, bind_tc_ok]
    exact ⟨_, rfl, p⟩

variable {P : Plan} {d : Slice base.Data} {pts : List Vector} (hP : Formed P) (hd : AreData d.val pts) (hs : Stands P pts)
include hP hd hs
theorem places_spec (h : IsRows I val (layout P.steps.val ρ).width x A s) (without : U64) (m : R) (hm : I.room m)
    (hv : val.length = P.terms.slots.val * coords ρ) {a : List (Rowed ρ)} {s' : Source}
    (e : P.steps.val.mapM (placeRows ρ pts (val.getD · 0) P.terms.slots.val (layout P.steps.val ρ).width) s = some (a, s'))
    (few : Few (A ++ .all a)) : check.rows.Rows.of_loop1 C ⟨0#usize, P.steps.len⟩ P.steps d without m x ⦃ m' x' =>
      IsRows I val (layout P.steps.val ρ).width x' (A ++ .all a) s' ∧ I.room m' ⦄ := by
  have W := w64 C
  unfold check.rows.Rows.of_loop1
  refine coins_loop _ _ _ (fun old c (y : R × _) => IsRows I val (layout P.steps.val ρ).width y.2 (A ++ .all old) c ∧ I.room y.1) _ _ rfl _ e
    ⟨by simpa using h, hm⟩ ?_ ?_
  · rintro j it it' ⟨m, y⟩ old b c₁ c₂ hj nx pre - eb ⟨hy, hm⟩
    have mem := List.getElem_mem hj
    simp only [check.rows.Rows.of_loop1.body, nx, bind_tc_ok]
    step as ⟨t, ht⟩
    subst ht
    step with place_spec C hd hs hy _ without m hm (step_small hP mem) hP.toShaped hj (step_at hj) hv ⟨fun p => by
      rw [layout_width]; exact Build.le_most (List.mem_map.2 ⟨_, mem, if_pos p⟩), (capped hP ρ).width⟩ eb
      (by rw [join_assoc, ← all_snoc]; exact few_prefix few pre) as ⟨y', m', hy', hm'⟩
    exact ⟨_, rfl, by rwa [all_snoc, ← join_assoc], hm'⟩
  · rintro it it' ⟨m, y⟩ nx p
    simp only [check.rows.Rows.of_loop1.body, nx, bind_tc_ok]
    exact ⟨_, rfl, p⟩
theorem domains_spec (h : IsRows I val width x A s) (without : U64) (m : R) (hm : I.room m) (n : Usize) (hn : n.val = degreeOf ρ)
    {b : List (Rowed ρ)} {s' : Source} (e : (List.range P.nodes.val.length).mapM (domainRows ρ P pts) s = some (b, s')) :
    check.rows.Rows.of_loop2 C ⟨0#usize, P.nodes.len⟩ P.nodes d without m ρ n x ⦃ x' m' => IsRows I val width x' (A ++ .all b) s' ∧ I.room m' ⦄ := by
  have W := w64 C
  have deg := degree_pos ρ
  unfold check.rows.Rows.of_loop2
  refine coins_loop _ _ _ (fun old c (y : R × _) => IsRows I val width y.2 (A ++ .all old) c ∧ I.room y.1) _ _ (by simp) _ e
    ⟨by simpa using h, hm⟩ ?_ ?_
  · rintro j it it' ⟨m, y⟩ old b c₁ c₂ hj nx - - eb ⟨hy, hm⟩
    rw [List.getElem_range, domainRows] at eb
    rw [List.length_range] at hj
    simp only [check.rows.Rows.of_loop2.body, nx, bind_tc_ok]
    step with node_spec P j hj as ⟨u, hu⟩
    subst hu
    step with bound_spec (nodeAt P j.val) ρ as ⟨f, hf⟩
    split at eb <;> simp only [*, iff_true, iff_false] at hf <;> simp only [hf, if_true]
    · obtain ⟨a, ea, rfl⟩ := map_some eb
      have bound : Bound ρ (nodeAt P j.val) := ‹_›
      step as ⟨i1⟩
      step as ⟨f, hf⟩
      subst f
      simp only [Bool.false_eq_true, if_false]
      step with node_spec P j hj as ⟨u, hu⟩
      subst hu
      have held := held_spec C hd hs j hj bound.1
      obtain ⟨_, -, p1, -, p3⟩ := spec_imp_exists held
      have cap := p1.caps.2
      step with family_spec C hy (nodeAt P j.val).count n (by omega) (by unfold countAt at p3; omega) (hn ▸ ea) as ⟨fa, y1, hfa, hy1⟩
      step with node_spec P j hj as ⟨u, hu⟩
      subst hu
      step with held as ⟨p, p1, p2, _⟩
      step with linear_spec C fa.deref (by rwa [deref_val]) hy1 _ p _ m (read_ok hP.toShaped hj bound K.computes) p1 p2
        ((family_length ea).trans (by rw [p3]; rfl)) hm as ⟨y2, m', hy2, hm'⟩
      exact ⟨_, rfl, by rwa [all_snoc, ← join_assoc], hm'⟩
    · obtain ⟨rfl, rfl⟩ := pure_some eb
      exact (spec_ok _).2 ⟨_, rfl, by rwa [all_snoc, join_empty], hm⟩
  · rintro it it' ⟨m, y⟩ nx p
    simp only [check.rows.Rows.of_loop2.body, nx, bind_tc_ok]
    exact ⟨_, rfl, p⟩
theorem of_spec (w : Usize) (hw : w.val = (layout P.steps.val ρ).width) (st : mldsa.keccak.Stream) (hst : From st s) (without : U64) (m : R)
    (hm : I.room m) {s' : Source} (e : rowsOf ρ P pts s = some ((val, A), s')) :
    check.rows.Rows.of C P d w st without m ⦃ x' m' => IsRows I val (layout P.steps.val ρ).width x' A s' ∧ I.room m' ⦄ := by
  have W := w64 C
  have sizes := (capped hP ρ).sizes
  obtain ⟨hv, count⟩ := counted_rows hP.toShaped e
  have few := count.few (by omega) (by omega)
  obtain ⟨a, b, s₁, s₂, e₁, e₂, e₃, rfl⟩ := rows_parts e
  have slots : P.terms.slots.val ≤ 256 := by have := hP.terms.slots; have := hP.terms.apart; omega
  have most := Nat.mul_le_mul slots (coords_le ρ)
  have lay := (Build.layouts_holds W.out P ρ hP.toShaped hP.mass).1
  have max := @Calls.wide W
  unfold check.rows.Rows.of
  step as ⟨σ, hσ⟩
  subst σ
  step as ⟨n, hn⟩
  step as ⟨σ, hσ⟩
  subst σ
  step as ⟨i, hi⟩
  step with mul64 P.terms.slots i (by rw [hi]; omega) as ⟨i1, hi1⟩
  rw [hi] at hi1
  step with draws_spec C i1 (by omega) st hst (hi1 ▸ e₁) as ⟨st1, v, hst1, hv1⟩
  step with add64 64#usize P.terms.slots (by simp; omega) as ⟨i2⟩
  step with lay as ⟨y, _, _, _, each, _⟩
  step with mul64 64#usize y.each (by simp; omega) as ⟨i3, hi3⟩
  step with alloc.vec.Vec.reserve_spec Global (alloc.vec.Vec.new G) i3 (by simp; omega) as ⟨l, hl⟩
  step with mul64 64#usize y.each (by simp; omega) as ⟨i4, hi4⟩
  step with alloc.vec.Vec.reserve_spec Global (alloc.vec.Vec.new G) i4 (by simp; omega) as ⟨r, hr⟩
  subst l r
  step with places_spec C hP hd hs (A := {}) (x := ⟨v, .new G, .new G, .new L, .new _, .new _, .with_capacity S i2, w, st1⟩)
    ⟨hv1, .nil, .nil, .nil, .nil, ⟨.nil, by simp, by simp⟩, .nil, hw, hst1⟩ without m hm hv e₂
    (by simpa using few.left) as ⟨m1, x1, hx1, hm1⟩
  exact domains_spec C hP hd hs (by simpa using hx1) without m1 hm1 n hn e₃

end Refine.LargeEngine.Sides
