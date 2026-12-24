import Refine.SeedEngine.Proof.Honest.WideBase
/-! # Forms modulo 2^n and P -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Wide
open Aeneas Aeneas.Std Rust seed_engine Classical Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Bridge Words
variable {R : Type} [CommRing R] {pt : ℕ → R} {a : R} {S f : ℕ}

theorem star_curve {p g i : ℕ} {x s : ℕ → ℕ → R} {X Y : ℕ → R} (hx : ∀ l < 256 * (p * g + p), OnCurve pt a S f (x · l) (X l))
    (hs : ∀ l < 256 * p, OnCurve pt a S f (s · l) (Y l)) :
    OnCurve pt a S (2 * f) (fun j => starAt p (x j) (s j) g i) (starAt p X Y g i) := by
  refine OnCurve.sum _ fun l hl => OnCurve.sum _ fun b hb => ?_
  have := mem_range.1 hl
  have := mem_range.1 hb
  exact two_mul f ▸ ((hx _ (by omega)).mul_left _).mul (hs _ (by omega))
theorem form_curve {t : Step} {g : Form} (hg : t.form = some g) {x : ℕ → ℕ → ℕ → R} {V : ℕ → ℕ → R} {p : Wire × Wire → ℕ} {i : ℕ}
    (hw : ∀ w ∈ t.mask.toList.map (·.val) ++ formWires g, OnCurve pt a S f (x · w i) (V w i))
    (hs : ∀ b ∈ g.star, OnCurve pt a S (2 * f) (fun j => starAt (p b) (x j b.1.val) (x j b.2.val) (i / 256) (i % 256))
      (starAt (p b) (V b.1.val) (V b.2.val) (i / 256) (i % 256))) :
    OnCurve pt a S ((if g.products.val = [] ∧ g.star = none then 1 else 2) * f) (fun j => maskedAt (x j) p t i) (maskedAt V p t i) := by
  have one (w) (h) := (hw w h).mono (show f ≤ (if g.products.val = [] ∧ g.star = none then 1 else 2) * f by split <;> omega)
  simp only [maskedAt, hg, Option.elim_some, formAt]
  refine ((OnCurve.add ?_ (OnCurve.list_sum _ fun b hb => ?_)).add ?_).sub ?_
  · cases e : g.star with
    | none => exact .zero ..
    | some b => simpa only [e, reduceCtorEq, and_false, if_false, Option.elim_some] using hs b e
  · have m (w) (h : w ∈ [b.1.val, b.2.val]) := hw w (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨b, hb, h⟩)))
    rw [if_neg fun c => List.ne_nil_of_mem hb c.1]
    exact two_mul f ▸ (m _ (by simp)).mul (m _ (by simp))
  · cases e : g.linear with
    | none => exact .zero ..
    | some b => exact one _ (List.mem_append_right _ (Words.Rings.linear_wire e))
  · cases e : t.mask with
    | none => exact .zero ..
    | some b => exact one _ (by simp [e])
/-- The claim for a reading whose vectors keep sums and products. -/
theorem keeps {P : Plan} (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) {g : Form} (hg : g ∈ (step P p).form)
    (hd : (step P p).dot = none) (A : Reading R)
    (At : ℕ → Vec → (ℕ → R) → Prop) (r : Bridge.Reads (step P p).ring (step P p).count.val (At (step P p).count.val))
    (into : ∀ c v, v.In (step P p).ring → (A.lanes v).length = c → At c v ((A.lanes v).getD · 0))
    (back : ∀ c v y, At c v y → v.In (step P p).ring ∧ A.lanes v = (List.range c).map y)
    (star : ∀ c x s, At c (starred (step P p).ring c x s) fun i => (Batch.starOf c (A.lanes x) (A.lanes s)).getD i 0)
    (same : ∀ c v y z, At c v y → (∀ i < c, y i = z i) → At c v z) (x : ℕ → Mem) (slot S : ℕ) (V : ℕ → ℕ → R)
    (hw : ∀ w ∈ (step P p).mask.toList.map (·.val) ++ reads g, (∀ j ∈ members S, ((x j).points w).In (step P p).ring) ∧
      A.Shares (node P w).count.val slot S P.terms.f.val (fun j => (x j).points w) (V w)) :
    (∀ j ∈ members S, (masked (x j).points (step P p) .none).In (step P p).ring) ∧ A.Shares (step P p).count.val slot S
      ((if g.products.val = [] ∧ g.star = none then 1 else 2) * P.terms.f.val) (fun j => masked (x j).points (step P p) .none) (maskedAt V (fun a => (node P a.2.val).count.val / 256) (step P p)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hm, -, -, hf, -⟩ := h.steps p hp
  obtain ⟨⟨so, -, wires⟩, -⟩ := hf g hg
  have cnt : ∀ w ∈ (step P p).mask.toList.map (·.val) ++ formWires g, (node P w).count.val = (step P p).count.val := fun w m => by
    rcases List.mem_append.1 m with m | m
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 m
      exact (hm b (by simpa using hb)).1.2.2
    · exact (wires w m).2.2
  have sub {w} (m : w ∈ (step P p).mask.toList.map (·.val) ++ formWires g) := hw w (by
    rw [reads, ← List.append_assoc]; exact List.mem_append_left _ m)
  have st (b) (hb : b ∈ g.star) (w) (m : w ∈ [b.1.val, b.2.val]) := hw w (List.mem_append_right _ (List.mem_append_right _
    (by simpa [starWires, Option.mem_def.1 hb] using m)))
  have fit (b) (hb : b ∈ g.star) : (node P b.2.val).count.val = 256 * ((node P b.2.val).count.val / 256) ∧ ∀ i < (step P p).count.val,
      256 * ((node P b.2.val).count.val / 256 * (i / 256) + (node P b.2.val).count.val / 256) ≤ (node P b.1.val).count.val := by
    obtain ⟨q, s, ⟨-, ⟨e, c⟩, y⟩ | ⟨-, c, -, y⟩⟩ := so b hb <;> rw [s.2.2, y.2.2, Nat.mul_div_cancel_left _ (by norm_num)] <;>
      refine ⟨rfl, fun i hi => ?_⟩
    · have := Nat.mul_le_mul_left q (show i / 256 + 1 ≤ e by omega)
      rw [c, show q * (256 * e) = 256 * (q * e) by ring]; rw [Nat.mul_succ] at this; omega
    · rw [Nat.div_eq_of_lt (show i < 256 by omega)]; simp
  let X (j w i : ℕ) := (A.lanes ((x j).points w)).getD i 0
  have at' (j) (hj : j ∈ members S) : At (step P p).count.val (masked (x j).points (step P p) .none)
      (maskedAt (X j) (fun a => (node P a.2.val).count.val / 256) (step P p)) := by
    have one (w) (m) := into _ _ ((sub m).1 j hj) (((sub m).2.1 j hj).trans (cnt w m))
    refine r.masked hg hd rfl rfl .none (fun w m => one w (List.mem_append_right _ m)) (fun b hb => one _ (by simp [Option.mem_def.1 hb]))
      fun b hb => same _ _ _ _ (star _ _ _) fun i hi => ?_
    rw [own_range ((st b hb _ (by simp)).2.1 j hj), own_range (((st b hb b.2.val (by simp)).2.1 j hj).trans (fit b hb).1),
      starOf_range _ _ (fit b hb).2, getD_range _ hi]
  refine ⟨fun j hj => (back _ _ _ (at' j hj)).1, shares_of A (fun j hj => (back _ _ _ (at' j hj)).2) fun i hi => ?_⟩
  refine form_curve hg (fun w m => (sub m).2.2 i (cnt w m ▸ hi)) fun b hb => star_curve (fun l hl => ?_) fun l hl => ?_
  · exact (st b hb _ (by simp)).2.2 l (hl.trans_le ((fit b hb).2 i hi))
  · exact (st b hb _ (by simp)).2.2 l ((fit b hb).1 ▸ hl)
theorem starOf_length (c : ℕ) (x s : List R) : (Batch.starOf c x s).length = c := by simp [Batch.starOf]

theorem formWide_holds : FormWide := by
  intro P x slot S h p hp s g hg Keeps
  refine ⟨fun n e V => keeps h hp hg (Terms.no_dot h hp (by simp [s, e]) (by simp [s, e])) (readZ P n.val) (AtZ n.val) (e ▸ readsZ n _) ?_ ?_ ?_ ?_ x slot S V,
    fun e V => keeps h hp hg (Terms.no_dot h hp (by simp [s, e]) (by simp [s, e])) readP AtP (e ▸ readsP _) ?_ ?_ ?_ ?_ x slot S V,
    fun e V => keeps h hp hg (Terms.no_dot h hp (by simp [s, e]) (by simp [s, e])) readLarge AtL (e ▸ readsL _) ?_ ?_ ?_ ?_ x slot S V⟩ <;> try rw [show (step P p).ring = _ from e]
  · rintro c (_ | _ | _ | _ | ⟨k, l⟩ | _) a b <;> first | exact a.elim | exact ⟨k, l, rfl, a, own_range b⟩
  · rintro c _ y ⟨k, l, rfl, a, b⟩; exact ⟨a, b⟩
  · intro c x s
    exact ⟨_, _, rfl, le_rfl, (map_readAt_self _).trans (own_range (starOf_length ..))⟩
  · rintro c _ y z ⟨k, l, rfl, a, b⟩ e; exact ⟨k, l, rfl, a, b.trans (List.map_congr_left fun i hi => e i (List.mem_range.1 hi))⟩
  · rintro c (_ | _ | _ | _ | _ | l | _) a b <;> first | exact a.elim | exact congrArg Vec.big (own_range b)
  · rintro c _ y rfl; exact ⟨trivial, rfl⟩
  · intro c x s; exact congrArg Vec.big (own_range (starOf_length ..))
  · rintro c _ y z rfl e; exact congrArg Vec.big (List.map_congr_left fun i hi => e i (List.mem_range.1 hi))
  · rintro c (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | l | _) a b <;> first | exact a.elim | exact congrArg Vec.large (own_range b)
  · rintro c _ y rfl; exact ⟨trivial, rfl⟩
  · intro c x s; exact congrArg Vec.large (own_range (starOf_length ..))
  · rintro c _ y z rfl e; exact congrArg Vec.large (List.map_congr_left fun i hi => e i (List.mem_range.1 hi))

end Refine.SeedEngine.Batch.Proof.Wide
