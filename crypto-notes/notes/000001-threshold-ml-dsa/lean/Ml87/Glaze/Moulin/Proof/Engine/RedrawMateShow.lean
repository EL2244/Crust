import Ml87.Glaze.Moulin.Proof.Engine.RedrawMateCalc
-- A copy of `Moulin.Proof.Engine.RedrawMateShow`, cut to what is used here, with no constant changed.
open Shared.Circuit
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {β γ : Type} {Δ : Points G} {δ : Dealt} {N : Option β → Prop} {W : Option β → Option β → Prop}
  (D : Scene G) (j : Party G)

theorem on_add (f : Form) (σ ε : Var → Fq) : f.on (σ + ε) = f.on σ + f.on ε := by
  simp only [Form.on, Pi.add_apply, mul_add, sum_add_distrib]
theorem on_sub (f : Form) (σ ε : Var → Fq) : f.on (σ - ε) = f.on σ - f.on ε := by
  simp only [Form.on, Pi.sub_apply, mul_sub, sum_sub_distrib]
theorem on_zero (f : Form) : f.on 0 = 0 := by simp only [Form.on, Pi.zero_apply, mul_zero, sum_const_zero]
theorem said_add' (g : Coin) (v v' : Dealt) : said g (v + v') = said g v + said g v' := by
  funext l; simp only [said, Prod.fst_add, Pi.add_apply, mul_add, sum_add_distrib]; ring
def Bad (ε : Var → Fq) (δ : Dealt) (h : Heard G) (seen : List (Form × Fq)) : Prop :=
  (∃ y ∈ seen, y.1.on ε ≠ 0) ∨ (j ∈ D.t.new ∧ said h.g δ ≠ 0)
theorem leaf_step {σ given t y v} {k : Heard G → Rounds G γ} {h seen z}
    (hl : Leaf (D.shows j σ given (.step t y v k) h seen).run (some z)) : ∃ r : Got G, v.length ≤ r.body.vals.length ∧
      let h' : Heard G := ⟨if t then r.g else h.g, if y then r.body.y else h.y, r.body.vals⟩
      Leaf (D.shows j σ given (k h') h' (seen ++ v.zip r.body.vals)).run (some z) := by
  rw [Scene.shows] at hl
  obtain ⟨r, -, hl⟩ := leaf_some hl
  obtain ⟨_, hg, hl⟩ := leaf_some hl
  exact ⟨r, (leaf_some_guard hg).1, hl⟩
theorem leaf_shows {σ given} {P : Rounds G (Option γ)} : ∀ {say h seen z}, P.Lists say →
    Leaf (D.shows j σ given P h seen).run (some z) →
      seen ⊆ z.2.2 ∧ z.2.1.g = h.g := by
  induction P with
  | done b => intro n h seen z _ hl; cases leaf_some_pure hl; exact ⟨List.Subset.refl _, rfl⟩
  | step t y v k ih =>
    intro n h seen z hM hl
    obtain ⟨r, -, hl⟩ := leaf_step D j hl
    obtain ⟨h1, h2⟩ := ih _ (hM.2.2 _) hl
    refine ⟨List.Subset.trans (List.subset_append_left _ _) h1, h2.trans ?_⟩
    simp [hM.1]
theorem bad_step {ε σ given t y v} {k : Heard G → Rounds G (Option γ)} {say h seen z} (hM : (Rounds.step t y v k).Lists say)
    (hb : (∃ f ∈ v, f.on ε ≠ 0) ∨ (y ∧ j ∈ D.t.new) ∧ said h.g δ ≠ 0)
    (hl : Leaf (D.shows j σ given (.step t y v k) h seen).run (some z)) : Bad D j ε δ z.2.1 z.2.2 := by
  rcases hb with ⟨f, hf, h0⟩ | ⟨⟨-, hj⟩, h0⟩
  · obtain ⟨r, hr, hl⟩ := leaf_step D j hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    refine .inl ⟨(v[i], r.body.vals[i]), (leaf_shows D j (hM.2.2 _) hl).1 (List.mem_append_right _ ?_), h0⟩
    exact List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩
  · exact .inr ⟨hj, (leaf_shows D j hM hl).2 ▸ h0⟩
theorem tw_shows (σ ε : Var → Fq) (given : Dealt)
    {f f' : Option γ × Heard G × List (Form × Fq) → Steps G β} (hf : ∀ z, ¬ Bad D j ε δ z.2.1 z.2.2 → Tw Δ δ N W (f z) (f' z))
    (hL : ∀ z, Bad D j ε δ z.2.1 z.2.2 → ∀ b, Leaf (f z).run (some b) ∨ Leaf (f' z).run (some b) → N (some b))
    {P : Rounds G (Option γ)} : ∀ {say h seen}, P.Lists say →
      Tw Δ δ N W (D.shows j σ given P h seen >>= f) (D.shows j (σ + ε) (given + δ) P h seen >>= f') := by
  induction P with
  | done b =>
    intro n h seen _
    simp only [Scene.shows, pure_bind]
    by_cases hb : Bad D j ε δ h seen
    · exact tw_apart (fun c hl => hL (b, h, seen) hb c (.inl hl)) fun c hl => hL (b, h, seen) hb c (.inr hl)
    · exact hf (b, h, seen) hb
  | step t y v k ih =>
    intro n h seen hM
    by_cases hb : (∃ f ∈ v, f.on ε ≠ 0) ∨ (y ∧ j ∈ D.t.new) ∧ said h.g δ ≠ 0
    · refine tw_apart (fun b hl => ?_) fun b hl => ?_ <;> obtain ⟨z, h1, h2⟩ := leaf_some hl
      · exact hL z (bad_step D j hM hb h1) b (.inl h2)
      · exact hL z (bad_step D j hM hb h1) b (.inr h2)
    · have e1 : v.map (D.share j (σ + ε)) = v.map (D.share j σ) := List.map_congr_left fun f hf => by
        have : f.on ε = 0 := by_contra fun h0 => hb (.inl ⟨f, hf, h0⟩)
        simp only [Scene.share, on_add, this, add_zero]
      have e2 : (if y ∧ j ∈ D.t.new then said h.g (given + δ) else 0) = if y ∧ j ∈ D.t.new then said h.g given else 0 := by
        split
        · rw [said_add', show said h.g δ = 0 from by_contra fun h0 => hb (.inr ⟨‹_›, h0⟩), add_zero]
        · rfl
      rw [Scene.shows, Scene.shows, e1, e2]
      simp only [bind_assoc]
      refine tw_call (alike_self fun h1 => ?_) fun r g _ => ?_
      · dsimp only at h1; split at h1 <;> cases h1
      · exact tw_same (quiet_run_guard _) fun _ => ih _ (hM.2.2 _)

def laned (cells : Fin 192 → Cell → Fq) (seen : List (Form × Fq)) (c : Coins G) : Scene G := { D with
  c2 := c.2.1
  lane := fun l => ∑ x : Fin 192 × Cell with D.L.Shown D.t x.1 x.2, c.2.1.2 l (.inl x) • (one (.inr x), cells x.1 x.2) +
    ∑ i : Fin 2097152, c.2.1.2 l (.inr i) • seen.getD i 0 }
theorem tw_middle (ht : D.L.Fits D.t) (σ ε : Var → Fq) (given : Dealt) (lo lo' : Inputs) (r : Got G) (g : Dealt)
    {f f' : Kept G × Scene G → Steps G β}
    (hf : ∀ out h seen c, ¬ Bad D j ε δ h seen → Tw Δ δ N W
      (f (⟨σ, given, some out, h, r.body.cells, seen, lo⟩, laned D r.body.cells seen c))
      (f' (⟨σ + ε, given + δ, some out, h, r.body.cells, seen, lo'⟩, laned D r.body.cells seen c)))
    (hL : ∀ z, Bad D j ε δ z.1.h z.1.seen → ∀ b, Leaf (f z).run (some b) ∨ Leaf (f' z).run (some b) → N (some b)) :
    Tw Δ δ N W (D.middle j σ given lo r >>= f) (D.middle j (σ + ε) (given + δ) lo' { r with given := g } >>= f') := by
  simp only [Scene.middle, bind_assoc]
  refine tw_shows D j σ ε given (fun z hz => ?_) (fun z hz b hb => ?_) (ht.lists _ _)
  · obtain ⟨_ | out, h, seen⟩ := z
    · exact tw_failure
    · simp only [bind_assoc, pure_bind]
      exact tw_same quiet_toss fun _ => tw_opening (e := .two) (by simp) _ fun c => hf out h seen c hz
  · obtain ⟨_ | out, h, seen⟩ := z
    · rcases hb with hb | hb <;> obtain ⟨_, h1, -⟩ := leaf_some hb <;> exact (leaf_some_failure h1).elim
    · simp only [bind_assoc, pure_bind] at hb
      rcases hb with hb | hb <;> obtain ⟨_, -, hb⟩ := leaf_some hb <;> obtain ⟨c, -, hb⟩ := leaf_some hb
      · exact hL (⟨σ, given, some out, h, r.body.cells, seen, lo⟩, laned D r.body.cells seen c) hz b (.inl hb)
      · exact hL (⟨σ + ε, given + δ, some out, h, r.body.cells, seen, lo'⟩, laned D r.body.cells seen c) hz b (.inr hb)
attribute [local irreducible] Form.on in
theorem sum_on {ι : Type} {_ : Fintype ι} {n : ℕ} (p : ι → Prop) {_ : DecidablePred p} (e : ι → Var) (a b : ι → Fq)
    (c : Fin n → Fq) {seen : List (Form × Fq)} {ε : Var → Fq} (h1 : ∀ x, p x → ε (e x) = 0) (h2 : ∀ y ∈ seen, y.1.on ε = 0) :
    (∑ x with p x, a x • (one (e x), b x) + ∑ i, c i • seen.getD i.val 0).1.on ε = 0 := by
  let φ : Form × Fq →ₗ[Fq] Fq :=
    { toFun := fun y => y.1.on ε
      map_add' := fun x y => by unfold Form.on; exact (sum_congr rfl fun v _ => add_mul _ _ _).trans sum_add_distrib
      map_smul' := fun a x => by
        unfold Form.on
        show ∑ v, a * x.1.1 v * ε v = a * ∑ v, x.1.1 v * ε v
        simp only [mul_sum, mul_assoc] }
  have hφ (y : Form × Fq) : y.1.on ε = φ y := rfl
  rw [hφ, map_add, map_sum, map_sum, sum_eq_zero fun x hx => ?_, sum_eq_zero fun i _ => ?_, add_zero]
  · rw [map_smul, List.getD_eq_getElem?_getD]
    cases e : seen[i.val]? with
    | none => rw [Option.getD_none, map_zero, smul_zero]
    | some y => rw [Option.getD_some, ← hφ, h2 y (List.mem_of_getElem? e), smul_zero]
  · rw [map_smul, ← hφ, Form.on, Fintype.sum_eq_single (e x) fun v hv => ?_, h1 x (mem_filter.1 hx).2, mul_zero, smul_zero]
    simp only [one, Pi.single_eq_of_ne hv, zero_mul]
theorem lane_on {cells seen c} {ε : Var → Fq} (h1 : ∀ p c, D.L.Shown D.t p c → ε (.inr (p, c)) = 0)
    (h2 : ∀ y ∈ seen, y.1.on ε = 0) (l : Fin 3) : ((laned D cells seen c).lane l).1.on ε = 0 := by
  unfold laned
  exact sum_on _ Sum.inr _ _ _ (fun x => h1 x.1 x.2) h2
end Moulin.Engine.Redraw
