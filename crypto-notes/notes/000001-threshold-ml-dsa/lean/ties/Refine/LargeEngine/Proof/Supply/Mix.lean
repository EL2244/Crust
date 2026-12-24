import Refine.LargeEngine.Proof.Supply.Piles
/-! All columns of a dealer, and the mix. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Supply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Refine.LargeEngine.Calls
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {p : Pool} [L : Laws B p.ρ] (hp : p.Ok)

/-- Adding no plane of x leaves the grid as it is. -/
theorem add_zero_planes (p : Pool) (g : Grid) (j : ℕ) (x : Grid) (a l : ℕ) : g.val a l = (p.add g j (x.rows 0 0)).val a l := by simp [Pool.add]
theorem add_succ (p : Pool) (g : Grid) (j : ℕ) (x : Grid) (k a l : ℕ) :
    (upToWord p (p.add g j (x.rows 0 k)) j k (coords p.ρ) (x.val k)).val a l = (p.add g j (x.rows 0 (k + 1))).val a l := by
  have := Nat.mod_lt a (coords_pos p.ρ)
  simp only [upToWord, Pool.add, rows_planes, rows_val, Nat.zero_add, this, true_and, add_assoc]
  congr 1
  by_cases e : a / coords p.ρ = p.rank j
  · rcases Nat.lt_trichotomy (l / p.groups) k with c | c | c
    · simp [e, c, c.ne, c.le, Nat.lt_succ_iff]
    · simp [e, c]
    · simp [e, c.ne', Nat.lt_succ_iff, c.not_ge, c.le.not_gt]
  · simp [e]
theorem add_rows (p : Pool) (g : Grid) (j : ℕ) (x : Grid) : p.add g j (x.rows 0 x.planes) = p.add g j x := by simp [Pool.add]
include hp
theorem add_one {d : supply.Dealt Self (UScalar ty)} {columns : ℕ} {g : Grid} (hd : IsDealt d p columns g) (j c : Usize) (hj : j.val < p.t.n.val)
    (hj' : p.Deals j.val) (hc : c.val < columns) (x : Slice (UScalar ty)) {f : ℕ → ℤ} (hx : Plane p.ρ p.words x.val f) :
    supply.Dealt.add B d p.t j c x ⦃ r => IsDealt r p columns (p.add g j.val (scatter (c.val + 1) [c.val] ⟨1, p.words, fun _ => f⟩)) ⦄ := by
  refine spec_mono (add_spec B hp hd j c hj hj' hc x hx) fun r h => dealt_congr h rfl rfl fun a l _ => ?_
  have := Nat.mod_lt a (coords_pos p.ρ)
  simp only [upToWord, Pool.add, scatter, this, true_and, List.length_singleton, sum_range_one, List.getD_cons_zero]
  congr 1
  by_cases e : l / p.groups = c.val
  · simp [e]
  · simp [e, Ne.symm e]
/-- The next column of x. -/
theorem add_next {d : supply.Dealt Self (UScalar ty)} {columns : ℕ} {g x : Grid} (j c : Usize) (hd : IsDealt d p columns (p.add g j.val (x.rows 0 c.val)))
    (hj : j.val < p.t.n.val) (hj' : p.Deals j.val) (hc : c.val < columns) (s : Slice (UScalar ty)) (hx : Plane p.ρ p.words s.val (x.val c.val)) :
    supply.Dealt.add B d p.t j c s ⦃ r => IsDealt r p columns (p.add g j.val (x.rows 0 (c.val + 1))) ⦄ :=
  spec_mono (add_spec B hp hd j c hj hj' hc s hx) fun _ h => dealt_congr h rfl rfl fun a l _ => add_succ p g _ x _ a l
theorem add_all_spec {d : supply.Dealt Self (UScalar ty)} {columns : ℕ} {g : Grid} (hd : IsDealt d p columns g) (j : Usize) (hj : j.val < p.t.n.val)
    (hj' : p.Deals j.val) (x : Planes Self (UScalar ty)) {h : Grid} (hx : Holds p.ρ x h) (hc : h.planes ≤ columns) (hw : h.count = p.words) :
    supply.Dealt.add_all B d p.t j x ⦃ r => IsDealt r p columns (p.add g j.val h) ⦄ := by
  unfold supply.Dealt.add_all supply.Dealt.add_all_loop
  refine index_loop _ (fun k (s : supply.Dealt _ _) => IsDealt s p columns (p.add g j.val (h.rows 0 k))) _ _ _ _ (by simp)
    (dealt_congr hd rfl rfl fun a l _ => add_zero_planes p g _ h a l) ?_ ?_
  · rintro k it it' s hk nx hs
    rw [hx.planes] at hk
    simp only [supply.Dealt.add_all_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (Planes.plane_spec B x h hx k hk) fun y hy => spec_bind (add_next B hp j k hs hj hj' (by omega) y (hw ▸ hy)) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, hr⟩
  · rintro it it' s nx hs
    simp only [supply.Dealt.add_all_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hx.planes, add_rows] at hs⟩
theorem column_spec {x out : Planes Self (UScalar ty)} {h o : Grid} {columns : ℕ} (hx : Holds p.ρ x h) (ho : Holds p.ρ out o)
    (e₁ : h.planes = upTo p.count p.groups) (e₂ : h.count = columns * p.groups) (e₃ : o.planes = columns) (e₄ : o.count = p.count)
    (g count c : Usize) (hg : g.val = p.groups) (hn : count.val = p.count) (hc : c.val < columns) :
    supply.Dealt.mix_loop0_loop0 B ⟨0#usize, x.planes⟩ x.planes x.count x.data g count out c ⦃ r =>
      Holds p.ρ r (o.setPlane c.val fun i => o.val c.val i + h.val (i / p.groups) (c.val * p.groups + i % p.groups)) ⦄ := by
  have := Calls.wide
  have G := (sized hp).groups.1
  have := hp.2.2.1
  have cap := hx.caps.2
  have room : c.val * p.groups + p.groups ≤ h.count := e₂ ▸ succ_mul_le hc
  unfold supply.Dealt.mix_loop0_loop0
  refine index_loop _ (fun k (s : Planes _ _) => Holds p.ρ s (o.setPlane c.val fun i => o.val c.val i +
    if i / p.groups < k then h.val (i / p.groups) (c.val * p.groups + i % p.groups) else 0)) _ _ _ _ (by simp)
    (holds_eq ho rfl rfl fun a _ i _ => by rw [setPlane_val]; split <;> simp [*]) ?_ ?_
  · rintro r it it' s hr nx hs
    rw [hx.planes] at hr
    have lt : r.val * p.groups < p.count := (lt_upTo G).1 (e₁ ▸ hr)
    have : r.val * g.val < 2 ^ 37 := by rw [hg]; omega
    have : c.val * g.val < 2 ^ 44 := by rw [hg]; omega
    simp only [supply.Dealt.mix_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Planes.plane_mut_spec B _ _ hs c (by simp; omega)) fun ⟨u, back⟩ ⟨hu, hb⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    step as ⟨i3, h3⟩
    refine spec_bind (Planes.plane_spec B x h hx r hr) fun y hy => ?_
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    rw [hg] at h3 h4 h5
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    have h7 : i7.val = min p.groups (p.count - r.val * p.groups) := by
      rw [h7, ← hg, ← hn, hg, ← h5, ← h6, ← hg]; simp only [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
    refine spec_bind (add_lanes_plane B u y i3 i4 i7 hu hy (by simp; omega) (by omega) (by simp; omega) (by omega)) fun s1 h1 =>
      (spec_ok _).2 ⟨_, rfl, holds_eq (hb _ _ h1) rfl rfl fun a _ i hi => ?_⟩
    simp only [setPlane_val, setPlane_count, if_true] at hi ⊢
    split
    · have m := Nat.div_add_mod' i p.groups
      have := Nat.mod_lt i G
      have span : (i3.val ≤ i ∧ i < i3.val + i7.val) ↔ i / p.groups = r.val := by rw [Nat.div_eq_iff G]; omega
      simp only [span, add_assoc]
      congr 1
      rcases Nat.lt_trichotomy (i / p.groups) r.val with k | k | k
      · simp [k, k.ne, k.le, Nat.lt_succ_iff]
      · rw [if_neg (by omega), if_pos k, if_pos (by omega), zero_add, k, h4, show i - i3.val = i % p.groups by rw [h3, ← k]; omega]
      · simp [k.ne', Nat.lt_succ_iff, k.not_ge, k.le.not_gt]
    · rfl
  · rintro it it' s nx hs
    simp only [supply.Dealt.mix_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, holds_eq hs rfl rfl fun a _ i hi => ?_⟩
    simp only [setPlane_val, setPlane_count] at hi ⊢
    split
    · beta_reduce
      rw [if_pos]
      rw [hx.planes, e₁, lt_upTo G]
      have := Nat.div_mul_le_self i p.groups
      omega
    · rfl
theorem mix_spec {d : supply.Dealt Self (UScalar ty)} {columns : ℕ} {g : Grid} (hd : IsDealt d p columns g) (a : U64) :
    supply.Dealt.mix B d p.t a ⦃ r => Holds p.ρ r (p.mix g) ⦄ := by
  have G := (sized hp).groups.1
  have := hp.2.2.1
  have e : g.count / p.groups = columns := by rw [hd.shape.2.1, Nat.mul_div_cancel _ G]
  have := hd.sizes
  have := hd.shape.2.2
  unfold supply.Dealt.mix
  step as ⟨n, hn⟩
  rw [hd.head.count, hd.sizes.1, rows_count, e] at hn
  refine spec_bind (cauchy_spec B hp _ hd.head.planes a) fun m hm => ?_
  refine spec_bind (Matrix.apply_spec B m _ hm _ _ _ _ hd.tail hd.head (by simp [Pool.cauchy, prime_coords]) hd.head.planes.symm rfl) fun x hx => ?_
  step as ⟨out, ho⟩
  unfold supply.Dealt.mix_loop0
  refine index_loop _ (fun k (s : Planes _ _) => Holds p.ρ s ⟨columns, p.count, fun c i => if c < k then (p.mix g).val c i else 0⟩) _ _ _ _ (by simp)
    (holds_eq ho hn.symm hd.sizes.2.1.symm fun _ _ _ _ => by simp) ?_ ?_
  · rintro c it it' s hc nx hs
    simp only [supply.Dealt.mix_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (column_spec B hp hx hs rfl hd.shape.2.1 rfl rfl _ _ c hd.sizes.1 hd.sizes.2.1 (by omega)) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, holds_eq hr rfl rfl fun k _ i _ => ?_⟩
    rw [setPlane_val]
    split
    · subst_vars
      simp [Pool.mix, Pool.cauchy, prime_coords]
    · exact if_congr (by omega) rfl rfl
  · rintro it it' s nx hs
    simp only [supply.Dealt.mix_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holds_eq hs e rfl fun k hk i _ => if_pos (hn ▸ hk)⟩

end Refine.LargeEngine.Proof.Supply
