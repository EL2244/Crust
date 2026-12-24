import Refine.LargeEngine.Proof.Supply.Cauchy
/-! Piles of words: new, add and mix. -/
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

omit L in
theorem dealt_congr {d : supply.Dealt Self (UScalar ty)} {columns : ℕ} {g h : Grid} (hd : IsDealt d p columns g) (e₁ : h.planes = g.planes)
    (e₂ : h.count = g.count) (e : ∀ a, ∀ l < g.count, g.val a l = h.val a l) : IsDealt d p columns h :=
  ⟨hd.sizes, e₁ ▸ e₂ ▸ hd.shape, holds_eq hd.head rfl e₂ fun _ _ l hl => e _ l hl, holds_eq hd.tail rfl e₂ fun _ _ l hl => e _ l hl⟩
include hp
theorem new_spec (count first columns : Usize) (hc : count.val = p.count) (hf : first.val = p.first) (h : columns.val ≤ 2 * p.t.n.val * coords p.ρ) :
    supply.Dealt.new B p.t columns (count, first) ⦃ r => IsDealt r p columns.val (p.empty columns.val) ⦄ := by
  have := Calls.wide
  have s := sizes hp.1
  have z := sized hp
  have := z.rows; have := z.groups; have := z.all; have := z.head.1; have := hp.2.2.1
  have w := coords_le p.ρ
  have c₁ : columns.val * p.groups ≤ 2 * (p.t.n.val * coords p.ρ * p.groups) := (Nat.mul_le_mul_right _ h).trans_eq (by ring)
  have c₂ : 2 * p.t.n.val * coords p.ρ ≤ 2 * 256 * 8 := Nat.mul_le_mul (by omega) w
  have c₃ : coords p.ρ * p.rows ≤ 8 * 256 := Nat.mul_le_mul w (by omega)
  have c₄ : p.t.f.val * coords p.ρ ≤ 256 * 8 := Nat.mul_le_mul (by omega) w
  unfold supply.Dealt.new
  simp only [L.ring, bind_tc_ok]
  step as ⟨w, hw⟩
  step with groups_spec _ hp.1 as ⟨g, hg⟩
  have hg : g.val = p.groups := by rw [hg, hc]; rfl
  step as ⟨i, hi⟩
  have hi : i.val = upTo p.count p.groups := by rw [hi, hc, hg]; rfl
  have : columns.val * g.val < 2 ^ 44 := by rw [hg]; omega
  step as ⟨a, ha⟩
  step as ⟨head, hh⟩
  have : p.t.f.val * w.val ≤ 256 * 8 := hw ▸ c₄
  step as ⟨b, hb⟩
  step as ⟨c, hc'⟩
  step as ⟨tail, ht⟩
  exact ⟨⟨hg, hc, hf⟩, ⟨rfl, rfl, by omega⟩, holds_eq hh hi.symm (by simp [Pool.empty, ha, hg]) fun _ _ _ _ => rfl,
    holds_eq ht (by simp [hb, hw]) (by simp [Pool.empty, hc', hg]) fun _ _ _ _ => rfl⟩
theorem words_spec {d : supply.Dealt Self (UScalar ty)} (hd : d.groups.val = p.groups) : supply.Dealt.words B d ⦃ r => r.val = p.words ⦄ := by
  have := Calls.wide
  have := (sized hp).words
  unfold supply.Dealt.words
  simp only [L.ring, bind_tc_ok]
  step as ⟨w, hw⟩
  have : w.val * d.groups.val = p.words := by rw [hw, hd]; rfl
  step as ⟨r, hr⟩
  omega
theorem deals_spec {d : supply.Dealt Self (UScalar ty)} (hc : d.count.val = p.count) (hf : d.first.val = p.first) (j : Usize) (hj : j.val < p.t.n.val) :
    supply.Dealt.deals B d p.t j ⦃ r => (r = true ↔ p.Deals j.val) ⦄ := by
  have := Calls.wide
  have s := sizes hp.1
  have := hp.2
  unfold supply.Dealt.deals
  simp only [L.ring, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc'⟩
  step with dealers_spec _ hp.1 as ⟨e, he⟩
  simp only [decide_eq_true_eq, UScalar.lt_equiv, hc', hb, ha, he, hc, hf]
  rfl
theorem place_spec {d : supply.Dealt Self (UScalar ty)} (hc : d.count.val = p.count) (hf : d.first.val = p.first) (j k : Usize)
    (hj : j.val < p.t.n.val) (hk : k.val < coords p.ρ) :
    supply.Dealt.place B d p.t j k ⦃ a b => a.val = coords p.ρ * p.rank j.val + k.val ∧ b.val = coords p.ρ * p.rows ⦄ := by
  have := Calls.wide
  have s := sizes hp.1
  have := hp.2
  have := (sized hp).rows
  have w := coords_le p.ρ
  unfold supply.Dealt.place
  simp only [L.ring, bind_tc_ok]
  step as ⟨w, hw⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc'⟩
  have hc' : c.val = p.rank j.val := by rw [hc', hb, ha, hf]; rfl
  have : c.val < p.t.n.val := hc' ▸ Nat.mod_lt _ (by omega)
  have : w.val * c.val ≤ 8 * 256 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨e, he⟩
  step as ⟨f, hf'⟩
  step with dealers_spec _ hp.1 as ⟨g, hg⟩
  have hg : g.val = p.dealers := by rw [hg, hc]; rfl
  step as ⟨h, hh⟩
  have : w.val * h.val ≤ 8 * 256 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i, hi⟩
  exact ⟨by rw [hf', he, hw, hc'], by rw [hi, hw, hh, hg]; rfl⟩
omit L hp in
/-- A change of plane a of a pile, in the head, in the tail or in neither. -/
theorem change {d : supply.Dealt Self (UScalar ty)} {columns a : ℕ} {g : Grid} (hd : IsDealt d p columns g) (f : ℕ → ℤ)
    (hu : upTo p.count p.groups ≤ coords p.ρ * p.rows) :
    (∀ x, a < upTo p.count p.groups → Holds p.ρ x ((g.rows 0 (upTo p.count p.groups)).setPlane a f) →
      IsDealt { d with head := x } p columns (g.setPlane a f)) ∧
    (∀ x, coords p.ρ * p.rows ≤ a → Holds p.ρ x ((g.rows (coords p.ρ * p.rows) (p.t.f.val * coords p.ρ)).setPlane (a - coords p.ρ * p.rows) f) →
      IsDealt { d with tail := x } p columns (g.setPlane a f)) ∧
    (upTo p.count p.groups ≤ a → a < coords p.ρ * p.rows → IsDealt d p columns (g.setPlane a f)) := by
  refine ⟨fun x ha hx => ⟨hd.sizes, hd.shape, holds_eq hx rfl rfl fun c _ i _ => ?_, holds_eq hd.tail rfl rfl fun c _ i _ => ?_⟩,
    fun x ha hx => ⟨hd.sizes, hd.shape, holds_eq hd.head rfl rfl fun c hc i _ => ?_, holds_eq hx rfl rfl fun c _ i _ => ?_⟩,
    fun ha hb => ⟨hd.sizes, hd.shape, holds_eq hd.head rfl rfl fun c hc i _ => ?_, holds_eq hd.tail rfl rfl fun c _ i _ => ?_⟩⟩ <;>
    simp only [rows_val, setPlane_val, Nat.zero_add, rows_planes] at *
  · rw [if_neg (by omega)]
  · rw [if_neg (by omega)]
  · by_cases e : c = a - coords p.ρ * p.rows
    · rw [if_pos e, if_pos (by omega)]
    · rw [if_neg e, if_neg (by omega)]
  · rw [if_neg (by omega)]
  · rw [if_neg (by omega)]
omit L in
theorem tail_lt {j k : ℕ} (hj : p.Deals j) (hk : k < coords p.ρ) : coords p.ρ * p.rank j + k < coords p.ρ * p.rows + p.t.f.val * coords p.ρ := by
  have := Nat.mul_le_mul_left (coords p.ρ) (Nat.succ_le_of_lt hj)
  rw [← (sized hp).rows.2.1, Nat.mul_succ, Nat.mul_add, Nat.mul_comm _ p.t.f.val] at this
  omega
theorem put_spec {d : supply.Dealt Self (UScalar ty)} {columns : ℕ} {g : Grid} (hd : IsDealt d p columns g) (j k : Usize) (hj : j.val < p.t.n.val)
    (hj' : p.Deals j.val) (hk : k.val < coords p.ρ) (x : Slice (UScalar ty)) {f : ℕ → ℤ} (hx : Plane p.ρ g.count x.val f) :
    supply.Dealt.put B d p.t j k x ⦃ r => IsDealt r p columns (g.setPlane (coords p.ρ * p.rank j.val + k.val) f) ⦄ := by
  have c := change (a := coords p.ρ * p.rank j.val + k.val) hd f (sized hp).head.1
  have := tail_lt hp hj' hk
  have := hd.head.planes
  unfold supply.Dealt.put
  refine spec_bind (place_spec B hp hd.sizes.2.1 hd.sizes.2.2 j k hj hk) fun ⟨a, b⟩ ⟨ha, hb⟩ => ?_
  simp only [Std.uncurry_apply_pair, ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv, rows_planes] at *
  split
  · step as ⟨i, hi⟩
    refine spec_bind (Planes.plane_mut_spec B _ _ hd.tail i (by simp; omega)) fun ⟨s, back⟩ ⟨hs, hb'⟩ => spec_bind (copy_plane B s x hs hx) fun s1 h1 => ?_
    exact (spec_ok _).2 (c.2.1 _ (by omega) (by rw [← ha, ← hb, ← hi]; exact hb ▸ hb' _ _ h1))
  · split
    · refine spec_bind (Planes.plane_mut_spec B _ _ hd.head a (by simp; omega)) fun ⟨s, back⟩ ⟨hs, hb'⟩ => spec_bind (copy_plane B s x hs hx) fun s1 h1 => ?_
      exact (spec_ok _).2 (c.1 _ (by omega) (ha ▸ hb' _ _ h1))
    · exact (spec_ok _).2 (c.2.2 (by omega) (by omega))
/-- The pile after the first k words of one column. -/
def upToWord (p : Pool) (g : Grid) (j c k : ℕ) (f : ℕ → ℤ) : Grid := ⟨g.planes, g.count, fun a l => g.val a l +
  if a / coords p.ρ = p.rank j ∧ a % coords p.ρ < k ∧ l / p.groups = c then f (a % coords p.ρ * p.groups + l % p.groups) else 0⟩
omit L in
theorem upToWord_succ (g : Grid) (j c : ℕ) {k : ℕ} (hk : k < coords p.ρ) (f : ℕ → ℤ) (a l : ℕ) :
    ((upToWord p g j c k f).setPlane (coords p.ρ * p.rank j + k) fun i => (upToWord p g j c k f).val (coords p.ρ * p.rank j + k) i +
      if c * p.groups ≤ i ∧ i < c * p.groups + p.groups then f (k * p.groups + (i - c * p.groups)) else 0).val a l =
      (upToWord p g j c (k + 1) f).val a l := by
  have G := (sized hp).groups.1
  have w := coords_pos p.ρ
  have m := Nat.div_add_mod a (coords p.ρ)
  have m' := Nat.div_add_mod' l p.groups
  have := Nat.mod_lt l G
  have span : (c * p.groups ≤ l ∧ l < c * p.groups + p.groups) ↔ l / p.groups = c := by
    rw [Nat.div_eq_iff G]; omega
  rw [setPlane_val]
  split
  · rename_i e
    have e₁ : a / coords p.ρ = p.rank j := by rw [e, Nat.mul_add_div w, Nat.div_eq_of_lt hk, Nat.add_zero]
    have e₂ : a % coords p.ρ = k := by rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    simp only [upToWord, ← e, e₁, e₂, span, Nat.lt_irrefl, false_and, and_false, if_false, add_zero, Nat.lt_succ_self, true_and]
    split
    · rename_i h; rw [show l - c * p.groups = l % p.groups by rw [← h]; omega]
    · rfl
  · rename_i e
    simp only [upToWord]
    congr 1
    refine if_congr (and_congr_right fun h => and_congr_left fun _ => ⟨by omega, fun h' => ?_⟩) rfl rfl
    rw [h] at m; omega
theorem add_spec {d : supply.Dealt Self (UScalar ty)} {columns : ℕ} {g : Grid} (hd : IsDealt d p columns g) (j c : Usize) (hj : j.val < p.t.n.val)
    (hj' : p.Deals j.val) (hc : c.val < columns) (x : Slice (UScalar ty)) {f : ℕ → ℤ} (hx : Plane p.ρ p.words x.val f) :
    supply.Dealt.add B d p.t j c x ⦃ r => IsDealt r p columns (upToWord p g j.val c.val (coords p.ρ) f) ⦄ := by
  have := Calls.wide
  have z := sized hp
  have := z.words
  have cap : g.count < 2 ^ 44 := hd.head.caps.2
  have room : c.val * p.groups + p.groups ≤ g.count := hd.shape.2.1 ▸ succ_mul_le hc
  unfold supply.Dealt.add
  simp only [L.ring, bind_tc_ok]
  step as ⟨w, hw⟩
  unfold supply.Dealt.add_loop
  refine spec_bind (index_loop _ (fun k (s : Planes _ _ × Planes _ _) => IsDealt { d with head := s.1, tail := s.2 } p columns (upToWord p g j.val c.val k f))
    (fun s => IsDealt { d with head := s.1, tail := s.2 } p columns (upToWord p g j.val c.val w.val f)) _ _ _ (by simp)
    (dealt_congr hd rfl rfl fun _ _ _ => by simp [upToWord]) ?_ ?_) fun ⟨a, b⟩ h => (spec_ok _).2 (hw ▸ h)
  · rintro k it it' ⟨u, v⟩ hk nx h
    rw [hw] at hk
    have ch := fun f => change (a := coords p.ρ * p.rank j.val + k.val) h f z.head.1
    have := tail_lt hp hj' hk
    have := h.head.planes
    have G := hd.sizes.1
    have room' : k.val * p.groups + p.groups ≤ p.words := succ_mul_le hk
    have : c.val * d.groups.val < 2 ^ 44 := by rw [G]; omega
    have : k.val * d.groups.val < 2 ^ 44 := by rw [G]; omega
    simp only [supply.Dealt.add_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (place_spec B hp (d := { d with head := u, tail := v }) hd.sizes.2.1 hd.sizes.2.2 j k hj hk) fun ⟨a, b⟩ ⟨ha, hb⟩ => ?_
    simp only [Std.uncurry_apply_pair, ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv, rows_planes] at *
    split
    · step as ⟨i, hi⟩
      refine spec_bind (Planes.plane_mut_spec B _ _ h.tail i (by simp; omega)) fun ⟨s, back⟩ ⟨hs, hb'⟩ => ?_
      simp only [Std.uncurry_apply_pair]
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      refine spec_bind (add_lanes_plane B s x i3 i4 d.groups hs hx (by rw [h3, G]; exact room) (by rw [h4, G]; exact room') (by simp [upToWord]; omega)
        (by omega)) fun s1 h1 => (spec_ok _).2 ⟨(u, _), rfl, dealt_congr ((ch _).2.1 _ (by omega) ?_) rfl rfl
          fun a l _ => upToWord_succ hp g _ _ hk f a l⟩
      have := hb' _ _ h1
      rwa [h3, h4, G, rows_val, hi, ha, hb, Nat.add_sub_cancel' (by omega)] at this
    · split
      · refine spec_bind (Planes.plane_mut_spec B _ _ h.head a (by simp; omega)) fun ⟨s, back⟩ ⟨hs, hb'⟩ => ?_
        simp only [Std.uncurry_apply_pair]
        step as ⟨i3, h3⟩
        step as ⟨i4, h4⟩
        refine spec_bind (add_lanes_plane B s x i3 i4 d.groups hs hx (by rw [h3, G]; exact room) (by rw [h4, G]; exact room') (by simp [upToWord]; omega)
          (by omega)) fun s1 h1 => (spec_ok _).2 ⟨(_, v), rfl, dealt_congr ((ch _).1 _ (by omega) ?_) rfl rfl
            fun a l _ => upToWord_succ hp g _ _ hk f a l⟩
        have := hb' _ _ h1
        rwa [h3, h4, G, rows_val, ha, Nat.zero_add] at this
      · exact (spec_ok _).2 ⟨(u, v), rfl, dealt_congr ((ch _).2.2 (by omega) (by omega)) rfl rfl fun a l _ => upToWord_succ hp g _ _ hk f a l⟩
  · rintro it it' ⟨u, v⟩ nx h
    simp only [supply.Dealt.add_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.LargeEngine.Proof.Supply
