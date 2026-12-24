import Refine.LargeEngine.Proof.Supply.Mix
import Refine.LargeEngine.Proof.Supply.Draws
/-! The draws for one part of a pool. -/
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

/-- x with word k of all groups toward holder l, in its first c columns. -/
def toward (p : Pool) (x : Grid) (l k c : ℕ) (f : ℕ → ℤ) : Grid := ⟨x.planes, x.count, fun a i => x.val a i +
  if a / coords p.ρ = l ∧ a % coords p.ρ < c ∧ i / p.groups = k then f (a % coords p.ρ * p.groups + i % p.groups) else 0⟩
include hp
theorem columns_spec {x : Planes Self (UScalar ty)} {g : Grid} (hx : Holds p.ρ x g) (e₁ : g.planes = p.t.n.val * coords p.ρ) (e₂ : g.count = p.words)
    (w G l k : Usize) (hw : w.val = coords p.ρ) (hG : G.val = p.groups) (hl : l.val < p.t.n.val) (hk : k.val < coords p.ρ)
    (v : alloc.vec.Vec (UScalar ty)) {f : ℕ → ℤ} (hv : Plane p.ρ p.words v.val f) :
    supply.Streams.read_loop0_loop0_loop0 B ⟨0#usize, w⟩ w G x v l k ⦃ r => Holds p.ρ r (toward p g l.val k.val (coords p.ρ) f) ⦄ := by
  have := Calls.wide
  have := (sized hp).words
  have cap := hx.caps.1
  have room : k.val * p.groups + p.groups ≤ p.words := succ_mul_le hk
  unfold supply.Streams.read_loop0_loop0_loop0
  refine index_loop _ (fun c (s : Planes _ _) => Holds p.ρ s (toward p g l.val k.val c f)) _ _ _ _ (by simp)
    (holds_eq hx rfl rfl fun _ _ _ _ => by simp [toward]) ?_ ?_
  · rintro c it it' s hc nx hs
    rw [hw] at hc
    have lt : l.val * coords p.ρ + c.val < g.planes := e₁ ▸ index_lt hl hc
    have room' : c.val * p.groups + p.groups ≤ p.words := succ_mul_le hc
    have : l.val * w.val < 2 ^ 16 := by rw [hw]; omega
    have : k.val * G.val < 2 ^ 40 := by rw [hG]; omega
    have : c.val * G.val < 2 ^ 40 := by rw [hG]; omega
    simp only [supply.Streams.read_loop0_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    rw [hi, hw] at hj
    refine spec_bind (Planes.plane_mut_spec B _ _ hs j (hj ▸ lt)) fun ⟨u, back⟩ ⟨hu, hb⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb'⟩
    rw [hG] at ha hb'
    refine spec_bind (add_lanes_plane B u v.deref a b G hu (by simpa using hv) (by simp only [toward]; omega) (by omega)
      (by simp only [toward]; omega) (by omega)) fun y hy => (spec_ok _).2 ⟨_, rfl, holds_eq (hb _ _ hy) rfl rfl fun x _ i _ => ?_⟩
    have := upToWord_succ (p := ⟨p.t, p.ρ, p.count, p.first⟩) hp
    have G := (sized hp).groups.1
    have m := Nat.div_add_mod' x (coords p.ρ)
    have m' := Nat.div_add_mod' i p.groups
    have := Nat.mod_lt i G
    have span : (a.val ≤ i ∧ i < a.val + p.groups) ↔ i / p.groups = k.val := by rw [Nat.div_eq_iff G]; omega
    rw [setPlane_val]
    split
    · rename_i e
      rw [hj] at e
      have e₁ : x / coords p.ρ = l.val := by rw [e, Nat.mul_comm, Nat.mul_add_div (coords_pos _), Nat.div_eq_of_lt hc, Nat.add_zero]
      have e₂ : x % coords p.ρ = c.val := by rw [e, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      simp only [toward, hj, ← e, e₁, e₂, hG, span, Nat.lt_irrefl, false_and, and_false, if_false, add_zero, Nat.lt_succ_self, true_and]
      split
      · rename_i h; rw [hb', show i - a.val = i % p.groups by rw [ha, ← h]; omega]
      · rfl
    · rename_i e
      simp only [toward]
      congr 1
      refine if_congr (and_congr_right fun h => and_congr_left fun _ => ⟨by omega, fun h' => ?_⟩) rfl rfl
      rw [h] at m; omega
  · rintro it it' s nx hs
    simp only [supply.Streams.read_loop0_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hw ▸ hs⟩
/-- One plane of scratch words. -/
def Scratch (p : Pool) (x : Planes Self (UScalar ty)) : Prop := x.data.val.length = wordsFor p.ρ p.words
theorem out_spec {st : supply.Streams} {S : ℕ → Source} (hs : Taped st.to.val p.t.n.val S) {x one : Planes Self (UScalar ty)} {g : Grid}
    (hx : Holds p.ρ x g) (e₁ : g.planes = p.t.n.val * coords p.ρ) (e₂ : g.count = p.words) (ho : Scratch p one) (w G l k : Usize)
    (hw : w.val = coords p.ρ) (hG : G.val = p.groups) (hl : l.val < p.t.n.val) (hk : k.val ≤ coords p.ρ) {y : Grid × Source}
    (hy : drawGrid p.ρ k.val p.words (S l.val) = some y) :
    supply.Streams.read_loop0_loop0 B ⟨0#usize, k⟩ st w G x one l ⦃ st' x' one' => st'.from = st.from ∧ st'.groups = st.groups ∧
      Taped st'.to.val p.t.n.val (Function.update S l.val y.2) ∧ Scratch p one' ∧ Holds p.ρ x' ⟨g.planes, g.count, fun a i => g.val a i +
        if a / coords p.ρ = l.val then y.1.val (i / p.groups) (a % coords p.ρ * p.groups + i % p.groups) else 0⟩ ⦄ := by
  have := Calls.wide
  have := (sized hp).words
  obtain ⟨-, -, past, T, h0, h1, h2⟩ := drawGrid_steps hy
  unfold supply.Streams.read_loop0_loop0
  refine index_loop _ (fun c (s : supply.Streams × Planes _ _ × Planes _ _) => s.1.from = st.from ∧ s.1.groups = st.groups ∧
    Taped s.1.to.val p.t.n.val (Function.update S l.val (T c)) ∧ Scratch p s.2.2 ∧ Holds p.ρ s.2.1 ⟨g.planes, g.count, fun a i => g.val a i +
      if a / coords p.ρ = l.val ∧ i / p.groups < c then y.1.val (i / p.groups) (a % coords p.ρ * p.groups + i % p.groups) else 0⟩) _ _ _ _ (by simp)
    ⟨rfl, rfl, by simpa [h0] using hs, ho, holds_eq hx rfl rfl fun _ _ _ _ => by simp⟩ ?_ ?_
  · rintro c it it' ⟨s, u, o⟩ hc nx ⟨a1, a2, a3, a4, a5⟩
    obtain ⟨v, hv, hv'⟩ := h2 c.val hc
    have : w.val * G.val = p.words := by rw [hw, hG]; rfl
    simp only [supply.Streams.read_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, L.ring]
    refine spec_bind (lend a3 l hl) fun ⟨z, back⟩ ⟨hz, hb⟩ => ?_
    simp only [Std.uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Function.update_self] at hz ⊢
    step as ⟨n, hn⟩
    step as ⟨b, hb'⟩
    refine spec_bind (draw_plane B z _ _ n b (v := v) (s' := T (c.val + 1)) hz hb' (by omega) (by rw [hn, this]; exact a4) (by rw [hn, this]; exact hv)) fun ⟨z', d⟩ ⟨hz', hd⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    rw [hn, this] at hd
    refine spec_bind (columns_spec B hp a5 e₁ e₂ w G l c hw hG hl (by omega) ⟨d⟩ hd) fun r hr =>
      (spec_ok _).2 ⟨(_, _, _), rfl, a1, a2, by simpa using hb _ _ hz', hd.length, holds_eq hr rfl rfl fun a _ i _ => ?_⟩
    have := Nat.mod_lt a (coords_pos p.ρ)
    simp only [toward, this, true_and, add_assoc]
    congr 1
    by_cases e : a / coords p.ρ = l.val
    · rcases Nat.lt_trichotomy (i / p.groups) c.val with k | k | k
      · simp [e, k, k.ne, k.le, Nat.lt_succ_iff]
      · simp [e, k, hv']
      · simp [e, k.ne', Nat.lt_succ_iff, k.not_ge, k.le.not_gt]
    · simp [e]
  · rintro it it' ⟨s, u, o⟩ nx ⟨a1, a2, a3, a4, a5⟩
    simp only [supply.Streams.read_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, a1, a2, h1 ▸ a3, a4, holds_eq a5 rfl rfl fun a _ i _ => ?_⟩
    by_cases e : i / p.groups < k.val
    · simp [e]
    · simp [e, past _ (Nat.le_of_not_lt e)]
theorem inn_spec {st : supply.Streams} {S : ℕ → Source} (hs : Taped st.from.val p.t.n.val S) {d : supply.Dealt Self (UScalar ty)}
    {one : Planes Self (UScalar ty)} {g : Grid} (hd : IsDealt d p (coords p.ρ) g) (ho : Scratch p one) (w G l k : Usize)
    (hw : w.val = coords p.ρ) (hG : G.val = p.groups) (hl : l.val < p.t.n.val) (hk : k.val ≤ coords p.ρ) (hk' : 0 < k.val → p.Deals l.val)
    {y : Grid × Source} (hy : drawGrid p.ρ k.val p.words (S l.val) = some y) :
    supply.Streams.read_loop0_loop1 B ⟨0#usize, k⟩ st p.t.n p.t.f p.t.slots p.t.base p.t.numbers w d G one l ⦃ st' d' one' =>
      st'.to = st.to ∧ st'.groups = st.groups ∧ Taped st'.from.val p.t.n.val (Function.update S l.val y.2) ∧ Scratch p one' ∧
      IsDealt d' p (coords p.ρ) ⟨g.planes, g.count, fun a =>
        if a / coords p.ρ = p.rank l.val ∧ a % coords p.ρ < k.val then y.1.val (a % coords p.ρ) else g.val a⟩ ⦄ := by
  have := Calls.wide
  have := (sized hp).words
  obtain ⟨-, -, -, T, h0, h1, h2⟩ := drawGrid_steps hy
  unfold supply.Streams.read_loop0_loop1
  refine index_loop _ (fun c (s : supply.Streams × supply.Dealt _ _ × Planes _ _) => s.1.to = st.to ∧ s.1.groups = st.groups ∧
    Taped s.1.from.val p.t.n.val (Function.update S l.val (T c)) ∧ Scratch p s.2.2 ∧ IsDealt s.2.1 p (coords p.ρ) ⟨g.planes, g.count, fun a =>
      if a / coords p.ρ = p.rank l.val ∧ a % coords p.ρ < c then y.1.val (a % coords p.ρ) else g.val a⟩) _ _ _ _ (by simp)
    ⟨rfl, rfl, by simpa [h0] using hs, ho, dealt_congr hd rfl rfl fun _ _ _ => by simp⟩ ?_ ?_
  · rintro c it it' ⟨s, u, o⟩ hc nx ⟨a1, a2, a3, a4, a5⟩
    obtain ⟨v, hv, hv'⟩ := h2 c.val hc
    have : w.val * G.val = p.words := by rw [hw, hG]; rfl
    simp only [supply.Streams.read_loop0_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, L.ring]
    refine spec_bind (lend a3 l hl) fun ⟨z, back⟩ ⟨hz, hb⟩ => ?_
    simp only [Std.uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Function.update_self] at hz ⊢
    step as ⟨n, hn⟩
    step as ⟨b, hb'⟩
    refine spec_bind (draw_plane B z _ _ n b (v := v) (s' := T (c.val + 1)) hz hb' (by omega) (by rw [hn, this]; exact a4) (by rw [hn, this]; exact hv)) fun ⟨z', e⟩ ⟨hz', he⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    rw [hn, this] at he
    have hc' : c.val < coords p.ρ := by omega
    refine spec_bind (put_spec B hp a5 l c hl (hk' (by omega)) hc' _ (f := fun i => (v.getD i 0 : ℕ)) (by
        simpa [hd.shape.2.1, Pool.words] using he)) fun r hr =>
      (spec_ok _).2 ⟨(_, _, _), rfl, a1, a2, by simpa using hb _ _ hz', he.length, dealt_congr hr rfl rfl fun a i _ => ?_⟩
    have m := Nat.div_add_mod a (coords p.ρ)
    rw [setPlane_val]
    split
    · rename_i e
      have e₁ : a / coords p.ρ = p.rank l.val := by rw [e, Nat.mul_add_div (coords_pos _), Nat.div_eq_of_lt hc', Nat.add_zero]
      have e₂ : a % coords p.ρ = c.val := by rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hc']
      simp [e₁, e₂, hv']
    · refine congrFun (if_congr (and_congr_right fun h => ⟨by omega, fun h' => ?_⟩) rfl rfl) i
      rw [h] at m; omega
  · rintro it it' ⟨s, u, o⟩ nx ⟨a1, a2, a3, a4, a5⟩
    simp only [supply.Streams.read_loop0_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, a1, a2, h1 ▸ a3, a4, a5⟩

end Refine.LargeEngine.Proof.Supply
