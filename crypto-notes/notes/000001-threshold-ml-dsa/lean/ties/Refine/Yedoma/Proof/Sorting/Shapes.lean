import Refine.Yedoma.Statement.Sorting
import Refine.Yedoma.Proof.Basics
/-! # Shapes and lanes -/
namespace Refine.Yedoma.Proof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma

theorem shape_spec (kind : profile.Kind) : profile.Kind.shape kind ⦃ s => Shape.of s = shape kind ⦄ := by
  cases kind <;> simp [profile.Kind.shape, Shape.of, shape, nats, profile.LOW]

/-- The digits of a block up to level k. -/
def digitsTo (s : Shape) (b k : ℕ) : ℕ × ℕ :=
  (List.range k).foldl (init := (b, 0)) fun x i => (x.1 / s.fans[i]!, x.2 * s.fans[i]! + x.1 % s.fans[i]!)
theorem fans_ok (kind : profile.Kind) : (shape kind).levels ≤ 4 ∧ ∀ i ≤ (shape kind).levels, 0 < (shape kind).fans[i]! ∧ (shape kind).fans[i]! ≤ 6 := by
  cases kind <;> decide
theorem position_lt (kind : profile.Kind) : ∀ b < (shape kind).blocks, (shape kind).position b < (shape kind).blocks := by
  cases kind <;> decide +kernel

theorem position_spec {kind} {sh : profile.Shape} (es : Shape.of sh = shape kind) (b : Usize) (hb : b.val < (shape kind).blocks) :
    sort.position sh b ⦃ r => r.val = (shape kind).position b.val ⦄ := by
  have h8 : sort.BLOCK.val = 8 := by simp [sort.BLOCK]
  have hl : sh.levels.val = (shape kind).levels := by rw [← es]; rfl
  have hf : ∀ i (h : i < 5), (sh.fans.val[i]'(by simpa using h)).val = (shape kind).fans[i]! := fun i h => by
    rw [← es]; simp [Shape.of, nats, h]
  have hp : sh.places.val / 8 = (shape kind).blocks := by rw [← es]; rfl
  have hB : (shape kind).blocks ≤ 192 := by cases kind <;> decide
  obtain ⟨l4, ok'⟩ := fans_ok kind
  have := usize_big
  unfold sort.position sort.position_loop
  refine spec_bind (index_loop _ (fun k x => (x.1.val, x.2.val) = digitsTo (shape kind) b.val k ∧ x.1.val ≤ 192 ∧ x.2.val < 6 ^ k)
    (fun x => (x.1.val, x.2.val) = digitsTo (shape kind) b.val (shape kind).levels ∧ x.1.val ≤ 192) 0#usize _ _ (by simp)
    ⟨rfl, by dsimp only; omega, by simp⟩ ?_ ?_) ?_
  · rintro j it it' ⟨rest, out⟩ hj e ⟨ho, h1, h2⟩
    dsimp only at ho h1 h2
    simp only [sort.position_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have hm := ok' j.val (by omega)
    have h6 : 6 ^ j.val ≤ 6 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
    step as ⟨m, em⟩
    have em : m.val = (shape kind).fans[j.val]! := by rw [em, hf _ (by omega)]
    have : out.val * m.val ≤ 6 ^ 4 * 6 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨a, ea⟩
    step as ⟨m', em'⟩
    have em' : m'.val = (shape kind).fans[j.val]! := by rw [em', hf _ (by omega)]
    step as ⟨d, ed⟩
    have hd : d.val < m.val := by rw [ed, em', em]; exact Nat.mod_lt _ hm.1
    step as ⟨o, eo⟩
    step as ⟨m'', em''⟩
    have em'' : m''.val = (shape kind).fans[j.val]! := by rw [em'', hf _ (by omega)]
    step as ⟨r, er⟩
    refine ⟨_, rfl, ?_, (er ▸ Nat.div_le_self _ _ : r.val ≤ rest.val).trans h1, ?_⟩
    · rw [digitsTo, List.range_succ, List.foldl_append, ← digitsTo, ← ho]
      simp only [List.foldl_cons, List.foldl_nil, er, eo, ea, ed, em, em', em'']
    · have : (out.val + 1) * m.val ≤ 6 ^ j.val * 6 := Nat.mul_le_mul h2 (by omega)
      dsimp only
      rw [eo, ea, pow_succ]
      rw [add_mul, one_mul] at this
      omega
  · rintro it it' ⟨rest, out⟩ e ⟨ho, h1, _⟩
    simp only [sort.position_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hl ▸ ho, h1⟩
  · rintro ⟨rest, out⟩ ⟨ho, h1⟩
    dsimp only at ho h1
    have hlt := position_lt kind _ hb
    have e : (shape kind).position b.val = rest.val * ((shape kind).blocks / (shape kind).wide) + out.val := by
      rw [show rest.val = (digitsTo (shape kind) b.val (shape kind).levels).1 by rw [← ho],
        show out.val = (digitsTo (shape kind) b.val (shape kind).levels).2 by rw [← ho]]; rfl
    have hm := ok' _ le_rfl
    simp only [uncurry_apply_pair]
    step as ⟨i, ei⟩
    step as ⟨m, em⟩
    have em : m.val = (shape kind).wide := by rw [em, hf _ (by omega), hl]; rfl
    have : 0 < m.val := by rw [em]; exact hm.1
    step as ⟨q, eq⟩
    have eq : q.val = (shape kind).blocks / (shape kind).wide := by rw [eq, ei, h8, hp, em]
    rw [← eq] at e
    step as ⟨p, ep⟩
    step as ⟨r, er⟩
    omega

theorem shapes : Shapes := fun kind => by
  refine spec_mono (shape_spec kind) fun sh es => ⟨es, fun n p a hn hp ha => ?_⟩
  have h8 : sort.BLOCK.val = 8 := by simp [sort.BLOCK]
  have hb : sh.places.val / 8 = (shape kind).blocks := by rw [← es]; rfl
  have hB : (shape kind).blocks ≤ 192 ∧ (shape kind).places = 8 * (shape kind).blocks := by cases kind <;> decide
  have := usize_big
  unfold sort.lane
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  rw [h8] at ei e1
  have : i.val * i1.val ≤ 7 * 192 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  rw [h8] at e3
  have hlt := position_lt kind i3.val (by omega)
  step with position_spec es i3 (by omega) as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have : i5.val * n.val ≤ 8 * 192 * 2 ^ 16 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  rw [e7, e6, e5, e4, e3, e2, e1, ei, hb]; rfl
end Refine.Yedoma.Proof
