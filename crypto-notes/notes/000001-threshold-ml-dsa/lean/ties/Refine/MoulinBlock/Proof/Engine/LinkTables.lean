import Refine.MoulinUnaided.Proof.Engine.LinkTables
import Refine.MoulinBlock.Proof.Engine.Project
import Refine.MoulinUnaided.Proof.Engine.LinkMath
/-! # src/engine/project.rs: the weights of the links, their table and their factors, in the long build -/
noncomputable section
namespace Refine.MoulinBlock.Engine.Link
export Refine.MoulinUnaided.Engine.Link (Weights Tab Keeps Keeps.trans Saves Saves.trans grow_loop umul uadd bmod_same half_prime
  goes turn_goes goes_lt goes_onto link_modulus each_four base_val evals_congr)
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.long.project
variable [X : Ext]
theorem factors_spec {p g w n} {ω : ℕ → ℕ → ℤ} (hp : PrimeIs p (prime g)) {deg len width k m : Usize} {l : Slice Weights}
    (hw : 0 < w) (hd : deg.val = 128 * w) (hl : len.val = 128 * w * n) (hx : width.val = w) (hk : k.val < 4) (hm : m.val = 128 * n)
    (most : 128 * w * n ≤ 16384) (t : Tab l.val (128 * w * n) ω) {v : alloc.vec.Vec I64} (hv : v.val.length = 4 * (128 * w * n)) :
    adjoints_loop0_loop0 ⟨0#usize, m⟩ deg l len width k p v ⦃ r =>
      Ints r.val (4 * (128 * w * n)) (turns w (128 * w * n) fun c t => Int.bmod (ω t (4 * k + c)) (prime g)) ⦄ := by
  generalize hF : (turns w (128 * w * n) fun c t => Int.bmod (ω t (4 * k + c)) (prime g)) = F
  let K (a b : alloc.vec.Vec I64) := Keeps F a.val b.val
  have refl (a) : K a a := ⟨rfl, fun _ => id⟩
  have wn : w ≤ 128 * w * n ∨ n = 0 := by rcases n with _ | n; exacts [.inr rfl, .inl (by nlinarith)]
  refine spec_mono (grow_loop K refl Keeps.trans
    (fun ρ a => ∀ j < w, ∀ c < 4, (a.val[128 * w * n * c + (goes w ρ + j)]!).val = F (128 * w * n * c + (goes w ρ + j)))
    (fun _ _ _ h k j hj c hc => k.2 _ (h j hj c hc)) _ id hm v ?_ fun _ _ _ e => ?_) ?_
  · intro ρ it it' a hρ e ka
    simp only [adjoints_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, base_val]
    have top := goes_lt hρ hw
    step as ⟨i, ei⟩
    refine spec_bind (umul _ _ ei hd (by rw [mul_comm]; unfold goes at top; omega)) fun st es => ?_
    step as ⟨κ, eκ⟩
    refine spec_bind (Pₘ := fun y => y.1.val = goes w ρ ∧ y.2.val = if ρ.val % 128 = 0 then 1 else -1) ?_ ?_
    · unfold goes at top ⊢
      split_ifs with z y y
      · exact spec.ret ⟨by rw [es, y, mul_comm]; rfl, rfl⟩
      · exact absurd (by scalar_tac) y
      · exact absurd (by scalar_tac) z
      · have back : (128 - ρ.val % 128) % 128 = 128 - ρ.val % 128 := by omega
        rw [back] at top ⊢
        step as ⟨i1, e1⟩
        rw [mul_comm] at es
        refine spec_bind (umul w (128 - ρ.val % 128) hx (by omega) (by omega)) fun i2 e2 => ?_
        exact spec_bind (uadd _ _ es e2 (by omega)) fun i3 e3 => spec.ret ⟨e3, by simp⟩
    rintro ⟨dst, sg⟩ ⟨et, eg⟩
    dsimp only at et eg
    refine spec_bind (grow_loop K refl Keeps.trans
      (fun j a => ∀ c < 4, (a.val[128 * w * n * c + (goes w ρ + j)]!).val = F (128 * w * n * c + (goes w ρ + j)))
      (fun _ _ _ h k c hc => k.2 _ (h c hc)) _ id hx a ?_ fun _ _ _ e => ?_) ?_
    · intro j it it' b hj e kb
      simp only [adjoints_loop0_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, each_four]
      refine spec_bind (grow_loop K refl Keeps.trans
        (fun c a => (a.val[128 * w * n * c + (goes w ρ + j)]!).val = F (128 * w * n * c + (goes w ρ + j)))
        (fun _ _ _ h k => k.2 _ h) _ id (n := 4) rfl b ?_ fun _ _ _ e => ?_) ?_
      · intro c it it' u hc e ku
        simp only [adjoints_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, each_four]
        have at' : w * ρ.val + j.val < 128 * w * n := by nlinarith
        have top := goes_lt hρ hj
        have len' : u.val.length = 4 * (128 * w * n) := by rw [ku.1, kb.1, ka.1, hv]
        have row : 128 * w * n * c.val + 128 * w * n ≤ 4 * (128 * w * n) := row_le hc
        refine spec_bind (umul _ _ hx rfl (by omega)) fun i0 e0 => spec_bind (uadd _ _ e0 rfl (by omega)) fun i1 e1 => ?_
        refine spec_bind (umul 4 _ rfl rfl (by omega)) fun i2 e2 => spec_bind (uadd _ _ e2 rfl (by omega)) fun i3 e3 => ?_
        refine spec_bind (At.slice l (by rw [t.1]; omega)) fun a ea => spec_bind (At.arr a (show _ < 16 by omega)) fun x ex => ?_
        have ex : x.val = ω (w * ρ.val + j.val) (4 * k.val + c.val) := by rw [ex, ea, e1, e3]; exact t.2 _ at' _ (by omega)
        refine spec_bind (prime_of hp x) fun y ey => spec_bind (prime_centre hp y (word_lt ey)) fun z ez => ?_
        rw [ey, Int.emod_bmod, ex] at ez
        have hz := half_prime (ω (w * ρ.val + j.val) (4 * k.val + c.val)) g
        rw [← ez, abs_le] at hz
        refine spec_bind (I64.mul_spec (by rw [eg]; split_ifs <;> scalar_tac) (by rw [eg]; split_ifs <;> scalar_tac)) fun f ef => ?_
        refine spec_bind (umul _ _ hl rfl (by omega)) fun i6 e6 => spec_bind (uadd _ _ e6 et (by omega)) fun i7 e7 => ?_
        refine spec_bind (uadd _ _ e7 rfl (by omega)) fun i8 e8 => ?_
        rw [add_assoc] at e8
        refine spec_bind (At.vec_cell u (by omega)) ?_
        rintro ⟨_, back⟩ ⟨-, eb⟩
        have good : f.val = F i8.val := by rw [e8, ← hF, turns_at _ top, turn_goes _ hj, ef, eg, ez]
        refine spec.ret ⟨_, rfl, ⟨by rw [eb]; simp, fun q hq => ?_⟩, ?_⟩
        · rw [eb, At.get_set]
          split_ifs with s
          exacts [s.1 ▸ good, hq]
        · rw [eb, ← e8, At.get_set, if_pos ⟨rfl, by omega⟩, good]
      · simp only [adjoints_loop0_loop0_loop0_loop0.body, e, bind_tc_ok]; rfl
      · rintro _ ⟨u, rfl, h⟩; exact spec.ret ⟨_, rfl, h⟩
    · simp only [adjoints_loop0_loop0_loop0.body, e, bind_tc_ok]; rfl
    · rintro _ ⟨u, rfl, h⟩; exact spec.ret ⟨_, rfl, h⟩
  · simp only [adjoints_loop0_loop0.body, e, bind_tc_ok]; rfl
  · rintro _ ⟨u, rfl, ku, h⟩
    refine ⟨ku.1.trans hv, fun q hq => ?_⟩
    have pos : 0 < 128 * w * n := by omega
    obtain ⟨ρ, hρ, j, hj, e⟩ := goes_onto hw (Nat.mod_lt q pos)
    have := h ρ hρ j hj (q / (128 * w * n)) (Nat.div_lt_of_lt_mul (by omega))
    rwa [e, Nat.div_add_mod] at this
omit X in
/-- The factors of the four links for each prime, on three auxiliary primes. -/
def Factors (l : List ring.evals.Evals) (i w n : ℕ) (φ : ℕ → ℕ → ℤ) : Prop := l.length = count (modOf (4 * i)) ∧
  ∀ g < count (modOf (4 * i)), EvalsAre l[g]! 7 w 3 0 (4 * (128 * w * n))
    (turns w (128 * w * n) fun c t => Int.bmod (φ c t) (prime (first (modOf (4 * i)) + g)))
theorem adjoints_spec {i deg : Usize} (hi : i.val < 3) {w n} (hw : 0 < w) (hn : 0 < n) (hd : deg.val = 128 * w)
    (most : 128 * w * n ≤ 16384) {l : Slice Weights} {ω} (t : Tab l.val (128 * w * n) ω) {φ : ℕ → ℕ → ℤ}
    (same : ∀ g < count (modOf (4 * i)), ∀ c < 4, ∀ t < 128 * w * n, ω t (4 * g + c) ≡ φ c t [ZMOD prime (first (modOf (4 * i)) + g)]) :
    adjoints i deg l ⦃ r => Factors r.val i w n φ ⦄ := by
  have le := end_le (modOf (4 * i))
  simp only [adjoints, link_modulus hi, bind_tc_ok, base_val]
  step as ⟨width, ew⟩
  have ew : width.val = w := by omega
  refine spec_bind (count_spec _) fun m em => ?_
  refine index_loop _ (fun j (o : alloc.vec.Vec _) => o.val.length = j ∧ ∀ g < j, EvalsAre o.val[g]! 7 w 3 0 (4 * (128 * w * n))
    (turns w (128 * w * n) fun c t => Int.bmod (φ c t) (prime (first (modOf (4 * i)) + g)))) _ _ m _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro g it it' o hg e ⟨h1, h2⟩
    have len : (Slice.len l).val = 128 * w * n := by simpa using t.1
    simp only [adjoints_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, each_four]
    refine spec_bind primes_spec fun a ha => spec_bind (first_spec _) fun f ef => ?_
    refine spec_bind (uadd _ _ ef rfl (by omega)) fun i1 e1 => spec_bind (At.arr a (show _ < 4 by omega)) fun p ep => ?_
    have hp : PrimeIs p (prime (first (modOf (4 * i)) + g)) := by rw [ep, e1]; exact ha _ (by omega)
    refine spec_bind (umul 4 _ rfl len (by omega)) fun i2 e2 => spec_bind (alloc.vec.from_elem_spec _ _ i2 rfl) fun v hv => ?_
    refine spec_bind (Usize.div_spec _ (by omega)) fun i3 e3 => ?_
    rw [len, ew, show 128 * w * n = w * (128 * n) by ring, Nat.mul_div_cancel_left _ hw] at e3
    refine spec_bind (factors_spec hp hw hd len ew (k := g) (by omega) e3 most t (by rw [hv.1]; simp [e2])) fun r hr => ?_
    have hr' : Ints r.deref.val (4 * (128 * w * n))
        (turns w (128 * w * n) fun c t => Int.bmod (φ c t) (prime (first (modOf (4 * i)) + g))) := by
      refine ⟨by simpa using hr.1, fun q hq => (show (r.deref.val[q]!).val = _ by simpa using hr.2 q hq).trans ?_⟩
      have pos : 0 < 128 * w * n := by positivity
      obtain ⟨ρ, hρ, j, hj, e⟩ := goes_onto hw (Nat.mod_lt q pos)
      simp only [turns, ← e, turn_goes _ hj]
      rw [bmod_same (same g (em ▸ hg) _ (Nat.div_lt_of_lt_mul (by omega)) _ (by nlinarith))]
    refine spec_bind (evals_of_parts hw deg hd LIFT_BITS (by unfold LIFT_BITS; decide) _ hr'
      ⟨(dvd_mul_right _ n).mul_left 4, by positivity, by omega⟩ fun q _ =>
        (turns_le (fun _ _ => half_prime _ _) q).trans_lt (by norm_num)) fun x hx => ?_
    rw [show primesFor LIFT_BITS.val = 3 by unfold LIFT_BITS; rfl] at hx
    refine spec_bind (alloc.vec.Vec.push_spec o x (by have := usize_big; omega)) fun o' eo => spec.ret ⟨_, rfl, by simp [eo, h1], fun j hj => ?_⟩
    by_cases z : j = g.val
    · rw [eo, z, ← h1]; simpa [h1] using hx
    · rw [eo, getElem!_pos _ j (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos]; exact h2 j (by omega)
  · intro it it' o e w
    simp only [adjoints_loop0.body, e, bind_tc_ok]
    rw [em] at w; exact spec.ret ⟨_, rfl, w⟩
end Refine.MoulinBlock.Engine.Link
