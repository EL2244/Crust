import FaestRefine.Proof.WiresKey
/-! quicksilver.rs: Wires::new -/
namespace FaestRefine.Wires
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Enc TfCore faest tf_core quicksilver
attribute [-step] Array.index_usize_spec Array.index_mut_usize_spec alloc.vec.Vec.index_usize_spec
variable {Δ : K} {s : Slice K}

/-- The first `n` entries of the three lists of `W`, from the states `S`, the round keys `R` and the middle states `M`. -/
structure Holds (Δ : K) (W : Wires) (n : Nat) (S R M : Nat → Nat → B) : Prop where
  fw : W.forward.val.map up = tab n fun j => (vz Δ).conjugates (S (j / 16) (j % 16))
  rk : W.round_keys.val.map (fun a => (a.val[0]!, 1)) = tab n fun j => (vz Δ).byteCombine (R (j / 16) (j % 16))
  bw : W.backward.val.map up = tab n fun j => (vz Δ).conjugates ((vz Δ).inverseAffine (M (j / 16) (13 * (j % 16) % 16)))
/-- The rounds leave these two fields alone. -/
def Same (W W' : Wires) : Prop := W'.low_key_bits = W.low_key_bits ∧ W'.key_inversions = W.key_inversions

theorem up_conjugates (Δ : K) {a c : Arr 8#usize} (h : ∀ j < 8, c.val[j]! = comb (root j) (a.val[·]!)) :
    up c = (vz Δ).conjugates (up a) := by rw [up, up, conjugates_U]; exact U_congr h

theorem pair_spec {b} (hb : Bases b) {k : Std.Array State 11#usize} {st sh : State} (r : Usize) (hr : r.val < 5)
    {S R M} {f g} (hst : St st f) (hg : St k.val[2 * r.val]! g) (hS : ∀ i, S r.val i = (vz Δ).addByte (f i) (g i))
    (hR : St k.val[2 * r.val + 1]! (R r.val)) (hM : St sh (M r.val)) {W₀ W : Wires} (h₀ : Same W₀ W)
    (h : Holds Δ W (16 * r.val) S R M) :
    Wires.new_loop0_loop0 ⟨0#usize, 16#usize⟩ Δ W b k st r sh ⦃ W' => Same W₀ W' ∧ Holds Δ W' (16 * (r.val + 1)) S R M ⦄ := by
  unfold Wires.new_loop0_loop0
  refine index_loop _ (fun n W' => Same W₀ W' ∧ Holds Δ W' (16 * r.val + n) S R M) _ _ _ _ (by simp) ⟨h₀, h⟩ ?_ ?_
  · rintro i it it' W hi e ⟨h₀, h1, h2, h3⟩
    have hi : i.val < 16 := hi
    have l1 := congrArg List.length h1; have l2 := congrArg List.length h2; have l3 := congrArg List.length h3
    simp only [List.length_map, length_tab] at l1 l2 l3
    simp only [Wires.new_loop0_loop0.body, e]; step*
    have q1 : (16 * r.val + i.val) / 16 = r.val := by omega
    have q2 : (16 * r.val + i.val) % 16 = i.val := by omega
    refine ⟨_, rfl, h₀, ?_, ?_, ?_⟩ <;>
      simp only [← Nat.add_assoc, tab_succ, v_post, v1_post, v2_post, List.map_append, h1, h2, h3, q1, q2, List.map_singleton]
    · rw [up_conjugates Δ a4_post, a3_post Δ, hS, ← hst _ hi, ← hg _ hi]; simp only [*]
    · rw [a7_post 0 (by omega), ← hR _ hi, up, byteCombine_U]; simp only [*]
    · rw [up_conjugates Δ a10_post, a9_post, ← hM _ (by omega)]; simp only [*]
  · intro it it' W e h
    simpa [Wires.new_loop0_loop0.body, e, Nat.mul_succ] using h

theorem rounds_spec {b} (hb : Bases b) {k : Std.Array State 11#usize} {inp out : State} {fi fo fk : Nat → B}
    (hk : ∀ j < 11, St k.val[j]! fun i => fk (16 * j + i)) (hi : St inp fi) (ho : St out fo) (a : Usize)
    (ha : 8 * (a.val + 64) ≤ s.length) {W : Wires} {w} (hw : w = fun i => wit s (a.val + i)) {S R}
    (hS : S = state Δ fi fo w fk) (hR : R = fun r i => fk (16 * (2 * r + 1) + i)) (h : Holds Δ W 0 S R (mid Δ fo w fk)) :
    Wires.new_loop0 ⟨0#usize, 5#usize⟩ s Δ W b k out a inp ⦃ W' => Same W W' ∧ Holds Δ W' 80 S R (mid Δ fo w fk) ⦄ := by
  unfold Wires.new_loop0
  refine index_loop _ (fun r (W', st) => St st (entry Δ fi fo w fk r) ∧ Same W W' ∧ Holds Δ W' (16 * r) S R (mid Δ fo w fk))
    _ _ _ _ (by simp) ⟨hi, ⟨rfl, rfl⟩, h⟩ ?_ ?_
  · rintro r it it' ⟨W', st⟩ hr e ⟨hst, h₀, h⟩
    have hr : r.val < 5 := hr
    have : (if r < 4#usize then do let i ← 16#usize * r; let i1 ← a + i; read_state s i1
        else do let x ← k.index_usize 10#usize; add_states out x) ⦃ sh => St sh (mid Δ fo w fk r.val) ⦄ := by
      unfold mid
      split
      · step*; simp only [show r.val < 4 by scalar_tac, if_true, hw, ← Nat.add_assoc]; simpa only [*] using sh_post
      · step as ⟨x, hx⟩; simp only [show ¬r.val < 4 by scalar_tac, if_false]
        exact add_states_spec ho (hx ▸ hk 10 (by omega))
    simp only [Wires.new_loop0.body, e]
    step with this as ⟨sh, hsh⟩
    step with pair_spec hb r hr hst (hk _ (by omega)) (fun _ => by rw [hS]; rfl) (hR ▸ hk _ (by omega)) hsh h₀ h as ⟨W'', h1, h2⟩
    step with mix_bits_spec (Δ := Δ) hsh as ⟨st', hst'⟩
    exact ⟨_, rfl, hst', h1, h2⟩
  · rintro it it' ⟨W', st⟩ e ⟨-, h⟩
    simpa [Wires.new_loop0.body, e] using h

theorem new_spec {k : keys.PublicKey} {x y : BitVec 128} (hx : Enc k.x.val x) (hy : Enc k.y.val y) {em : Bool}
    (hem : k.scheme.params.even_mansour = em) {n : Nat} (hs : s.length = 8 * (n + 64)) :
    Wires.new k s Δ ⦃ W =>
      let out := output Δ em (wit s) (bytesOf y); let key := keys Δ em (wit s) (bytesOf x); let w i := wit s (n + i)
      W.low_key_bits.val = [s.val[0]!, s.val[1]!] ∧ W.key_inversions.val.length ≤ 40 ∧
      recorded Δ W.key_inversions.val = (if em then [] else keyVals Δ (wit s) 10) ∧
      Holds Δ W 80 (state Δ (input Δ em (wit s) (bytesOf x)) out w key) (fun r i => key (16 * (2 * r + 1) + i))
        (mid Δ out w key) ∧
      W.key_inversions.val.map (·.val) = tab (if em then 0 else 40) (keyEntry Δ (wit s)) ⦄ := by
  have : 1 < s.val.length := by scalar_tac
  unfold Wires.new
  step as ⟨g, hg⟩; step as ⟨g', hg'⟩; step as ⟨b, hb⟩
  step with encryption_spec (s := s) hx hy (by omega) hb (hem := hem) as ⟨key, inp, out, W, hk, hi, ho, hW⟩
  · rfl
  obtain ⟨v, hW, hl, hv, he⟩ := hW
  step; step as ⟨a, ha⟩
  obtain rfl : n = a.val := by scalar_tac
  step with rounds_spec (Δ := Δ) (s := s) (W := W) hb hk hi ho a hs.ge rfl rfl rfl
    (by rw [hW]; exact ⟨rfl, rfl, rfl⟩) as ⟨W', h₀, h⟩
  obtain ⟨h1, h2⟩ := h₀
  exact ⟨by rw [h1, hW, getElem!_pos s.val 0 (by omega), getElem!_pos s.val 1 (by omega), ← hg, ← hg']; rfl,
    by rw [h2, hW, hl]; split <;> omega, by rw [h2, hW, hv], h, by rw [h2, hW, he]⟩

end FaestRefine.Wires
