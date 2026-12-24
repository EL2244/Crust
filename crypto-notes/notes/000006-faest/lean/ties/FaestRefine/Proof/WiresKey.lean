import FaestRefine.Proof.WiresOps
/-! quicksilver.rs: the round keys, the plaintext and the ciphertext -/
namespace FaestRefine.Wires
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Enc TfCore faest tf_core quicksilver
attribute [-step] Array.index_usize_spec Array.index_mut_usize_spec alloc.vec.Vec.index_usize_spec
variable {Δ : K} {s : Slice K}

/-- The values of the constraints on recorded inversions. -/
def recorded (Δ : K) (l : List (Arr 4#usize)) : List K := l.flatMap fun a => invVals Δ a.val[0]! a.val[1]! a.val[2]! a.val[3]!
/-- The output of inversion `i` in round `j` of the key schedule. -/
def keyOut (Δ : K) (w : Nat → B) (j i : Nat) : B :=
  let z := vz Δ
  let t := z.addByte (w (16 + (4 * j + i))) (keyByte Δ w (16 * j + i))
  z.inverseAffine (if i = 0 then Faest.Byte.zipWith z.A.addc t (.ofFn fun b => .ofBool ((rcon j).val.getLsbD b)) else t)
/-- What is recorded of inversion number `t`. -/
def keyEntry (Δ : K) (w : Nat → B) (t : Nat) : List K :=
  let x := (vz Δ).conjugates (keyByte Δ w (16 * (t / 4) + (12 + (t % 4 + 1) % 4)))
  let y := (vz Δ).conjugates (keyOut Δ w (t / 4) (t % 4))
  [x.b0.1, x.b1.1, y.b0.1, y.b1.1]
/-- `W'` is `W` with `n` inversions, on which the constraints take the values `c`. -/
def Inverted (Δ : K) (w : Nat → B) (W W' : Wires) (n : Nat) (c : List K) : Prop :=
  ∃ v, W' = { W with key_inversions := v } ∧ v.val.length = n ∧ recorded Δ v.val = c ∧
    v.val.map (·.val) = tab n (keyEntry Δ w)

theorem next_key_spec (hs : 448 ≤ s.length) (r : Usize) (hr : r.val < 10) {p : State}
    (hp : St p fun i => keyByte Δ (wit s) (16 * r.val + i)) :
    Wires.expand_key_loop0_loop0 ⟨0#usize, 16#usize⟩ s r p p ⦃ c => St c fun i => keyByte Δ (wit s) (16 * (r.val + 1) + i) ⦄ := by
  unfold Wires.expand_key_loop0_loop0
  refine fill_all _ (fun i v => up v = keyByte Δ (wit s) (16 * (r.val + 1) + i)) _ ?_ ?_
  · intro i it it' y hi e h _
    simp only [Wires.expand_key_loop0_loop0.body, e]
    have hi : i.val < 16 := hi
    step*; split <;> step*
    · refine ⟨a, ?_, by simp only [*]⟩
      rw [keyByte, if_neg (by omega), if_pos (by scalar_tac), a_post]; congr 1; scalar_tac
    · refine ⟨a, ?_, by simp only [*]⟩
      rw [keyByte, if_neg (by omega), if_neg (by scalar_tac), a_post Δ]
      subst_vars
      rw [hp _ hi, h _ (by omega)]
      dsimp only; congr 2 <;> omega
  · intro it it' a e; simp [Wires.expand_key_loop0_loop0.body, e]

theorem inversions_spec {b} (hb : Bases b) {w : Nat → B} (r : Usize) (hr : r.val < 10) {p c : State}
    (hp : St p fun i => keyByte Δ w (16 * r.val + i)) (hc : St c fun i => keyByte Δ w (16 * (r.val + 1) + i))
    {W₀ W : Wires} (h : Inverted Δ w W₀ W (4 * r.val) (keyVals Δ w r.val)) :
    Wires.expand_key_loop0_loop1 ⟨0#usize, 4#usize⟩ W b Δ r p c ⦃ W' =>
      Inverted Δ w W₀ W' (4 * (r.val + 1)) (keyVals Δ w (r.val + 1)) ⦄ := by
  unfold Wires.expand_key_loop0_loop1
  refine index_loop _ (fun k W' => Inverted Δ w W₀ W' (4 * r.val + k)
    (keyVals Δ w r.val ++ (tab k fun i => (keyCons Δ w r.val i).map (lifted Δ)).flatten)) _ _ _ _ (by simp)
    (by simpa [tab] using h) ?_ ?_
  · rintro i it it' _ hi e ⟨v, rfl, hl, hv, hw⟩
    have hi : i.val < 4 := hi
    have : (if i = 0#usize then do let a ← aes.RCON; a.index_usize r else ok 0#u8)
        ⦃ x => ⟨x.bv⟩ = if i.val = 0 then rcon r.val else 0 ⦄ := by
      simp only [aes.RCON]; step*
      · simp only [*, Array.from_val, List.getElem!_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, getD_tab 10 _ _ hr]
        rfl
      · rw [if_neg (by scalar_tac)]; rfl
    simp only [Wires.expand_key_loop0_loop1.body, e]
    step with this as ⟨x, hx⟩; step*
    refine ⟨_, rfl, _, rfl, by simp [*]; omega, ?_⟩
    have e1 : up a = keyByte Δ w (16 * r.val + (12 + (i.val + 1) % 4)) := by
      rw [a_post, hp _ (by omega), i4_post, i3_post, i2_post]
    have e2 : up a3 = (vz Δ).addByte (w (16 + (4 * r.val + i.val))) (keyByte Δ w (16 * r.val + i.val)) := by
      rw [a3_post Δ, a1_post, a2_post, hp _ (by omega), hc _ (by omega)]
      dsimp only
      rw [keyByte, if_neg (by omega), if_pos (by omega)]; congr 2; omega
    have e3 : keyCons Δ w r.val i.val = invCons Δ (up a) (up a5) := by
      rw [keyCons, ← e1, ← e2, a5_post, a4_post Δ, rcon_post, hx]
      split <;> simp only [up, addc_U, add_zero_U]
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      have e4 : keyOut Δ w r.val i.val = up a5 := by
        rw [keyOut, ← e2, a5_post, a4_post Δ, rcon_post, hx]
        split <;> simp only [up, addc_U, add_zero_U]
      rw [← Nat.add_assoc, tab_succ, ← hw, keyEntry, show (4 * r.val + i.val) / 4 = r.val by omega,
        show (4 * r.val + i.val) % 4 = i.val by omega, ← e1, e4, up, up, conjugates_U, conjugates_U, v_post]
      simp only [U, Faest.Byte.ofFn, ← x_post 0 (by omega), ← x_post 1 (by omega), ← y_post 0 (by omega), ← y_post 1 (by omega)]
      simp [g_post, g1_post, g2_post, g3_post]
    rw [tab_succ, List.flatten_concat, ← List.append_assoc, ← hv, e3, up, up, invCons_U, v_post,
      ← x_post 0 (by omega), ← x_post 1 (by omega), ← y_post 0 (by omega), ← y_post 1 (by omega)]
    simp [recorded, g_post, g1_post, g2_post, g3_post]
  · intro it it' W e h
    simpa [Wires.expand_key_loop0_loop1.body, e, keyVals, tab_succ r.val, Nat.mul_succ] using h

theorem expand_key_spec (hs : 448 ≤ s.length) {b} (hb : Bases b) (W : Wires) (hW : W.key_inversions.val = []) :
    W.expand_key b s Δ ⦃ k W' => (∀ j < 11, St k.val[j]! fun i => keyByte Δ (wit s) (16 * j + i)) ∧
      Inverted Δ (wit s) W W' 40 (keyVals Δ (wit s) 10) ⦄ := by
  unfold Wires.expand_key Wires.expand_key_loop0; step as ⟨a, ha⟩
  refine index_loop _ (fun n (W', k) => (∀ j ≤ n, St k.val[j]! fun i => keyByte Δ (wit s) (16 * j + i)) ∧
    Inverted Δ (wit s) W W' (4 * n) (keyVals Δ (wit s) n)) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨fun j hj i hi => ?_, _, rfl, by simp [hW], by rw [hW]; rfl, by rw [hW]; rfl⟩
    obtain rfl : j = 0 := by simpa using hj
    exact (ha i hi).trans (by dsimp only; rw [keyByte, if_pos (by omega)])
  · rintro r it it' ⟨W', k⟩ hr e ⟨hk, h⟩
    simp only [Wires.expand_key_loop0.body, e]
    step as ⟨p, hp⟩; subst hp
    step with next_key_spec hs r hr (hk _ le_rfl) as ⟨c, hc⟩
    step with inversions_spec hb r hr (hk _ le_rfl) hc h as ⟨W'', h'⟩; step*
    refine ⟨_, rfl, fun j hj => ?_, h'⟩
    rw [a_post, get_set _ _ _ _ (by scalar_tac)]
    split
    · simp only [*]
    · exact hk j (by omega)
  · rintro it it' ⟨W', k⟩ e ⟨hk, h⟩
    simp only [Wires.expand_key_loop0.body, e]; step*

theorem encryption_spec {k : keys.PublicKey} {x y : BitVec 128} (hx : Enc k.x.val x) (hy : Enc k.y.val y)
    (hs : 448 ≤ s.length) {b} (hb : Bases b) (W : Wires) (hW : W.key_inversions.val = []) {em : Bool}
    (hem : k.scheme.params.even_mansour = em) :
    W.encryption k b s Δ ⦃ r W' => (∀ j < 11, St r.1.val[j]! fun i => keys Δ em (wit s) (bytesOf x) (16 * j + i)) ∧
      St r.2.1 (input Δ em (wit s) (bytesOf x)) ∧ St r.2.2 (output Δ em (wit s) (bytesOf y)) ∧
      Inverted Δ (wit s) W W' (if em then 0 else 40) (if em then [] else keyVals Δ (wit s) 10) ⦄ := by
  unfold Wires.encryption
  step with constant_state_spec hy as ⟨o, ho⟩
  rw [hem]; cases em
  · simp only [Bool.false_eq_true, if_false]
    step with expand_key_spec hs hb W hW as ⟨r, W', hr, h⟩
    step with constant_state_spec hx as ⟨i, hi⟩
    exact ⟨hr, hi, ho, h⟩
  · simp only [if_true]
    step as ⟨i, hi⟩
    simp only [Nat.zero_add] at hi
    step with public_round_keys_spec hx as ⟨r, hr⟩
    step with add_states_spec (Δ := Δ) hi ho as ⟨o', ho'⟩
    exact ⟨hr, hi, ho', _, rfl, by simp [hW], by rw [hW]; rfl, by rw [hW]; rfl⟩

end FaestRefine.Wires
