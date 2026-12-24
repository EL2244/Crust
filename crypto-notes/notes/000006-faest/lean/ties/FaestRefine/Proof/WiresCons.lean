import FaestRefine.Proof.WiresNew
/-! quicksilver.rs: Wires::constraints -/
namespace FaestRefine.Wires
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Enc TfCore faest tf_core quicksilver
attribute [-step] Array.index_usize_spec Array.index_mut_usize_spec alloc.vec.Vec.index_usize_spec
variable {Δ : K}

theorem map_eq_tab {X Y : Type} [Inhabited X] {l : List X} {f : X → Y} {g : Nat → Y} {n : Nat} (h : l.map f = tab n g) :
    l.length = n ∧ ∀ i < n, f l[i]! = g i := by
  have hl : l.length = n := by simpa using congrArg List.length h
  exact ⟨hl, fun i hi => by simpa [tab, hi, hl] using congrArg (·[i]?) h⟩

@[scoped step] theorem join_spec (a b : K × K) : quicksilver.join a b ⦃ r => r = join a b ⦄ := by
  obtain ⟨p, f⟩ := a; obtain ⟨q, g⟩ := b
  unfold quicksilver.join; step*; simp [*, join, GF.add_zero]

@[scoped step] theorem linear_sbox_spec (x : Arr 8#usize) (ζ : Arr 9#usize) :
    linear_sbox x ζ ⦃ r => r = linear (x.val[·]!) (ζ.val[·]!) ⦄ := by
  unfold linear_sbox; step*; subst_vars
  exact congrArg Prod.snd ‹_›

theorem mix_elements_spec {s : Arr 16#usize} {f} (h : ∀ i < 16, s.val[i]! = f i) :
    mix_elements s ⦃ r => ∀ i < 16, r.val[i]! = mixElem f i ⦄ := by
  unfold mix_elements mix_elements_loop
  refine fill_all _ (fun i v => v = mixElem f i) _ ?_ ?_
  · intro i it it' y hi e _ _
    simp only [mix_elements_loop.body, e]; step*
    rw [mixElem, ← i1_post, ← i2_post, ← i3_post, ← h _ hi, ← h _ i1_post1, ← h _ i2_post1, ← h _ i3_post1]
    subst_vars; rfl
  · intro it it' a e; simp [mix_elements_loop.body, e]

theorem zeta_spec {b : Arr 8#usize} (hb : ∀ i < 8, b.val[i]! = alpha8 128 ^ i) (z : Arr 9#usize) :
    Wires.constraints_loop1 ⟨0#usize, 9#usize⟩ b z ⦃ r => ∀ i < 9, r.val[i]! = zeta Δ i ⦄ := by
  unfold Wires.constraints_loop1
  refine fill_all _ (fun i v => v = zeta Δ i) _ ?_ ?_
  · intro i it it' y hi e _ _
    simp only [Wires.constraints_loop1.body, e]; step*
    have : ∀ i < 9, byte ([0x05, 0x09, 0xf9, 0x25, 0xf4, 0x01, 0xb5, 0x8f, 0x63].getD i 0) = ⟨ZETA.val[i]!.bv⟩ := by
      unfold ZETA; decide
    have h := congrArg (vz g).byteCombine a_post
    rw [up, cbyte_U, byteCombine_U, byteCombine_U, Prod.mk.injEq] at h
    rw [zeta, this _ hi, lift8_eq, ← i1_post, a1_post, g1_post, dot_comb hb, ← g_post]
    exact congrArg (fun v => ControlFlow.cont (it', y.set i v)) h.1
  · intro it it' a e; simp [Wires.constraints_loop1.body, e]

theorem inversion_values_spec (v : alloc.vec.Vec (Arr 4#usize)) (hv : v.val.length ≤ 40) {p : Arr 8#usize}
    (hp : ∀ i < 8, p.val[i]! = Δ ^ i) (out : alloc.vec.Vec K) (ho : out.val.length = 1) :
    Wires.constraints_loop0 ⟨0#usize, v.len⟩ v Δ p out ⦃ r =>
      r.val = out.val ++ recorded Δ v.val ∧ r.val.length ≤ 81 ⦄ := by
  unfold Wires.constraints_loop0
  refine index_loop _ (fun n r => r.val = out.val ++ recorded Δ (v.val.take n) ∧ r.val.length = 1 + 2 * n) _ _ _ _
    (by simp) (by simp [recorded, ho]) ?_ ?_
  · rintro i it it' r hi e ⟨h, hl⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [Wires.constraints_loop0.body, e]; step*
    refine ⟨_, rfl, ?_, by simp [out2_post, out1_post, hl]; omega⟩
    rw [List.take_succ_eq_append_getElem hi, ← getElem!_pos, ← a_post, out2_post, out1_post, h, g2_post, g4_post, g_post,
      g3_post, g1_post, hp 5 (by omega)]
    simp [recorded, invVals, x_post, x_squared_post, y_post, y_squared_post, GF.add_zero]
  · rintro it it' r e ⟨h, hl⟩
    simp only [Wires.constraints_loop0.body, e]; step*
    exact ⟨_, rfl, by simpa using h, by scalar_tac⟩

theorem pair_values_spec {W : Wires} {S R M} (h : Holds Δ W 80 S R M) {p : Arr 8#usize} (hp : ∀ i < 8, p.val[i]! = Δ ^ i)
    {ζ : Arr 9#usize} (hζ : ∀ i < 9, ζ.val[i]! = zeta Δ i) (r : Usize) (hr : r.val < 5) (z : K)
    (out : alloc.vec.Vec K) (ho : out.val.length ≤ 200) {it it'} (e : nextOf it = ok (some r, it')) :
    Wires.constraints_loop2.body z W.forward W.round_keys W.backward p ζ (zeta Δ 8 * Δ ^ 7) it out ⦃ x => ∃ o, x = .cont (it', o) ∧
      o.val = out.val ++ (pairCons Δ (S r.val) (R r.val) (M r.val)).map (·.1) ∧ o.val.length = out.val.length + 16 ⦄ := by
  obtain ⟨l1, h1⟩ := map_eq_tab h.fw; obtain ⟨l2, h2⟩ := map_eq_tab h.rk; obtain ⟨l3, h3⟩ := map_eq_tab h.bw
  have q : ∀ i < 16, (16 * r.val + i) / 16 = r.val ∧ (16 * r.val + i) % 16 = i ∧ 16 * r.val + i < 80 := by omega
  rw [pairCons_val Δ (c := fun i j => W.forward.val[16 * r.val + i]!.val[j]!)
    (y := fun i j => W.backward.val[16 * r.val + i]!.val[j]!) (r := fun i => W.round_keys.val[16 * r.val + i]!.val[0]!)
    (fun i hi => by simpa only [q i hi, up] using (h1 _ (q i hi).2.2).symm)
    (fun i hi => by simpa only [q i hi] using (h2 _ (q i hi).2.2).symm)
    (fun i hi => by simpa only [q i hi, up] using (h3 _ (q i hi).2.2).symm)]
  simp only [Wires.constraints_loop2.body, e, Wires.constraints_loop2_loop0, Wires.constraints_loop2_loop1]
  have := fill_all (fun x => Wires.constraints_loop2_loop0.body W.forward ζ (zeta Δ 8 * Δ ^ 7) r x.1 x.2)
    (fun t v => v = linear (W.forward.val[16 * r.val + 5 * t % 16]!.val[·]!) (zeta Δ) + zeta Δ 8 * Δ ^ 7)
    (Array.repeat 16#usize z) ?_ ?_
  · step with this as ⟨s, hs⟩
    step with mix_elements_spec hs as ⟨m, hm⟩
    generalize mixElem _ = μ at hm
    generalize hF : (fun i => _ + μ i + _ * Δ ^ 6) = F
    have := index_loop (fun x => Wires.constraints_loop2_loop1.body W.round_keys W.backward p r m x.1 x.2)
      (fun n o => o.val = out.val ++ tab n F) (fun o => o.val = out.val ++ tab 16 F) 0#usize 16#usize out (by simp)
      (by simp [tab]) ?_ ?_
    · step with this as ⟨o, h⟩
      exact ⟨o, rfl, h, by simp [h]⟩
    · intro i it it' o hi e ho
      have : o.val.length = out.val.length + i.val := by simp [ho]
      simp only [Wires.constraints_loop2_loop1.body, e]; step*
      rw [tab_succ, ← List.append_assoc, ← ho, ← hF]
      simp only [← hm _ hi, ← hp 6 (by omega)]
      subst_vars
      exact ⟨_, rfl, by rw [out1_post, i2_post, i3_post, i1_post]⟩
    · intro it it' o e ho
      simp [Wires.constraints_loop2_loop1.body, e, ho]
  · intro i it it' y hi e _ _
    simp only [Wires.constraints_loop2_loop0.body, e]; step*
    simp (disch := omega) only [*, linear]
  · intro it it' a e; simp [Wires.constraints_loop2_loop0.body, e]

theorem constraints_spec {W : Wires} {S R M} (h : Holds Δ W 80 S R M) (hv : W.key_inversions.val.length ≤ 40) :
    W.constraints Δ ⦃ o => o.val = W.low_key_bits.val[0]! * W.low_key_bits.val[1]! * Δ ^ 5 :: recorded Δ W.key_inversions.val ++
      (tab 5 fun r => pairCons Δ (S r) (R r) (M r)).flatten.map (·.1) ⦄ := by
  have l1 := (map_eq_tab h.fw).1
  unfold Wires.constraints Wires.constraints_loop2
  step as ⟨p, hp⟩; step*
  · simp [alloc.vec.Vec.with_capacity]; scalar_tac
  step with inversion_values_spec _ hv hp out1 (by simp [*, alloc.vec.Vec.with_capacity]) as ⟨o, ho, hl⟩
  step; step as ⟨b, hb⟩; step
  step with zeta_spec (Δ := Δ) (by simpa only [*] using hb) as ⟨ζ, hζ⟩
  step; step; step as ⟨c, hc⟩; step as ⟨n, hn⟩
  have hn : n.val = 5 := by scalar_tac
  obtain rfl : c = zeta Δ 8 * Δ ^ 7 := by simp (disch := omega) only [*]
  refine index_loop _ (fun k r => r.val = o.val ++ (tab k fun r => pairCons Δ (S r) (R r) (M r)).flatten.map (·.1) ∧
    r.val.length ≤ 81 + 16 * k) _ _ _ _ (by simp) (by simp [tab, hl]) ?_ ?_
  · rintro i it it' r hi e ⟨hr, hl⟩
    refine spec_mono (pair_values_spec h hp hζ i (by omega) _ r (by omega) e) ?_
    rintro _ ⟨r', rfl, h1, h2⟩
    exact ⟨_, rfl, by simp [h1, hr, tab_succ], by omega⟩
  · rintro it it' r e ⟨hr, -⟩
    simp only [Wires.constraints_loop2.body, e]; step*
    exact ⟨_, rfl, by rw [hr, ho, out1_post, hn, g4_post, g2_post, g_post, g1_post, g3_post, hp 5 (by omega)]; rfl⟩

end FaestRefine.Wires
