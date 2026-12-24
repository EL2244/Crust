import Refine.Ogive.Proof.Circuit.Steps
/-! # Random wires, prefixes and the adder -/
noncomputable section
namespace Refine.Ogive.Circ
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
open Program
variable {x : circuit.Program} {c : Program}

theorem ran_bind {α β γ : Type} {code : Result (α × circuit.Program)} {m : Make β} {K : ℕ} {P : α → β → Program → Prop}
    (h : code ⦃ Ran m c K P ⦄) {f : α × circuit.Program → Result γ} {post : γ → Prop}
    (k : ∀ a x' b c', m c = (b, c') → IsBuilt x' c' → c.Grows c' K → P a b c' → f (a, x') ⦃ post ⦄) : (code >>= f) ⦃ post ⦄ :=
  spec_bind h fun ⟨a, x'⟩ ⟨b, c', e, h1, h2, h3⟩ => k a x' b c' e h1 h2 h3
theorem uadd (a b : Usize) (h : a.val + b.val < 2 ^ 31) : (a + b) ⦃ r => r.val = a.val + b.val ⦄ := by
  have := usize_big; step as ⟨r, e⟩; exact e
theorem usub (a b : Usize) (h : b.val ≤ a.val) : (a - b) ⦃ r => r.val = a.val - b.val ⦄ := by step as ⟨r, e⟩; exact e
theorem umul (a b : Usize) (h : a.val * b.val < 2 ^ 31) : (a * b) ⦃ r => r.val = a.val * b.val ⦄ := by
  have := usize_big; step as ⟨r, e⟩; exact e
theorem udiv (a b : Usize) (h : b.val ≠ 0) : (a / b) ⦃ r => r.val = a.val / b.val ⦄ := by step as ⟨r, e⟩; exact e
theorem urem (a b : Usize) (h : b.val ≠ 0) : (a % b) ⦃ r => r.val = a.val % b.val ⦄ := by step as ⟨r, e⟩; exact e
theorem ushr (a b : Usize) (h : b.val < 32) : (a >>> b) ⦃ r => r.val = a.val / 2 ^ b.val ⦄ := by
  have : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  step as ⟨r, e⟩; rw [e, Nat.shiftRight_eq_div_pow]
theorem upow (b : Usize) (h : b.val < 31) : (1#usize <<< b) ⦃ r => r.val = 2 ^ b.val ⦄ := by
  have : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  have := usize_big
  have : 2 ^ b.val < 2 ^ 31 := Nat.pow_lt_pow_right (by decide) h
  step as ⟨r, e⟩
  rw [e, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (by scalar_tac)
/-- A loop of the code beside each. -/
theorem each_loop {σ τ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (f : ℕ → Make τ) (c₀ : Program)
    (I : ℕ → σ → List τ → Program → Prop) (post : β → Prop) (b : Usize) {n : ℕ} (eb : b.val = n) (s : σ) (h0 : I 0 s [] c₀)
    (hs : ∀ (i : Usize) it it' s t c, i.val < n → nextOf it = ok (some i, it') → I i.val s t c →
      body (it, s) ⦃ r => ∃ s' y c', r = cont (it', s') ∧ f i.val c = (y, c') ∧ I (i.val + 1) s' (t ++ [y]) c' ⦄)
    (hd : ∀ it it' s t c, nextOf it = ok (none, it') → Make.each 0 n f c₀ = (t, c) → I n s t c →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) : loop body (⟨0#usize, b⟩, s) ⦃ post ⦄ := by
  subst eb
  refine make_loop body (fun l j => do pure (l ++ [← f j])) [] c₀ I post _ _ s (Nat.zero_le _) h0 ?_ hd
  intro i it it' s t c _ hi e h
  refine spec_mono (hs i it it' s t c hi e h) ?_
  rintro _ ⟨s', y, c', rfl, e2, k⟩
  exact ⟨s', _, c', rfl, by rw [Make.bind_eq e2]; rfl, k⟩
theorem sum2 (h : IsBuilt x c) (hs : c.ops.length < 2048) (i j : Usize) {a b : ℕ} (ea : i.val = a) (eb : j.val = b)
    (ha : a < c.ops.length) (hb : b < c.ops.length) :
    circuit.Program.sum x (Array.make 2#usize [i, j]).to_slice ⦃ Ran (Make.sum [a, b]) c 1 IsWire ⦄ :=
  sum_spec h hs _ (by subst ea eb; rfl) (by simp [Has, ha, hb])
theorem sum3 (h : IsBuilt x c) (hs : c.ops.length < 2048) (i j k : Usize) {a b d : ℕ} (ea : i.val = a) (eb : j.val = b) (ed : k.val = d)
    (ha : a < c.ops.length) (hb : b < c.ops.length) (hd : d < c.ops.length) :
    circuit.Program.sum x (Array.make 3#usize [i, j, k]).to_slice ⦃ Ran (Make.sum [a, b, d]) c 1 IsWire ⦄ :=
  sum_spec h hs _ (by subst ea eb ed; rfl) (by simp [Has, ha, hb, hd])
theorem dot1 (h : IsBuilt x c) (hs : c.ops.length < 2048) (i j : Usize) {a b : ℕ} (ea : i.val = a) (eb : j.val = b)
    (ha : a < c.ops.length) (hb : b < c.ops.length) :
    circuit.Program.dot x (Array.make 1#usize [(Array.make 2#usize [i, j] : Array Usize 2#usize)]).to_slice
      ⦃ Ran (Make.dot [(a, b)]) c 1 fun r b c' => IsWire r b c' ∧ 1 ≤ c'.layers ⦄ :=
  dot_spec h hs _ (by subst ea eb; rfl) (by simp [Has, ha, hb]) (by simp)

/-- The wires lie in layer 0. -/
def Flat (c : Program) (l : List ℕ) : Prop := ∀ y ∈ l, c.layer[y]! = 0
theorem Flat.grow {a b : Program} {K : ℕ} {l : List ℕ} (h : Flat a l) (k : a.Has l) (f : a.Formed) (g : a.Grows b K) : Flat b l :=
  fun y hy => (g.at (by rw [f.layer]; exact k y hy)).trans (h y hy)
theorem randoms_spec (h : IsBuilt x c) (n : Usize) (hs : c.ops.length + n.val ≤ 2048) : circuit.Program.randoms x n
    ⦃ Ran (Make.each 0 n.val fun _ => Make.rand) c n.val fun r b c' => AreWires n.val r b c' ∧ Flat c' b ⦄ := by
  unfold circuit.Program.randoms circuit.Program.randoms_loop
  refine make_loop _ (fun l _ => do pure (l ++ [← Make.rand])) [] c (fun k (s : circuit.Program × alloc.vec.Vec Usize) t c' =>
    IsBuilt s.1 c' ∧ c.Grows c' k ∧ AreWires k s.2 t c' ∧ Flat c' t) _ _ _ _ (by simp)
    ⟨h, .refl c, ⟨rfl, rfl, has_nil _⟩, fun _ h => nomatch h⟩ ?_ ?_
  · rintro i it it' ⟨y, out⟩ t c1 - hi e ⟨h1, g1, ⟨a1, a2, a3⟩, f1⟩
    have := g1.size
    simp only [circuit.Program.randoms_loop.body, e, bind_tc_ok]
    refine ran_bind (random_spec h1 (by omega)) fun w y2 b c2 e2 h2 g2 ⟨⟨w1, w2⟩, w3⟩ => ?_
    refine spec_bind (word_push out a1 w w1 (by omega)) fun o ho => (spec_ok _).2 ⟨(y2, o), t ++ [b], c2, rfl,
      by rw [Make.bind_eq e2]; rfl, h2, g1.trans g2, ⟨ho, by simp [a2], (a3.grow g2).snoc w2⟩, fun z hz => ?_⟩
    rcases List.mem_append.1 hz with k | k
    · exact f1.grow a3 h1.2 g2 z k
    · rw [List.mem_singleton.1 k]; exact w3
  · rintro it it' ⟨y, out⟩ t c1 e e1 ⟨h1, g1, a1, f1⟩
    simp only [circuit.Program.randoms_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, t, c1, e1, h1, g1, a1, f1⟩

theorem prefixes_spec (h : IsBuilt x c) (n : Usize) (h1 : 1 ≤ n.val) (hs : c.ops.length + 2 * n.val ≤ 2048) :
    circuit.Program.prefixes x n ⦃ Ran (Make.prefixes n.val) c (2 * n.val) (AreWires (n.val + 1)) ⦄ := by
  unfold circuit.Program.prefixes circuit.Program.prefixes_loop
  refine ran_bind (random_spec h (by omega)) fun w y0 b c0 e0 h0 g0 ⟨⟨w1, w2⟩, _⟩ => ?_
  simp only [lift, bind_tc_ok]
  refine make_loop _ (fun p j => do let r ← Make.rand; pure (p ++ [← Make.dot [(p[j]!, r)]])) [0, b] c0
    (fun k (s : circuit.Program × alloc.vec.Vec Usize) t c' => IsBuilt s.1 c' ∧ c.Grows c' (2 * k) ∧ AreWires (k + 1) s.2 t c') _ _ _ _ h1
    ⟨h0, g0.mono (by simp), by rw [← w1]; rfl, rfl, by simp [Has]; omega⟩ ?_ ?_
  · rintro i it it' ⟨y, out⟩ t c1 - hi e ⟨h1, g1, a1, a2, a3⟩
    have := g1.size
    simp only [circuit.Program.prefixes_loop.body, e, bind_tc_ok, lift]
    refine ran_bind (random_spec h1 (by omega)) fun w y2 r c2 e2 h2 g2 ⟨⟨r1, r2⟩, _⟩ => ?_
    have := g2.size
    refine spec_bind (word_read out a1 i rfl (by omega)) fun u hu => ?_
    refine ran_bind (dot1 h2 (by omega) u w hu r1 ((a3.grow g2).get (by omega)) r2) fun z y3 d c3 e3 h3 g3 ⟨⟨d1, d2⟩, _⟩ => ?_
    exact spec_bind (word_push out a1 z d1 (by omega)) fun o ho => (spec_ok _).2 ⟨(y3, o), t ++ [d], c3, rfl,
      by rw [Make.bind_eq e2, Make.bind_eq e3]; rfl, h3, (g1.trans (g2.trans g3)).mono (by omega), ho, by simp [a2],
      ((a3.grow g2).grow g3).snoc d2⟩
  · rintro it it' ⟨y, out⟩ t c1 e e1 ⟨h1, g1, a1⟩
    simp only [circuit.Program.prefixes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, t, c1, by unfold Make.prefixes; rw [Make.bind_eq e0]; exact e1, h1, g1, a1⟩

theorem adder_spec (h : IsBuilt x c) (hs : c.ops.length + 40 ≤ 2048) (u v : Slice Usize) {a b : List ℕ} (ea : nats u.val = a)
    (eb : nats v.val = b) (ha : c.Has a) (hb : c.Has b) (hl : 1 ≤ a.length ∧ a.length ≤ 7 ∧ a.length ≤ b.length) (out : Bool) :
    circuit.Program.adder x u v out ⦃ Ran (Make.add a b out) c 40 fun r s c' =>
      AreWires a.length r.1 s.1 c' ∧ IsWire r.2 s.2 c' ∧ 1 ≤ c'.layers ⦄ := by
  have lu : (Slice.len u).val = a.length := by rw [← ea]; simp
  unfold circuit.Program.adder circuit.Program.adder_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (word_slice u ea 0#usize (k := 0) rfl (by omega)) fun i hi => spec_bind (word_slice v eb 0#usize (k := 0) rfl (by omega)) fun j hj => ?_
  refine ran_bind (sum2 h (by omega) i j hi hj (ha.get (by omega)) (hb.get (by omega))) fun s y0 s' c0 e0 h0 g0 ⟨s1, s2⟩ => ?_
  have := g0.size
  refine spec_bind (word_slice u ea 0#usize (k := 0) rfl (by omega)) fun i hi => spec_bind (word_slice v eb 0#usize (k := 0) rfl (by omega)) fun j hj => ?_
  refine ran_bind (dot1 h0 (by omega) i j hi hj ((ha.grow g0).get (by omega)) ((hb.grow g0).get (by omega)))
    fun k y1 k' c1 e1 h1 g1 ⟨k1, k2⟩ => ?_
  refine spec_bind (make_loop _ (fun (p : List ℕ × ℕ) j => do
      let s := p.1 ++ [← Make.sum [a[j]!, b[j]!, p.2]]
      if j < a.length - 1 ∨ out then pure (s, ← Make.sum [← Make.dot [(← Make.sum [a[j]!, p.2], ← Make.sum [b[j]!, p.2])], p.2])
      else pure (s, p.2)) ([s'], k') c1
    (fun k (z : circuit.Program × Bool × alloc.vec.Vec Usize × Usize) t c' => IsBuilt z.1 c' ∧ c.Grows c' (5 * k) ∧ z.2.1 = out ∧
      AreWires k z.2.2.1 t.1 c' ∧ IsWire z.2.2.2 t.2 c' ∧ 1 ≤ c'.layers)
    (fun r => Ran (Make.add a b out) c 40 (fun (r : alloc.vec.Vec Usize × Usize) s c' =>
      AreWires a.length r.1 s.1 c' ∧ IsWire r.2 s.2 c' ∧ 1 ≤ c'.layers) (r.2, r.1)) _ _ _ (by rw [lu]; exact hl.1)
    ⟨h1, (g0.trans g1).mono (by simp), rfl, ⟨by rw [← s1]; rfl, rfl, by have := g1.size; simp [Has]; omega⟩, k1, k2⟩ ?_ ?_)
    fun ⟨_, _, _⟩ h => (spec_ok _).2 h
  · rintro i it it' ⟨y, o, s, k⟩ ⟨t, d⟩ c2 h1i hi e ⟨h2, g2, rfl, ⟨a1, a2, a3⟩, ⟨d1, d2⟩, top⟩
    dsimp only at h2 a1 a2 a3 d1 d2
    rw [lu] at hi
    have := g2.size
    have xa := (ha.grow g2).get hi; have xb := (hb.grow g2).get (i := i.val) (by omega)
    simp only [circuit.Program.adder_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (word_slice u ea i rfl hi) fun p hp => spec_bind (word_slice v eb i rfl (by omega)) fun q hq => ?_
    refine ran_bind (sum3 h2 (by omega) p q k hp hq d1 xa xb d2) fun w y3 w' c3 e3 h3 g3 ⟨w1, w2⟩ => ?_
    have := g3.size
    refine spec_bind (word_push s a1 w w1 (by omega)) fun s2 hs2 => ?_
    step as ⟨m, hm⟩
    have carry (o' : Bool) (ho : o' = o) (hc : i.val < a.length - 1 ∨ o = true) : (do
        let i5 ← Slice.index_usize u i
        let (i6, self2) ← circuit.Program.sum y3 (Array.make 2#usize [i5, k]).to_slice
        let i7 ← Slice.index_usize v i
        let (i8, self3) ← circuit.Program.sum self2 (Array.make 2#usize [i7, k]).to_slice
        let (product, self4) ← circuit.Program.dot self3 (Array.make 1#usize [(Array.make 2#usize [i6, i8] : Array Usize 2#usize)]).to_slice
        let (carry1, self5) ← circuit.Program.sum self4 (Array.make 2#usize [product, k]).to_slice
        ok (cont (it', self5, o', s2, carry1) : ControlFlow (Span × circuit.Program × Bool × alloc.vec.Vec Usize × Usize)
          (circuit.Program × alloc.vec.Vec Usize × Usize))) ⦃ r => ∃ s' t' c', r = cont (it', s') ∧ (do
          let s := t ++ [← Make.sum [a[i.val]!, b[i.val]!, d]]
          if i.val < a.length - 1 ∨ o then pure (s, ← Make.sum [← Make.dot [(← Make.sum [a[i.val]!, d], ← Make.sum [b[i.val]!, d])], d])
          else pure (s, d) : Make _) c2 = (t', c') ∧ IsBuilt s'.1 c' ∧ c.Grows c' (5 * (i.val + 1)) ∧ s'.2.1 = o ∧
          AreWires (i.val + 1) s'.2.2.1 t'.1 c' ∧ IsWire s'.2.2.2 t'.2 c' ∧ 1 ≤ c'.layers ⦄ := by
      refine spec_bind (word_slice u ea i rfl hi) fun p hp => ?_
      refine ran_bind (sum2 h3 (by omega) p k hp d1 (by omega) (by omega)) fun f y4 f' c4 e4 h4 g4 ⟨f1, f2⟩ => ?_
      have := g4.size
      refine spec_bind (word_slice v eb i rfl (by omega)) fun q hq => ?_
      refine ran_bind (sum2 h4 (by omega) q k hq d1 (by omega) (by omega)) fun n y5 n' c5 e5 h5 g5 ⟨n1, n2⟩ => ?_
      have := g5.size
      refine ran_bind (dot1 h5 (by omega) f n f1 n1 (by omega) n2) fun r y6 r' c6 e6 h6 g6 ⟨⟨r1, r2⟩, _⟩ => ?_
      have := g6.size
      refine ran_bind (sum2 h6 (by omega) r k r1 d1 r2 (by omega)) fun z y7 z' c7 e7 h7 g7 ⟨z1, z2⟩ => ?_
      have g := g4.trans (g5.trans (g6.trans g7))
      exact (spec_ok _).2 ⟨(y7, o', s2, z), (t ++ [w'], z'), c7, rfl,
        by rw [Make.bind_eq e3, if_pos hc, Make.bind_eq e4, Make.bind_eq e5, Make.bind_eq e6, Make.bind_eq e7]; rfl,
        h7, (g2.trans (g3.trans g)).mono (by omega), ho, ⟨hs2, by simp [a2], ((a3.grow g3).snoc w2).grow g⟩, ⟨z1, z2⟩,
        top.trans ((g3.trans g).layers)⟩
    split
    · exact carry o rfl (.inl (by scalar_tac))
    · split
      · exact carry true (by simp [*]) (.inr ‹_›)
      · rename_i n1 n2
        exact (spec_ok _).2 ⟨(y3, false, s2, k), (t ++ [w'], d), c3, rfl,
          by rw [Make.bind_eq e3, if_neg (by rintro (j | j); exacts [n1 (by scalar_tac), n2 j])]; rfl,
          h3, (g2.trans g3).mono (by omega), by simp [n2], ⟨hs2, by simp [a2], (a3.grow g3).snoc w2⟩, ⟨d1, by omega⟩,
          top.trans g3.layers⟩
  · rintro it it' ⟨y, o, s, k⟩ t c2 e e2 ⟨h2, g2, -, a1⟩
    simp only [circuit.Program.adder_loop.body, e, bind_tc_ok]
    rw [lu] at e2 g2 a1
    exact (spec_ok _).2 ⟨_, rfl, t, c2, by unfold Make.add; rw [Make.bind_eq e0, Make.bind_eq e1]; exact e2, h2, g2.mono (by omega), a1⟩
end Refine.Ogive.Circ
