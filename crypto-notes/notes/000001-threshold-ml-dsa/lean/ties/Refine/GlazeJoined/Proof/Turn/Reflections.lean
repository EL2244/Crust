import Refine.GlazeJoined.Proof.Turn.Pair
/-! # The vectors of the reflections -/
noncomputable section
namespace Refine.GlazeJoined.Turn
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze Glaze.Rotation
variable {α β γ σ : Type}

/-- A loop whose turns make one try each, and go on to another state once one is kept. -/
theorem retry_phase (body : σ → Result (ControlFlow σ γ)) (t : ℕ → Option (α × ℕ)) (keep : α → Prop) (At : σ → ℕ → Prop) (Next : σ → α × ℕ → Prop)
    (g : α × ℕ → Option β) (post : γ → β → Prop) (s : σ) (i : ℕ) (h0 : At s i)
    (hs : ∀ s j, At s j → Runs (body s) (t j) fun r x => ∃ s', r = cont s' ∧ (keep x.1 → Next s' x) ∧ (¬ keep x.1 → At s' x.2))
    (hn : ∀ s x, retry t keep i = some x → Next s x → Runs (loop body s) (g x) post) : Runs (loop body s) ((retry t keep i).bind g) post := by
  cases e : retry t keep i with
  | none =>
    refine loop_div' body (fun s => ∃ j, At s j ∧ retry t keep j = none) ?_ s ⟨i, h0, e⟩
    rintro s ⟨j, h1, h2⟩
    have := hs s j h1
    rw [retry_eq] at h2
    cases e' : t j with
    | none => rw [e'] at this; exact .inl this
    | some x =>
      rw [e'] at this h2
      rw [Option.bind_some] at h2
      have k : ¬ keep x.1 := fun k => by simp [k] at h2
      rw [if_neg k] at h2
      exact .inr (spec_mono this fun r ⟨s', a, _, h⟩ => ⟨s', a, x.2, h k, h2⟩)
  | some y =>
    have key : ∀ n s i, At s i → tried t n i >>= t = some y → keep y.1 → (∀ m < n, ¬ ∃ x ∈ tried t m i >>= t, keep x.1) →
        ∃ s', Next s' y ∧ loop body s = loop body s' := by
      intro n
      induction n with
      | zero =>
        intro s i h1 h2 k _
        have := hs s i h1
        rw [show t i = some y by simpa [tried] using h2] at this
        obtain ⟨r, er, s', rfl, a, _⟩ := spec_imp_exists this
        exact ⟨s', a k, by rw [loop_turn, er, bind_tc_ok]⟩
      | succ n ih =>
        intro s i h1 h2 k lo
        have := hs s i h1
        cases e' : t i with
        | none => simp [tried_shift, e'] at h2
        | some x =>
          have sh (n : ℕ) : tried t (n + 1) i = tried t n x.2 := by rw [tried_shift, e']; rfl
          rw [e'] at this
          obtain ⟨r, er, s', rfl, _, a⟩ := spec_imp_exists this
          obtain ⟨s'', b, c⟩ := ih s' x.2 (a fun k' => lo 0 (by omega) ⟨x, by simp [tried, e'], k'⟩) (by rwa [sh] at h2) k
            fun m hm => by rw [← sh]; exact lo (m + 1) (by omega)
          exact ⟨s'', b, by rw [loop_turn, er, ← c, bind_tc_ok]⟩
    have k := (retry_mem e).1
    have e' := e
    unfold retry at e'
    split at e'
    · rename_i h
      obtain ⟨s', a, b⟩ := key _ s i h0 e' k fun m hm => Nat.find_min h hm
      rw [b]; exact hn s' y e a
    · cases e'
theorem firstKept_retry (w : ℕ) (keep : Bytes → Option α) (f : Flow) (i : ℕ) : firstKept w keep f i =
    (retry (fun j => some (keep (read f j w), j + w)) (·.isSome) i).bind fun p => p.1.map (·, p.2) := by
  have tr (n : ℕ) : tried (fun j => some (keep (read f j w), j + w)) n i = some (i + w * n) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [tried, ih, Nat.mul_succ, Nat.add_assoc]
  unfold firstKept retry
  simp only [tr, Option.bind_eq_bind, Option.bind_some, Option.mem_def, Option.some.injEq, exists_eq_left']
  split
  · rename_i h
    simp only [Option.bind_some, Nat.mul_succ, Nat.add_assoc]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (Nat.find_spec h)
    simp only [hv, Option.get_some, Option.map_some]
  · rfl

theorem round20 (g : I64) (h : |g.val| ≤ 29 * 2 ^ 47) {β : Type} (k : I64 → Result β) (post : β → Prop)
    (hk : ∀ v : I64, v.val = roundedUp g.val 20 → k v ⦃ post ⦄) :
    (do let i3 ← 1#i64 <<< 19#i32
        let i4 ← g + i3
        let i5 ← i4 >>> 20#i32
        k i5) ⦃ post ⦄ := by
  have := abs_le.1 h
  step as ⟨a, ha⟩
  rw [shl64 (by norm_num)] at ha
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  exact hk c (by rw [hc, shr_eq, hb, ha]; rfl)
theorem fill_runs (w64 : Words64) {f} (m : Usize) (hm : m.val ≤ 257) (k : ℕ) : ∀ (ps : List (ℤ × ℤ)) (d : glaze.draw.Draw) (x : alloc.vec.Vec I64) i,
    Gives d f i → ps.length + k = (m.val + 1) / 2 → ints x.val = flat ps →
    Runs (glaze_joined.rotation.reflections_loop0_loop0 d m x) (draws (pair f) k i) fun r p => Gives r.1 f p.2 ∧ ints r.2.val = flat (ps ++ p.1) := by
  unfold glaze_joined.rotation.reflections_loop0_loop0
  induction k with
  | zero =>
    intro ps d x i g l h
    have len : x.val.length = 2 * ps.length := by rw [← ints_length, h, flat_length]
    rw [loop_turn]
    simp only [glaze_joined.rotation.reflections_loop0_loop0.body]
    rw [if_neg (by scalar_tac)]
    simp only [bind_tc_ok]
    exact Runs.ok ⟨g, by simpa using h⟩
  | succ k ih =>
    intro ps d x i g l h
    have len : x.val.length = 2 * ps.length := by rw [← ints_length, h, flat_length]
    rw [draws_cons, show pair f i = _ from firstKept_retry _ _ f i, Option.bind_assoc]
    refine retry_phase _ _ _ (fun (s : glaze.draw.Draw × alloc.vec.Vec I64) j => Gives s.1 f j ∧ s.2 = x)
      (fun s p => Gives s.1 f p.2 ∧ ∀ y ∈ p.1, ints s.2.val = flat (ps ++ [y])) _ _ _ i ⟨g, rfl⟩ ?_ ?_
    · rintro ⟨d, x⟩ j ⟨g, rfl⟩
      refine Runs.some ?_
      simp only [glaze_joined.rotation.reflections_loop0_loop0.body]
      rw [if_pos (by scalar_tac), (read_take f j).1, (read_take f j).2]
      step with u64_spec d g as ⟨a, d1, ha, g1⟩
      step with u64_spec d1 g1 as ⟨b, d2, hb, g2⟩
      step as ⟨n, hn⟩
      have hn' : n.val = 2 ^ 28 := by rw [hn]; simp [U64.size, U64.numBits]
      rw [← ha, ← hb]
      by_cases c : 2 ^ 28 ≤ a.val
      · rw [if_pos (show a ≥ n by scalar_tac), if_pos c]
        obtain ⟨b1, b2⟩ := box_le b.val c a.hBounds
        step with pair_spec w64 a b c as ⟨p, hp⟩
        rw [← hp] at b1 b2 ⊢
        step with arr_read p 0#usize (by simp) as ⟨u, hu⟩
        refine round20 u (hu ▸ b1) _ _ fun u' hu' => ?_
        step as ⟨v1, e1⟩
        step with arr_read p 1#usize (by simp) as ⟨v, hv⟩
        refine round20 v (hv ▸ b2) _ _ fun v' hv' => ?_
        have : v1.val.length < 1000 := by rw [e1, List.length_append, show (d, x).2.val.length = _ from len]; simp; omega
        step as ⟨v2, e2⟩
        refine ⟨_, rfl, fun _ => ⟨g2, ?_⟩, fun z => (z rfl).elim⟩
        rintro _ ⟨rfl⟩
        rw [flat_snoc, e2, e1, ← h]
        simp [ints, hu', hv', hu, hv]
      · rw [if_neg (show ¬ a ≥ n by scalar_tac), if_neg c]
        exact (spec_ok _).2 ⟨_, rfl, nofun, fun _ => ⟨g2, rfl⟩⟩
    · rintro ⟨d, y⟩ ⟨o, j⟩ e ⟨g, h⟩
      obtain ⟨p, rfl⟩ := Option.isSome_iff_exists.1 (retry_mem e).1
      have := ih (ps ++ [p]) d y j g (by simp; omega) (h p rfl)
      simp only [Option.map_some, Option.bind_some]
      cases e : draws (pair f) k j with
      | none => rw [e] at this; exact this
      | some q => rw [e] at this; exact spec_mono this fun r hr => by simpa using hr

theorem squares_spec (v : alloc.vec.Vec I64) (m : Usize) (hm : m.val = v.val.length) (h : sq (ints v.val) < 2 ^ 100) :
    glaze_joined.rotation.reflections_loop0_loop1 ⟨0#usize, m⟩ 0#u128 v ⦃ r => (r.val : ℤ) = sq (ints v.val) ⦄ := squares_spec' v m hm h

/-- The reflections from number t on. -/
def rest (f : Flow) (t n : ℕ) (p : List (List ℤ × ℤ) × ℕ) : Option (List (List ℤ × ℤ) × ℕ) :=
  (List.range' t n).foldlM (fun (p : List (List ℤ × ℤ) × ℕ) t => (reflection (257 - t) f p.2).map fun x => (p.1 ++ [x.1], x.2)) p
theorem reflections_loop (w64 : Words64) {f} (n : ℕ) : ∀ (l : List (List ℤ × ℤ)) (d : glaze.draw.Draw) (out : alloc.vec.Vec (alloc.vec.Vec I64)) i,
    Gives d f i → l.length + n = 257 → out.val.map (ints ·.val) = l.map (·.1) →
    Runs (glaze_joined.rotation.reflections_loop0 d out) (rest f l.length n (l, i)) fun r p => r.val.map (ints ·.val) = p.1.map (·.1) := by
  have dim := dim_val
  unfold glaze_joined.rotation.reflections_loop0
  induction n with
  | zero =>
    intro l d out i g hl h
    have len : out.val.length = l.length := by simpa using congrArg List.length h
    rw [loop_turn]
    simp only [glaze_joined.rotation.reflections_loop0.body]
    rw [if_neg (by scalar_tac)]
    simp only [bind_tc_ok]
    exact Runs.ok h
  | succ n ih =>
    intro l d out i g hl h
    have len : out.val.length = l.length := by simpa using congrArg List.length h
    rw [rest, List.range'_succ, List.foldlM_cons, reflection_eq, Option.map_map, Option.bind_eq_bind, Option.bind_map]
    refine retry_phase _ _ _ (fun (s : glaze.draw.Draw × alloc.vec.Vec (alloc.vec.Vec I64)) j => Gives s.1 f j ∧ s.2 = out)
      (fun s p => Gives s.1 f p.2 ∧ s.2.val.map (ints ·.val) = l.map (·.1) ++ [lifted p.1]) _ _ _ i ⟨g, rfl⟩ ?_ ?_
    · rintro ⟨d, out⟩ j ⟨g, rfl⟩
      simp only [glaze_joined.rotation.reflections_loop0.body]
      rw [if_pos (by scalar_tac)]
      refine Runs.step ?_
      step as ⟨m, hm⟩
      replace hm : m.val = 257 - l.length := by rw [hm, dim]; simp [len]
      refine Runs.step ?_
      step as ⟨c, hc⟩
      rw [← hm]
      have el := @entries_le m.val f j
      unfold entries at el ⊢
      refine Runs.map (fill_runs w64 m (by omega) _ [] d _ j g (by simp) (by simp [ints, flat])) ?_
      rintro ⟨d1, v1⟩ ⟨ps, j'⟩ e ⟨g1, h1⟩
      obtain ⟨lx, sh⟩ := el (by rw [show draws _ _ _ = _ from e]; rfl)
      rw [List.nil_append] at h1
      dsimp only at g1 h1 lx sh ⊢
      simp only [uncurry_apply_pair]
      step as ⟨x, hx⟩
      have ex : ints x.val = (flat ps).take m.val := by rw [hx, ← h1]; simp [ints, List.map_take]
      change ((flat ps).take m.val).length = _ at lx
      change Short ((flat ps).take m.val) at sh
      show _ ⦃ r => ∃ s', r = cont s' ∧ ((m.val : ℤ) * 2 ^ 56 ≤ 4 * sq ((flat ps).take m.val) → _ ∧ _ = _ ++ [lifted ((flat ps).take m.val)]) ∧
        (¬ (m.val : ℤ) * 2 ^ 56 ≤ 4 * sq ((flat ps).take m.val) → _) ⦄
      rw [← ex] at lx sh ⊢
      have lx' : x.val.length = m.val := by simpa using lx
      obtain ⟨n0, n1⟩ := norm_le sh (by omega)
      obtain ⟨s0, s1⟩ := lifted_le sh (by omega) (by omega)
      have q0 := sq_nonneg' (ints x.val)
      have x0 := ints_at x (i := 0) (by omega)
      have hd := abs_le.1 (head_le (ints x.val))
      step with squares_spec x m lx'.symm (by omega) as ⟨n2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5, _⟩
      have e5' : i5.val = m.val * 2 ^ 56 := by
        rw [e5, e4, Nat.shiftLeft_eq, show U128.size = 2 ^ 128 by simp [U128.size, U128.numBits], UScalar.cast_val_eq]
        show m.val % 2 ^ 128 * _ % _ = _
        omega
      split
      · rename_i big
        step as ⟨i6, e6⟩
        step with isqrt_val i6 as ⟨i7, e7⟩
        step with half_up i7 as ⟨r, er⟩
        have er' : (r.val : ℤ) = norm (ints x.val) := by
          rw [er, e7, e6, Rotation.norm, ← e2, show (4 * (n2.val : ℤ)).toNat = 4 * n2.val by omega]; push_cast; rfl
        step as ⟨nr, en⟩
        have en' : nr.val = norm (ints x.val) := by rw [en, to64 r (by omega), er']
        step as ⟨u, eu⟩
        have eu' : u.val = (ints x.val)[0]! := by rw [x0, eu]
        refine spec_bind (Pₘ := fun s : I64 => s.val = sign (ints x.val) * norm (ints x.val)) ?_ fun s es => ?_
        · rw [sign, ← eu']
          split
          · rw [spec_ok, if_pos (by scalar_tac), one_mul, en']
          · step as ⟨s, es⟩
            rw [if_neg (by scalar_tac), es, en']; ring
        have p : -(233 * 2 ^ 28) ≤ s.val ∧ s.val ≤ 233 * 2 ^ 28 := by rw [es, sign]; split <;> omega
        step as ⟨i10, back, e8, e9⟩
        have e8' : i10.val = (ints x.val)[0]! := by rw [x0, e8]
        step as ⟨i11, e10⟩
        step as ⟨o, eo⟩
        refine ⟨_, rfl, fun _ => ⟨g1, ?_⟩, fun z => (z (by scalar_tac)).elim⟩
        rw [eo, List.map_append, h, lifted, ← es, ← e8', ← e10, e9]; simp [ints, List.map_set]
      · rename_i big
        exact (spec_ok _).2 ⟨_, rfl, fun z => (big (by scalar_tac)).elim, fun _ => ⟨g1, rfl⟩⟩
    · rintro ⟨d, y⟩ ⟨x, j⟩ e ⟨g, h⟩
      have := ih (l ++ [(lifted x, sign x)]) d y j g (by simp; omega) (by simpa using h)
      rw [List.length_append, List.length_singleton] at this
      exact this

theorem reflections_runs (w64 : Words64) (s : Slice U8) (i k : Usize) (hs : s.length = 64) :
    Runs (glaze_joined.rotation.reflections s i k) (expand cshake (bytes s.val) i.val k.val) fun r y => r.val.map (ints ·.val) = y.vectors := by
  have hs' : s.val.length = 64 := hs
  have nm : Named (Rust.toStr "glaze/rotation") "glaze/rotation" := ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
  rw [expand_eq]
  unfold glaze_joined.rotation.reflections
  simp only [lift, bind_tc_ok]
  generalize ha : (core.num.U64.to_le_bytes (UScalar.cast .U64 i)).to_slice = a
  generalize hb : (core.num.U64.to_le_bytes (UScalar.cast .U64 k)).to_slice = b
  have ea : bytes a.val = eight i.val := by rw [← ha, to_slice_val, eight_bytes]
  have eb' : bytes b.val = eight k.val := by rw [← hb, to_slice_val, eight_bytes]
  have la : a.val.length = 8 := by rw [← ha]; simp
  have lb : b.val.length = 8 := by rw [← hb]; simp
  have ps : parts [s, a, b] = [bytes s.val, eight i.val, eight k.val] := by simp [parts, ea, eb']
  refine Runs.step (spec_mono (draw_new_spec nm _ (by simp [hs', la, lb])) fun d g => ?_)
  rw [to_slice_val, show (Array.make 3#usize [s, a, b]).val = [s, a, b] from rfl, ps] at g
  have := reflections_loop w64 257 [] d (alloc.vec.Vec.with_capacity _ glaze.rotation.DIM) 0 g rfl rfl
  change Runs _ (made _ 257) _ at this
  cases e : made (stream cshake "glaze/rotation" [bytes s.val, eight i.val, eight k.val]) 257 <;> rw [e] at this <;> exact this

end Refine.GlazeJoined.Turn
