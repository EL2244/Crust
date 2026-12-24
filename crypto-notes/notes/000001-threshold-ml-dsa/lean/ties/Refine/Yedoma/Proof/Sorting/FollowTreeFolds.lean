import Refine.Yedoma.Proof.Sorting.FollowTreeUp
import Refine.Yedoma.Proof.Sorting.FollowSlot
/-! # The code follows the folds and the bits of a place -/
namespace Refine.Yedoma.Proof.Sorting
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
variable {C σ W S : Type} {I : gates.Gates C W S} {G : Gates σ W S} {R : C → σ → Prop}

theorem runs_spec (i : core.marker.Copy W) (w : W) (outer m k len : Usize) (hk : k.val < m.val) (ho : outer.val * m.val ≤ 2 ^ 16)
    (h : outer.val * m.val * len.val < 2 ^ 24) :
    sort.runs i w outer m k len ⦃ r => runs r.val = (List.range outer.val).map fun o => (w, (o * m.val + k.val) * len.val, len.val) ⦄ := by
  have := usize_big
  unfold sort.runs sort.runs_loop
  refine index_loop _ (fun j x => runs x.val = (List.range j).map fun o => (w, (o * m.val + k.val) * len.val, len.val)) _ 0#usize _ _
    (by simp) (by simp [runs]) ?_ ?_
  · intro o it it' x ho' e hx
    have hl : x.val.length = o.val := by simpa [runs_length] using congrArg List.length hx
    have e1 : (o.val + 1) * m.val ≤ outer.val * m.val := Nat.mul_le_mul_right _ ho'
    rw [Nat.add_mul] at e1
    have e2 : (o.val * m.val + k.val) * len.val ≤ outer.val * m.val * len.val := Nat.mul_le_mul_right _ (by omega)
    have e3 : outer.val ≤ outer.val * m.val := Nat.le_mul_of_pos_right _ (by omega)
    simp only [sort.runs_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨d, hd⟩
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by rw [hy, runs_append, hx]; simp [runs, List.range_succ, hd, hb, ha]⟩
  · intro it it' x e hx
    simp only [sort.runs_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hx⟩

theorem filter_mapM {α β : Type} (p : α → Bool) (g : α → Does σ β) (l : List α) (a : List β) :
    (a ++ ·) <$> (l.filter p).mapM g = l.foldlM (fun x c => if p c then (fun b => x ++ [b]) <$> g c else pure x) a := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih => by_cases h : p c <;> simp [h, List.mapM_cons, List.foldlM_cons, ← ih]

theorem fold_spec (hT : Tracks I G R) {c : C} {s t : σ} (hR : R c s) (w : W) (outer m mask : Usize) {O M K : ℕ} {r : W}
    (eo : outer.val = O) (em : m.val = M) (ek : mask.val = K) (ho : 1 ≤ O ∧ O ≤ 192) (hm : 1 ≤ M ∧ M ≤ 6)
    (run : G.fold w O M K s = some (r, t)) : sort.fold I c w outer m mask ⦃ x c' => x = r ∧ R c' t ⦄ := by
  subst eo em ek
  simp only [Gates.fold, run_bind] at run
  obtain ⟨n, t0, r0, l, t1, r1, a, t2, r2, r3⟩ := run
  obtain ⟨n', r0', e0⟩ := Option.map_eq_some_iff.1 r0
  cases e0
  have := usize_big
  have hl := mapM_length r1
  have hl' : l.length ≤ m.val := hl ▸ (List.length_filter_le ..).trans (by simp)
  have r1' := run_map.2 ⟨_, _, r1, (rfl : (([] : List (Member W)) ++ l, t1) = _)⟩
  rw [filter_mapM] at r1'
  have hom : outer.val * m.val ≤ 192 * 6 := Nat.mul_le_mul ho.2 hm.2
  have hpos : 0 < outer.val * m.val := Nat.mul_pos ho.1 hm.1
  unfold sort.fold sort.fold_loop
  step with hT.count c s w hR _ r0' as ⟨i, hi, hn⟩
  simp only [lanes] at hn
  step as ⟨i1, hi1⟩
  step as ⟨len, hlen⟩
  have elen : n / (outer.val * m.val) = len.val := by rw [hlen, hi, hi1]
  have hfit : outer.val * m.val * len.val ≤ n := elen ▸ Nat.mul_div_le ..
  rw [elen] at r1' r3
  refine spec_bind (range_follows _ _ (fun k x y t => x.2.val = y ∧ y.length ≤ k ∧ R x.1 t) (fun x => x.2.val = l ∧ R x.1 t1) m _ rfl r1'
    ⟨rfl, le_rfl, hR⟩ ?_ ?_) ?_
  · rintro k it it' ⟨c, out⟩ y t z u hk e ⟨rfl, hlen', hR⟩ run
    simp only [sort.fold_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    have ej : j = mask ↔ k.val &&& mask.val = mask.val := by
      rw [← UScalar.val_and, ← hj]; exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
    split
    · next h =>
      rw [if_pos (by simpa using ej.1 h)] at run
      simp only [run_map] at run
      obtain ⟨_, _, ⟨v, u', run, e1⟩, e2⟩ := run
      cases e1; cases e2
      step with runs_spec I.coremarkerCopyInst w outer m k len hk (by omega) (by omega) as ⟨q, hq⟩
      step with concat_f hT hR run (l := alloc.vec.Vec.deref q) (by rw [deref_val, hq]) as ⟨x, c', ex, hR'⟩
      step as ⟨o, ho'⟩
      exact ⟨_, rfl, by simp [ho', ex], by simpa using hlen', hR'⟩
    · next h =>
      rw [if_neg (by simpa using fun h' => h (ej.2 h'))] at run
      cases run
      exact spec_ok _ |>.2 ⟨_, rfl, rfl, by omega, hR⟩
  · rintro it it' ⟨c, out⟩ e ⟨h1, -, h3⟩
    simp only [sort.fold_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa using h1, h3⟩
  · rintro ⟨c1, out⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    step with xor_f hT h2 r2 (l := alloc.vec.Vec.deref out) (by simpa using h1) (by omega) as ⟨x, c2, ex, h3⟩
    have : outer.val * len.val ≤ outer.val * m.val * len.val := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hm.1)
    step as ⟨i2, hi2⟩
    exact wire_f hT h3 r3 ex hi2

theorem fold_from_spec (hT : Tracks I G R) {c : C} {s t : σ} (hR : R c s) (sh : profile.Shape) (hs : Fine (.of sh)) (w : W) (i : Usize)
    {n : ℕ} {r : W} (hi : i.val = n) (run : (List.range' n ((Shape.of sh).levels - n)).foldlM
      (fun w k => G.fold w (Shape.of sh).slots (Shape.of sh).fans[k]! 0) w s = some (r, t)) :
    sort.fold_from I c sh w i ⦃ x c' => x = r ∧ R c' t ⦄ := by
  have hlev : sh.levels.val ≤ 4 := hs.levels
  have hsl : 1 ≤ sh.slots.val ∧ sh.slots.val ≤ 32 := hs.slots
  unfold sort.fold_from sort.fold_from_loop
  refine fold_follows _ _ (fun _ x y t => x.2 = y ∧ R x.1 t) _ i sh.levels _ (as_range _ _ hi rfl run) ⟨rfl, hR⟩ ?_ ?_
  · rintro k it it' ⟨c, x⟩ y t z u - hk e ⟨rfl, hR⟩ run
    simp only [sort.fold_from_loop.body, e, bind_tc_ok]
    step as ⟨m, hm⟩
    have em : m.val = (Shape.of sh).fans[k.val]! := by rw [hm]; exact (nats_get (by simp; omega)).symm
    step with fold_spec hT hR x sh.slots m 0#usize rfl em rfl ⟨hsl.1, hsl.2.trans (by norm_num)⟩ (hs.fans _ hk.le) run as ⟨v, c', ev, hR'⟩
    exact ⟨_, rfl, ev, hR'⟩
  · rintro it it' ⟨c, x⟩ e hJ
    simp only [sort.fold_from_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hJ⟩

/-- A loop on a range of u32 from 0 that follows mapM over the numbers of its turns. -/
theorem map_follows32 {τ α β ρ : Type} (body : Stretch .U32 × ρ → Result (ControlFlow (Stretch .U32 × ρ) β)) (g : ℕ → Does τ α)
    (J : ρ → List α → τ → Prop) (post : β → Prop) (b : U32) (x : ρ) {n : ℕ} {m : List α} {t t' : τ} (hn : b.val = n)
    (run : (List.range n).mapM g t = some (m, t')) (h0 : J x [] t)
    (hs : ∀ (i : U32) it it' x y t z u, i.val < n → core.iter.range.IteratorRange.next core.iter.range.StepU32 it = ok (some i, it') →
      y.length = i.val → J x y t → g i.val t = some (z, u) → body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ J x' (y ++ [z]) u ⦄)
    (hd : ∀ it it' x, core.iter.range.IteratorRange.next core.iter.range.StepU32 it = ok (none, it') → J x m t' →
      body (it, x) ⦃ r => ∃ z, r = done z ∧ post z ⦄) : loop body (⟨0#u32, b⟩, x) ⦃ post ⦄ := by
  subst hn
  rw [mapM_as_fold] at run
  refine span_loop steps32 body (fun k x => ∃ y u, y.length = k ∧ J x y u ∧
    ((List.range b.val).drop k).foldlM (fun x c => (fun b => x ++ [b]) <$> g c) y u = some (m, t')) post 0#u32 b x ⟨[], t, rfl, h0, run⟩ ?_ ?_
  · rintro i it it' x - hi e ⟨y, u, hl, hJ, rest⟩
    rw [List.drop_eq_getElem_cons (by simpa using hi), List.getElem_range] at rest
    obtain ⟨_, u', e', rest⟩ := run_foldlM_cons.1 rest
    obtain ⟨z, _, e', e''⟩ := run_map.1 e'
    cases e''
    refine spec_mono (hs i it it' x y u z u' hi e hl hJ e') ?_
    rintro _ ⟨x', rfl, hJ'⟩
    exact .inl ⟨x', rfl, _, u', by simp [hl], hJ', rest⟩
  · rintro it it' x e ⟨y, u, -, hJ, rest⟩
    rw [List.drop_of_length_le (by simp)] at rest
    cases rest
    exact hd it it' x e hJ

theorem shl_one (b : U32) (h : b.val ≤ 3) : (1#usize <<< b : Result Usize) ⦃ r => r.val = 2 ^ b.val ⦄ := by
  have := usize_big
  have : b.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
  step as ⟨r, hr⟩
  have : 2 ^ b.val ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) h
  rw [hr, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
  have : Usize.size = Usize.max + 1 := by simp [Usize.size, Usize.max]
  omega

theorem level_bits_spec (hT : Tracks I G R) {c : C} {s t : σ} (hR : R c s) (sh : profile.Shape) (hs : Fine (.of sh)) (w : W) (i : Usize)
    (out : alloc.vec.Vec W) (hi : i.val < sh.levels.val) (ho : out.val.length < 2 ^ 16) {r : List W}
    (run : G.levelBits (.of sh) w i.val s = some (r, t)) :
    sort.level_bits I c sh w i out ⦃ c' x => x.val = out.val ++ r ∧ r.length ≤ 2 ∧ R c' t ⦄ := by
  have := usize_big
  have hlev : sh.levels.val ≤ 4 := hs.levels
  have hsl : 1 ≤ sh.slots.val ∧ sh.slots.val ≤ 32 := hs.slots
  have hf := hs.fans i.val hi.le
  have hlog : (Shape.of sh).fans[i.val]!.log2 ≤ 2 := Nat.lt_succ_iff.1 ((Nat.log2_lt (by omega)).2 (by omega))
  have hr : r.length ≤ 2 := by have := mapM_length run; simp only [List.length_range] at this; omega
  unfold sort.level_bits sort.level_bits_loop
  step as ⟨m, hm⟩
  have em : m.val = (Shape.of sh).fans[i.val]! := by rw [hm]; exact (nats_get (by simp; omega)).symm
  step as ⟨n, hn⟩
  refine map_follows32 _ _ (fun x y t => x.2.val = out.val ++ y ∧ R x.1 t) _ n _ (by rw [hn, em]) run ⟨by simp, hR⟩ ?_ ?_
  · rintro b it it' ⟨c, x⟩ y t z u hb e hl ⟨hx, hR⟩ run
    obtain ⟨v, t1, r1, r2⟩ := run_bind.1 run
    have lx : x.val.length = out.val.length + b.val := by simpa [hl] using congrArg List.length hx
    simp only [sort.level_bits_loop.body, e, bind_tc_ok]
    step as ⟨m', hm'⟩
    step with shl_one b (by omega) as ⟨k, hk⟩
    step with fold_spec hT hR w sh.slots m' k rfl (by rw [hm', ← hm, em]) hk ⟨hsl.1, hsl.2.trans (by norm_num)⟩ hf r1 as ⟨v', c1, ev, h1⟩
    subst ev
    step as ⟨i8, hi8⟩
    step with fold_from_spec hT h1 sh hs v' i8 hi8 r2 as ⟨q, c2, eq', h2⟩
    step as ⟨o, ho'⟩
    exact ⟨_, rfl, by simp [ho', hx, eq'], h2⟩
  · rintro it it' ⟨c, x⟩ e ⟨h1, h2⟩
    simp only [sort.level_bits_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1, hr, h2⟩

theorem block_bits_spec (hT : Tracks I G R) {c : C} {s t : σ} (hR : R c s) (sh : profile.Shape) (hs : Fine (.of sh)) (chosen : W)
    {r : List W} (run : G.blockBits (.of sh) chosen s = some (r, t)) :
    sort.block_bits I c sh chosen ⦃ x c' => x.val = r ∧ r.length ≤ 11 ∧ R c' t ⦄ := by
  simp only [Gates.blockBits, run_bind, run_pure] at run
  obtain ⟨rest, t1, r1, ⟨out, rest', roots⟩, t2, r2, last, t3, r3, e⟩ := run
  cases e
  have := usize_big
  have hlev : sh.levels.val ≤ 4 := hs.levels
  have hsl : 1 ≤ sh.slots.val ∧ sh.slots.val ≤ 32 := hs.slots
  have hsl' : 1 ≤ (Shape.of sh).slots ∧ (Shape.of sh).slots ≤ 192 := ⟨hsl.1, hsl.2.trans (by norm_num)⟩
  unfold sort.block_bits sort.block_bits_loop0 sort.block_bits_loop1
  step as ⟨wide, hwide⟩
  have ew : wide.val = (Shape.of sh).wide := by rw [hwide]; exact (nats_get (i := sh.levels.val) (by simp; omega)).symm
  have hw : 1 ≤ (Shape.of sh).wide ∧ (Shape.of sh).wide ≤ 6 := hs.fans _ le_rfl
  have hsw : 1 ≤ sh.slots.val * wide.val ∧ sh.slots.val * wide.val ≤ 32 * 6 :=
    ⟨Nat.mul_pos hsl.1 (ew ▸ hw.1), Nat.mul_le_mul hsl.2 (ew ▸ hw.2)⟩
  step with fold_spec hT hR chosen sh.slots wide 0#usize rfl ew rfl hsl' hw r1 as ⟨x1, c1, e1, h1⟩
  subst e1
  refine spec_bind (range_follows _ _ (fun k x y t => x.2.1.val = y.1 ∧ x.2.2 = y.2 ∧ y.1.length ≤ 2 * k ∧ R x.1 t)
    (fun x => x.2.1.val = out ∧ x.2.2 = roots ∧ out.length ≤ 8 ∧ R x.1 t2) sh.levels _ rfl r2 ⟨rfl, rfl, le_rfl, h1⟩ ?_ ?_) ?_
  · rintro i it it' ⟨c, o, p, q⟩ ⟨y1, y2, y3⟩ t z u hi e ⟨rfl, e2, hlen, hR⟩ run
    cases e2
    have hi : i.val < sh.levels.val := hi
    have hlen : o.val.length ≤ 2 * i.val := hlen
    obtain ⟨bits, u1, s1, run⟩ := run_bind.1 run
    obtain ⟨p', u2, s2, q', u3, s3, e3⟩ : ∃ p' u2, (if i.val + 1 < (Shape.of sh).levels then
        G.fold p (Shape.of sh).slots (Shape.of sh).fans[i.val]! 0 else pure p) u1 = some (p', u2) ∧ ∃ q' u3,
        G.fold q ((Shape.of sh).slots * (Shape.of sh).wide) (Shape.of sh).fans[i.val]! 0 u2 = some (q', u3) ∧
          some ((o.val ++ bits, p', q'), u3) = some (z, u) := by
      by_cases h : i.val + 1 < (Shape.of sh).levels <;> simpa only [h, if_true, if_false, run_bind, run_pure] using run
    cases e3
    have hf := hs.fans i.val hi.le
    simp only [sort.block_bits_loop0.body, e, bind_tc_ok]
    step with level_bits_spec hT hR sh hs p i o hi (by omega) s1 as ⟨c1, o1, a1, a2, h1⟩
    step as ⟨i4, hi4⟩
    have em (m : Usize) (hm : m = sh.fans.val[i.val]'(by simp; omega)) : m.val = (Shape.of sh).fans[i.val]! := by
      rw [hm]; exact (nats_get (by simp; omega)).symm
    refine spec_bind (Pₘ := fun x => x.2 = p' ∧ R x.1 u2) ?_ ?_
    · split
      · next h =>
        rw [if_pos (show i.val + 1 < (Shape.of sh).levels by show _ < sh.levels.val; scalar_tac)] at s2
        step as ⟨m, hm⟩
        step with fold_spec hT h1 p sh.slots m 0#usize rfl (em m hm) rfl hsl' hf s2 as ⟨v, c2, ev, h2⟩
        exact ⟨ev, h2⟩
      · next h =>
        rw [if_neg (show ¬ i.val + 1 < (Shape.of sh).levels by show ¬ _ < sh.levels.val; scalar_tac)] at s2
        cases s2
        exact spec_ok _ |>.2 ⟨rfl, h1⟩
    · rintro ⟨c2, v⟩ ⟨rfl, h2⟩
      step as ⟨i5, hi5⟩
      step as ⟨m, hm⟩
      step with fold_spec hT h2 q i5 m 0#usize (by rw [hi5, ew]; rfl) (em m hm) rfl (by rw [← ew]; exact hsw) hf s3 as ⟨v', c3, ev, h3⟩
      exact ⟨_, rfl, a1, by rw [ev], by simp; omega, h3⟩
  · rintro it it' ⟨c, o, p, q⟩ e ⟨h1, h2, h3, h4⟩
    simp only [sort.block_bits_loop0.body, e, bind_tc_ok]
    cases h2
    exact ⟨_, rfl, h1, rfl, by have : (Shape.of sh).levels ≤ 4 := hlev; dsimp only at h3; omega, h4⟩
  · rintro ⟨c2, o, q⟩ ⟨rfl, rfl, ho, h2⟩
    dsimp only at ho h2 r3
    have hcases : ∀ x, 1 ≤ x → x ≤ 6 → (if x ≤ 1 then 1 else 2 ^ ((x - 1).log2 + 1)) ≤ 8 ∧ (if x ≤ 1 then 1 else 2 ^ ((x - 1).log2 + 1)) ≠ 0 ∧
        Nat.log2 (if x ≤ 1 then 1 else 2 ^ ((x - 1).log2 + 1)) = Nat.clog 2 x ∧ Nat.clog 2 x ≤ 3 := by
      intro x h1 h2; interval_cases x <;> simp <;> decide
    obtain ⟨k1, k2, k3, k4⟩ := hcases wide.val (ew ▸ hw.1) (ew ▸ hw.2)
    step as ⟨i, hi⟩
    step as ⟨n, hn⟩
    have hlast : last.length ≤ 3 := by have := mapM_length r3; rw [List.length_range, ← ew] at this; omega
    refine map_follows32 _ _ (fun x y t => x.2.val = o.val ++ y ∧ R x.1 t) _ n _ (by rw [hn, hi, k3, ew]) r3 ⟨by simp, h2⟩ ?_ ?_
    · rintro b it it' ⟨c, x⟩ y t z u hb e hl ⟨hx, hR⟩ run
      rw [← ew] at hb
      have lx : x.val.length = o.val.length + b.val := by simpa [hl] using congrArg List.length hx
      simp only [sort.block_bits_loop1.body, e, bind_tc_ok]
      step with shl_one b (by omega) as ⟨k, hk⟩
      step with fold_spec hT hR q sh.slots wide k rfl ew hk hsl' hw run as ⟨v, c1, ev, h1⟩
      step as ⟨p, hp⟩
      exact ⟨_, rfl, by simp [hp, hx, ev], h1⟩
    · rintro it it' ⟨c, x⟩ e ⟨h1, h2⟩
      simp only [sort.block_bits_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, h1, by simp; omega, h2⟩

theorem place_bits_spec (hT : Tracks I G R) {c : C} {s t : σ} (hR : R c s) (sh : profile.Shape) (hs : Fine (.of sh)) (each : Usize)
    (one : Slice (Member W)) (chosen : W) (hl : one.val.length = 8) {r : List W}
    (run : G.placeBits (.of sh) each.val one.val chosen s = some (r, t)) :
    sort.place_bits I c sh each one chosen ⦃ x c' => x.val = r ∧ R c' t ⦄ := by
  simp only [Gates.placeBits, run_bind, run_pure] at run
  obtain ⟨low, t1, r1, high, t2, r2, e⟩ := run
  cases e
  have := usize_big
  have hlow : low.length = 3 := by simpa using mapM_length r1
  unfold sort.place_bits sort.place_bits_loop
  refine spec_bind (map_follows _ _ _ (fun x y t => x.2.val = y ∧ R x.1 t) (fun x => x.2.val = low ∧ R x.1 t1) 3#usize _ (by simp) r1
    ⟨rfl, hR⟩ ?_ ?_) ?_
  · rintro b it it' ⟨c, x⟩ y t z u hb e hlen ⟨rfl, hR⟩ run
    have hb' : b.val < 3 := by simpa using hb
    have hlen : x.val.length = b.val := hlen
    rw [List.getElem_range] at run
    obtain ⟨a, u1, s1, s2⟩ := run_bind.1 run
    simp only [sort.place_bits_loop.body, e, bind_tc_ok]
    step with with_bit_f I.coremarkerCopyInst one b hl hb' as ⟨v, hv⟩
    step with xor_f hT hR s1 (l := alloc.vec.Vec.deref v) (by rw [deref_val, hv]) (by simp) as ⟨a', c1, ea, h1⟩
    step with wire_f hT h1 s2 ea (n := each) rfl as ⟨w, c2, ew, h2⟩
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by simp [ho, ew], h2⟩
  · rintro it it' ⟨c, x⟩ e hJ
    simp only [sort.place_bits_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hJ⟩
  · rintro ⟨c1, o⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    step with block_bits_spec hT h2 sh hs chosen r2 as ⟨v, c2, ev, lv, h3⟩
    step with extend_spec' _ hT.copy o (alloc.vec.Vec.deref v) (by simp [h1, ev]; omega) as ⟨p, hp⟩
    exact ⟨by simp [hp, h1, ev], h3⟩
end Refine.Yedoma.Proof.Sorting
