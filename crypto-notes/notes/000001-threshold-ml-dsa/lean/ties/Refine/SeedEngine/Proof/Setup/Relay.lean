import Refine.SeedEngine.Proof.Setup.Sent
/-! # The set-up: the coordinator -/
noncomputable section
namespace Refine.SeedEngine.Proof.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (Gives Took read)
variable {t : Ground}

theorem map_set {α β : Type} (φ : α → β) {l : List α} {n : ℕ} {G : ℕ → β} (e : l.map φ = (List.range n).map G) (i : ℕ) (a : α) :
    (l.set i a).map φ = (List.range n).map (Function.update G i (φ a)) := by
  rw [List.map_set, e]
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  by_cases c : i = j
  · subst c; simp
  · simp [List.getElem_set_ne c, Function.update_of_ne (Ne.symm c)]
theorem map_at {α β : Type} (φ : α → β) {l : List α} {n : ℕ} {G : ℕ → β} (e : l.map φ = (List.range n).map G) (i : ℕ)
    (h : i < l.length) : φ l[i] = G i := by
  have hn : l.length = n := by simpa using congrArg List.length e
  have := congrArg (·[i]?) e
  simpa [h, hn ▸ h] using this
theorem empties {T : Type} (i : core.clone.Clone T) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneallocvecVec i) (alloc.vec.Vec.new T) n ⦃ r => r.val = List.replicate n.val (alloc.vec.Vec.new T) ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ n (by
    obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := i.clone) (s := (alloc.vec.Vec.new T).slice) nofun)
    simp [alloc.vec.CloneVec.clone, e, ← h])) fun _ h => h.1

theorem scale_spec (W : Words64) {n : ℕ} {f} (p : alloc.vec.Vec Usize) (m : Usize) (hm : m.val = n * n) (T : Table n p f)
    (hf : ∀ j v, f j v ≤ 2 ^ 32) : setup.relayed_loop0 ⟨0#usize, m⟩ p ⦃ r => Table n r fun j v => 32 * f j v ⦄ := by
  have big := big W
  unfold setup.relayed_loop0
  refine index_loop _ (fun k x => Table n x fun j v => if n * j + v < k then 32 * f j v else f j v) _ _ _ _
    (by simp) (by simpa using T) ?_ ?_
  · intro i it it' x hi e I
    have hn : 0 < n := Nat.pos_of_ne_zero fun c => by simp [c] at hm; omega
    have ha : i.val / n < n := Nat.div_lt_of_lt_mul (hm ▸ hi)
    have hb : i.val % n < n := Nat.mod_lt _ hn
    have ei : i.val = n * (i.val / n) + i.val % n := (Nat.div_add_mod _ _).symm
    have li : i.val < x.val.length := by rw [I.1]; omega
    simp only [setup.relayed_loop0.body, e, bind_tc_ok]
    step as ⟨y, back, h1, h2⟩
    have ey := I.at ha hb ei li
    rw [← h1, ← ei, if_neg (lt_irrefl _)] at ey
    have := hf (i.val / n) (i.val % n)
    step as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    rw [h2]
    refine (I.set ha hb i z ei).congr fun j _ v hv => ?_
    split
    · rename_i c
      rw [c.1, c.2, ← ei, if_pos (by omega)]; omega
    · rename_i c
      have : n * j + v ≠ i.val := fun d => c (place_inj hv hb (d.trans ei))
      simp [show n * j + v < i.val + 1 ↔ n * j + v < i.val by omega]
  · intro it it' x e I
    simp only [setup.relayed_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I.congr fun j hj v hv => by simp [hm, place_lt hj hv]⟩

/-- Where the part of j for v starts. -/
def offset (round j : ℕ) (len : ℕ → ℕ) (v : ℕ) : ℕ := if round = 1 then 0 else total v j len
/-- What the reply to v takes from the message m of j. -/
def piece (round j : ℕ) (len : ℕ → ℕ) (m : Bytes) (v : ℕ) : Bytes :=
  if (round = 1 ∨ v ≠ j) ∧ offset round j len v + len v ≤ m.length then (m.drop (offset round j len v)).take (len v) else []
theorem piece_length (round j len m v) : (piece round j len m v).length ≤ len v := by
  unfold piece; split <;> simp

/-- The copy of one part, if the message holds it. -/
theorem copy_spec (W : Words64) (m : Slice (alloc.vec.Vec U8)) (out : alloc.vec.Vec (alloc.vec.Vec U8)) (j v a len : Usize) {n : ℕ} {G}
    (hj : j.val < m.val.length) (hv : v.val < n) (e : owned out.val = (List.range n).map G) (ha : a.val ≤ 2 ^ 50) (hl : len.val ≤ 2 ^ 50)
    (hG : (G v.val).length ≤ 2 ^ 50) {β : Type} (z : β) :
    (do
      let i2 ← a + len
      let v1 ← Slice.index_usize m j
      let v2 ←
        if i2 <= alloc.vec.Vec.len v1 then do
          let (v3, index_mut_back) ← out.index_mut_usize v
          let v4 ← Slice.index_usize m j
          let i4 ← a + len
          let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v4 { start := a, «end» := i4 }
          let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s
          ok (index_mut_back v5)
        else ok out
      ok (v2, z)) ⦃ r => r.2 = z ∧ owned r.1.val = (List.range n).map (Function.update G v.val (G v.val ++
        if a.val + len.val ≤ (m.val[j.val]).val.length then ((bytes (m.val[j.val]).val).drop a.val).take len.val else [])) ⦄ := by
  have big := big W
  have lo : out.val.length = n := by simpa [owned] using congrArg List.length e
  step as ⟨i2, h2⟩
  step as ⟨v1, h1⟩
  refine spec_bind (Pₘ := fun r => owned r.val = (List.range n).map (Function.update G v.val (G v.val ++
    if a.val + len.val ≤ (m.val[j.val]).val.length then ((bytes (m.val[j.val]).val).drop a.val).take len.val else []))) ?_
    fun r h => (spec_ok _).2 ⟨rfl, h⟩
  split
  · rename_i c
    have c : a.val + len.val ≤ (m.val[j.val]).val.length := by simpa [nums, h1, h2] using c
    step as ⟨v3, back, h3, hb⟩
    have e3 : bytes v3.val = G v.val := h3 ▸ map_at _ e _ _
    have l3 : v3.val.length = (G v.val).length := by rw [← e3, bytes_length]
    step as ⟨v4, h4⟩
    step as ⟨i4, h5⟩
    subst h4
    simp only [alloc.vec.Vec.index]
    refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, i4⟩ _ (by simp; omega)
      (by show i4.val ≤ (m.val[j.val]).val.length; omega)) fun s ⟨hs, ls⟩ => ?_
    have hs : s.val = List.slice a.val i4.val (m.val[j.val]).val := hs
    have ls : s.val.length = i4.val - a.val := ls
    step with extend_spec v3 s (by omega) as ⟨v5, h6⟩
    rw [if_pos c, hb]
    have := map_set (fun s : alloc.vec.Vec U8 => bytes s.val) e v.val v5
    rw [h6, bytes_append, e3, hs, List.slice, bytes_take, bytes_drop, h5, Nat.add_sub_cancel_left] at this
    simpa only [owned, alloc.vec.Vec.set_val_eq] using this
  · rename_i c
    have c : ¬ a.val + len.val ≤ (m.val[j.val]).val.length := by simpa [nums, h1, h2] using c
    simp [c, e]

theorem one_spec (W : Words64) (hn : t.n.val ≤ 31) (round j : Usize) (m : Slice (alloc.vec.Vec U8)) (p : alloc.vec.Vec Usize)
    (out : alloc.vec.Vec (alloc.vec.Vec U8)) {f G} (hr : 1 ≤ round.val) (hj : j.val < t.n.val) (hm : j.val < m.val.length)
    (T : Table t.n.val p f) (hf : ∀ j v, f j v ≤ 2 ^ 40) (e : owned out.val = (List.range t.n.val).map G) (hG : ∀ v, (G v).length ≤ 2 ^ 50) :
    setup.relayed_loop1_loop0 t.toTerms ⟨0#usize, t.n⟩ round m p out j 0#usize ⦃ r a => a.val = offset round.val j.val (f j.val) t.n.val ∧
      owned r.val = (List.range t.n.val).map fun v => G v ++ piece round.val j.val (f j.val) (bytes (m.val[j.val]).val) v ⦄ := by
  have big := big W
  have nn : t.n.val * t.n.val ≤ 31 * 31 := Nat.mul_le_mul hn hn
  unfold setup.relayed_loop1_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U8) × Usize) => x.2.val = offset round.val j.val (f j.val) k ∧
    owned x.1.val = (List.range t.n.val).map fun v => G v ++
      if v < k then piece round.val j.val (f j.val) (bytes (m.val[j.val]).val) v else []) _ _ _ _
    (by simp) ⟨by simp [offset], by simpa using e⟩ ?_ ?_
  · rintro v it it' ⟨x, a⟩ hv e ⟨I1, I2⟩
    dsimp only at I1 I2
    have pl := place_lt hj hv
    have ha : a.val ≤ 2 ^ 50 := by
      have := total_le (n := v.val) (j := j.val) (hf j.val)
      have : v.val * 2 ^ 40 ≤ 31 * 2 ^ 40 := Nat.mul_le_mul_right _ (by omega)
      rw [I1, offset]; split <;> omega
    simp only [setup.relayed_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨i, h1⟩
    step as ⟨i1, h2⟩
    have e1 : i1.val = t.n.val * j.val + v.val := by omega
    have l1 : i1.val < p.val.length := by rw [T.1]; omega
    step as ⟨len, h3⟩
    have el : len.val = f j.val v.val := h3 ▸ T.at hj hv e1 l1
    have := hf j.val v.val
    refine spec_bind (Pₘ := fun r => r.2 = it' ∧ owned r.1.val = (List.range t.n.val).map fun w => G w ++
      if w < v.val + 1 then piece round.val j.val (f j.val) (bytes (m.val[j.val]).val) w else []) ?_ ?_
    · have copy (c : round.val = 1 ∨ v.val ≠ j.val) := spec_mono (copy_spec W m x j v a len hm hv I2 ha (by omega)
        (by simpa using hG v.val) it') (P₁ := fun r => r.2 = it' ∧ owned r.1.val = (List.range t.n.val).map fun w => G w ++
          if w < v.val + 1 then piece round.val j.val (f j.val) (bytes (m.val[j.val]).val) w else []) (by
        rintro r ⟨r1, r2⟩
        refine ⟨r1, r2.trans (List.map_congr_left fun w _ => ?_)⟩
        by_cases d : w = v.val
        · subst d; simp [piece, c, I1, el]
        · simp [Function.update_of_ne d, show w < v.val + 1 ↔ w < v.val by omega])
      split
      · rename_i c
        exact copy (.inl (by simp [c]))
      · rename_i c
        split
        · rename_i c'
          exact copy (.inr (by simpa [nums] using c'))
        · rename_i c'
          have c : round.val ≠ 1 := by simpa [nums] using c
          have c' : v.val = j.val := by simpa [nums] using c'
          refine (spec_ok _).2 ⟨rfl, I2.trans (List.map_congr_left fun w _ => ?_)⟩
          by_cases d : w = v.val
          · subst d; simp [piece, c, c']
          · simp [show w < v.val + 1 ↔ w < v.val by omega]
    · rintro ⟨y, it2⟩ ⟨rfl, hy⟩
      dsimp only at hy ⊢
      split
      · rename_i c
        have c : round.val ≠ 1 := by have : 1 < round.val := by simpa [nums] using c
                                     omega
        split
        · rename_i c'
          have c' : v.val ≠ j.val := by simpa [nums] using c'
          step as ⟨a1, h4⟩
          exact ⟨_, rfl, by simp [offset, c, total_succ, c', h4, I1, el], hy⟩
        · rename_i c'
          have c' : v.val = j.val := by simpa [nums] using c'
          exact (spec_ok _).2 ⟨_, rfl, by rw [I1, offset, offset, total_succ, if_pos c']; rfl, hy⟩
      · rename_i c
        have c : round.val = 1 := by have : ¬ 1 < round.val := by simpa [nums] using c
                                     omega
        exact (spec_ok _).2 ⟨_, rfl, by simp [I1, offset, c], hy⟩
  · rintro it it' ⟨x, a⟩ e ⟨I1, I2⟩
    simp only [setup.relayed_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I1, I2.trans (List.map_congr_left fun v hv => by simp [List.mem_range.1 hv])⟩

/-- The length that is due from j. -/
def due (n round j : ℕ) (len : ℕ → ℕ) : ℕ := if round = 1 then 64 else total n j len

theorem all_spec (W : Words64) (hn : t.n.val ≤ 31) (round : Usize) (m : Slice (alloc.vec.Vec U8)) (p : alloc.vec.Vec Usize)
    (out : alloc.vec.Vec (alloc.vec.Vec U8)) {f} (hr : 1 ≤ round.val) (hm : m.val.length = t.n.val)
    (T : Table t.n.val p f) (hf : ∀ j v, f j v ≤ 2 ^ 40) (e : out.val = List.replicate t.n.val (alloc.vec.Vec.new U8)) :
    setup.relayed_loop1 t.toTerms ⟨0#usize, t.n⟩ round m p out true ⦃ r good =>
      (good = true ↔ ∀ j < t.n.val, (owned m.val)[j]!.length = due t.n.val round.val j (f j)) ∧ owned r.val =
        (List.range t.n.val).map fun v => (List.range t.n.val).flatMap fun j => piece round.val j (f j) (owned m.val)[j]! v ⦄ := by
  unfold setup.relayed_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U8) × Bool) =>
    (x.2 = true ↔ ∀ j < k, (owned m.val)[j]!.length = due t.n.val round.val j (f j)) ∧ owned x.1.val =
      (List.range t.n.val).map fun v => (List.range k).flatMap fun j => piece round.val j (f j) (owned m.val)[j]! v) _ _ _ _
    (by simp) ⟨by simp, by simp [e, owned]⟩ ?_ ?_
  · rintro j it it' ⟨x, good⟩ hj e ⟨I1, I2⟩
    dsimp only at I1 I2
    have lj : j.val < m.val.length := hm ▸ hj
    have em : (owned m.val)[j.val]! = bytes (m.val[j.val]).val := by rw [getElem!_pos _ _ (by simpa [owned] using lj)]; simp [owned]
    simp only [setup.relayed_loop1.body, e, bind_tc_ok]
    step with one_spec W hn round j m p x hr hj lj T hf I2 (fun v => by
      have : ∀ k, ((List.range k).flatMap fun j => piece round.val j (f j) (owned m.val)[j]! v).length ≤ k * 2 ^ 40 := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          have := (piece_length round.val k (f k) (owned m.val)[k]! v).trans (hf k v)
          rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]; omega
      have := this j.val
      have : j.val * 2 ^ 40 ≤ 31 * 2 ^ 40 := Nat.mul_le_mul_right _ (by omega)
      omega) as ⟨y, a, h1, h2⟩
    step as ⟨v, hv⟩
    refine spec_bind (Pₘ := fun r => r.val = due t.n.val round.val j.val (f j.val)) ?_ fun a1 h3 => ?_
    · split
      · rename_i c
        simp [due, c]
      · rename_i c
        have c : round.val ≠ 1 := by simpa [nums] using c
        simp [due, c, h1, offset]
    · refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, I1, Nat.forall_lt_succ_right, em, bytes_length, ← h3, ← hv]
        simp [nums]
      · rw [h2]
        simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, em]
  · rintro it it' ⟨x, a⟩ e I
    simp only [setup.relayed_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem loop2_eq : setup.relayed_loop2 = setup.relayed_loop1 := rfl

theorem flatMap_others (n v : ℕ) {f g : ℕ → Bytes} (h0 : f v = []) (h : ∀ j < n, j ≠ v → f j = g j) :
    (List.range n).flatMap f = (others n v).flatMap g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, others_succ, List.flatMap_append, List.flatMap_append, ih fun j hj => h j (by omega)]
    split
    · rename_i c; simp [c, h0]
    · rename_i c; simp [h n (by omega) c]
theorem range_flatMap {α : Type} (m : List (List α)) : ((List.range m.length).flatMap fun j => m[j]!) = m.flatten := by
  rw [List.flatMap_def]
  congr 1
  exact List.ext_getElem (by simp) fun j h1 h2 => by simp [h2]

/-- The end of relay, on a table of the lengths of parts. -/
theorem tail_spec (W : Words64) (V : t.Good) (round : Usize) (m : Slice (alloc.vec.Vec U8)) (p : alloc.vec.Vec Usize) {f}
    (hr : 1 ≤ round.val) (hr' : round.val ≤ 4) (hm : m.val.length = t.n.val) (T : Table t.n.val p f) (hf : ∀ j v, f j v ≤ 2 ^ 40)
    (e : f = if round.val = 1 then fun _ _ => 64 else size t round.val) :
    (do
      let out ← alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) (alloc.vec.Vec.new U8) t.n
      let (out1, good) ← setup.relayed_loop1 t.toTerms { start := 0#usize, «end» := t.n } round m p out true
      if good then ok (core.result.Result.Ok out1) else ok (core.result.Result.Err Abort.Malformed))
    ⦃ r => Matches (fun a b => owned a.val = b) r (relay t round.val (owned m.val)) ⦄ := by
  have lm : (owned m.val).length = t.n.val := by simpa [owned] using hm
  step with empties as ⟨out, ho⟩
  step with all_spec W V.valid.2.2.1 round m p out hr hm T hf ho as ⟨y, good, h1, h2⟩
  rw [relay, if_neg (not_not.2 ⟨V.2, lm, hr, hr'⟩)]
  generalize owned m.val = M at *
  by_cases c : round.val = 1
  · rw [if_pos c] at e
    have h1 : good = true ↔ ∀ x ∈ M, x.length = 64 := by
      rw [h1, List.forall_mem_iff_forall_getElem, ← lm]
      refine forall_congr' fun j => ⟨fun h hj => ?_, fun h hj => ?_⟩
      · simpa [due, c, hj] using h hj
      · simpa [due, c, hj] using h hj
    rw [if_pos c]
    split
    · rename_i g
      rw [if_pos (h1.1 g), spec_ok]
      show owned y.val = _
      rw [h2, ← range_flatMap, lm]
      refine List.eq_replicate_iff.2 ⟨by simp, fun b hb => ?_⟩
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb
      refine List.flatMap_congr fun j hj => ?_
      have hj : j < M.length := by simpa [lm] using hj
      have := h1.1 g _ (List.getElem_mem hj)
      simp [piece, offset, c, e, hj, this]
    · rename_i g
      rw [if_neg (h1.not.1 g), spec_ok]
      rfl
  · rw [if_neg c] at e
    subst e
    simp only [due, if_neg c] at h1
    rw [if_neg c]
    split
    · rename_i g
      rw [if_pos (h1.1 g), spec_ok]
      show owned y.val = _
      rw [h2]
      refine List.map_congr_left fun v hv => flatMap_others _ _ (by simp [piece, c]) fun j hj ne => ?_
      have := total_part (len := size t round.val j) (List.mem_range.1 hv) ne.symm
      rw [← h1.1 g j hj] at this
      rw [piece, offset, if_neg c, if_pos ⟨.inr ne.symm, this⟩, part]
    · rename_i g
      rw [if_neg (h1.not.1 g), spec_ok]
      rfl

theorem relayed_spec (W : Words64) (t : Ground) (kin : ∀ F ∈ t.on, Kin.Ok F) (round : Usize) (m : Slice (alloc.vec.Vec U8)) :
    setup.relayed t.toTerms t.on round m ⦃ r => Matches (fun a b => owned a.val = b) r (relay t round.val (owned m.val)) ⦄ := by
  have big := big W
  have lm : (owned m.val).length = m.val.length := by simp [owned]
  have refuse (h : ¬ (t.Serves ∧ m.val.length = t.n.val ∧ 1 ≤ round.val ∧ round.val ≤ 4)) :
      (ok (.Err .Order) : Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec U8)) Abort))
        ⦃ r => Matches (fun a b => owned a.val = b) r (relay t round.val (owned m.val)) ⦄ := by
    rw [relay, lm, if_pos h, spec_ok]; rfl
  unfold setup.relayed
  step with keys_serves_spec W t.toTerms t.on as ⟨b, hb⟩
  split
  swap
  · rename_i c; exact refuse fun h => c (hb.2 h.1)
  rename_i c
  have V : t.Good := ⟨kin, hb.1 c⟩
  split
  · rename_i c; exact refuse fun h => by simp [nums] at c; exact c h.2.1
  rename_i c1
  have hm : m.val.length = t.n.val := by simpa [nums] using c1
  split
  · rename_i c; exact refuse fun h => by simp [c] at h
  rename_i c2
  have c2 : round.val ≠ 0 := by simpa [nums] using c2
  split
  · rename_i c; exact refuse fun h => by simp [setup.ROUNDS] at c; omega
  rename_i c3
  have c3 : round.val ≤ 4 := by simpa [nums, setup.ROUNDS] using c3
  have hn : t.n.val ≤ 31 := V.valid.2.2.1
  have nn : t.n.val * t.n.val ≤ 31 * 31 := Nat.mul_le_mul hn hn
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step with alloc.vec.from_elem_spec core.clone.CloneUsize i2 i3 rfl as ⟨p, o1, o2⟩
  split
  · rename_i c
    have c : round.val = 3 := by simp [c]
    step with sent_spec W V as ⟨p1, T1⟩
    step as ⟨i4, h4⟩
    step with scale_spec W p1 i4 h4 T1 (sends_length V) as ⟨p2, T2⟩
    exact tail_spec W V round m p2 (by omega) c3 hm T2 (fun j v => by have := sends_length V j v; omega)
      (by funext j v; simp [c, size])
  · rename_i c
    have c : round.val ≠ 3 := by simpa [nums] using c
    have e2 : i2.val = if round.val = 1 then 64 else if round.val = 2 then 1568 else 32 := by
      have : i1.val = 0 ∨ i1.val = 1 ∨ i1.val = 3 := by omega
      rcases this with d | d | d <;> simp [h2, d, ext.CIPHERTEXT_BYTES, show round.val = i1.val + 1 by omega]
    rw [loop2_eq]
    exact tail_spec W V round m p (by omega) c3 hm (Table.const t.n i2 p o1 h3) (fun _ _ => by rw [e2]; split_ifs <;> omega)
      (by funext j v; rw [e2]; split <;> simp [size, c])
theorem relays_holds : Relays := fun W t round m => by
  refine ⟨relayed_spec W ⟨t, none⟩ (by simp) round m, fun F K => ?_⟩
  have rest := relayed_spec W ⟨t, some F⟩ (by simpa using K) round m
  unfold setup.relay_on
  simp only [family.Family.impl.signers, bind_tc_ok, uncurry_apply_pair]
  by_cases c : F.signers.val = 0
  · rwa [if_neg (show ¬ (F.signers != 0#u32) = true by simpa [nums] using c), if_neg fun x => x.1 c]
  rw [if_pos (show (F.signers != 0#u32) = true by simpa [nums] using c)]
  by_cases e : round.val = 2
  · rw [if_pos (show round = 2#usize by simpa [nums] using e), if_pos ⟨c, e⟩, spec_ok]; rfl
  · rwa [if_neg (show ¬ round = 2#usize by simpa [nums] using e), if_neg fun x => e x.2]

end Refine.SeedEngine.Proof.Setup
