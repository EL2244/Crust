import Refine.NunatakCores.Proof.Pool.Steps
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical

namespace Pool
variable {φ : Type} (ρ : pool.Flight → φ)

theorem bind_spec (p : pool.Pool) (L : view.Limits) (x : items.Name) (g : Array U8 64#usize) (k : Usize) (drops : Bool) (d : Prop)
    (hd : drops = true ↔ d) : pool.Pool.bind p L x (.Bound g k) drops ⦃ b p' => p'.attempts = p.attempts ∧
      memory ρ p' = ((memory ρ p).bind (nameId x) (bytes g.val, k.val) d).1 ∧ (b = true ↔ ((memory ρ p).bind (nameId x) (bytes g.val, k.val) d).2) ⦄ := by
  unfold pool.Pool.bind
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (find_spec ρ p x)
  simp only [eo, bind_tc_ok, Memory.bind, ← ho]
  cases o with
  | none => simp
  | some i =>
    have hi : i.val < p.items.val.length := by simpa using find_lt ho.symm
    obtain ⟨r1, e1⟩ := lock_ok
    obtain ⟨r2, e2⟩ := void_ok
    obtain ⟨w, ew, hw⟩ := swap_eq Global p.items i hi
    have ec : (∃ h ∈ some (kept p.items.val[i.val]), h.state = Stand.locked) ↔ stand p.items.val[i.val].state = stand .Locked :=
      ⟨by rintro ⟨_, ⟨⟩, h⟩; exact h, fun h => ⟨_, rfl, h⟩⟩
    simp only [index_eq _ _ hi, index_mut_eq _ _ hi, bind_tc_ok, state_ne, e1, e2, holds_eq, ew, uncurry_apply_pair, if_true, Option.map_some,
      Option.filter_some, item_at ρ p hi, decide_eq_true_eq, ec]
    by_cases c : stand p.items.val[i.val].state = stand .Locked
    · cases drops
      · have : ¬ d := by simpa using hd
        simp only [c, decide_true, Bool.not_true, Bool.false_eq_true, if_false, if_true, Option.elim, if_neg this, spec_ok, uncurry_apply_pair]
        exact ⟨rfl, put_eq ρ p i hi _, by simp⟩
      · have : d := by simpa using hd
        simp only [c, decide_true, Bool.not_true, Bool.false_eq_true, if_false, if_true, Option.elim, if_pos this, spec_ok, uncurry_apply_pair]
        exact ⟨rfl, erase_eq ρ p w _ hw, by simp⟩
    · simp [c]

/-- The fold of Memory.bind over the names of an attempt. -/
def bound (m : Memory φ) (names : List Ident) (key : Ident) (void : Bool) : Memory φ × Prop :=
  names.zipIdx.foldl (fun r y => let s := r.1.bind y.1 key (void ∧ 0 < y.2); (s.1, r.2 ∧ s.2)) (m, ¬ void)

theorem pass_inner (p : pool.Pool) (L : view.Limits) (o : items.Order) (g : Array U8 64#usize) (void : Bool) (k : Usize)
    (hk : k.val < o.attempts.val.length) (h1 : (named o).length ≤ 64) (h2 : ∀ a ∈ named o, a.length ≤ 7) :
    pool.Pool.pass_loop1_loop0 ⟨0#usize, alloc.vec.Vec.len o.attempts.val[k.val]⟩ p L o.attempts g void k (alloc.vec.Vec.new _) (¬ void)
      (alloc.vec.Vec.len o.attempts.val[k.val]) ⦃ r => r.1.attempts = p.attempts ∧ r.2.1 = void ∧
        r.2.2.1.val.map nameId = namesOf o (bytes g.val) k.val ∧
        memory ρ r.1 = (bound (memory ρ p) (namesOf o (bytes g.val) k.val) (bytes g.val, k.val) void).1 ∧
        (r.2.2.2 = true ↔ (bound (memory ρ p) (namesOf o (bytes g.val) k.val) (bytes g.val, k.val) void).2) ⦄ := by
  have hk' : k.val < (named o).length := by simpa [named] using hk
  have en : (named o).getD k.val [] = o.attempts.val[k.val].val.map (·.map nameId) := by simp [named, List.getElem?_eq_getElem hk]
  have h7 : o.attempts.val[k.val].val.length ≤ 7 := by
    simpa using h2 (o.attempts.val[k.val].val.map (·.map nameId)) (List.mem_map.2 ⟨_, List.getElem_mem hk, rfl⟩)
  have hn : (namesOf o (bytes g.val) k.val).length = o.attempts.val[k.val].val.length := by simp only [namesOf, en, List.length_mapIdx, List.length_map]
  unfold pool.Pool.pass_loop1_loop0
  refine index_loop _ (fun j (s : pool.Pool × Bool × alloc.vec.Vec items.Name × Bool) => s.1.attempts = p.attempts ∧ s.2.1 = void ∧
    s.2.2.1.val.map nameId = (namesOf o (bytes g.val) k.val).take j ∧
    memory ρ s.1 = (bound (memory ρ p) ((namesOf o (bytes g.val) k.val).take j) (bytes g.val, k.val) void).1 ∧
    (s.2.2.2 = true ↔ (bound (memory ρ p) ((namesOf o (bytes g.val) k.val).take j) (bytes g.val, k.val) void).2)) _ _ _ _ (by simp)
    ⟨rfl, rfl, by simp, rfl, by simp [bound]⟩ ?_ ?_
  · rintro j it it' ⟨q, b, names, whole⟩ hj e ⟨ha, rfl, hn', hm, hw⟩
    dsimp only at ha hn' hm hw
    have hj : j.val < o.attempts.val[k.val].val.length := by simpa using hj
    have big := usize_big
    have hm7 : k.val * o.attempts.val[k.val].val.length ≤ 64 * 7 := Nat.mul_le_mul (by omega) h7
    obtain ⟨a, ea, ha'⟩ := spec_imp_exists (Usize.mul_spec (x := k) (y := alloc.vec.Vec.len o.attempts.val[k.val])
      (by rw [vec_len_val]; omega))
    rw [vec_len_val] at ha'
    obtain ⟨a', ea', ha''⟩ := spec_imp_exists (Usize.add_spec (x := a) (y := j) (by rw [ha']; omega))
    have hl : names.val.length = j.val := by have := congrArg List.length hn'; simp at this; omega
    obtain ⟨x, ex, hx⟩ : ∃ x, core.option.Option.unwrap_or o.attempts.val[k.val].val[j.val] ({ batch := g, index := a' } : items.Name) = x ∧
        nameId x = (namesOf o (bytes g.val) k.val)[j.val] := by
      refine ⟨_, rfl, ?_⟩
      simp only [namesOf, en, List.getElem_mapIdx, List.getElem_map, List.length_map]
      cases o.attempts.val[k.val].val[j.val] <;> simp [core.option.Option.unwrap_or, nameId, ha', ha'']
    obtain ⟨w, ew, hw'⟩ := push_eq names x (by omega)
    have hb : ∀ drops : Bool, (drops = true ↔ (b = true ∧ 0 < j.val)) → ∃ b1 q', pool.Pool.bind q L x (.Bound g k) drops = ok (b1, q') ∧
        q'.attempts = p.attempts ∧ w.val.map nameId = (namesOf o (bytes g.val) k.val).take (j.val + 1) ∧
        memory ρ q' = (bound (memory ρ p) ((namesOf o (bytes g.val) k.val).take (j.val + 1)) (bytes g.val, k.val) b).1 ∧
        ((whole && b1) = true ↔ (bound (memory ρ p) ((namesOf o (bytes g.val) k.val).take (j.val + 1)) (bytes g.val, k.val) b).2) := by
      intro drops hd
      obtain ⟨⟨b1, q'⟩, eb, u1, u2, u3⟩ := spec_imp_exists (bind_spec ρ q L x g k drops _ hd)
      have hlen : ((namesOf o (bytes g.val) k.val).take j.val).length = j.val := by simp; omega
      refine ⟨b1, q', eb, u1.trans ha, ?_⟩
      rw [List.take_succ_eq_append_getElem (by omega), ← hx, bound, List.zipIdx_append, List.foldl_append, ← bound, hlen]
      simp only [List.zipIdx_singleton, List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.add_zero, ← hm]
      exact ⟨by simp [hw', hn'], u2, by rw [Bool.and_eq_true, hw, u3]⟩
    simp only [pool.Pool.pass_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hk, index_eq _ _ hj, ea, ea', lift, ex]
    cases b
    · obtain ⟨b1, q', eb, u⟩ := hb false (by simp)
      simp only [Bool.false_eq_true, if_false, eb, ew, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, u.1, rfl, u.2⟩
    · obtain ⟨b1, q', eb, u⟩ := hb (decide (j > 0#usize)) (by simp)
      simp only [if_true, eb, ew, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, u.1, rfl, u.2⟩
  · rintro it it' ⟨q, b, names, whole⟩ e h
    simp only [pool.Pool.pass_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [hn])] at h⟩

theorem pass_new (p : pool.Pool) (made : items.Made) (h : p.items.val.length + made.items.val.length < 2 ^ 30) :
    pool.Pool.pass_loop0 p made ⦃ r => r.2.1 = made.digest ∧ r.2.2 = made.attempts ∧ r.1.attempts = p.attempts ∧ r.1.items.val.map kept =
      p.items.val.map kept ++ made.items.val.reverse.map fun x => (⟨(bytes made.digest.val, x.1.val), x.2, .locked⟩ : Kept) ⦄ := by
  unfold pool.Pool.pass_loop0
  refine loop.spec_decr_nat (fun x => x.2.items.val.length) (fun x => x.2.digest = made.digest ∧ x.2.attempts = made.attempts ∧
    x.1.attempts = p.attempts ∧ x.1.items.val.length + x.2.items.val.length < 2 ^ 30 ∧
    x.1.items.val.map kept ++ x.2.items.val.reverse.map (fun x => (⟨(bytes made.digest.val, x.1.val), x.2, .locked⟩ : Kept)) =
      p.items.val.map kept ++ made.items.val.reverse.map fun x => (⟨(bytes made.digest.val, x.1.val), x.2, .locked⟩ : Kept))
    _ _ _ ?_ ⟨rfl, rfl, rfl, h, rfl⟩
  rintro ⟨q, m⟩ ⟨h1, h2, h3, h4, h5⟩
  dsimp only at h1 h2 h3 h4 h5
  obtain ⟨⟨o, v⟩, e, ho, hv⟩ := spec_imp_exists (alloc.vec.Vec.pop_spec Global m.items)
  dsimp only at ho hv
  simp only [pool.Pool.pass_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
  rcases List.eq_nil_or_concat m.items.val with c | ⟨l, ⟨i, x⟩, c⟩
  · rw [c] at ho h5
    subst ho
    exact ⟨h1, h2, h3, by simpa using h5⟩
  · rw [List.concat_eq_append] at c
    rw [c] at ho hv h4 h5
    rw [List.getLast?_concat] at ho
    rw [List.dropLast_concat] at hv
    subst ho
    obtain ⟨w, ew, hw⟩ := push_eq q.items ⟨⟨m.digest, i⟩, x, .Locked⟩ (by have := usize_big; omega)
    simp only [uncurry_apply_pair, ew, bind_tc_ok, spec_ok]
    refine ⟨⟨h1, h2, h3, by simp [hw, hv] at h4 ⊢; omega, ?_⟩, by simp [hv, c]⟩
    rw [← h5, hw, hv]
    simp [kept, nameId, stand, h1]

theorem pass_attempts (L : view.Limits) (o : items.Order) (g : Array U8 64#usize) (h1 : (named o).length ≤ 64) (h2 : ∀ a ∈ named o, a.length ≤ 7)
    (v : alloc.vec.Vec items.Attempt) (p : pool.Pool) (hv : v.val.length ≤ (named o).length) (hp : p.attempts.val.length < 2 ^ 30) :
    pool.Pool.pass_loop1 v p L o g ⦃ r => memory ρ r = v.val.zipIdx.reverse.foldl (Memory.ready o (bytes g.val)) (memory ρ p) ⦄ := by
  unfold pool.Pool.pass_loop1
  refine loop.spec_decr_nat (fun x => x.1.val.length) (fun x => x.1.val.length ≤ (named o).length ∧
    x.2.attempts.val.length + x.1.val.length < 2 ^ 30 + 64 ∧
    x.1.val.zipIdx.reverse.foldl (Memory.ready o (bytes g.val)) (memory ρ x.2) =
      v.val.zipIdx.reverse.foldl (Memory.ready o (bytes g.val)) (memory ρ p)) _ _ _ ?_ ⟨hv, by dsimp only; omega, rfl⟩
  rintro ⟨u, q⟩ ⟨h3, h4, h5⟩
  dsimp only at h3 h4 h5
  obtain ⟨⟨d, u'⟩, e, hd, hu⟩ := spec_imp_exists (alloc.vec.Vec.pop_spec Global u)
  dsimp only at hd hu
  simp only [pool.Pool.pass_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
  rcases List.eq_nil_or_concat u.val with c | ⟨l, x, c⟩
  · rw [c] at hd h5
    subst hd
    exact (spec_ok _).2 h5
  · rw [List.concat_eq_append] at c
    rw [c] at hd hu h3 h4 h5
    rw [List.getLast?_concat] at hd
    rw [List.dropLast_concat] at hu
    subst hd
    simp only [List.length_append, List.length_singleton] at h3 h4
    have hk : (alloc.vec.Vec.len u').val < o.attempts.val.length := by rw [vec_len_val, hu]; simpa [named] using h3
    have ek : (alloc.vec.Vec.len u').val = l.length := by rw [vec_len_val, hu]
    obtain ⟨⟨q', b, names, whole⟩, e', a1, rfl, a3, a4, a5⟩ := spec_imp_exists (pass_inner ρ q L o g x.void _ hk h1 h2)
    dsimp only at a1 a3 a4 a5
    have big := usize_big
    obtain ⟨w, ew, hw⟩ := push_eq q'.attempts ⟨g, alloc.vec.Vec.len u', o.signers, o.approvers, none, names, x, none⟩ (by rw [a1]; omega)
    have em : memory ρ { q' with attempts := w } = ⟨(memory ρ q').items, (memory ρ q').attempts ++
        [⟨(bytes g.val, l.length), o.signers.val, o.approvers.val, none, namesOf o (bytes g.val) l.length, x, none⟩]⟩ := by
      simp only [memory, hw, List.map_append, List.map_singleton, opened, a3, ek, Option.map_none]
    rw [List.zipIdx_append, List.zipIdx_singleton, List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons,
      Nat.zero_add, Memory.ready] at h5
    rw [ek] at a4 a5
    dsimp only at h5
    rw [← bound, ← a4, ← em] at h5
    simp only [index_eq _ _ hk, bind_tc_ok, e', uncurry_apply_pair, ew]
    cases whole
    · rw [if_neg (by rw [← a5]; simp)] at h5
      obtain ⟨n, en, hn⟩ := spec_imp_exists (Usize.sub_spec (x := alloc.vec.Vec.len w) (y := 1#usize) (by simp [hw]))
      have hn : n.val = q'.attempts.val.length := by simp [hw] at hn; omega
      obtain ⟨q'', e'', h''⟩ := spec_imp_exists (close_spec ρ { q' with attempts := w } n (by simp [hw, hn]))
      have hl : q''.attempts.val.length = q'.attempts.val.length := by
        rw [← attempts_length ρ, h'', Memory.close, attempt_at ρ _ (by simp [hw, hn])]
        simp [out_length, hw]
      simp only [Bool.false_eq_true, if_false, en, e'', bind_tc_ok, spec_ok]
      refine ⟨⟨by rw [hu]; omega, by rw [hl, a1, hu]; omega, ?_⟩, by simp [hu, c]⟩
      rw [← h5, h'', hu, hn, attempts_length]
    · rw [if_pos (a5.1 rfl)] at h5
      simp only [if_true, spec_ok]
      exact ⟨⟨by rw [hu]; omega, by simp only [hw, a1, hu, List.length_append, List.length_singleton]; omega, by rw [← h5, hu]⟩, by simp [hu, c]⟩

theorem pass_free (v : alloc.vec.Vec pool.Held) :
    pool.Pool.pass_loop2 ⟨0#usize, alloc.vec.Vec.len v⟩ v ⦃ r => r.val.map kept = (v.val.map kept).map (Kept.freed .locked) ⦄ := by
  unfold pool.Pool.pass_loop2
  refine index_loop _ (fun k (w : alloc.vec.Vec pool.Held) => w.val.map kept =
    (v.val.map kept).mapIdx fun j x => if j < k then Kept.freed (stand .Locked) x else x) _ _ _ _ (by simp)
    (List.ext_getElem (by simp) (by simp)) ?_ ?_
  · intro i it it' w hi e hw
    obtain ⟨hv, h⟩ := free_turn _ v w i (by simpa using hi) hw
    simp only [pool.Pool.pass_loop2.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hv, index_mut_eq _ _ hv, state_eq]
    by_cases c : stand w.val[i.val].state = stand .Locked
    · simp only [c, decide_true, if_true, spec_ok]; exact ⟨_, rfl, h _ (.inl ⟨c, rfl⟩)⟩
    · simp only [c, decide_false, Bool.false_eq_true, if_false, spec_ok]; exact ⟨_, rfl, h _ (.inr ⟨c, rfl⟩)⟩
  · intro it it' w e hw
    simp only [pool.Pool.pass_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, by rw [hw, ← free_end]; simp [stand]⟩

theorem pass_spec (p : pool.Pool) (L : view.Limits) (o : items.Order) (h1 : (named o).length ≤ 64) (h2 : ∀ a ∈ named o, a.length ≤ 7)
    (made : items.Made) (h3 : made.attempts.val.length ≤ (named o).length) (h4 : p.items.val.length + made.items.val.length < 2 ^ 30)
    (h5 : p.attempts.val.length < 2 ^ 30) : pool.Pool.pass p L o made ⦃ r => memory ρ r = (memory ρ p).pass o made ⦄ := by
  unfold pool.Pool.pass
  obtain ⟨⟨q, g, v⟩, e1, rfl, rfl, a1, a2⟩ := spec_imp_exists (pass_new p made h4)
  dsimp only at a1 a2
  obtain ⟨q', e2, b⟩ := spec_imp_exists (pass_attempts ρ L o made.digest h1 h2 made.attempts q h3 (a1 ▸ h5))
  obtain ⟨w, e3, c⟩ := spec_imp_exists (pass_free q'.items)
  simp only [e1, e2, e3, bind_tc_ok, uncurry_apply_pair, spec_ok, Memory.pass]
  have : memory ρ q = ⟨(memory ρ p).items ++ made.items.val.reverse.map fun x => (⟨(bytes made.digest.val, x.1.val), x.2, .locked⟩ : Kept),
      (memory ρ p).attempts⟩ := by simp only [memory, a1, a2]
  rw [← this, ← b]
  simp only [memory, c]
end Pool

end Refine.NunatakCores
