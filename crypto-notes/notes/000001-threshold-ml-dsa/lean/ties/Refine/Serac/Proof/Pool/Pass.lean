import Refine.Serac.Proof.Pool.Steps
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Ident Stand out)
open Refine.NunatakCores.Pool (index_eq index_mut_eq slice_index_eq swap_eq push_eq out_map out_length succ_eq bytes_eq)

namespace Pool
variable {φ : Type} (ρ : pool.Flight → φ)

theorem bind_spec (p : pool.Pool) (L : view.Limits) (x : order.Name) (g : Array U8 64#usize) (k : Usize) (drops : Bool) (d : Prop)
    (hd : drops = true ↔ d) : pool.Pool.bind p L x (.Bound g k) drops ⦃ b p' => p'.attempts = p.attempts ∧
      memory ρ p' = ((memory ρ p).bind (nameId x) (bytes g.val, k.val) d).1 ∧ (b = true ↔ ((memory ρ p).bind (nameId x) (bytes g.val, k.val) d).2) ⦄ := by
  unfold pool.Pool.bind
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (find_spec ρ p x)
  simp only [eo, bind_tc_ok, Memory.bind, ← ho]
  cases o with
  | none => simp
  | some i =>
    have hi : i.val < p.items.val.length := by simpa using find_lt ho.symm
    obtain ⟨r2, e2⟩ := void_ok
    obtain ⟨w, ew, hw⟩ := swap_eq Global p.items i hi
    simp only [index_mut_eq _ _ hi, bind_tc_ok, e2, holds_eq, ew, uncurry_apply_pair, if_true, Option.map_some, Option.elim]
    cases drops
    · have : ¬ d := by simpa using hd
      simp only [Bool.false_eq_true, if_false, if_neg this, spec_ok]
      exact ⟨rfl, put_eq ρ p i hi _, by simp⟩
    · have : d := by simpa using hd
      simp only [if_true, if_pos this, spec_ok]
      exact ⟨rfl, erase_eq ρ p w _ hw, by simp⟩

/-- The fold of Memory.bind over the names of an attempt. -/
def bound (m : Memory φ) (names : List Ident) (key : Ident) (void : Bool) : Memory φ × Prop :=
  names.zipIdx.foldl (fun r y => let s := r.1.bind y.1 key (void ∧ 0 < y.2); (s.1, r.2 ∧ s.2)) (m, ¬ void)

theorem pass_inner (p : pool.Pool) (L : view.Limits) (o : Slice (alloc.vec.Vec (Option order.Name))) (g : Array U8 64#usize) (void : Bool)
    (k n stages : Usize) (hk : k.val < o.val.length) (h1 : o.val.length ≤ 128) (h7 : o.val[k.val].val.length ≤ 4)
    (en' : n.val = o.val[k.val].val.length) (es : stages.val = o.val[k.val].val.length - 1) :
    pool.Pool.pass_loop1_loop0 ⟨0#usize, n⟩ p L o g void k (alloc.vec.Vec.new _) (¬ void) stages ⦃ r =>
      r.1.attempts = p.attempts ∧ r.2.1 = void ∧ r.2.2.1.val.map nameId = namesOf (partsOf o.val) (bytes g.val) k.val ∧
        memory ρ r.1 = (bound (memory ρ p) (namesOf (partsOf o.val) (bytes g.val) k.val) (bytes g.val, k.val) void).1 ∧
        (r.2.2.2 = true ↔ (bound (memory ρ p) (namesOf (partsOf o.val) (bytes g.val) k.val) (bytes g.val, k.val) void).2) ⦄ := by
  have en : (partsOf o.val).getD k.val [] = o.val[k.val].val.map (·.map nameId) := by simp [partsOf, List.getElem?_eq_getElem hk]
  have hn : (namesOf (partsOf o.val) (bytes g.val) k.val).length = o.val[k.val].val.length := by
    simp only [namesOf, en, List.length_mapIdx, List.length_map]
  unfold pool.Pool.pass_loop1_loop0
  refine index_loop _ (fun j (s : pool.Pool × Bool × alloc.vec.Vec order.Name × Bool) => s.1.attempts = p.attempts ∧ s.2.1 = void ∧
    s.2.2.1.val.map nameId = (namesOf (partsOf o.val) (bytes g.val) k.val).take j ∧
    memory ρ s.1 = (bound (memory ρ p) ((namesOf (partsOf o.val) (bytes g.val) k.val).take j) (bytes g.val, k.val) void).1 ∧
    (s.2.2.2 = true ↔ (bound (memory ρ p) ((namesOf (partsOf o.val) (bytes g.val) k.val).take j) (bytes g.val, k.val) void).2)) _ _ _ _ (by simp)
    ⟨rfl, rfl, by simp, rfl, by simp [bound]⟩ ?_ ?_
  · rintro j it it' ⟨q, b, names, whole⟩ hj e ⟨ha, rfl, hn', hm, hw⟩
    dsimp only at ha hn' hm hw
    have hj : j.val < o.val[k.val].val.length := en' ▸ hj
    have big := usize_big
    have hm7 : k.val * stages.val ≤ 128 * 4 := Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨a, ea, ha'⟩ := spec_imp_exists (Usize.mul_spec (x := k) (y := stages) (by omega))
    obtain ⟨a1, ea1, ha1⟩ := spec_imp_exists (Usize.add_spec (x := a) (y := j) (by rw [ha']; omega))
    obtain ⟨a2, ea2, ha2⟩ : ∃ x : Usize, core.cmp.Ord.max.trait_default core.cmp.OrdUsize a1 1#usize = ok x ∧ x.val = max a1.val 1 :=
      (spec_imp_exists (core.cmp.Ord.max.trait_default_Usize.spec a1 1#usize)).imp fun _ h => ⟨h.1, by rw [h.2]; simp⟩
    obtain ⟨a', ea', ha'', -⟩ := spec_imp_exists (Usize.sub_spec (x := a2) (y := 1#usize) (by simp [ha2]))
    have ha3 : a'.val = k.val * (o.val[k.val].val.length - 1) + j.val - 1 := by
      rw [ha'', ha2, ha1, ha', es, show (1#usize).val = 1 from rfl]; omega
    have hl : names.val.length = j.val := by have := congrArg List.length hn'; simp at this; omega
    obtain ⟨x, ex, hx⟩ : ∃ x, core.option.Option.unwrap_or o.val[k.val].val[j.val] ({ batch := g, index := a' } : order.Name) = x ∧
        nameId x = (namesOf (partsOf o.val) (bytes g.val) k.val)[j.val] := by
      refine ⟨_, rfl, ?_⟩
      simp only [namesOf, en, List.getElem_mapIdx, List.getElem_map, List.length_map]
      cases o.val[k.val].val[j.val] <;> simp [core.option.Option.unwrap_or, nameId, ha3]
    obtain ⟨w, ew, hw'⟩ := push_eq names x (by omega)
    have hb : ∀ drops : Bool, (drops = true ↔ (b = true ∧ 0 < j.val)) → ∃ b1 q', pool.Pool.bind q L x (.Bound g k) drops = ok (b1, q') ∧
        q'.attempts = p.attempts ∧ w.val.map nameId = (namesOf (partsOf o.val) (bytes g.val) k.val).take (j.val + 1) ∧
        memory ρ q' = (bound (memory ρ p) ((namesOf (partsOf o.val) (bytes g.val) k.val).take (j.val + 1)) (bytes g.val, k.val) b).1 ∧
        ((whole && b1) = true ↔ (bound (memory ρ p) ((namesOf (partsOf o.val) (bytes g.val) k.val).take (j.val + 1)) (bytes g.val, k.val) b).2) := by
      intro drops hd
      obtain ⟨⟨b1, q'⟩, eb, u1, u2, u3⟩ := spec_imp_exists (bind_spec ρ q L x g k drops _ hd)
      have hlen : ((namesOf (partsOf o.val) (bytes g.val) k.val).take j.val).length = j.val := by simp; omega
      refine ⟨b1, q', eb, u1.trans ha, ?_⟩
      rw [List.take_succ_eq_append_getElem (by omega), ← hx, bound, List.zipIdx_append, List.foldl_append, ← bound, hlen]
      simp only [List.zipIdx_singleton, List.foldl_cons, List.foldl_nil, Nat.zero_add, ← hm]
      exact ⟨by simp [hw', hn'], u2, by rw [Bool.and_eq_true, hw, u3]⟩
    simp only [pool.Pool.pass_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, slice_index_eq _ _ hk, index_eq _ _ hj, ea, ea1, ea2, ea',
      lift, ex]
    cases b
    · obtain ⟨b1, q', eb, u⟩ := hb false (by simp)
      simp only [Bool.false_eq_true, if_false, eb, ew, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, u.1, rfl, u.2⟩
    · obtain ⟨b1, q', eb, u⟩ := hb (decide (j > 0#usize)) (by simp)
      simp only [if_true, eb, ew, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, u.1, rfl, u.2⟩
  · rintro it it' ⟨q, b, names, whole⟩ e h
    simp only [pool.Pool.pass_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by rw [hn, en'])] at h⟩

theorem pass_new (p : pool.Pool) (made : attempts.Made) (h : p.items.val.length + made.blocks.val.length < 2 ^ 30) :
    pool.Pool.pass_loop0 p made ⦃ r => r.2.1 = made.digest ∧ r.2.2 = made.attempts ∧ r.1 = { p with items := r.1.items } ∧ r.1.items.val.map keptOf =
      p.items.val.map keptOf ++ made.blocks.val.reverse.map fun x => (⟨(bytes made.digest.val, x.1.val), .Block x.2, .locked⟩ : Kept) ⦄ := by
  unfold pool.Pool.pass_loop0
  refine loop.spec_decr_nat (fun x => x.2.blocks.val.length) (fun x => x.2.digest = made.digest ∧ x.2.attempts = made.attempts ∧
    x.1 = { p with items := x.1.items } ∧ x.1.items.val.length + x.2.blocks.val.length < 2 ^ 30 ∧
    x.1.items.val.map keptOf ++ x.2.blocks.val.reverse.map (fun x => (⟨(bytes made.digest.val, x.1.val), .Block x.2, .locked⟩ : Kept)) =
      p.items.val.map keptOf ++ made.blocks.val.reverse.map fun x => (⟨(bytes made.digest.val, x.1.val), .Block x.2, .locked⟩ : Kept))
    _ _ _ ?_ ⟨rfl, rfl, rfl, h, rfl⟩
  rintro ⟨q, m⟩ ⟨h1, h2, h3, h4, h5⟩
  dsimp only at h1 h2 h3 h4 h5
  obtain ⟨⟨o, v⟩, e, ho, hv⟩ := spec_imp_exists (alloc.vec.Vec.pop_spec Global m.blocks)
  dsimp only at ho hv
  simp only [pool.Pool.pass_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
  rcases List.eq_nil_or_concat m.blocks.val with c | ⟨l, ⟨i, x⟩, c⟩
  · rw [c] at ho h5
    subst ho
    exact ⟨h1, h2, h3, by simpa using h5⟩
  · rw [List.concat_eq_append] at c
    rw [c] at ho hv h4 h5
    rw [List.getLast?_concat] at ho
    rw [List.dropLast_concat] at hv
    subst ho
    obtain ⟨w, ew, hw⟩ := push_eq q.items ⟨⟨m.digest, i⟩, .Block x, .Locked⟩ (by have := usize_big; omega)
    simp only [uncurry_apply_pair, ew, bind_tc_ok, spec_ok]
    refine ⟨⟨h1, h2, by rw [h3], by simp [hw, hv] at h4 ⊢; omega, ?_⟩, by simp [hv, c]⟩
    rw [← h5, hw, hv]
    simp [keptOf, nameId, stand, h1]

theorem pass_attempts (L : view.Limits) (o : Slice (alloc.vec.Vec (Option order.Name))) (S : U32) (g : Array U8 64#usize)
    (h1 : o.val.length ≤ 128) (h2 : ∀ a ∈ o.val, 1 ≤ a.val.length ∧ a.val.length ≤ 4)
    (v : alloc.vec.Vec attempts.Attempt) (p : pool.Pool) (hv : v.val.length ≤ o.val.length) (hp : p.attempts.val.length < 2 ^ 30) :
    pool.Pool.pass_loop1 v p L o S g ⦃ r =>
      memory ρ r = v.val.zipIdx.reverse.foldl (Memory.ready (partsOf o.val) S.val (bytes g.val)) (memory ρ p) ⦄ := by
  unfold pool.Pool.pass_loop1
  refine loop.spec_decr_nat (fun x => x.1.val.length) (fun x => x.1.val.length ≤ o.val.length ∧
    x.2.attempts.val.length + x.1.val.length < 2 ^ 30 + 128 ∧
    x.1.val.zipIdx.reverse.foldl (Memory.ready (partsOf o.val) S.val (bytes g.val)) (memory ρ x.2) =
      v.val.zipIdx.reverse.foldl (Memory.ready (partsOf o.val) S.val (bytes g.val)) (memory ρ p)) _ _ _ ?_ ⟨hv, by dsimp only; omega, rfl⟩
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
    have hk : (alloc.vec.Vec.len u').val < o.val.length := by rw [vec_len_val, hu]; omega
    have ek : (alloc.vec.Vec.len u').val = l.length := by rw [vec_len_val, hu]
    obtain ⟨g1, g4⟩ := h2 _ (List.getElem_mem hk)
    obtain ⟨st, es, hs, -⟩ := spec_imp_exists (Usize.sub_spec (x := alloc.vec.Vec.len o.val[(alloc.vec.Vec.len u').val]) (y := 1#usize)
      (by simpa using g1))
    rw [vec_len_val, show (1#usize).val = 1 from rfl] at hs
    obtain ⟨n1, en1, hn1⟩ := spec_imp_exists (Usize.add_spec (x := 1#usize) (y := st) (by have := usize_big; scalar_tac))
    obtain ⟨⟨q', b, names, whole⟩, e', a1, rfl, a3, a4, a5⟩ := spec_imp_exists (pass_inner ρ q L o g x.void _ n1 st hk h1 g4
      (by rw [hn1, hs, show (1#usize).val = 1 from rfl]; omega) hs)
    dsimp only at a1 a3 a4 a5
    have big := usize_big
    obtain ⟨w, ew, hw⟩ := push_eq q'.attempts ⟨g, alloc.vec.Vec.len u', S, names, x, none⟩ (by rw [a1]; omega)
    have em : memory ρ { q' with attempts := w } = { memory ρ q' with attempts := (memory ρ q').attempts ++
        [⟨(bytes g.val, l.length), S.val, namesOf (partsOf o.val) (bytes g.val) l.length, x, none⟩] } := by
      simp only [memory, hw, List.map_append, List.map_singleton, openedOf, a3, ek, Option.map_none]
    rw [List.zipIdx_append, List.zipIdx_singleton, List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons,
      Nat.zero_add, Memory.ready] at h5
    rw [ek] at a4 a5
    dsimp only at h5
    rw [← bound, ← a4, ← em] at h5
    simp only [slice_index_eq _ _ hk, bind_tc_ok, es, en1, e', uncurry_apply_pair, ew]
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
    pool.Pool.pass_loop2 ⟨0#usize, alloc.vec.Vec.len v⟩ v ⦃ r => r.val.map keptOf = (v.val.map keptOf).map (Kept.freed .locked) ⦄ := by
  unfold pool.Pool.pass_loop2
  refine index_loop _ (fun k (w : alloc.vec.Vec pool.Held) => w.val.map keptOf =
    (v.val.map keptOf).mapIdx fun j x => if j < k then Kept.freed (stand .Locked) x else x) _ _ _ _ (by simp)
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

theorem pass_spec (p : pool.Pool) (L : view.Limits) (o : Slice (alloc.vec.Vec (Option order.Name))) (S : U32) (h1 : o.val.length ≤ 128)
    (h2 : ∀ a ∈ o.val, 1 ≤ a.val.length ∧ a.val.length ≤ 4) (made : attempts.Made) (h3 : made.attempts.val.length ≤ o.val.length)
    (h4 : p.items.val.length + made.blocks.val.length < 2 ^ 30) (h5 : p.attempts.val.length < 2 ^ 30) :
    pool.Pool.pass p L o S made ⦃ r => memory ρ r = (memory ρ p).pass (partsOf o.val) S.val made ⦄ := by
  unfold pool.Pool.pass
  obtain ⟨⟨q, g, v⟩, e1, rfl, rfl, a1, a2⟩ := spec_imp_exists (pass_new p made h4)
  dsimp only at a1 a2
  obtain ⟨q', e2, b⟩ := spec_imp_exists (pass_attempts ρ L o S made.digest h1 h2 made.attempts q h3 (by rw [a1]; exact h5))
  obtain ⟨w, e3, c⟩ := spec_imp_exists (pass_free q'.items)
  simp only [e1, e2, e3, bind_tc_ok, uncurry_apply_pair, spec_ok, Memory.pass]
  have : memory ρ q = ⟨(memory ρ p).items ++ made.blocks.val.reverse.map (fun x => (⟨(bytes made.digest.val, x.1.val), .Block x.2, .locked⟩ : Kept)),
      (memory ρ p).kits, (memory ρ p).pools, (memory ρ p).attempts⟩ := by
    rw [a1]; simp only [memory, a2]
  rw [← this, ← b]
  simp only [memory, c]
end Pool

end Refine.Serac.Proof
