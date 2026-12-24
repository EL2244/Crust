import Refine.FrazilLarge.Proof.Coordinator.Owed
/-! # The end of a list, and of a batch in work -/
noncomputable section
namespace Refine.FrazilLarge.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.key (Group)
open frazil_large.coordinator (Coordinator)
open large_engine.relay (Relay)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Frazil (Ident nameBytes)
open Refine.LargeEngine.Proof (bang nats_getD!)
open Refine.LargeEngine.Proof.Gauss (sget vget vput aget aput bang_set bang_replicate)
open View (vat vlend)
variable [W : Fact Words64] {c : Coordinator}

omit W in
theorem owe_keeps (b : Board) (γ : Bytes) : (b.oweDrop γ).run = b.run ∧ (b.oweDrop γ).loads = b.loads := by
  unfold Board.oweDrop
  cases (b.seats.findIdx? (·.1 = γ)).bind fun i => b.seats[i]?.map (i, ·) <;> exact ⟨rfl, rfl⟩
omit W in
theorem ends_keeps (g : Group) (b : Board) (f : Live) (k : Option Bytes) : (b.ends g f k).run = b.run ∧ (b.ends g f k).loads = b.loads := by
  have fold (l : List Bytes) (step : Board → Bytes → Board) (hs : ∀ b x, (step b x).run = b.run ∧ (step b x).loads = b.loads) (b : Board) :
      (l.foldl step b).run = b.run ∧ (l.foldl step b).loads = b.loads := by
    induction l generalizing b with
    | nil => exact ⟨rfl, rfl⟩
    | cons a l ih => exact ⟨(ih _).1.trans (hs b a).1, (ih _).2.trans (hs b a).2⟩
  refine fold _ _ (fun b x => ?_) _
  split
  exacts [⟨rfl, rfl⟩, owe_keeps _ _]
omit W in
theorem ends_congr (g : Group) (b : Board) {f f' : Live} (k : Option Bytes) (h1 : f.coin = f'.coin) (h2 : f.positions = f'.positions)
    (h3 : f.opened = f'.opened) : b.ends g f k = b.ends g f' k := by simp only [Board.ends, h1, h2, h3]
omit W in
theorem dups_snoc (l : List Bytes) (x : Bytes) : (l ++ [x]).eraseDups = l.eraseDups ++ if x ∈ l then [] else [x] := by
  rw [List.eraseDups_append]
  by_cases h : x ∈ l <;> simp [List.removeAll, h, List.eraseDups_cons]

/-- The entry that ends a list at the signer with rank i. -/
def endEntry (f : Live) (keys : Option Bytes) (i : ℕ) : Bytes :=
  keys.elim (entry 4 f.coin []) fun k => entry 7 f.coin (le 1 (f.opened - 1) ++ cutAt k (32 * i) 32)
theorem ending_spec (r : coordinator.Run) (keys : Option (alloc.vec.Vec U8)) (i : Usize)
    (hk : ∀ v ∈ keys, 1 ≤ r.opened.val ∧ r.opened.val ≤ 16 ∧ 32 * (i.val + 1) ≤ v.val.length) : coordinator.ending r keys i ⦃ v =>
      bytes v.val = endEntry (live r) (keys.map sent) i.val ∧ Entered (bytes v.val) ∧ v.val.length ≤ 44 ⦄ := by
  unfold coordinator.ending
  cases keys with
  | none =>
    simp only [lift, bind_tc_ok]
    refine spec_mono (bare_entry W.out _ _) fun v hv => ?_
    have hv : bytes v.val = entry 4 (ident r.coin) [] := by simpa [view.CLOSE] using hv
    have l := congrArg List.length hv
    rw [entry_length, bytes_length] at l
    exact ⟨hv, .one (by rw [hv, entry_length, entry_kind]; rfl), by simp at l; omega⟩
  | some k =>
    obtain ⟨h1, h2, h3⟩ := hk k rfl
    simp only [lift, bind_tc_ok]
    have cast : (UScalar.cast .U8 r.opened).val = r.opened.val := by scalar_tac
    step as ⟨o, ho⟩
    refine key_at k i h3 _ _ fun s hs ls => ?_
    have e : joined (Array.make 2#usize [(Array.make 1#usize [o]).to_slice, s]).to_slice = le 1 (r.opened.val - 1) ++ cutAt (bytes k.val) (32 * i.val) 32 := by
      rw [← hs, ← cast, ← ho, ← one_byte]; simp [joined, parts, Array.make]
    have l : (cutAt (bytes k.val) (32 * i.val) 32).length = 32 := by rw [← hs, bytes_length, ls]
    refine spec_mono (Sums.entry_spec _ _ _ W.out (by simp [e, l])) fun v hv => ?_
    have hv : bytes v.val = entry 7 (ident r.coin) (le 1 (r.opened.val - 1) ++ cutAt (bytes k.val) (32 * i.val) 32) := by
      simpa [view.SHOW, e] using hv
    have l' := congrArg List.length hv
    rw [entry_length, bytes_length, List.length_append, l, le_length] at l'
    exact ⟨hv, .one (by rw [bytes_length, l', hv, entry_kind]; rfl), by omega⟩
theorem tell_loop (v : alloc.vec.Vec (alloc.vec.Vec U8)) (r : coordinator.Run) (keys : Option (alloc.vec.Vec U8)) (S : alloc.vec.Vec Usize)
    (n : Usize) (hn : n.val ≤ S.val.length) (hS : Rising v.val.length (nats S.val))
    (hk : ∀ k ∈ keys, 1 ≤ r.opened.val ∧ r.opened.val ≤ 16 ∧ 32 * n.val ≤ k.val.length) (L : ℕ) (hL : L ≤ 2 ^ 38)
    (hv : ∀ o ∈ owned v.val, Entered o ∧ o.length + 44 ≤ L) :
    Coordinator.end_loop0 ⟨0#usize, n⟩ v r.coin r.positions r.d r.picks r.chains r.opened r.asked keys S ⦃ w =>
      owned w.val = ((nats S.val).take n.val).zipIdx.foldl (fun o x => o.modify x.1 (· ++ endEntry (live r) (keys.map sent) x.2)) (owned v.val) ∧
      w.val.length = v.val.length ∧ ∀ o ∈ owned w.val, Entered o ∧ o.length ≤ L ⦄ := by
  have big := LargeEngine.Calls.wide
  unfold Coordinator.end_loop0
  refine index_loop _ (fun k (w : alloc.vec.Vec (alloc.vec.Vec U8)) => owned w.val = ((nats S.val).take k).zipIdx.foldl
      (fun o x => o.modify x.1 (· ++ endEntry (live r) (keys.map sent) x.2)) (owned v.val) ∧ w.val.length = v.val.length ∧
      ∀ j (h : j < w.val.length), Entered (bytes w.val[j].val) ∧ w.val[j].val.length + (if j ∈ (nats S.val).take k then 0 else 44) ≤ L)
    _ _ _ _ (by simp) ⟨by simp, rfl, fun j h => by simpa using hv _ (List.mem_map_of_mem (List.getElem_mem h))⟩ ?_ ?_
  · rintro i it it' w hi e ⟨h1, h2, h3⟩
    have li : i.val < S.val.length := by omega
    have li' : i.val < (nats S.val).length := by simpa using li
    have ej : (nats S.val)[i.val] = S.val[i.val].val := by simp [nats]
    have lj : S.val[i.val].val < w.val.length := h2 ▸ hS.2 _ (ej ▸ List.getElem_mem li')
    have out := ej ▸ not_mem_take (hS.1.imp Nat.ne_of_lt) li'
    have old := h3 _ lj
    rw [if_neg out] at old
    simp only [Coordinator.end_loop0.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ li, lend_eq _ _ lj]
    refine spec_bind (ending_spec r keys i fun k hk' => ⟨(hk k hk').1, (hk k hk').2.1, by have := (hk k hk').2.2; omega⟩) fun x ⟨x1, x2, x3⟩ => ?_
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_, by simp [h2], fun j h => ?_⟩
    · rw [take_succ _ li', List.zipIdx_append, List.foldl_append, ← h1, owned_set, hy, bytes_append, deref_val, x1, ej]
      simp only [List.zipIdx_singleton, List.foldl_cons, List.foldl_nil]
      rw [List.modify_eq_set_get _ (show _ < (owned w.val).length by simpa using lj)]
      simp [owned, li.le]
    · simp only [alloc.vec.Vec.set_val_eq, List.getElem_set, take_succ _ li', ej, List.mem_append, List.mem_singleton]
      split <;> rename_i k
      · rw [hy, bytes_append, deref_val, if_pos (.inr k.symm)]
        exact ⟨old.1.append x2, by simp; omega⟩
      · simpa [Ne.symm k] using h3 j (by simpa using h)
  · rintro it it' w e ⟨h1, h2, h3⟩
    simp only [Coordinator.end_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, h2, fun o ho => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ho
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨(h3 j hj).1, by have := (h3 j hj).2; simp; omega⟩
theorem return_loop (v : alloc.vec.Vec (view.Name × coordinator.Kept × view.Name)) (a : alloc.vec.Vec (view.Name × coordinator.Kept)) (keep : Usize)
    (hv : v.val.length ≤ 16) (ha : a.val.length + 16 ≤ 2 ^ 38) : Coordinator.end_loop1 v a keep (alloc.vec.Vec.new _) ⦃ a' l =>
      a'.val = (v.val.drop keep.val).map (fun x => (x.1, x.2.1)) ++ a.val ∧ l.val = v.val.reverse.flatMap fun x => [x.1.batch, x.2.2.batch] ⦄ := by
  have big := LargeEngine.Calls.wide
  unfold Coordinator.end_loop1
  refine loop.spec_decr_nat (fun s => s.1.val.length) (fun s => ∃ m ≤ v.val.length, s.1.val = v.val.take m ∧
    s.2.1.val = (v.val.drop (max m keep.val)).map (fun x => (x.1, x.2.1)) ++ a.val ∧
    s.2.2.val = (v.val.drop m).reverse.flatMap fun x => [x.1.batch, x.2.2.batch]) _ _ _ ?_ ⟨_, le_rfl, by simp, by simp, by simp⟩
  rintro ⟨u, b, l⟩ ⟨m, hm, h1, h2, h3⟩
  dsimp only at h1 h2 h3
  obtain ⟨⟨o, u'⟩, e, ho, hu⟩ := spec_imp_exists (alloc.vec.Vec.pop_spec Global u)
  dsimp only at ho hu
  simp only [Coordinator.end_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
  cases m with
  | zero =>
    obtain rfl : o = none := by simp [ho, h1]
    exact (spec_ok _).2 ⟨by simpa using h2, by simpa using h3⟩
  | succ m =>
    rw [h1, take_succ _ (show m < v.val.length by omega)] at ho hu
    rw [List.getLast?_concat] at ho
    rw [List.dropLast_concat] at hu
    subst ho
    have lu : u'.val.length = m := by simp [hu]; omega
    have ll : l.val.length ≤ 32 := by simp [h3, List.length_flatMap]; omega
    have lb : b.val.length ≤ 16 + a.val.length := by simp [h2]; omega
    have lu0 : u.val.length = m + 1 := by simp [h1]; omega
    have next : (v.val.drop m) = v.val[m] :: v.val.drop (m + 1) := List.drop_eq_getElem_cons (by omega)
    simp only [unpair, lift, bind_tc_ok]
    refine spec_bind (extend_spec' _ array_clone _ _ (by simp; omega)) fun l' hl => ?_
    have el : l'.val = (v.val.drop m).reverse.flatMap fun x => [x.1.batch, x.2.2.batch] := by
      rw [hl, h3, next, List.reverse_cons, List.flatMap_append]; simp [Array.make]
    split <;> rename_i k
    · have k : keep.val ≤ m := by scalar_tac
      unfold coordinator.put_first
      step as ⟨n, hn⟩
      obtain ⟨w, e1, hw⟩ := push_eq (alloc.vec.Vec.with_capacity _ n) (v.val[m].1, v.val[m].2.1) (by simp; omega)
      obtain ⟨y, z, e2, hy⟩ := append_eq w b (by simp [hw]; omega)
      simp only [e1, e2, bind_tc_ok, uncurry_apply_pair]
      refine (spec_ok _).2 ⟨⟨m, by omega, hu, ?_, el⟩, by dsimp only; omega⟩
      rw [hy, hw, h2, max_eq_left k, max_eq_left (by omega), next]; rfl
    · have k : m < keep.val := by scalar_tac
      exact (spec_ok _).2 ⟨⟨m, by omega, hu, by rw [h2, max_eq_right k.le, max_eq_right (by omega)], el⟩, by dsimp only; omega⟩
/-- A batch that is used up is dropped. -/
def spend (b : Board) (γ : Bytes) : Board :=
  if (∃ x ∈ b.attempts, x.1.1 = γ) ∨ ∃ x ∈ b.kits, x.1 = γ then b else { b with coins := b.coins.filter (·.1 ≠ γ) }.oweDrop γ
theorem spend_loop (h : FitDesk c) (room : Room (board c)) (l : alloc.vec.Vec Digest) :
    Coordinator.end_loop2 ⟨0#usize, l.len⟩ c l ⦃ c' => Went c c' ((digests l).eraseDups.foldl spend (board c)) ⦄ := by
  unfold Coordinator.end_loop2
  refine index_loop _ (fun k s => Went c s (((digests l).take k).eraseDups.foldl spend (board c))) _ _ _ _ (by simp) ⟨.refl h, room⟩ ?_ ?_
  · intro i it it' s hi e hs
    have hi : i.val < l.val.length := by simpa using hi
    have li : i.val < (digests l).length := by simpa [digests] using hi
    have ei : (digests l)[i.val] = bytes l.val[i.val].val := by simp [digests]
    simp only [Coordinator.end_loop2.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi]
    refine spec_bind (cut_to l i hi.le) fun u hu => ?_
    rw [Stock.lent_eq, bind_tc_ok, hu, List.map_take, take_succ _ li, dups_snoc, ei, ← digests]
    simp only [decide_eq_true_eq]
    split
    · exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
    rw [List.foldl_append, ← hs.1.board, List.foldl_cons, List.foldl_nil, spend]
    refine spec_bind (has_spec s _) fun y hy => ?_
    split <;> rename_i k
    · exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos (hy.1 k), hs.1.board]; exact hs⟩
    rw [if_neg (mt hy.2 k)]
    refine spec_bind (drop_names_spec _ _) fun v hv => ?_
    have eb : board { s with coins := v } = { board s with coins := (board s).coins.filter (·.1 ≠ bytes l.val[i.val].val) } := by
      simp only [board, hv]
    have fit : FitDesk { s with coins := v } := ⟨hs.1.1.fixed, { hs.1.1.fit with }⟩
    refine spec_bind (owe_drop_spec fit { hs.room with } _) fun s' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← eb]; exact Went.after hs.1 h'
  · intro it it' s e hs
    simp only [Coordinator.end_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [digests])] at hs⟩
omit W in
theorem live_length (r : coordinator.Run) : (live r).positions.length = r.positions.val.length := by simp [live]
theorem end_spec (h : FitDesk c) (hr : c.run = none) (r : coordinator.Run) (keys : Option (alloc.vec.Vec U8))
    (room : Room { board c with run := some (live r) }) (h16 : r.positions.val.length ≤ 16)
    (fit : ∀ x ∈ (live r).positions, FitKept c.group.profile x.2.1)
    (hk : ∀ k ∈ keys, 1 ≤ r.opened.val ∧ r.opened.val ≤ r.positions.val.length ∧ 32 * c.group.profile.t.val ≤ k.val.length) :
    Coordinator.end c r keys ⦃ c' => Went c c' ((board c).ends c.group (live r) (keys.map sent)) ⦄ := by
  have big := LargeEngine.Calls.wide
  obtain ⟨r1, r2, r3, r4⟩ := room
  simp only [Option.isSome_some, Bool.toNat_true] at r1 r2 r3 r4
  unfold Coordinator.end
  refine spec_bind (Pₘ := fun x => x.1 = c.task ∧ nats x.2.val = (board c).task.elim [] (·.1) ∧ Rising c.owed.val.length (nats x.2.val) ∧
    x.2.val.length ≤ c.group.profile.t.val) ?_ ?_
  · rcases e : c.task with _ | t
    · simp [board, e, Rising, nats]
    · simp only [unpair, LargeEngine.Calls.vec_clone core.clone.CloneUsize fun _ => rfl, bind_tc_ok]
      exact (spec_ok _).2 ⟨rfl, by simp [board, e], h.owed_length ▸ (h.signers e).1, (h.signers e).2.le⟩
  rintro ⟨_, S⟩ ⟨rfl, h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [uncurry_apply_pair]
  refine spec_bind (Pₘ := fun x => x.1 = c.group.profile.chain ∧
    x.2.val = if c.group.profile.chain ∨ r.opened.val = 0 then S.val.length else 0) ?_ ?_
  · by_cases k : r.opened.val = 0 <;> cases c.group.profile.chain <;> simp [k, UScalar.eq_equiv]
  rintro ⟨_, n⟩ ⟨rfl, hn⟩
  dsimp only at hn
  simp only [uncurry_apply_pair]
  have ln : n.val ≤ S.val.length := by split at hn <;> omega
  refine spec_bind (tell_loop c.owed r keys S n ln h2 (fun k e => ⟨(hk k e).1, by have := hk k e; omega, by have := hk k e; omega⟩)
    (2 ^ 38 - 11 * ((board c).seats.length + (board c).loads.length + (board c).work.isSome.toNat)) (by omega)
    fun o ho => ⟨h.fit.owed.2 o ho, by have := r1 o ho; omega⟩) fun v ⟨v1, v2, v3⟩ => ?_
  refine spec_bind (Pₘ := fun k => k.val = if (keys.map sent).isSome then r.opened.val else r.positions.val.length) (by cases keys <;> simp) fun keep hkeep => ?_
  have k16 : keep.val ≤ 16 := by
    cases keys with
    | none => simpa [hkeep] using h16
    | some k => have := hk k rfl; simp at hkeep; omega
  obtain ⟨s0, s1, es⟩ := List.length_eq_two.1 (show c.counts.spent.val.length = 2 from c.counts.spent.property)
  have b0 := r3 s0.val (by simp [board, es, nats])
  have b1 := r3 s1.val (by simp [board, es, nats])
  rw [aget c.counts.spent 0#usize (by simp), aget c.counts.spent 1#usize (by simp), es]
  simp only [bind_tc_ok, lift]
  refine spec_bind (add64 _ _ (by simp; omega)) fun x0 e0 => spec_bind (add64 _ _ (by simp; omega)) fun x1 e1 => ?_
  rw [aput _ 0#usize _ (by simp), bind_tc_ok, aput _ 1#usize _ (by simp), bind_tc_ok]
  generalize ha : (c.counts.spent.set 0#usize x0).set 1#usize x1 = a
  have ea : nats a.val = [s0.val + keep.val, s1.val + r.positions.val.length] := by simpa [← ha, es, nats, cast64] using And.intro e0 e1
  refine spec_bind (return_loop _ _ keep h16 (by simpa [board] using r2)) ?_
  rintro ⟨u, l⟩ ⟨hu, hl⟩
  simp only [uncurry_apply_pair]
  have eb : board { c with counts := { c.counts with spent := a }, attempts := u, owed := v } = { board c with
      owed := (if c.group.profile.chain ∨ (live r).opened = 0 then (board c).task.elim [] (·.1) else []).zipIdx.foldl
        (fun o x => o.modify x.1 (· ++ endEntry (live r) (keys.map sent) x.2)) (board c).owed
      counts := { (board c).counts with spent := List.zipWith (· + ·) (board c).counts.spent [keep.val, (live r).positions.length] }
      attempts := ((live r).positions.drop keep.val).map (fun x => (x.1, x.2.1)) ++ (board c).attempts } := by
    have : (nats S.val).take n.val = if c.group.profile.chain ∨ (live r).opened = 0 then (board c).task.elim [] (·.1) else [] := by
      rw [hn, ← h1]
      by_cases k : c.group.profile.chain ∨ r.opened.val = 0
      · rw [if_pos k, if_pos (by exact k)]; simp
      · rw [if_neg k, if_neg (by exact k)]; rfl
    rw [← this]
    simp only [board, v1, ea, hu, es, live, List.map_append, List.map_map, ← List.map_drop, List.length_map]
    rfl
  have fit' : FitDesk { c with counts := { c.counts with spent := a }, attempts := u, owed := v } := ⟨h.fixed, { h.fit with
    owed := ⟨by simpa [board, v2] using h.owed_length, fun o ho => (v3 o ho).1⟩
    attempts := fun x hx => by
      rw [eb] at hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact fit y (List.mem_of_mem_drop hy)
      · exact h.fit.attempts x hx }⟩
  have room' : Room (board { c with counts := { c.counts with spent := a }, attempts := u, owed := v }) := by
    refine ⟨fun o ho => ?_, ?_, fun x hx => ?_, r4⟩
    · have := (v3 o ho).2
      obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos (l := (board c).owed) (by have := List.length_pos_of_mem ho; simpa [board, v2] using this)
      have := r1 z hz
      simp [board, hr] at *; omega
    · simp [board, hr, hu] at r2 ⊢; omega
    · simp [board, hr, ea] at hx ⊢; omega
  refine spec_mono (spend_loop fit' room' l) fun c' hc => ?_
  have el : digests l = (live r).positions.reverse.flatMap fun x => [x.1.1, x.2.2.1] := by
    simp [digests, hl, live, List.map_flatMap, List.flatMap_map, ident, ← List.map_reverse]
  rw [eb, el, hkeep, ← live_length] at hc
  exact hc
theorem abandon_spec (h : FitDesk c) (room : Room (board c)) : Coordinator.abandon c ⦃ c' => Went c c' ((board c).abandon c.group) ⦄ := by
  unfold Coordinator.abandon Board.abandon
  rcases e : c.run with _ | r
  · have : ({ c with run := none } : Coordinator) = c := by rw [← e]
    simp only [core.option.Option.take, uncurry_apply_pair, this, show (board c).run = none by simp [board, e]]
    exact (spec_ok _).2 ⟨.refl h, room⟩
  · have er : (board c).run = some (live r) := by simp [board, e]
    have fit := (h.fit.run _ er).2.positions
    simp only [core.option.Option.take, uncurry_apply_pair, er, Option.elim_some]
    exact end_spec (c := { c with run := none }) ⟨h.fixed, { h.fit with run := nofun }⟩ rfl r none (er ▸ room) (live_length r ▸ fit.2.1) fit.2.2 nofun
theorem fail_spec (h : FitDesk c) (room : Room (board c)) : Coordinator.fail c ⦃ c' => Went c c' (board c).fail ⦄ := by
  unfold Coordinator.fail Board.fail
  rcases e : c.work with _ | w
  · have : ({ c with work := none } : Coordinator) = c := by rw [← e]
    simp only [core.option.Option.take, uncurry_apply_pair, this, show (board c).work = none from e]
    exact (spec_ok _).2 ⟨.refl h, room⟩
  · have ew : (board c).work = some w := e
    have fit := h.fit.parts.2.2.2 _ ew
    have h' : FitDesk { c with work := none } := ⟨h.fixed, { h.fit with parts := ⟨h.fit.parts.1, h.fit.parts.2.1, h.fit.parts.2.2.1, nofun⟩ }⟩
    have r (o) (ho : o ∈ (board c).owed) := room.owed o ho
    simp only [ew, Option.isSome_some, Bool.toNat_true] at r
    have stay : Went c { c with work := none } { board c with work := none } :=
      ⟨.refl h', { room with owed := fun o ho => by have := r o ho; simp; omega }⟩
    simp only [core.option.Option.take, unpair, ew, Option.elim_some, Relay.digest, bind_tc_ok, meets_eq, decide_eq_true_eq]
    refine spec_bind (ended_spec _ fit.1) fun x hx => ?_
    split <;> rename_i k
    swap
    · rw [if_neg fun u => k (hx.2 u.1)]; exact (spec_ok _).2 stay
    split <;> rename_i u
    · rw [if_neg fun z => z.2 u]; exact (spec_ok _).2 stay
    rw [if_pos ⟨hx.1 k, u⟩]
    refine spec_mono (owe_spec h' _ _ fit.2.2 fun o ho => by have := r o ho; omega) fun c' hc => ⟨hc, { room with owed := fun o ho => ?_ }⟩
    obtain ⟨o', ho', le⟩ := owe_owed ho
    have := r o' ho'
    simp [Board.owe]; omega

end Refine.FrazilLarge.Desk
