import Refine.Serac.Statement.Nonces
import Refine.Serac.Proof.Turns
import Refine.Serac.Proof.Profile.Facts
/-! # The turns in a batch of nonces -/
noncomputable section
namespace Refine.Serac.Proof.Nonces
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch (Ring node shown step lanesOf)
open Refine.NunatakCores (deg Serves)
open Turn Refine.Serac.Nonces
variable {r : run.Run} {m h : ℕ} {l : nonces.Slot} {z : Except Abort Unit × run.Run}

theorem negated (v : alloc.vec.Vec U64) : nonces.joined_loop ⟨0#usize, v.len⟩ v ⦃ u => u.val.length = v.val.length ∧
    ∀ i (h1 : i < v.val.length) (h2 : i < u.val.length), (u.val[i].val + v.val[i].val) % 2 ^ 64 = 0 ⦄ := by
  unfold nonces.joined_loop
  refine index_loop _ (fun k (u : alloc.vec.Vec U64) => u.val.length = v.val.length ∧ ∀ i (h1 : i < v.val.length) (h2 : i < u.val.length),
    if i < k then (u.val[i].val + v.val[i].val) % 2 ^ 64 = 0 else u.val[i] = v.val[i]) _ _ _ v (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' u hi en ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [nonces.joined_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨_, back, _, hk⟩
    refine ⟨_, rfl, by simp [hk, h1], fun j j1 j2 => ?_⟩
    have := h2 j j1 (h1 ▸ j1)
    by_cases e : i.val = j
    · subst e
      have : a.val < 2 ^ 64 := a.hBounds
      simp only [lt_irrefl, if_false] at *
      simp only [hk, Nat.lt_succ_self, if_true, alloc.vec.Vec.set_val_eq, List.getElem_set_self, hb, ← ‹_ = v.val[i.val]›, ← ha]
      omega
    · simp only [hk, alloc.vec.Vec.set_val_eq, List.getElem_set_ne e]
      by_cases c : j < i.val
      · simpa [c, Nat.lt_succ_of_lt c] using this
      · simpa [c, show ¬ j < i.val + 1 by omega] using this
  · rintro it it' u en ⟨h1, h2⟩
    simp only [nonces.joined_loop.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, fun i a b => by simpa [a] using h2 i a b⟩
theorem calm_joined (key) : Calm (joined m h l key) :=
  (reads_point _).calm.then fun _ => (reads_ring _ _ _).calm.then fun _ => (calm_giveRing _ _ _ _ _).then fun _ => calm_giveRing _ _ _ _ _
theorem joined_spec {key : Slice U64} (hk : key.val.length = m * 1280) (e : joined m h l key.val r = some z) :
    nonces.joined r l key ⦃ s => s = z.2 ∧ s.plan = r.plan ⦄ := by
  unfold Nonces.joined at e
  obtain ⟨a, p1, e⟩ := (reads_point _).bind e
  obtain ⟨y, p2, e⟩ := (reads_ring _ _ _).bind e
  obtain ⟨_, s, g1, g2⟩ := (calm_giveRing _ _ _ _ _).bind e
  obtain ⟨v, a1, a2, -, -, rfl⟩ := ring_some p2
  obtain ⟨-, -, hh, -, pl, -⟩ := giveRing_some g1
  unfold nonces.joined
  rw [array_get (by simp), bind_tc_ok, show l.mask.val[(0#usize : Usize).val]! = mask l 0 from rfl, wide_eq p1 a1, bind_tc_ok]
  step with to_vec64 as ⟨v', hv⟩
  step with negated as ⟨u, u1, u2⟩
  rw [deref_val] at hv
  rw [array_get (by simp), bind_tc_ok, show l.mask.val[(2#usize : Usize).val]! = mask l 2 from rfl,
    give_wide_eq g1 u (by simp [pointsG_length, u1, hv, a2]) (by
      rw [List.length_map, pointsG_length, ← hv]; exact pointsG_neg (by omega) u1 u2), bind_tc_ok]
  step with to_vec64 as ⟨w, hw⟩
  rw [give_wide_eq g2 w (by rw [pointsG_length, hw, hk]) (by rw [pointsG_length, hw])]
  exact .ret ⟨rfl, (giveRing_some g2).2.2.2.2.1.trans pl⟩

theorem odd_inner (sq : Slice U64) (any : U64) (p : Prop) [Decidable p] (h0 : any.val = if p then 1 else 0) :
    nonces.odd_loop0_loop0 ⟨0#usize, sq.len⟩ any sq ⦃ y => y.val = if p ∨ ∃ x ∈ nats sq.val, Odd x then 1 else 0 ⦄ := by
  unfold nonces.odd_loop0_loop0
  refine index_loop _ (fun k (y : U64) => y.val = if p ∨ ∃ x ∈ nats (sq.val.take k), Odd x then 1 else 0) _ _ _ any (by simp)
    (by simpa [nats] using h0) ?_ ?_
  · intro i it it' y hi en hy
    have hi : i.val < sq.val.length := by simpa using hi
    simp only [nonces.odd_loop0_loop0.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    refine ⟨_, rfl, ?_⟩
    have eb : b.val = a.val % 2 := by rw [hb, UScalar.val_and]; exact Nat.and_one_is_mod _
    rw [hc, UScalar.val_or, hy, eb, List.take_succ_eq_append_getElem hi, ← ha]
    simp only [nats, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, or_and_right, exists_or, exists_eq_left,
      ← or_assoc, Nat.odd_iff]
    rcases Nat.mod_two_eq_zero_or_one a.val with o | o <;> simp only [o] <;> split <;> simp_all
  · intro it it' y en hy
    simp only [nonces.odd_loop0_loop0.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using hy⟩
theorem odd_spec {θ : List (List ℕ)} {s} (h6 : l.lifted.val.length = 6) 
    (e : (l.lifted.val.mapM fun x : Wire × Public => do Turn.numbers (← told x.2)) r = some (.ok θ, s)) :
    nonces.odd r l ⦃ b => (b = true ↔ ∃ x ∈ θ.flatten, Odd x) ⦄ := by
  have all := mapM_reads (fun _ _ => (reads_told _).then reads_numbers) e
  have lθ : θ.length = 6 := all.length_eq ▸ h6
  unfold nonces.odd
  refine spec_bind (Pₘ := fun y : U64 => y.val = if ∃ x ∈ θ.flatten, Odd x then 1 else 0) ?_ fun y hy => ?_
  · unfold nonces.odd_loop0
    refine index_loop _ (fun k (y : U64) => y.val = if ∃ x ∈ (θ.take k).flatten, Odd x then 1 else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' y hi en hy
      have hi : i.val < 6 := by simpa using hi
      obtain ⟨a, p1, p2⟩ := (reads_told _).bind (all.get (i := i.val) (by omega) (by omega))
      obtain ⟨v, a1, -, -, -, ev⟩ := numbers_some p2
      simp only [List.get_eq_getElem] at p1 ev
      simp only [nonces.odd_loop0.body, en, bind_tc_ok, pair_eq, cell_eq (List.getElem?_eq_getElem (show i.val < l.lifted.val.length by omega)),
        public_wide_eq p1 a1]
      step with odd_inner v.deref y _ hy as ⟨c, hc⟩
      refine ⟨_, rfl, ?_⟩
      rw [hc, List.take_succ_eq_append_getElem (by omega), ev, deref_val]
      simp [or_and_right, exists_or]
    · intro it it' y en hy
      simp only [nonces.odd_loop0.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by simpa [← lθ] using hy⟩
  · refine .ret ?_
    split at hy <;> simp [-List.mem_flatten, *, UScalar.eq_equiv]

theorem add_bit_spec (hm : Degree m) (h6 : l.lifted.val.length = 6) (h5 : l.kept.val.length = 5) {n y t} (i : Usize) (hi : i.val < 6) (x : Slice U64)
    (e : lifted m h n l.lifted.val[i.val]! l.kept.val[i.val]? r = some y) (hx : x.val.length = m * n)
    (ht : 1 ≤ h → h ≤ 64 → pointsG m h n x.val = t) : y.2 = r ∧ nonces.add_bit r l i x ⦃ res out => out.val.length = m * n ∧ match y.1 with
      | .error err => res = .Err err
      | .ok v => res = .Ok () ∧ (1 ≤ h → h ≤ 64 → pointsG m h n out.val = plusTimes t (if i.val < 5 then 2 ^ i.val else -31) v) ⦄ := by
  obtain ⟨rho, sq, kept, e1, e2, e3, k1, k2, add⟩ := lifted_add hm e
  refine ⟨e3, ?_⟩
  unfold nonces.add_bit
  rw [index_get (by omega), bind_tc_ok]
  simp only [pair_eq, e1, e2, bind_tc_ok]
  split
  · have c : i.val < 5 := by scalar_tac
    obtain ⟨b, rfl, eb⟩ := k2 _ (List.getElem?_eq_getElem (by omega))
    rw [cell_eq (List.getElem?_eq_getElem (by omega)), bind_tc_ok, eb, bind_tc_ok]
    step as ⟨w, hw⟩
    refine add x w _ 0 t hx ht ?_
    rw [if_pos c, hw, Nat.shiftLeft_eq, U64.size_eq, one_mul, Nat.mod_eq_of_lt
      (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (show i.val < 64 by omega)) (by norm_num))]
    simp
  · have c : ¬ i.val < 5 := by scalar_tac
    obtain rfl := k1 (List.getElem?_eq_none (by omega))
    step as ⟨w, hw⟩
    refine add x w _ 1 t hx ht ?_
    rw [if_neg c, hw]; norm_num
theorem lifted_spec (hm : Degree m) (h6 : l.lifted.val.length = 6) (h5 : l.kept.val.length = 5) (e : nonce m h l r = some z) :
    nonces.lifted r l ⦃ a s => a = answer z.1 ∧ s = z.2 ⦄ := by
  unfold nonce at e
  obtain ⟨a, p1, e⟩ := (reads_point _).bind e
  obtain ⟨y, p2, e⟩ := (reads_ring _ _ _).bind e
  obtain ⟨v, a1, a2, -, -, rfl⟩ := ring_some p2
  rw [pointsG_length] at e
  obtain ⟨y, ey, rest⟩ : ∃ y, (List.range 6).foldlM (m := Turn) (fun x i => do
      pure (plusTimes x (if i < 5 then 2 ^ i else -31) (← lifted m h a.2 l.lifted.val[i]! l.kept.val[i]?))) (List.replicate a.2 0) r = some y ∧
      match y.1 with
      | .error err => z = (.error err, y.2)
      | .ok x => giveRing m h l.x 17#usize x y.2 = some z := by
    rcases bind_some e with ⟨_, _, f, g⟩ | ⟨_, _, f, g⟩ <;> exact ⟨_, f, g⟩
  unfold nonces.lifted
  rw [index_get (by simp [h6]), bind_tc_ok]
  simp only [pair_eq]
  rw [show l.lifted.val[(0#usize : Usize).val]! = l.lifted.val[0]! from rfl, wide_eq p1 a1, bind_tc_ok]
  step as ⟨u, hu⟩
  step as ⟨x, hx⟩
  refine spec_bind (Pₘ := fun s : zeroize.Zeroizing (alloc.vec.Vec U64) × core.result.Result Unit Abort => y.2 = r ∧ s.1.val.val.length = m * a.2 ∧
    match y.1 with
    | .error err => s.2 = .Err err
    | .ok t => s.2 = .Ok () ∧ (1 ≤ h → h ≤ 64 → pointsG m h a.2 s.1.val.val = t)) ?_ ?_
  · unfold nonces.lifted_loop
    refine loop_turns _ _ _ (fun _ (s : zeroize.Zeroizing (alloc.vec.Vec U64) × core.result.Result Unit Abort) t r' => r' = r ∧
      s.1.val.val.length = m * a.2 ∧ match t with
      | .error err => s.2 = .Err err
      | .ok t => s.2 = .Ok () ∧ (1 ≤ h → h ≤ 64 → pointsG m h a.2 s.1.val.val = t)) _ _ _ _ (by simp) ey
      ⟨rfl, by simp [hx, hu, a2], rfl, fun _ _ => by rw [hx, hu]; exact pointsG_zero _⟩ ?_ ?_ ?_
    · rintro i k it it' ⟨x, _⟩ t r j y hi hj en ⟨rfl, b1, rfl, b2⟩ f
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hj
      obtain rfl : k = i.val := by simpa using hi.symm
      rw [List.getElem_range] at f
      obtain ⟨y', f', g⟩ : ∃ y', lifted m h a.2 l.lifted.val[i.val]! l.kept.val[i.val]? r = some y' ∧ y = (y'.1.map
          (plusTimes t (if i.val < 5 then 2 ^ i.val else -31)), y'.2) := by
        rcases bind_some f with ⟨_, _, f, g⟩ | ⟨_, _, f, g⟩
        · exact ⟨_, f, g⟩
        · exact ⟨_, f, pure_some g⟩
      obtain ⟨c, add⟩ := add_bit_spec hm h6 h5 i (by simpa using hk) x.val.deref f' (by simpa using b1) (by simpa using b2)
      simp only [nonces.lifted_loop.body, en, bind_tc_ok, core.result.Result.is_ok, if_true,
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
      rw [show x.val.slice = x.val.deref by apply Slice.ext; simp; rfl]
      refine spec_bind add ?_
      rintro ⟨res, out⟩ ⟨d1, d2⟩
      refine .ret ⟨_, rfl, by rw [g]; exact c, d1, ?_⟩
      subst g
      obtain ⟨_ | _, _⟩ := y' <;> exact d2
    · rintro i k it it' ⟨x, _⟩ err _ hi hk en ⟨rfl, b1, rfl⟩
      simp only [nonces.lifted_loop.body, en, bind_tc_ok, core.result.Result.is_ok, Bool.false_eq_true, if_false]
      exact .ret ⟨_, rfl, trivial, b1, rfl⟩
    · rintro it it' ⟨x, st⟩ en b
      simp only [nonces.lifted_loop.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, b⟩
  rintro ⟨x1, st⟩ ⟨c, d1, d2⟩
  obtain ⟨err | t, s⟩ := y <;> dsimp only at c d1 d2 rest <;> subst c
  · subst d2 rest
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, answer]
  · obtain ⟨rfl, d2⟩ := d2
    obtain ⟨-, g1, g2, g3, -⟩ := giveRing_some rest
    have et := d2 g1 (by omega)
    have lt : t.length = a.2 := by rw [← et, pointsG_length]
    simp [core.result.Result.Insts.CoreOpsTry.branch, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, core.mem.take,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, give_wide_eq rest x1.val (lt ▸ d1) (lt ▸ et), g3, answer]

theorem last_spec (hm : Degree m) (h6 : l.lifted.val.length = 6) (h5 : l.kept.val.length = 5) {d : Usize}
    (e : (do let P ← plan; need (l.x.val < P.nodes.val.length); if d.val = (node P l.x.val).ready.val then nonce m h l : Turn Unit) r = some z) :
    (do let p ← run.Run.impl.plan r; let i ← Plan.ready p l.x; if d = i then nonces.lifted r l else ok (core.result.Result.Ok (), r))
      ⦃ a s => a = answer z.1 ∧ s = z.2 ⦄ := by
  obtain ⟨a, e⟩ := need_bind (plan_bind e)
  simp only [run.Run.impl.plan, Plan.ready, node_eq a, bind_tc_ok]
  split at e <;> rename_i c
  · rw [if_pos (UScalar.eq_of_val_eq c)]; exact lifted_spec hm h6 h5 e
  · rw [if_neg fun f => c (congrArg _ f)]; cases pure_some e; exact .ret ⟨rfl, rfl⟩
theorem work_spec (hm : Degree m) (h6 : l.lifted.val.length = 6) (h5 : l.kept.val.length = 5) {key : Slice U64} (hk : key.val.length = m * 1280)
    (e : inTurn m h l key.val r = some z) : nonces.work r l key ⦃ a s => a = answer z.1 ∧ s = z.2 ⦄ := by
  unfold inTurn at e
  replace e := done_bind e
  unfold nonces.work
  simp only [run.Run.impl.done, bind_tc_ok]
  by_cases c0 : r.done.val = 0
  · have c0' : r.done = 0#usize := UScalar.eq_of_val_eq c0
    simp only [c0, if_true, Nat.zero_ne_one, if_false] at e
    obtain ⟨_, s, f, e⟩ := (calm_joined _).bind e
    rw [if_pos c0']
    refine spec_bind (joined_spec hk f) ?_
    rintro _ ⟨rfl, -⟩
    rw [if_neg (by rw [c0']; decide)]
    exact last_spec hm h6 h5 (c0 ▸ e)
  rw [if_neg fun f => c0 (congrArg _ f), bind_tc_ok]
  by_cases c1 : r.done.val = 1
  · rw [if_pos (UScalar.eq_of_val_eq c1)]
    simp only [c1, Nat.one_ne_zero, if_true, if_false] at e
    obtain ⟨θ, f, e⟩ := (Reads.mapM fun _ _ => (reads_told _).then reads_numbers).bind e
    step with odd_spec h6 f as ⟨b, hb⟩
    split at e <;> rename_i o
    · rw [if_pos (hb.2 o)]
      rcases bind_some e with ⟨_, _, f, rfl⟩ | ⟨_, _, f, -⟩ <;> cases f
      exact .ret ⟨rfl, rfl⟩
    · rw [if_neg (mt hb.1 o)]
      exact last_spec hm h6 h5 (c1 ▸ e)
  · rw [if_neg fun f => c1 (congrArg _ f)]
    simp only [c0, c1, if_false] at e
    exact last_spec hm h6 h5 e

theorem turn_spec {sh} {b : nonces.Batch} (hs : FitShare sh) (hb : Shaped sh.group.profile b.layout) (e : turn sh b.layout b.run = some z) :
    nonces.Batch.work b sh ⦃ a b' => a = answer z.1 ∧ b' = ⟨z.2, b.layout⟩ ⦄ := by
  have hp := hs.group.row
  have ls : b.layout.slots.val.length ≤ sh.ring.val.length := by rw [hb.slots.1, hs.ring.1]; simp [filled]
  replace e := plan_bind e
  rw [forM_fold] at e
  unfold nonces.Batch.work nonces.Batch.work_loop
  refine spec_bind (Pₘ := fun s : run.Run × core.result.Result Unit Abort => s = (z.2, answer z.1)) ?_ (by rintro _ rfl; exact .ret ⟨rfl, rfl⟩)
  refine loop_turns _ _ _ (fun _ s t r => s = (r, answer t)) _ _ _ _ (by simp [ls]) e rfl ?_ ?_ ?_
  · rintro i k it it' _ t r x y hi hx en rfl f
    obtain rfl : k = i.val := by simpa using hi.symm
    obtain ⟨x1, x2⟩ := List.getElem?_zip_eq_some.1 hx
    have m1 := hb.slots.2 _ (List.mem_of_getElem? x1)
    simp only [nonces.Batch.work_loop.body, en, bind_tc_ok, pair_eq, cell_eq x1, cell_eq x2]
    simp only [answer, core.result.Result.is_ok, if_true, bind_tc_ok]
    refine spec_bind (work_spec hp.cores.degree.1 m1.1 m1.2 (key := x.2.deref) (by simpa using (hs.ring.2 _ (List.mem_of_getElem? x2)).1)
      (by simpa using f)) ?_
    rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    exact .ret ⟨_, rfl, rfl⟩
  · rintro i k it it' _ err r hi hk en rfl
    simp [nonces.Batch.work_loop.body, en, answer, core.result.Result.is_ok]
  · rintro it it' _ en rfl
    simp [nonces.Batch.work_loop.body, en]
theorem step_spec [X : serac.Ext] {sh} {b : nonces.Batch} {k reply a} (hs : FitShare sh) (hb : Shaped sh.group.profile b.layout)
    (e : round (turn sh b.layout) b.run k reply = ok (some a)) : nonces.Batch.step b sh k reply ⦃ r b' => r = a.1 ∧ b' = ⟨a.2, b.layout⟩ ⦄ := by
  unfold nonces.Batch.step
  rcases round_cases e with ⟨err, s, f, rfl⟩ | ⟨u, s, z, f, g, rest⟩ <;> rw [f]
  · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  obtain ⟨⟨_, _⟩, w, rfl, rfl⟩ := spec_imp_exists (turn_spec (b := ⟨s, b.layout⟩) hs hb g)
  obtain ⟨err | _, s'⟩ := z
  · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, nonces.Batch.checked, w, answer, core.result.Result.is_err, rest.1, rest.2]
  · obtain ⟨a1, a2⟩ := a
    simp [core.result.Result.Insts.CoreOpsTry.branch, nonces.Batch.checked, w, answer, core.result.Result.is_err, show _ = ok (a1, a2) from rest]

end Refine.Serac.Proof.Nonces
