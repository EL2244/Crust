import Refine.NunatakCores.Proof.Layout.Runs.Shape
/-! # Origins, empty slots and the last round of g -/
noncomputable section
namespace Refine.NunatakCores.Proof.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
open Refine.SeedEngine.Batch.Build (vec)
variable {p : Profile} {o : items.Order}

/-- The counts of the entries E by side. -/
def Counts (E : List (ℕ × Bool)) (a : Array Usize 2#usize) (b : Bool) : Prop := nats a.val = [E.count (0, b), E.count (1, b)]
def before (o : items.Order) (k i : ℕ) := entries ((carries o).take k ++ [(carries o)[k]!.take i])
theorem before_succ {k i} (hi : i < (carries o)[k]!.length) : before o k (i + 1) = before o k i ++ [(min i 1, ((carries o)[k]!)[i]!)] := by
  simp only [before, entries, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.mapIdx_concat, List.length_take_of_le hi.le, getElem!_pos _ i hi]
theorem before_zero (k) : before o k 0 = entries ((carries o).take k) := by simp [before, entries]
theorem before_all {k} (hk : k < (carries o).length) : before o k (carries o)[k]!.length = entries ((carries o).take (k + 1)) := by
  rw [before, List.take_length, List.take_add_one, List.getElem?_eq_getElem hk, getElem!_pos (carries o) k hk]; rfl
theorem count_true (l : List (List Bool)) : (entries l).countP (·.2) = (entries l).count (0, true) + (entries l).count (1, true) := by
  have h : ∀ x ∈ entries l, x.1 ≤ 1 := by
    intro x hx
    obtain ⟨a, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, -, rfl⟩ := List.mem_mapIdx.1 hx
    exact min_le_right ..
  generalize entries l = E at h
  induction E with
  | nil => rfl
  | cons x E ih =>
    obtain ⟨a, b⟩ := x
    have := h (a, b) (by simp)
    rw [List.countP_cons, List.count_cons, List.count_cons, ih fun y hy => h y (by simp [hy])]
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    all_goals cases b <;> simp <;> omega
theorem Counts.get {E a b} (h : Counts E a b) : ∃ x y, a.val = [x, y] ∧ x.val = E.count (0, b) ∧ y.val = E.count (1, b) := by
  obtain ⟨x, y, e⟩ := List.length_eq_two.1 (show a.val.length = 2 by simp)
  simp only [Counts, e, nats, List.map, List.cons.injEq] at h
  exact ⟨x, y, e, h.1, h.2.1⟩

theorem two_get {α : Type} {a : Array α 2#usize} {x y} (h : a.val = [x, y]) : a.index_usize 0#usize = ok x ∧ a.index_usize 1#usize = ok y := by
  constructor <;> simp [Array.index_usize, h]

theorem origins_inner (hp : Row p) (ho : Short p o) (k n : Usize) (hk : k.val < attempts o) (hn : n.val = (carries o)[k.val]!.length)
    (new old : Array Usize 2#usize) (h1 : Counts (before o k.val 0) new false) (h2 : Counts (before o k.val 0) old true) :
    layout.origins_loop0_loop0 ⟨0#usize, n⟩ o.attempts new old k (alloc.vec.Vec.new _) ⦃ a b v =>
      Counts (before o k.val n.val) a false ∧ Counts (before o k.val n.val) b true ∧ v.val = (List.range n.val).map (origin o k.val) ⦄ := by
  unfold layout.origins_loop0_loop0
  have hk' : k.val < o.attempts.val.length := hk
  have ek : (carries o)[k.val]! = o.attempts.val[k.val].val.map (·.isSome) := by simp [carries, hk']
  refine index_loop _ (fun i (s : _ × _ × alloc.vec.Vec Origin) => Counts (before o k.val i) s.1 false ∧ Counts (before o k.val i) s.2.1 true ∧
    s.2.2.val = (List.range i).map (origin o k.val)) _ _ _ _ (by simp) ⟨h1, h2, rfl⟩ ?_ ?_
  · rintro i it it' ⟨a, b, v⟩ hi e ⟨h1, h2, h3⟩
    obtain ⟨a0, a1, ea, ha0, ha1⟩ := h1.get
    obtain ⟨b0, b1, eb, hb0, hb1⟩ := h2.get
    dsimp only at ea eb h3
    have big := before_le hp ho k.val i.val
    have c (y) : (before o k.val i.val).count y ≤ 455 := (List.count_le_length (a := y)).trans big
    have c0 := c (0, true); have c1 := c (1, true); have c2 := c (0, false); have c3 := c (1, false)
    have hl : i.val < o.attempts.val[k.val].val.length := by simpa [ek] using hi.trans_eq hn
    have hv : v.val.length = i.val := by simp [h3]
    have hs : n.val ≤ 7 := by
      have := ho.2 _ (List.getElem_mem hk'); have := hp.block_eq; simp [ek] at hn; omega
    have ei : ((carries o)[k.val]!)[i.val]! = (o.attempts.val[k.val].val[i.val]).isSome := by simp [ek, hl]
    have t := count_true ((carries o).take k.val ++ [(carries o)[k.val]!.take i.val])
    simp only [layout.origins_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨side, hside⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have es : side.val = min i.val 1 := by
      rw [hside]; by_cases z : 0 < i.val <;> simp [z] <;> omega
    have ey : ((carries o)[k.val]!)[i.val]! = y.isSome := by rw [ei, hy]; simp only [hx]
    have eo : origin o k.val i.val = if y.isSome then .Carried (word ((before o k.val i.val).count (side.val, true)))
        (word (b0.val + b1.val)) else .New (word ((before o k.val i.val).count (side.val, false))) := by
      simp only [origin, ey, es, t, hb0, hb1, before]
    have ec (a : Array Usize 2#usize) (b) : Counts (before o k.val (i.val + 1)) a b ↔ Counts (before o k.val i.val ++ [(side.val, y.isSome)]) a b := by
      rw [before_succ (hn ▸ hi), ey, es]
    have er : (List.range (i.val + 1)).map (origin o k.val) = v.val ++ [origin o k.val i.val] := by simp [List.range_succ, h3]
    clear hy hx ei ey t hside
    obtain rfl | rfl : side = 0#usize ∨ side = 1#usize := by scalar_tac
    all_goals
      clear es
      cases y
      all_goals
        simp only [core.option.Option.is_some, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_true, if_false,
          (two_get ea).1, (two_get ea).2, (two_get eb).1, (two_get eb).2, bind_tc_ok] at eo ec ⊢
        step*
        refine ⟨_, rfl, (ec _ _).2 ?_, (ec _ _).2 ?_, ?_⟩
        · simp [nats, Counts, *]
        · simp [nats, Counts, *]
        · rw [er, eo]; simp only [*]; congr <;> exact word_eq (by simp [*])
  · rintro it it' ⟨a, b, v⟩ e h
    simpa [layout.origins_loop0_loop0.body, e] using h

theorem origins_runs (hp : Row p) (ho : Short p o) : layout.origins o ⦃ v a b => lists v.val = origins o ∧
    nats a.val = [tally o 0 false, tally o 1 false] ∧ nats b.val = [tally o 0 true, tally o 1 true] ⦄ := by
  unfold layout.origins layout.origins_loop0
  have := ho.1
  refine index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec Origin) × _ × _) => lists s.1.val = (origins o).take k ∧
    Counts (entries ((carries o).take k)) s.2.1 false ∧ Counts (entries ((carries o).take k)) s.2.2 true) _ _ _ _ (by simp)
    ⟨rfl, by simp [Counts, nats, entries], by simp [Counts, nats, entries]⟩ ?_ ?_
  · rintro k it it' ⟨v, a, b⟩ hk e ⟨h1, h2, h3⟩
    have hk' : k.val < o.attempts.val.length := by simpa using hk
    have hc : k.val < (carries o).length := by rwa [carries_length]
    have hv : v.val.length ≤ k.val := by simpa [lists] using (congrArg List.length h1).trans_le (List.length_take_le ..)
    simp only [layout.origins_loop0.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have hn : x.len.val = (carries o)[k.val]!.length := by simp [carries, hk', hx]
    step with origins_inner hp ho k x.len hk' hn a b (before_zero (o := o) _ ▸ h2) (before_zero (o := o) _ ▸ h3) as ⟨a', b', w, g1, g2, g3⟩
    have : attempts o = o.attempts.val.length := rfl
    step as ⟨v', hv'⟩
    rw [hn, before_all hc] at g1 g2
    refine ⟨_, rfl, ?_, g1, g2⟩
    dsimp only at h1 ⊢
    rw [hv', List.take_add_one, ← h1, origins, List.getElem?_mapIdx, List.getElem?_eq_getElem hc]
    simp [lists, g3, hn, hc]
  · rintro it it' ⟨v, a, b⟩ e ⟨h1, h2, h3⟩
    have : (alloc.vec.Vec.len o.attempts).val = (carries o).length := by simp [carries]
    rw [this, List.take_length] at h2 h3
    rw [this, List.take_of_length_le (by simp [origins])] at h1
    simp only [layout.origins_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, h2, h3⟩

theorem vec_nil' {α : Type} : vec ([] : List α) = alloc.vec.Vec.new α := vec_eq' rfl
theorem pairs_vec {v : alloc.vec.Vec (Usize × Usize)} {l} (h : pairs v = l) : vec (l.map fun x => (word x.1, word x.2)) = v := by
  subst h; exact vec_eq' (by simp [pairs, Function.comp_def])
theorem slot_runs' (W : Words64) (hp : Cores p) (s : Usize) (hs : s.val < p.slots.val) : layout.Slot.new p s ⦃ l => l = blank p s.val none none ⦄ := by
  unfold layout.Slot.new
  have e0 : profile.NONCE.val = 1280 := by simp [profile.NONCE]
  step with runs_spec' W _ s hp (.inl e0) hs as ⟨v, hv⟩
  step with block_spec' hp as ⟨b, hb⟩
  step with runs_spec' W _ s hp (.inr hb) hs as ⟨w, hw⟩
  rw [e0] at hv; rw [hb] at hw
  have := hp.block_eq
  have h0 : placesIn p 0 s.val ≤ 1280 := inSlot_length ..
  have h1 : placesIn p 1 s.val ≤ block p := inSlot_length ..
  have e1 : (spread (pairs v)).length = placesIn p 0 s.val := by rw [hv, hp.spread_runs (.inl rfl) hs]; rfl
  have e2 : (spread (pairs w)).length = placesIn p 1 s.val := by rw [hw, hp.spread_runs (.inr rfl) hs]; rfl
  simp only [show Array.index_usize (Array.make 2#usize [v, w]) 0#usize = ok v from rfl,
    show Array.index_usize (Array.make 2#usize [v, w]) 1#usize = ok w from rfl, bind_tc_ok]
  step with count_spec W v (by omega) as ⟨i, hi⟩
  step with count_spec W w (by omega) as ⟨j, hj⟩
  obtain rfl := word_eq (hi.trans e1); obtain rfl := word_eq (hj.trans e2)
  simp only [blank, size, if_true, one_ne_zero, if_false, pairs_vec hv, pairs_vec hw, vec_nil']
theorem slot_runs (W : Words64) (hp : Row p) (s : Usize) (hs : s.val < p.slots.val) : layout.Slot.new p s ⦃ l => l = blank p s.val none none ⦄ :=
  slot_runs' W (.inl hp) s hs

@[step] theorem max_spec (a b : Usize) : core.cmp.Ord.max.trait_default core.cmp.OrdUsize a b ⦃ r => r.val = max a.val b.val ⦄ := by
  step*
theorem rounded_runs {c c' : circuit.Builder} {l : Slot} {out} (h : ∀ x ∈ l.nonces, x.g.val.length = 3)
    (e : (l.nonces.elim [] (·.g.val)).mapM (fun u => look (Program.ready_public · u)) c = ok (out, c')) :
    c' = c ∧ layout.rounded c l ⦃ r => r.val = out.foldr max 0 ⦄ := by
  refine ⟨(mapM_same (fun _ _ _ _ e => (look_ok e).choose_spec.2.2) e).1, ?_⟩
  unfold layout.rounded
  cases hl : l.nonces with
  | none => rw [hl] at e; obtain ⟨rfl, -⟩ := pure_ok e; simp
  | some x =>
    rw [hl] at e h
    unfold layout.rounded_loop
    refine sim_mapM stepsSize _ _ _ _ _ e (fun pre d s => d = c ∧ s.val = pre.foldr max 0) (by simp [h x rfl]) ⟨rfl, rfl⟩ ?_ ?_
    · rintro i it it' s pre hk _ y d hi n ⟨rfl, hs⟩ e
      obtain ⟨z, e1, rfl, rfl⟩ := look_ok e
      simp only [layout.rounded_loop.body, n, bind_tc_ok]
      simp at hk hi
      step as ⟨u, hu⟩
      simp only [hu, hi, show x.g.val[pre.length] = (Option.elim (some x) [] (·.g.val))[pre.length] from rfl, e1, bind_tc_ok]
      step as ⟨m, hm⟩
      have := Batch.Build.most_append pre [z.val]
      simp only [Batch.Build.most] at this
      exact ⟨_, rfl, by rw [this, hm, hs]; simp⟩
    · rintro it it' s n ⟨-, hs⟩
      simpa [layout.rounded_loop.body, n] using hs

end Refine.NunatakCores.Proof.Lay
