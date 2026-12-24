import Refine.GlazeJoined.Proof.Pool.Link
/-! # The reply to Link in src/listing.rs, the ready pool and a new member -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeJoined.Pooled.Sn
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust moulin_mpc glaze_joined
open Refine.MoulinUnaided.Wire (Wide asks ok_bind err_bind check_eq same_spec vec_at vec_clone Ends)
open Refine.Glaze (F Four cshake stream digest two eight four fp fourOf strs text Runs Canon Holds drawF draws)
open Refine.Mldsa (read Gives)
attribute [local irreducible] Glaze.Runs

theorem all_snoc {α : Type} (t : List (Option α)) (y : Option α) : (t ++ [y]).mapM id = t.mapM id >>= fun u => y.map fun v => u ++ [v] := by
  rw [List.mapM_append]; cases t.mapM id <;> cases y <;> rfl
theorem all_length {α : Type} {t : List (Option α)} {u} (h : t.mapM id = some u) : u.length = t.length := by
  induction t generalizing u with
  | nil => cases h; rfl
  | cons y t ih =>
    simp only [List.mapM_cons, id, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, z, hz, rfl⟩ := h
    simp [ih hz]
theorem zip_snoc {α β : Type} [Inhabited α] (l : List α) (u : List β) (v : β) (h : u.length < l.length) : l.zip (u ++ [v]) = l.zip u ++ [(l[u.length]!, v)] := by
  induction u generalizing l with
  | nil => cases l <;> simp_all
  | cons b u ih => cases l with
    | nil => simp at h
    | cons c l => simpa using ih l (by simpa using h)
variable [X : glaze_joined.Ext] (w : Wide)
include w
theorem read_four_spec (b : Slice U8) (hb : b.length < 2 ^ 32) : listing.read_four b ⦃ r => r.map fourOf = (unpackF 4 (bytes b.val)).map four ∧ ∀ t ∈ r, Words t.val ⦄ := by
  have hB : (bytes b.val).length < 2 ^ 32 := by simpa using hb
  unfold listing.read_four glaze_proof.pack.Reader.new
  simp only [bind_tc_ok]
  refine spec_bind (Glaze.Argument.fp_spec (w64 w) hB (s := some 0) ⟨b, 0#usize, true⟩ ⟨rfl, rfl, rfl, by simp⟩) fun ⟨x0, r0⟩ g0 =>
    spec_bind (Glaze.Argument.fp_spec (w64 w) hB r0 g0.1) fun ⟨x1, r1⟩ g1 => spec_bind (Glaze.Argument.fp_spec (w64 w) hB r1 g1.1) fun ⟨x2, r2⟩ g2 =>
    spec_bind (Glaze.Argument.fp_spec (w64 w) hB r2 g2.1) fun ⟨x3, r3⟩ g3 => spec_bind (Glaze.Argument.end_spec' (w64 w) hB r3 g3.1) fun ⟨c, _⟩ hc => ?_
  simp only [Std.uncurry_apply_pair, Glaze.Argument.Got] at g0 g1 g2 g3 hc ⊢
  rw [unpackF_eq, Glaze.Argument.many]
  simp only [draws_succ', Glaze.draws, Option.bind_eq_bind, Option.bind_some, pure]
  generalize Glaze.Argument.element (bytes b.val) = el at *
  have no {o : Option (List F × ℕ)} (h : c = false) (e : (o.bind fun x => if Ended (bytes b.val) (some x.2) then some x.1 else none) = none) :
      (if c = true then ok (some (Array.make 4#usize [x0, x1, x2, x3])) else ok none) ⦃ r => r.map fourOf =
        (o.bind fun x => if Ended (bytes b.val) (some x.2) then some x.1 else none).map four ∧ ∀ t ∈ r, Words t.val ⦄ := by
    rw [h, e]; exact (spec_ok _).2 ⟨rfl, nofun⟩
  rcases e0 : el 0 with _ | ⟨y0, a0⟩ <;> simp only [e0, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none] at g0 g1 g2 g3 hc ⊢
  · exact no (o := none) (by simpa using hc) rfl
  rcases e1 : el a0 with _ | ⟨y1, a1⟩ <;> simp only [e1, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none] at g1 g2 g3 hc ⊢
  · exact no (o := none) (by simpa using hc) rfl
  rcases e2 : el a1 with _ | ⟨y2, a2⟩ <;> simp only [e2, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none] at g2 g3 hc ⊢
  · exact no (o := none) (by simpa using hc) rfl
  rcases e3 : el a2 with _ | ⟨y3, a3⟩ <;> simp only [e3, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none] at g3 hc ⊢
  · exact no (o := none) (by simpa using hc) rfl
  replace hc : c = true ↔ Ended (bytes b.val) (some a3) := hc
  have p0 := g0.2 _ rfl; have p1 := g1.2 _ rfl; have p2 := g2.2 _ rfl; have p3 := g3.2 _ rfl
  split
  · rename_i k
    rw [if_pos (hc.1 k)]
    refine (spec_ok _).2 ⟨by simp [fourOf, p0.2, p1.2, p2.2, p3.2], ?_⟩
    rintro _ ⟨⟩ y hy
    simp only [Array.make, Array.from_val, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    exacts [p0.1, p1.1, p2.1, p3.1]
  · rename_i k
    rw [if_neg fun z => k (hc.2 z)]; exact (spec_ok _).2 ⟨rfl, nofun⟩
variable {a : Ask} (ok' : Sane a) {x : listing.Lister} {m : Member}
include ok'
section
variable (s : SettingIs a x.setting) (hl : text x.list = m.list ∧ m.list.length = a.set.length * a.entry) {p : Usize} (hp : p.val < a.set.length)
include s hl hp
theorem nodes_spec : x.nodes p ⦃ v => text v = ((cut a.entry a.set.length m.list)[p.val]!).take (a.L.block.hash * a.blocks) ∧
    v.val.length = a.L.block.hash * a.blocks ⦄ := by
  have big : Usize.max = 2 ^ 64 - 1 := w
  have := ok'.entry; have eh := s.layout.block.hash
  have room : a.set.length * a.entry ≤ 128 * 2 ^ 23 := Nat.mul_le_mul ok'.few.2 ok'.entry.2
  have r2 : a.entry * (p.val + 1) ≤ a.set.length * a.entry := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hp
  have le : a.L.block.hash * a.blocks ≤ a.entry := by unfold Ask.entry; omega
  have ll : x.list.val.length = a.set.length * a.entry := by rw [← hl.2, ← hl.1, text, bytes_length]
  rw [mul_add] at r2
  unfold listing.Lister.nodes
  refine spec_bind (entry_spec w ok' s) fun en hen => spec_bind (Usize.mul_spec (by rw [hen]; omega)) fun i hi =>
    spec_bind (Usize.mul_spec (by rw [eh, s.blocks]; omega)) fun j hj => spec_bind (Usize.add_spec (by rw [hi, hj, hen, eh, s.blocks]; omega)) fun k hk => ?_
  rw [hen] at hi; rw [eh, s.blocks] at hj
  refine spec_bind (piece (y := x.list.slice) (by show _ ∧ _ ≤ x.list.val.length; omega)) fun u ⟨hu, lu⟩ => spec_mono (to_vec_spec _) fun v hv => ⟨?_, by rw [hv]; simp only [Slice.length] at lu; omega⟩
  rw [text, hv, hu, cut_at _ _ _ hp, List.take_take, min_eq_left le, ← hl.1, hi, show k.val - a.entry * p.val = a.L.block.hash * a.blocks by omega]; rfl
theorem accepts_runs (es : bytes x.pool.sid.val = m.pool.sid ∧ bytes x.pool.toss.val = m.pool.toss) (lt : x.pool.ties.val.length = a.set.length) (y : Slice U8)
    (hy : y.length = a.tied) : Runs (x.accepts p y) (m.accepts cshake a p.val (bytes y.val)) fun r z => (r.1 = true ↔ z.isSome) ∧
      ∃ T, r.2 = { x with pool := { x.pool with ties := T } } ∧ (T = x.pool.ties ∨ ∃ t, Words t.val ∧ T = x.pool.ties.set p t) ∧
        ∀ v ∈ z, ∃ t, fourOf t = v ∧ T = x.pool.ties.set p t := by
  have big : Usize.max = 2 ^ 64 - 1 := w
  have := ok'.entry; have ek := s.layout.key.hash; have := ok'.proof; have := ok'.hash.2
  have room : a.set.length * a.entry ≤ 128 * 2 ^ 23 := Nat.mul_le_mul ok'.few.2 ok'.entry.2
  have r2 : a.entry * (p.val + 1) ≤ a.set.length * a.entry := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hp
  have ee : a.entry = a.L.block.hash * a.blocks + a.L.key.hash + 64 := rfl
  have et : a.tied = 22 + a.L.keyProof := rfl
  have ll : x.list.val.length = a.set.length * a.entry := by rw [← hl.2, ← hl.1, text, bytes_length]
  have f : listing.FOUR.val = 22 := by unfold listing.FOUR; rfl
  have := ok'.few
  rw [mul_add] at r2
  unfold listing.Lister.accepts Member.accepts
  refine Runs.step (spec_mono (entry_spec w ok' s) fun en hen => Runs.step (spec_mono (Usize.add_spec (by simp; omega)) fun j hj =>
    Runs.step (spec_mono (Usize.mul_spec (by simp [hen, hj, mul_add]; omega)) fun k hk => ?_)))
  simp only [hen, hj, mul_add] at hk
  refine Runs.step (spec_mono (Usize.sub_spec (by simp at hk ⊢; omega)) fun en' ⟨hen', _⟩ => ?_)
  simp at hk hen'
  refine Runs.step ?_; step as ⟨u, hu, lu⟩
  refine Runs.step (spec_mono (read_four_spec w u (by omega)) fun o ⟨ho, wo⟩ => ?_)
  rw [hu, f, List.slice, List.drop_zero, Nat.sub_zero, bytes, List.map_take] at ho
  change _ = (unpackF 4 ((bytes y.val).take 22)).map four at ho
  rcases o with _ | t <;> rcases e : unpackF 4 ((bytes y.val).take 22) with _ | v <;> simp only [e, Option.map_some, Option.map_none, reduceCtorEq] at ho
  · exact Runs.ok ⟨by simp, _, rfl, .inl rfl, nofun⟩
  replace ho : fourOf t = four v := Option.some.inj ho
  have wt := wo t rfl
  simp only [Option.elim, ← ho]
  rw [← alloc.vec.Vec.index_slice_index, vec_at x.setting.set (i := p) (by rw [s.len]; exact hp), bind_tc_ok]
  refine Runs.step ?_; step as ⟨d, hd, hd', hbk⟩
  refine Runs.step (spec_mono (Usize.sub_spec (by omega)) fun i3 ⟨h3, _⟩ => ?_)
  refine Runs.step (spec_mono (piece (y := x.list.slice) (by show _ ∧ _ ≤ x.list.val.length; omega)) fun u2 ⟨hu2, lu2⟩ => ?_)
  have ld : d.1.length = u2.length := by omega
  refine Runs.step ?_; step as ⟨s3, hs3⟩
  refine Runs.step (spec_mono (context_spec _ _ _) fun ctx hc => Runs.step (spec_mono (key_binding_spec _ _ t wt) fun bd hbd => ?_))
  have up := upsilon_runs (w64 w) x.pool.toss x.setting.set.val[p.val]!
  rw [s.at hp, es.2] at up hbd; rw [s.at hp, es.1, key_block] at hc
  refine Runs.bind up fun U _ _ ⟨u1, u2'⟩ => ?_
  subst u1
  rw [← alloc.vec.Vec.index_mut_slice_index, lend x.pool.ties (i := p) (by omega)]
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  refine Runs.step ?_; step as ⟨π, hπ⟩
  have ed : bytes u2.val = ((cut a.entry a.set.length m.list)[p.val]!.drop (a.L.block.hash * a.blocks)).take a.L.key.hash := by
    rw [hu2, cut_at _ _ _ hp, List.drop_take, List.take_take, List.drop_drop, ← hl.1, min_eq_left (by omega), show en'.val - i3.val = a.L.key.hash by omega,
      show i3.val = a.entry * p.val + a.L.block.hash * a.blocks by omega]; rfl
  have lk : u2.val.length = a.L.key.hash := by simp only [Slice.length] at lu2; omega
  have pad : Padded (d.2 s3) (bytes u2.val) := by
    rw [Padded, hbk, hs3, bytes_length, lk, List.setSlice!]
    simp only [Array.repeat_val, List.length_replicate, List.take_zero, List.nil_append, Nat.sub_zero, zero_add, lk, bytes_append,
      show (64#usize).val = 64 from rfl, min_eq_left (show a.L.key.hash ≤ 64 by omega), List.drop_replicate, List.take_of_length_le lk.le]
    simp only [bytes, zeros, List.map_replicate]; rfl
  have vk := ((keyBlocks (w64 w) a.L U u2').2 _ ctx (d.2 s3) bd t π s.layout wt).2 _ pad (by simpa using lk)
  rw [hc, hbd, ed, hπ, f, bytes, List.map_drop] at vk
  refine Runs.bind vk fun b _ _ e => ?_
  subst e
  refine Runs.ok ⟨by cases b <;> simp, _, rfl, .inr ⟨t, wt, rfl⟩, fun v hv => ⟨t, ?_, rfl⟩⟩
  cases b <;> simp at hv; exact hv
end
theorem links_spec (y : Slice glaze_proof.field.Fp) (hy : y.val.length = 4 * a.quartets ∧ Words y.val) (n : Usize) (hn : n.val = a.quartets)
    (v : alloc.vec.Vec Fours) (hv : v.val = []) : listing.Lister.settle_loop4 ⟨0#usize, n⟩ v y ⦃ r => Quads r.val ∧
      r.val.map fourOf = (List.range a.quartets).map fun g => four ((y.val.map fp).drop (4 * g)) ⦄ := by
  have big : Usize.max = 2 ^ 64 - 1 := w
  have := ok'.quartets; have ly := hy.1
  unfold listing.Lister.settle_loop4
  refine index_loop _ (fun k (r : alloc.vec.Vec Fours) => Quads r.val ∧ r.val.map fourOf = (List.range k).map fun g => four ((y.val.map fp).drop (4 * g)))
    _ _ _ _ (by simp) ⟨by simp [hv, Quads], by simp [hv]⟩ ?_ ?_
  · rintro g it it' o hg e ⟨p1, p2⟩
    have lo : o.val.length = g.val := by simpa using congrArg List.length p2
    simp only [listing.Lister.settle_loop4.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩; step as ⟨f0, h0⟩; step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩; step as ⟨f1, h1⟩; step as ⟨i3, hi3⟩; step as ⟨i4, hi4⟩; step as ⟨f2, h2⟩
    step as ⟨i5, hi5⟩; step as ⟨i6, hi6⟩; step as ⟨f3, h3⟩
    refine spec_bind (alloc.vec.Vec.push_spec o _ (by omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, fun t ht => ?_, ?_⟩
    · rw [ho'] at ht
      refine (List.mem_append.1 ht).elim (p1 t) fun q z hz => ?_
      rw [List.mem_singleton.1 q] at hz
      simp only [Array.make, Array.from_val, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact hy.2 _ (by simp only [h0, h1, h2, h3]; exact List.getElem_mem _)
    · rw [ho', List.map_append, p2, List.range_succ, List.map_append, List.map_singleton, List.map_singleton]
      congr 2; funext j
      rw [four_at, four, getElem!_pos (List.drop _ _) _ (by simp; omega), List.getElem_drop, List.getElem_map]
      fin_cases j <;> simp [h0, h1, h2, h3, hi, hi1, hi2, hi3, hi4, hi5, hi6]
  · rintro it it' o e p
    simp only [listing.Lister.settle_loop4.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ p⟩

end Refine.GlazeJoined.Pooled.Sn
