import Refine.SeedEngineFirm.Proof.Party.Words
import Refine.SeedEngine.Proof.Draw
/-! # Firm parties: the own elements of a tally -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {r : run.Run} {x : Member} {P : Plan} {k : keys.Keys}

abbrev Held := Usize × Usize × check.slots.Spread

theorem apart_spec (all : alloc.vec.Vec Held) (c : Usize) : run.firm.apart all c ⦃ a b =>
    a.val = all.val.filter (·.1 = c) ∧ b.val = all.val.filter (·.1 ≠ c) ⦄ := by
  simp only [run.firm.apart, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, Std.uncurry_apply_pair]
  have lt := all.property
  unfold run.firm.apart_loop
  refine loop.spec_decr_nat (fun u => u.1.val.length) (fun u => ∃ l, all.val = l ++ u.1.val.reverse ∧ u.2.1.val = l.filter (·.1 = c) ∧
    u.2.2.val = l.filter (·.1 ≠ c)) _ _ _ ?_ ⟨[], by simp [core.slice.Slice.reverse]; rfl, rfl, rfl⟩
  rintro ⟨u, a, b⟩ ⟨l, h1, h2, h3⟩
  simp only at h1 h2 h3
  simp only [run.firm.apart_loop.body]
  step as ⟨o, u', ho, hu⟩
  rcases List.eq_nil_or_concat' u.val with e | ⟨t, ⟨i, j, d⟩, e⟩
  · simp only [ho, e, List.getLast?_nil, spec_ok]
    simp [h1, h2, h3, e]
  have la := (List.length_filter_le (fun y : Held => decide (y.1 = c)) l)
  have lb := (List.length_filter_le (fun y : Held => decide (y.1 ≠ c)) l)
  have ll : l.length < all.val.length := by simp [h1, e]
  simp only [ho, e, List.getLast?_concat, Std.uncurry_apply_pair]
  split <;> rename_i q <;> (try have q' : ¬ i.val = c.val := by simpa [nums] using q) <;> step as ⟨v, hv⟩ <;>
    exact ⟨⟨l ++ [(i, j, d)], by simp [h1, e, hu], by simp [*, List.filter_append], by simp [*, List.filter_append]⟩, by simp [hu, e]⟩

theorem rel_filter {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool} (h : ∀ a b, R a b → p a = q b) {l m}
    (e : List.Forall₂ R l m) : List.Forall₂ R (l.filter p) (m.filter q) := by
  induction e with
  | nil => exact .nil
  | cons a _ ih => rw [List.filter_cons, List.filter_cons, h _ _ a]; split; exacts [.cons a ih, ih]

theorem gap_spec (O : Others) (B : Below) (W : Words64) (F : FirmOk x.plan) (R : Acts r x) (c i : Usize) (hc : c.val < (tallies x.plan).length)
    (hi : i.val < (ringsOf x.plan c.val).length) (nd : (testAt x.plan c.val i.val).gap.val ≠ [] → ∀ l ∈ x.link, GapNeeds x.plan l x.mem) :
    run.firm.Run.gap r c i ⦃ d => IsVec (deg x.plan) 1 (widened (testAt x.plan c.val i.val).ring) x.plan.terms.slots.val d (x.gap c.val i.val) ⦄ := by
  obtain ⟨l, e1, e2, e3⟩ := test_read B c i hc hi
  have T := test_in F hc hi
  simp only [run.firm.Run.gap, R.fixed.1, e1, e2, e3, bind_tc_ok, alloc.vec.Vec.index_slice_index, ringEq_eq, lift, Member.gap]
  generalize testAt x.plan c.val i.val = t at *
  unfold rule.LINK_SUMS rule.SHORT_SUMS
  step as ⟨a, _⟩
  step as ⟨b, _⟩
  have sh : (UScalar.cast_fromBool .Usize (decide (t.ring = .P26))).val = if t.ring = .P26 then 1 else 0 := by
    rw [UScalar.cast_fromBool_val_eq]; split <;> simp [*]
  have : (UScalar.cast_fromBool .Usize (decide (t.ring = .P26))).val < 2 := by rw [sh]; split <;> omega
  step as ⟨u, _⟩
  have one : (UScalar.cast_fromBool .Usize true).val = 1 := by rw [UScalar.cast_fromBool_val_eq]; rfl
  simp only [holds_eq, bind_tc_ok]
  step as ⟨n, hn⟩
  have L := R.link.1
  generalize hl : r.link = l0 at L
  generalize hy : x.link = y at L
  cases L with
  | none => rw [spec_ok]; split <;> exact trivial
  | @some a y L =>
    step as ⟨z, hz⟩
    split <;> rename_i q
    · simp [show t.gap.val = [] by simpa [hz] using q]
    have q : t.gap.val ≠ [] := by simpa [hz] using q
    have lk := (R.link.2 y hy).1
    have ring : gapRing (if t.ring = .P26 then 1 else 0) = widened t.ring := by
      obtain ⟨s, j, g, -⟩ := _root_.not_forall_not.1 (T.blinds.2.1.1.not.1 q)
      rw [← g.2]; unfold gapRing; split <;> simp [widened]
    have := O.gaps _ _ _ a y (UScalar.cast_fromBool .Usize (decide (t.ring = .P26))) n ⟨W, F.toFramed, ((link_rules F).1 lk).2, R.store⟩ L (nd q y hy) (by omega) (by simp [hn, one])
    simpa [q, sh, hn, one, ring] using this

theorem sums_spec (O : Others) (B : Below) (W : Words64) {X : Ext} {aes} (A : Aes X aes) (L : Aligns X) (F : FirmOk x.plan) (R : Acts r x)
    (E : Either k) (fit : x.On k) (c : Usize) (hc : c.val < (tallies x.plan).length) (d : Slice store.Data) {w : List Vec}
    (ld : d.val.length = (ringsOf x.plan c.val).length) (hw : ∀ i < d.val.length,
      IsVec (deg x.plan) 1 (widened (ringsOf x.plan c.val)[i]!) 1 d.val[i]! w[i]! ∧ w[i]!.There) {a} (e : x.sums aes k c.val w = .ok a) :
    run.firm.Run.sums r k c d ⦃ o r' => AreSums (deg x.plan) (ringsOf x.plan c.val) o.val a.1 ∧ Acts r' a.2 ⦄ := by
  obtain ⟨⟨s, es, S⟩, -⟩ := R.firm
  obtain ⟨l, el, hl⟩ := tallies_eq B x.plan
  simp only [Member.sums] at e
  obtain ⟨⟨n1, n2⟩, e⟩ := need_bind.1 e
  obtain rfl := halts_pure.1 e
  generalize hm : (if x.plan.run = true then _ else _ : Mem) = m at *
  have C := F.tallies.2 (tallies x.plan)[c.val]! (by rw [getElem!_pos (tallies x.plan) _ hc]; exact List.getElem_mem hc)
  unfold run.firm.Run.sums
  rw [R.fixed.1, el, bind_tc_ok]
  step as ⟨T, hT⟩
  have hT : T = (tallies x.plan)[c.val]! := by rw [hT, getElem!_pos (tallies x.plan) _ hc]; simp [hl]
  refine spec_bind (Pₘ := fun u => u.1 = x.plan.run ∧ Stands x.plan u.2 m) ?_ ?_
  · split <;> rename_i q
    · rw [if_pos q] at hm
      have ln : T.«name».val < r.names.val.length := by have := n1 q; rw [← R.names, ← hT] at this; simpa using this
      rcases hg : T.regions with ⟨i, j⟩
      simp only [Std.uncurry_apply_pair]
      step as ⟨g, hg'⟩
      have rg := C.ranges
      rw [← hT, hg] at rg
      step with drawsAmong_holds W X aes A L _ k _ _ .RunBlind T.«name» i j g F.draw.1 E.keyed fit.2.2.1 R.store rg.2.1
        (fun a h1 h2 _ _ => rg.2.2.2 a h1 h2) as ⟨u, hu⟩
      refine ⟨q.symm, ?_⟩
      rw [← hm, ← hT, hg, ← R.names]
      convert hu using 2
      · simp [hg', ln]
      · ext a; simp [Among, nums]
    · rw [if_neg q] at hm
      have q : x.plan.run = false := by simpa using q
      step with O.draws W X aes A L _ k _ _ .Blind r.rid (F.batch q).draw.1 (F.batch q).draw.2 E.keyed fit.2.2.1 R.store as ⟨u, hu⟩
      exact ⟨q.symm, by rwa [← hm, ← R.fixed.2.2.2.1]⟩
  rintro ⟨b, u⟩ ⟨rfl, U⟩
  simp only [Std.uncurry_apply_pair, run.firm.Run.state_mut, es, bind_tc_ok]
  step with core.mem.take_spec (alloc.vec.Vec.Insts.CoreDefaultDefault Held) s.spreads (alloc.vec.Vec.new Held) rfl as ⟨v, v1, hv⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
  step with apart_spec as ⟨found, left, hf, hl'⟩
  have wf : List.Forall₂ (IsWork x.plan) found.val (x.works.filter (·.check = c.val)) :=
    hf ▸ rel_filter (fun a b h => by simp [← h.1, nums]) S.works
  have wl : List.Forall₂ (IsWork x.plan) left.val (x.works.filter (·.check ≠ c.val)) :=
    hl' ▸ rel_filter (fun a b h => by simp [← h.1, nums]) S.works
  have R2 := (R.put U).turn (s := s) es (ph := s.phase) S.tally wl (lt_of_le_of_lt (List.length_filter_le ..) R.logs.2.2.2.2.2.2.2)
    S.logs.2.2 R.logs.2.2.2.2.2.2.1 (S.fixed.2.1 ▸ id)
  rw [S.fixed.2.1] at R2
  generalize hr2 : ({ r with plan := x.plan, store := u, firm := some { s with spreads := left } } : run.Run) = r2
  have R2 : Acts r2 { x with mem := m, works := x.works.filter (·.check ≠ c.val) } := by
    rw [← hr2]; convert R2 using 2
    · exact R.fixed.1.symm
    · rw [← S.fixed.2.1]
  have F2 : FirmOk ({ x with mem := m, works := x.works.filter (·.check ≠ c.val) } : Member).plan := F
  have p2 : r2.plan = x.plan := R2.fixed.1
  have me : r2.me.val < x.plan.terms.n.val := by rw [R2.fixed.2.1]; exact me_lt (x := x) F.toFramed R.remains
  have um := umax W
  have l4 : (ringsOf x.plan c.val).length ≤ 4 := by simpa [ringsOf] using C.rings.2.length_le
  -- the element of ring i
  let f (i : ℕ) (u : Work) := u.claims.total x.plan (testAt x.plan c.val i) m x.me
    (({ x with mem := m, works := x.works.filter (·.check ≠ c.val) } : Member).gap c.val i) w[i]!
  let Is (i : ℕ) (a : store.Data) (v : Vec) := IsVec (deg x.plan) 1 (ringsOf x.plan c.val)[i]! 1 a v ∧ v.There
  have inner (i : Usize) (hi : i.val < (ringsOf x.plan c.val).length) (out : alloc.vec.Vec store.Data) (lo : out.val.length ≤ 4) :
      run.firm.Run.sums_loop0_loop0 ⟨0#usize, found.len⟩ r2 c d found out i ⦃ r' o => r' = r2 ∧ ∃ l, o.val = out.val ++ l ∧
        List.Forall₂ (Is i.val) l ((x.works.filter fun u => u.check = c.val ∧ u.ring = i.val).map (f i.val)) ⦄ := by
    obtain ⟨⟨u0, one, lev⟩, nb, ng⟩ := n2 i.val hi
    have split : (x.works.filter fun u => u.check = c.val ∧ u.ring = i.val) = (x.works.filter (·.check = c.val)).filter (·.ring = i.val) := by
      rw [List.filter_filter]; exact List.filter_congr fun u _ => by simp [Bool.and_comm]
    have lf := wf.length_eq
    generalize hx : x.works.filter (·.check = c.val) = xs at *
    unfold run.firm.Run.sums_loop0_loop0
    refine index_loop _ (fun n o => ∃ l, o.val = out.val ++ l ∧ List.Forall₂ (Is i.val) l (((xs.take n).filter (·.ring = i.val)).map (f i.val)))
      _ _ _ _ (by simp) ⟨[], by simp, by simp⟩ ?_ ?_
    · rintro j it it' o hj nx ⟨l, h1, h2⟩
      have hj : j.val < found.val.length := by simpa using hj
      have iw := List.forall₂_iff_get.1 wf |>.2 j.val hj (lf ▸ hj)
      simp only [List.get_eq_getElem] at iw
      obtain ⟨⟨c', i', sp⟩, e0, q⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec found j hj)
      rw [← q] at iw
      simp only [run.firm.Run.sums_loop0_loop0.body, nx, alloc.vec.Vec.index_slice_index, e0, bind_tc_ok, Std.uncurry_apply_pair]
      rw [List.take_succ_eq_append_getElem (lf ▸ hj), List.filter_append, List.map_append]
      split <;> rename_i q'
      swap
      · have : ¬ xs[j.val].ring = i.val := fun a => q' (UScalar.eq_of_val_eq (iw.2.1.trans a))
        exact (spec_ok _).2 ⟨_, rfl, l, h1, by simpa [this] using h2⟩
      have ri : xs[j.val].ring = i.val := iw.2.1.symm.trans (congrArg _ q')
      have same : xs[j.val] = u0 := by
        have : xs[j.val] ∈ xs.filter (·.ring = i.val) := List.mem_filter.2 ⟨List.getElem_mem _, by simpa using ri⟩
        rw [← split, one] at this; simpa using this
      have ci : xs[j.val].check = c.val := by
        have all : ∀ a ∈ xs, a.check = c.val := fun a ha => by rw [← hx] at ha; exact of_decide_eq_true (List.mem_filter.1 ha).2
        exact all _ (List.getElem_mem _)
      obtain ⟨_, e1, e2, e3⟩ := test_read B c i hc hi
      simp only [p2, e1, e2, e3, bind_tc_ok]
      step with gap_spec O B W F2 R2 c i hc hi ng as ⟨g, hg⟩
      have H := iw.2.2.2.2
      rw [ci, ri, same, lev] at H
      have wd := hw i.val (ld ▸ hi)
      rw [getElem!_pos (ringsOf x.plan c.val) _ hi, ring_at hi] at wd
      refine spec_bind (total_spec B W F (test_in F hc hi) R2.store H nb r2.me me hg wd.1 wd.2) fun tm ht => ?_
      step as ⟨y, hy⟩
      rw [hy, ← getElem!_pos d.val _ (ld ▸ hi), ← bind_assoc_eq]
      refine spec_bind ht fun z hz => ?_
      have : (((xs.take j.val).filter (·.ring = i.val))).length ≤ 1 := by
        have := ((List.take_sublist j.val xs).filter (·.ring = i.val)).length_le
        rwa [← split, one] at this
      have := h2.length_eq
      have : o.val.length ≤ 5 := by simp_all; omega
      step as ⟨o', ho⟩
      refine ⟨_, rfl, l ++ [z], by simp [ho, h1], List.rel_append h2 ?_⟩
      rw [R2.fixed.2.1] at hz
      rw [List.filter_cons_of_pos (by simpa using ri), List.filter_nil, same]
      refine .cons ?_ .nil
      change IsVec _ 1 (ringsOf x.plan c.val)[i.val]! 1 z _ ∧ _
      rw [getElem!_pos (ringsOf x.plan c.val) i.val hi, ring_at hi]
      exact hz
    · rintro it it' o nx ⟨l, h1, h2⟩
      simp only [run.firm.Run.sums_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, rfl, l, h1, by rwa [split, ← List.take_length (l := xs), ← lf]⟩
  unfold run.firm.Run.sums_loop0
  let all (n : ℕ) := (List.range n).flatMap fun i => (x.works.filter fun u => u.check = c.val ∧ u.ring = i).map (f i)
  refine index_loop _ (fun n (a : run.Run × alloc.vec.Vec store.Data) => a.1 = r2 ∧ a.2.val.length = n ∧ (all n).length = n ∧
    ∀ i < n, Is i a.2.val[i]! (all n)[i]!) _ _ _ _ (by simp) ⟨rfl, rfl, rfl, nofun⟩ ?_ ?_
  · rintro i it it' ⟨_, o⟩ hi nx ⟨rfl, h1, h2, h3⟩
    have hi : i.val < (ringsOf x.plan c.val).length := by simpa [ld] using hi
    simp only [run.firm.Run.sums_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    simp only at h1 h3
    step with inner i hi o (by omega) as ⟨r', o', e', l, q1, q2⟩
    obtain ⟨⟨u0, one, -⟩, -⟩ := n2 i.val hi
    have nx' : all (i.val + 1) = all i.val ++ [f i.val u0] := by simp only [all, List.range_succ, List.flatMap_append, List.flatMap_singleton, one]; rfl
    rw [one] at q2
    obtain ⟨z, _, hz, ⟨⟩, rfl⟩ := List.forall₂_cons_right_iff.1 q2
    refine ⟨_, rfl, e', by simp [q1, h1], by simp [nx', h2], fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with a | rfl
    · dsimp only
      rw [q1, nx', getElem!_pos _ j (by simp; omega), getElem!_pos _ j (by simp; omega), List.getElem_append_left (by omega),
        List.getElem_append_left (by omega), ← getElem!_pos o.val j, ← getElem!_pos (all i.val) j]
      exact h3 j a
    · dsimp only
      rw [q1, nx', getElem!_pos _ i.val (by simp; omega), getElem!_pos _ i.val (by simp; omega), List.getElem_concat_length h1.symm,
        List.getElem_concat_length h2.symm]
      exact hz
  · rintro it it' ⟨_, o⟩ nx ⟨rfl, h1, h2, h3⟩
    simp only [run.firm.Run.sums_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    simp only [Slice.len_val, Slice.length, ld] at h1 h2 h3
    exact ⟨_, rfl, ⟨h1, h2, fun i h => by rw [← getElem!_pos o.val i h]; exact h3 i (h1 ▸ h)⟩, R2⟩

end Refine.SeedEngineFirm.Proof
