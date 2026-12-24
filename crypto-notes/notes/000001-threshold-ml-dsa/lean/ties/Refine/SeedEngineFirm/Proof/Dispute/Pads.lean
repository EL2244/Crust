import Refine.SeedEngineFirm.Proof.Dispute.PadsUnder
/-! # Step 4 of the search: the pads and covers under a lane -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

variable {g : walk.pads.Under} {p i e : ℕ} {c : Carrier} {sets : List ℕ} {base : field.Base}
/-- The place of the lane in its element. -/
def mineOf (all : List (ℕ × ℕ × ℕ × ℕ)) (p i : ℕ) : ℕ × ℕ × ℕ × ℕ := ((all.filter (·.2.2 = (p, i))).getLast?).getD (0, 0, 0, 0)
theorem mine_spec (h : Under C b g p i c e sets) : walk.pads.Under.mine g ⦃ r => ∃ z0 z1 z2 z3 : Usize, r.val = [z0, z1, z2, z3] ∧
    (z0.val, z1.val, z2.val, z3.val) = mineOf (entries b.P c.load e) p i ⦄ := by
  unfold walk.pads.Under.mine walk.pads.Under.mine_loop
  refine index_loop _ (fun k (r : Array Usize 4#usize) => ∃ z0 z1 z2 z3 : Usize, r.val = [z0, z1, z2, z3] ∧
    (z0.val, z1.val, z2.val, z3.val) = mineOf ((entries b.P c.load e).take k) p i) _ _ _ _ (by simp) ⟨0#usize, 0#usize, 0#usize, 0#usize, rfl, rfl⟩ ?_ ?_
  · intro k it it' o hk e' ho
    have hk : k.val < (entries b.P c.load e).length := by simpa [h.length] using hk
    obtain ⟨z, z0, z1, z2, z3, e1, ez, et⟩ := h.entry k hk
    have no : (z2.val, z3.val) ≠ (p, i) → mineOf ((entries b.P c.load e).take (k.val + 1)) p i = mineOf ((entries b.P c.load e).take k.val) p i := fun n => by
      rw [List.take_succ_eq_append_getElem hk, ← et, mineOf, List.filter_append, List.filter_singleton, decide_eq_false n]; simp [mineOf]
    simp only [walk.pads.Under.mine_loop.body, e', bind_tc_ok]
    refine ok_then e1 (ok_then (four_at ez).2.2.1 ?_)
    split
    · next q =>
      refine ok_then e1 (ok_then (four_at ez).2.2.2 ?_)
      split
      · next q' =>
        refine ok_then e1 ((spec_ok _).2 ⟨_, rfl, z0, z1, z2, z3, ez, ?_⟩)
        rw [List.take_succ_eq_append_getElem hk, ← et, mineOf, List.filter_append, List.filter_singleton,
          decide_eq_true (show (z2.val, z3.val) = (p, i) by rw [q, q', h.place.1, h.place.2.1])]
        simp
      · next q' => exact (spec_ok _).2 ⟨_, rfl, no (fun n => q' (UScalar.eq_of_val_eq ((Prod.mk.inj n).2.trans h.place.2.1.symm))) ▸ ho⟩
    · next q => exact (spec_ok _).2 ⟨_, rfl, no (fun n => q (UScalar.eq_of_val_eq ((Prod.mk.inj n).1.trans h.place.1.symm))) ▸ ho⟩
  · intro it it' o e' ho
    simp only [walk.pads.Under.mine_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [h.length] using ho⟩
/-- The parts of the members of U, by rank. -/
def AreParts (C : Dead R T) (n : ℕ) (l : List (alloc.vec.Vec (Array U64 8#usize))) (z : List (List R)) : Prop :=
  l.length = z.length ∧ ∀ j (hj : j < l.length), l[j].val.length = n ∧ ∀ k (hk : k < l[j].val.length), C.IsPt l[j].val[k] (cell z j k)
theorem added_spec (h : On C I u b) (hb : IsBase C b.P base) (ha : Under C b g p i c e sets) (U : U32) (hU : U.val &&& preparers b.P = U.val)
    {l : Slice (alloc.vec.Vec (Array U64 8#usize))} {z} (hl : AreParts C (entries b.P c.load e).length l.val z) (ll : l.val.length = (listed U.val).length)
    (k s : Usize) (hk : k.val < (entries b.P c.load e).length) (hs : s.val < b.P.terms.slots.val) : walk.pads.added b.P.terms base g U l (k, s) ⦃ r =>
      C.IsPt r ((listed U.val).mapIdx fun j m => C.weight b.P.terms U.val m s.val * factorAt C b.P c.load m (entries b.P c.load e)[k.val] * cell z j k.val).sum ⦄ := by
  have hP := h.valid
  have S := h.laws.smalls hP _ hb
  have lt : U.val < 2 ^ b.P.terms.n.val := (hU ▸ Nat.and_le_right).trans_lt h.staffed.2.2.2.1
  obtain ⟨f1, -, -, -, f2⟩ := ha.all.2.2 _ (List.getElem_mem hk)
  obtain ⟨w, j0, j1, j2, j3, e1, ez, et⟩ := ha.entry k hk
  rw [← et] at f1 f2 ⊢
  unfold walk.pads.added walk.pads.added_loop
  simp only [uncurry_apply_pair]
  refine spec_bind (members_spec U) fun m hm => spec_bind ha.load fun ld hld => ?_
  have lm : m.val.length = (listed U.val).length := by simp [← hm]
  have sl := hld.fields.2.2.2.2.1
  refine index_loop _ (fun q r => C.IsPt r (((listed U.val).mapIdx fun j m => C.weight b.P.terms U.val m s.val *
    factorAt C b.P c.load m (j0.val, j1.val, j2.val, j3.val) * cell z j k.val).take q).sum) _ _ _ _ (by simp) (near_zero h.laws hP hb (by simp [nats])) ?_ ?_
  · intro q it it' o hq e' ho
    have hq : q.val < (listed U.val).length := by simpa [lm] using hq
    obtain ⟨t, e2, et'⟩ := spec_imp_exists (listed_at hm q hq)
    have tn : t.val < b.P.terms.n.val := by
      by_contra n
      have := (mem_listed.1 (et' ▸ List.getElem_mem hq)).2
      rw [Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.1 n)))] at this; cases this
    simp only [walk.pads.added_loop.body, e', bind_tc_ok]
    refine ok_then e2 (ok_then e1 (ok_then (four_at ez).1 ?_))
    refine spec_bind (indicator_spec h.laws hP hb t j0 _ tn (by have := (ha.bundle.1 (ha.packed hk)).1; rwa [← sl] at this) f1) fun f hf => ok_then e2 ?_
    refine spec_bind (S.slot s hs) fun y1 h1 => spec_bind (S.weight U t _ _ lt tn (S.near _ _ h1)) fun y2 h2 => ok_then e1 (ok_then (four_at ez).2.1 ?_)
    refine spec_bind (S.power j1 f2) fun y3 h3 => ?_
    obtain ⟨l1, l2⟩ := hl.2 q.val (by omega)
    step as ⟨o1, eo1⟩
    subst eo1
    step as ⟨o2, eo2⟩
    have h4 : C.IsPt o2 (cell z q.val k.val) := by rw [eo2]; exact l2 _ _
    refine spec_bind (S.mul _ _ _ _ (S.near _ _ h3) (S.near _ _ h4)) fun y5 h5 => spec_bind (S.mul _ _ _ _ (S.near _ _ h2) hf) fun y6 h6 => ?_
    refine spec_bind (S.mul _ _ _ _ (S.near _ _ h6) (S.near _ _ h5)) fun y7 h7 => spec_bind (S.add _ _ _ _ (S.near _ _ ho) (S.near _ _ h7)) fun r hr => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hq), List.sum_append, List.sum_singleton, List.getElem_mapIdx, ← et', factorAt, ← sl,
      h.laws.weight, mul_assoc, mul_assoc, ← mul_assoc]
    exact hr
  · intro it it' o e' ho
    simp only [walk.pads.added_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lm])] at ho⟩
theorem spill_spec (h : On C I u b) (hb : IsBase C b.P base) (ha : Under C b g p i c e sets) (U : U32) (hU : U.val &&& preparers b.P = U.val)
    {l : Slice (alloc.vec.Vec (Array U64 8#usize))} {z} (hl : AreParts C (entries b.P c.load e).length l.val z) (ll : l.val.length = (listed U.val).length)
    (n : Usize) (hn : n.val ≤ 22) : walk.pads.spill b.P.terms base g U l n ⦃ r => let all := entries b.P c.load e; let m := mineOf all p i
      r.map (fun k => (all[k.val]!, k.val)) = (all.zipIdx.find? fun a => a.1 ≠ m ∧ C.coordinate (((listed U.val).mapIdx fun j h =>
        C.weight b.P.terms U.val h m.1 * factorAt C b.P c.load h a.1 * cell z j a.2).sum) m.2.1 n.val ≠ 0) ∧ ∀ k ∈ r, k.val < all.length ⦄ := by
  have S := h.laws.smalls h.valid _ hb
  have db := h.framed.deg_bounds
  unfold walk.pads.spill walk.pads.Under.count walk.pads.spill_loop
  refine spec_bind (mine_spec ha) fun m ⟨m0, m1, m2, m3, ey, et⟩ => ?_
  have ok : m0.val < b.P.terms.slots.val ∧ m1.val < 8 := by
    unfold mineOf at et
    cases q : ((entries b.P c.load e).filter (·.2.2 = (p, i))).getLast? with
    | none => rw [q] at et; obtain ⟨q0, q1, -⟩ : m0.val = 0 ∧ m1.val = 0 ∧ _ := by simpa using et
              have := h.valid.2.2.2.2.1; omega
    | some t =>
      rw [q, Option.getD_some] at et
      obtain ⟨f1, -, -, -, f2⟩ := ha.all.2.2 t (List.mem_filter.1 (List.mem_of_getLast? q)).1
      rw [← et] at f1 f2
      exact ⟨f1, f2.trans_le (by split <;> omega)⟩
  simp only [bind_tc_ok, ← et]
  set P : (ℕ × ℕ × ℕ × ℕ) × ℕ → Bool := fun a => decide (a.1 ≠ (m0.val, m1.val, m2.val, m3.val) ∧ C.coordinate (((listed U.val).mapIdx fun j h =>
    C.weight b.P.terms U.val h m0.val * factorAt C b.P c.load h a.1 * cell z j a.2).sum) m1.val n.val ≠ 0) with eP
  refine span_scan stepsSize _ (fun k => ((entries b.P c.load e).zipIdx.take k).find? P = none) _ _ _ (by simp) ?_ ?_
  · intro k it it' _ hk e' no
    have hk : k.val < (entries b.P c.load e).length := by simpa [ha.length] using hk
    obtain ⟨w, w0, w1, w2, w3, e1, ew, ek⟩ := ha.entry k hk
    have step' : (entries b.P c.load e).zipIdx.take (k.val + 1) = (entries b.P c.load e).zipIdx.take k.val ++ [((entries b.P c.load e)[k.val], k.val)] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hk)]; simp
    have next : P ((entries b.P c.load e)[k.val], k.val) = false → ((entries b.P c.load e).zipIdx.take (k.val + 1)).find? P = none := fun q => by
      rw [step', List.find?_append, no]; simp [q]
    have ne : w ≠ m ↔ (entries b.P c.load e)[k.val] ≠ (m0.val, m1.val, m2.val, m3.val) := by
      rw [← ek, ne_eq, ne_eq, not_iff_not]
      exact ⟨fun q => by subst q; obtain ⟨rfl, rfl, rfl, rfl, -⟩ : w0 = m0 ∧ w1 = m1 ∧ w2 = m2 ∧ w3 = m3 ∧ True := by simpa [ew] using ey
                         rfl,
        fun q => Aeneas.Std.Array.ext _ _ (by simp only [Prod.mk.injEq, ← UScalar.eq_equiv] at q; simp [ew, ey, q])⟩
    simp only [walk.pads.spill_loop.body, e', bind_tc_ok]
    refine ok_then (four_at ey).1 (spec_bind (added_spec h hb ha U hU hl ll k m0 hk ok.1) fun s hs => ok_then e1 ?_)
    refine ok_then (z := decide (w ≠ m)) (by simp [core.array.equality.PartialEqArray.ne, words_eq]) ?_
    split
    · next q =>
      refine ok_then (four_at ey).2.1 (spec_bind (S.coordinate _ _ m1 n hs ok.2 hn) fun t ⟨ht, _⟩ => ?_)
      split
      · next q' =>
        refine (spec_ok _).2 (.inr ⟨_, rfl, ?_, fun _ e => Option.some.inj e ▸ hk⟩)
        have yes : P ((entries b.P c.load e)[k.val], k.val) = true := decide_eq_true ⟨ne.1 (of_decide_eq_true q), by rw [← ht]; scalar_tac⟩
        rw [← List.take_append_drop (k.val + 1) (entries b.P c.load e).zipIdx, step', List.find?_append, List.find?_append, no]
        simp [yes, hk]
      · next q' => exact (spec_ok _).2 (.inl ⟨rfl, next (decide_eq_false fun r => r.2 (by rw [← ht]; scalar_tac))⟩)
    · next q => exact (spec_ok _).2 (.inl ⟨rfl, next (decide_eq_false fun r => q (decide_eq_true (ne.2 r.1)))⟩)
  · intro it it' e' no
    simp only [walk.pads.spill_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [List.take_of_length_le (by simp [ha.length])] at no; exact no.symm, by simp⟩
theorem parts_on_spec {n} {l : Slice (alloc.vec.Vec (Array U64 8#usize))} {z} (hl : AreParts C n l.val z) (k : Usize) (hk : k.val < n) :
    walk.pads.parts_on l k ⦃ r => List.Forall₂ C.IsPt r.val (column z k.val) ⦄ := by
  unfold walk.pads.parts_on walk.pads.parts_on_loop
  refine spec_mono (SeedEngineFirm.Proof.push_loop (·.val) _ (fun j d => C.IsPt d (cell z j k.val)) (fun _ _ => True) _ _ _ (by simp) trivial ?_ ?_) ?_
  · intro j it it' out _ hj e lo _
    have hj : j.val < l.val.length := by simpa using hj
    obtain ⟨l1, l2⟩ := hl.2 _ hj
    have := l.property
    simp only [walk.pads.parts_on_loop.body, e, bind_tc_ok]
    step as ⟨q, eq⟩
    subst eq
    step as ⟨w, ew⟩
    step as ⟨out', eo⟩
    exact ⟨out', w, rfl, eo, by rw [ew]; exact l2 _ _⟩
  · intro it it' out e
    simp [walk.pads.parts_on_loop.body, e]
  rintro r ⟨-, m, e, hm⟩
  rw [e, column_eq, List.forall₂_map_right_iff, ← hl.1]
  simpa [List.range_eq_range'] using hm

variable {a : walk.Walk T} {W : Walk R} {d : walk.Desk} {x : Slice (Option (alloc.vec.Vec U8))} {y : List Bytes}
theorem differ_spec (h : OnTest C I u v) (ha : Idle C a v W) (hc : IsCache cache v.toSeen) (hg : Under C v.toSeen g p i c e sets) (hx : Answered x y)
    {U t l} (hU : U &&& preparers v.P = U) (hs : Safe y U sets.length 32 0 t) (hl : Hears y sets t l) :
    walk.pads.Walk.differ I a u g t.other x ⦃ r a' => Moves C v ((otherClaim l).elim (stop W .order) fun z => let f := (firstClaim l z.1).getD (0, [])
      toKey v W p i z.1 (2 ^ f.1 + 2 ^ z.2.1) f.2 z.2.2) r a' cache ⦄ := by
  unfold walk.pads.Walk.differ
  rw [← hl.2.1]
  cases eo : t.other with
  | none => exact (spec_ok _).2 (ha.stuck hc)
  | some o =>
    obtain ⟨k, s, s'⟩ := o
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hs.2.2 _ eo
    have f := hl.2.2 _ eo
    have lk := hg.keys.1
    have lt := (mem_listed.1 k4).1
    have lt' := (mem_listed.1 k5).1
    dsimp only at k1 k6 f
    simp only [Option.map_some, Option.elim_some, f, Option.getD_some, uncurry_apply_pair, lift, bind_tc_ok]
    refine spec_bind (said_spec hx k2) fun z hz => ?_
    step as ⟨z1, e1⟩
    refine spec_bind (said_spec hx k3) fun z' hz' => ?_
    step as ⟨z2, e2⟩
    step as ⟨B, eB⟩
    refine spec_bind (one_shift _ lt) fun i2 h2 => spec_bind (one_shift _ lt') fun i3 h3 => ?_
    have two : (i2 ||| i3).val = 2 ^ s.by.val ||| 2 ^ s'.by.val := by rw [UScalar.val_or, h2, h3]
    have sub : ∀ j ∈ listed U, (preparers v.P).testBit j := fun j m => by
      have := (mem_listed.1 m).2; rw [← hU, Nat.testBit_and] at this; exact (Bool.and_eq_true _ _ ▸ this).2
    have eB' : B.val = sets[k.val]! := by rw [← hg.sets.1, nats_get (by omega), eB]
    have hc' := cap_eq
    have c1 := h.framed.steps _ hg.lane.1
    have c2 := h.framed.lengths.2.1
    have := quarrel_move h ha hc (Array.make 3#usize [g.place, g.lane, UScalar.cast .Usize B]) (p := p) (i := i) (B := sets[k.val]!)
      (by simp [nats, hg.place.1, hg.place.2.1, eB']) (by
        have := hg.lane.1; have := hg.lane.2.1; have := c1.2.2.1; have := B.hBounds
        intro n m
        have m : n = g.place ∨ n = g.lane ∨ n = UScalar.cast .Usize B := by simpa using m
        rcases m with rfl | rfl | rfl
        exacts [by rw [hg.place.1]; omega, by rw [hg.place.2.1]; omega, by simpa using this]) (i2 ||| i3)
      ⟨by rw [two, pair_members lt lt', card_pair k6.ne], by rw [two, pair_in (sub _ k4) (sub _ k5)]⟩ z1 z2 ⟨by simpa [e1] using hz.2, by simpa [e2] using hz'.2⟩
    rwa [two, pair_add k6, show bytes z1.val = (padSaid y s).2 by simpa [e1] using hz.1, show bytes z2.val = (padSaid y s').2 by simpa [e2] using hz'.1] at this
theorem pads_step (h : Turn C I d v a W cache x y) {terms} {l : Slice (sums.Value T)} (hw : W.wait = .pads terms)
    (hl : List.Forall₂ (IsValue C (IsWhole (step v.P W.ask.n[0]!).ring)) l.val terms) :
    walk.pads.Walk.padded I a d cache l x ⦃ r a' => Moves C v (onPadsOf C v W (logOf ⟨d.log⟩) terms y) (either r) a' cache ⦄ := by
  have L := h.laws
  have ok := h.ok.wait
  rw [hw] at ok
  obtain ⟨o1, o2, o3, o4, o5⟩ := ok
  have hU : W.asked &&& preparers v.P = W.asked := h.ok.ask.2.2
  have ea : a.asked.val = W.asked := h.idle.1.2.2.2.2.2.1
  have en : nats a.ask.n.val = W.ask.n := congrArg Ask.n h.idle.1.2.2.2.2.1
  have ly : y.length = (listed W.asked).length := h.answers.2.trans (listed_length _).symm
  unfold walk.pads.Walk.padded onPadsOf
  refine spec_bind (members_spec _) fun asked hs => ?_
  step as ⟨p, ep⟩
  step as ⟨i, ei⟩
  have ep : W.ask.n[0]! = p.val := by rw [← en, nats_get (by simp), ep]
  have ei : W.ask.n[1]! = i.val := by rw [← en, nats_get (by simp), ei]
  rw [ea] at hs
  simp only [ep, ei] at o2 o3 o4 o5 hl ⊢
  rw [h.plan]
  refine spec_bind (under_new h.toOn p i o2 o4 o5 ((hU ▸ Nat.and_le_right).trans_lt h.staffed.2.2.2.1) asked.deref (by simpa using hs)) fun o ho => ?_
  cases ec : carrier v.P p.val with
  | none =>
    rw [ec] at ho
    simp only [ho, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame]
    exact (spec_ok _).2 (h.idle.stuck h.cache)
  | some c =>
  rw [ec] at ho
  obtain ⟨g, rfl, hg⟩ := ho
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Option.elim_some]
  refine spec_bind (fromElem_spec _ _ rfl _) fun f ef => ?_
  refine spec_bind (hear_all_spec h.toOn h.log hg h.answers.1 asked.deref (by simpa [← o3] using hs) (by simp [ly, ← hs]) hl o1
    (t := ⟨f, none⟩) ⟨by simp [ef, hg.keys.1], rfl⟩) ?_
  rintro ⟨r, t⟩ hr
  rw [← o3] at hr
  let said (j : ℕ) := saidAt C v p.val i.val c (elementOf c i.val) (setsOf v.P c W.asked) (listed W.asked)[j]! y[j]!
  have es : ((listed W.asked).mapIdx fun j h => saidAt C v p.val i.val c (elementOf c i.val) (setsOf v.P c W.asked) h y[j]!) =
      (List.range y.length).map said := List.ext_getElem (by simp [ly]) fun j h1 _ => by
    simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range, said, getElem!_pos (listed W.asked) j (by simpa using h1)]
  have es' := es
  simp only [saidAt, itemsTo, ← said_eq, elementOf, setsOf] at es'
  rw [es', names_congr (q := fun j => ¬ Gives' C v (logOf ⟨d.log⟩) p.val i.val c (elementOf c i.val) (terms.getD (rank v.P (listed W.asked)[j]!) 0)
    (listed W.asked)[j]! (said j)) fun j hj => by rw [getElem!_pos (List.map said _) j (by simpa [ly] using hj)]; simp only [List.getElem_map, List.getElem_range]; rfl]
  cases r with
  | Err n =>
    obtain ⟨z, B, rfl, eB⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame, bind_tc_ok, uncurry_apply_pair]
    rw [naming, if_neg z]
    exact (spec_ok _).2 (h.idle.stop h.cache eB)
  | Ok all =>
  obtain ⟨z, la, h1, h2, h3⟩ := hr
  rw [naming, if_pos z]
  have parts : AreParts C (entries v.P c.load (elementOf c i.val)).length all.deref.val (((List.range y.length).map said).map (·.elim [] (·.1))) := by
    refine ⟨by simp [la], fun j hj => ?_⟩
    have hj' : j < all.val.length := by simpa using hj
    obtain ⟨q, eq, q1, q2⟩ := h1 j hj'
    have : cell (((List.range y.length).map said).map (·.elim [] (·.1))) j = fun k => q.1.getD k 0 := by
      funext k; simp [cell, List.getElem?_eq_getElem (show j < (List.range y.length).length by simpa [la] using hj'), show said j = some q from eq]
    simp only [deref_val, this]
    exact ⟨q1.length_eq.trans q2, fun k hk => by
      rw [List.getD_eq_getElem _ _ (q1.length_eq ▸ hk)]; exact (List.forall₂_iff_get.1 q1).2 k hk (q1.length_eq ▸ hk)⟩
  simp only [uncurry_apply_pair, L.rings.1, bind_tc_ok]
  refine spec_bind (h.plan ▸ h.base) fun base hb => spec_bind (step_at p o2) ?_
  rintro _ rfl
  refine spec_bind (bits_spec' (h.facts.rings _ o2) h.facts.wires.1) fun n ⟨e1, n22⟩ => ?_
  refine spec_bind (spill_spec h.toOn hb hg a.asked (ea ▸ hU) parts (by simp [la, ea, ly]) n n22) fun s ⟨s1, s2⟩ => ?_
  simp only [ea, e1, mineOf, factorAt, elementOf] at s1
  rw [← s1]
  cases s with
  | none =>
    have ec : ((listed W.asked).zip ((List.range y.length).map said)).flatMap (fun a => a.2.elim [] (·.2.map fun b => (b.1, a.1, b.2.1))) =
        claimsTo said W.asked y.length := by
      rw [claimsTo, show (listed W.asked).zip ((List.range y.length).map said) = (List.range y.length).map fun j => ((listed W.asked)[j]!, said j) from
        List.ext_getElem (by simp [ly]) fun j h1 _ => by simp [List.getElem?_eq_getElem (show j < (listed W.asked).length by simp at h1; omega)], List.flatMap_map]
    simp only [Option.map_none, ec]
    exact spec_bind (differ_spec h.toOnTest h.idle h.cache hg h.answers.1 hU h2 h3) fun ⟨_, _⟩ hm => (spec_ok _).2 hm
  | some k =>
  have hk := s2 k rfl
  obtain ⟨w, w0, w1, w2, w3, e2, ew, ek⟩ := hg.entry k hk
  obtain ⟨-, f1, f2, f3, -⟩ := hg.all.2.2 _ (List.getElem_mem hk)
  have pk := hg.packed hk
  rw [← ek] at f1 f2 f3
  have ek' := (getElem!_pos _ k.val hk).trans ek.symm
  unfold elementOf at ek'
  simp only [Option.map_some, ek']
  refine ok_then e2 (ok_then (four_at ew).2.2.1 ?_)
  have lc : cache.lines.val.length = v.P.steps.val.length := by simpa using congrArg List.length h.cache.2.2.2.1
  step as ⟨o, eo⟩
  have eo : o.map (·.val) = lineOf v.P w2.val := by
    have := congrArg (·[w2.val]?) h.cache.2.2.2.1
    simpa [eo, List.getElem?_eq_getElem (lc ▸ f1), show w2.val < _ from f1] using this
  rw [← eo]
  cases o with
  | none =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame, bind_tc_ok]
    exact (spec_ok _).2 (h.idle.stuck h.cache)
  | some q =>
  obtain ⟨q1, q2⟩ := List.mem_filter.1 (List.mem_of_getLast? eo.symm)
  have q1 := List.mem_range.1 q1
  obtain ⟨q3, q4⟩ := (h.facts.lines _ q1).2.2.2.2.2 _ (of_decide_eq_true q2)
  obtain ⟨-, -, rg, sd, -⟩ := carrier_facts h.facts o2 ec
  obtain ⟨_, _, _, B, -⟩ := (carrier_kinds h.facts o2 ec).2.2.resolve_right fun k => by obtain ⟨_, e⟩ := pk; rw [k.2.1] at e; cases e
  have all' : W.asked = preparers v.P := by rw [o3, ← sd, B.senders]
  simp only [bind_tc_ok, Option.map_some, Option.elim_some]
  refine spec_bind (parts_on_spec parts k hk) fun m hm => ok_then e2 (ok_then (four_at ew).2.2.2 ?_)
  refine spec_bind (put_spec h.idle h.cache a.asked _ _ ea kinds.2.2.2.2.1 (l := [q.val, w3.val]) (y := .part _) (by simp [nats]) hm
    (h.idle.ok (by simp) hU ⟨all', by simp [ByRank, column_length, ly, all', listed_length], by simpa [put] using q1, ?_, by simpa [put, ← q4] using f2⟩))
    fun ⟨_, _⟩ hm => (spec_ok _).2 hm
  have : (line v.P q.val).ring = (step v.P p.val).ring := by rw [← q3, f3, rg]
  simpa [put, this] using (L.classes _ (h.facts.rings _ o2) o5).2 (hg.bundle.1 pk).2.1

end Refine.SeedEngineFirm.Dispute
