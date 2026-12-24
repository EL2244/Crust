import Refine.SeedEngine.Proof.Plan.Tails
/-! # Guards, and the parties that seal -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof
open Common (Bytes)
variable (P : Plan)

theorem besides_eq (U j : ℕ) : besides U j = (listed U).erase j := rfl
theorem besides_length (U j : ℕ) : (besides U j).length = ((members U).erase j).card := by
  rw [besides_eq, List.length_erase, Finset.card_erase_eq_ite, listed_length, ← listed_toFinset]
  simp only [List.mem_toFinset]
theorem besides_le (U j : ℕ) : (besides U j).length ≤ 32 := (List.length_erase_le).trans (listed_le U)
theorem mem_besides {U j l : ℕ} : l ∈ besides U j ↔ l ≠ j ∧ l < 32 ∧ U.testBit l := by
  rw [besides_eq, (listed_nodup U).mem_erase_iff, mem_listed]
theorem besides_nodup (U j : ℕ) : (besides U j).Nodup := (listed_nodup U).erase j
theorem tagBytes_le (r j : ℕ) : tagBytes P r j ≤ 1024 := by
  have := besides_le (sealers P r) j
  unfold tagBytes; split <;> omega
theorem sumBytes_le (r v : ℕ) : sumBytes P r v ≤ 32 := by unfold sumBytes; split <;> omega
section
variable {P}
theorem guards_none (h : P.seals = none) : guards P = 0 := by simp [guards, h]
theorem sealers_none (h : P.seals = none) (r : ℕ) : sealers P r = 0 := by
  rw [sealers, List.filter_eq_nil_iff.2 fun p _ => by simp [Sealed, h]]; rfl
theorem listers_none (h : P.seals = none) (r : ℕ) : listers P r = 0 := by simp [listers, sealers_none h]
theorem tagBytes_none (h : P.seals = none) (r j : ℕ) : tagBytes P r j = 0 := by simp [tagBytes, guards_none h]
theorem sumBytes_none (h : P.seals = none) (r v : ℕ) : sumBytes P r v = 0 := by simp [sumBytes, listers_none h]
/-- Plain keys meet plain plans alone. -/
theorem guardedAs_plain {k : keys.Keys} (hk : k.«seal» = none) : GuardedAs P k ↔ P.seals = none := by
  unfold GuardedAs; cases P.seals <;> simp [hk]
end
theorem sendersAt_append (l : List ℕ) (p : ℕ) : sendersAt P (l ++ [p]) = sendersAt P l ||| (step P p).senders.val := by
  simp [sendersAt]
theorem sendersAt_bit (l : List ℕ) (j : ℕ) : (sendersAt P l).testBit j ↔ ∃ p ∈ l, Sends (step P p) j := by
  induction l using List.reverseRecOn with
  | nil => simp [sendersAt]
  | append_singleton l p ih => simp [sendersAt_append, ih, Sends, or_and_right, exists_or]
theorem inside_iff (U V : U32) : U &&& ~~~V = 0#u32 ↔ U.val &&& V.val = U.val := by
  rw [← UScalar.val_and, ← UScalar.eq_equiv, U32.eq_equiv_bv_eq, U32.eq_equiv_bv_eq]
  show U.bv &&& ~~~V.bv = 0#32 ↔ U.bv &&& V.bv = U.bv
  simp only [BitVec.eq_of_getLsbD_eq_iff, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero]
  refine forall₂_congr fun i hi => ?_
  cases U.bv.getLsbD i <;> cases V.bv.getLsbD i <;> simp [hi]

@[step] theorem guards_spec : sealed.Plan.guards P ⦃ U => U.val = guards P ⦄ := by
  unfold sealed.Plan.guards guards; cases P.seals <;> simp
theorem isSealed_eq (k : keys.Keys) : seed_engine.sealed.Keys.sealed k = ok k.«seal».isSome := rfl
@[step] theorem guarded_as_spec (k : keys.Keys) : sealed.Plan.guarded_as P k ⦃ b => (b = true ↔ GuardedAs P k) ⦄ := by
  unfold sealed.Plan.guarded_as
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ P.covered = true ∨ ∃ s ∈ P.steps.val, s.unseen.val ≠ 0) ?_ fun a ha => ?_
  · unfold sealed.Plan.guarded_as_loop0
    refine list_loop P.steps.val _ (fun l (b : Bool) => b = true ↔ P.covered = true ∨ ∃ s ∈ l, s.unseen.val ≠ 0) _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' b hi e hb _
      simp only [sealed.Plan.guarded_as_loop0.body, e, bind_tc_ok]
      step as ⟨s, hs⟩
      refine ⟨_, rfl, ?_⟩
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, ← or_assoc, ← hb, ← hs]
      simp [UScalar.eq_equiv]
    · intro it it' b e hb
      simp only [sealed.Plan.guarded_as_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hb⟩
  unfold GuardedAs
  cases e : P.seals with
  | none =>
    simp only [isSealed_eq, alloc.vec.Vec.is_empty, bind_tc_ok]
    cases k.«seal» <;> by_cases x : P.steps.val = [] <;> by_cases y : P.lines.val = [] <;> simp [x, y]
  | some S =>
    have loop (n : Usize) (l : List Node) (hn : n.val = l.length) (hl : l <+: P.nodes.val) :
        sealed.Plan.guarded_as_loop1 ⟨0#usize, n⟩ P.nodes a ⦃ b => (b = true ↔ a = true ∨ ∃ x ∈ l, ¬ (PlainRing x.ring ∨ ShortRing x.ring)) ⦄ := by
      unfold sealed.Plan.guarded_as_loop1
      refine list_loop l _ (fun l (b : Bool) => b = true ↔ a = true ∨ ∃ x ∈ l, ¬ (PlainRing x.ring ∨ ShortRing x.ring)) _ _ _ hn (by simp) ?_ ?_
      · intro i it it' b hi e hb _
        have := hl.length_le
        simp only [sealed.Plan.guarded_as_loop1.body, e, bind_tc_ok]
        step as ⟨x, hx⟩
        rw [← hl.getElem hi] at hx
        subst hx
        simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, ← or_assoc, ← hb]
        cases (l[i.val]).ring <;> simp [PlainRing, ShortRing]
      · intro it it' b e hb
        simp only [sealed.Plan.guarded_as_loop1.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, hb⟩
    dsimp only
    cases q : S.lean
    · refine spec_bind (Pₘ := (· = 0#usize)) (by simp) ?_
      rintro _ rfl
      refine spec_bind (loop _ [] rfl List.nil_prefix) fun b hb => ?_
      simp only [isSealed_eq, bind_tc_ok]
      rw [ha] at hb
      cases k.«seal» <;> simp [← Bool.not_eq_true, hb]
    · refine spec_bind (Pₘ := (· = P.nodes.len)) (by simp) ?_
      rintro _ rfl
      refine spec_bind (loop _ P.nodes.val (by simp) (List.prefix_refl _)) fun b hb => ?_
      simp only [isSealed_eq, bind_tc_ok]
      rw [ha] at hb
      cases k.«seal» <;> simp [← Bool.not_eq_true, hb, or_iff_not_imp_left]
theorem listed_eq (s : Step) : sealed.listed s = ok (decide (SendsLists s)) := by
  unfold sealed.listed SendsLists; cases s.kind <;> simp
theorem isKept_eq (a : Kind) : Kind.Insts.CoreCmpPartialEqKind.eq a .Kept = ok (decide (a = .Kept)) := by
  cases a <;> simp [Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, Kind.read_discriminant]
theorem notKept_eq (a : Kind) : core.cmp.PartialEq.ne.trait_default Kind.Insts.CoreCmpPartialEqKind a .Kept = ok (decide (a ≠ .Kept)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, isKept_eq]
theorem isOpen_eq (a : Kind) : Kind.Insts.CoreCmpPartialEqKind.eq a .Open = ok (decide (a = .Open)) := by
  cases a <;> simp [Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, Kind.read_discriminant]
variable {P}
theorem passed_spec (h : Framed P) (r : Usize) (h2 : r.val ≤ rounds P) : sealed.Plan.passed P r ⦃ b => (b = true ↔ AfterVerdict P r.val) ⦄ := by
  unfold sealed.Plan.passed
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ 1 < r.val ∧ (verdictIn P (r.val - 1)).isSome) ?_ fun g hg => ?_
  · split <;> rename_i c
    · have c : 1 < r.val := c
      step as ⟨i, hi⟩
      step with verdict_in_spec P as ⟨o, ho⟩
      simp [← hi, ← ho, c]
    · have c : ¬ 1 < r.val := c
      simp [c]
  have loop (n : Usize) (l : List ℕ) (hn : n.val = l.length) (hl : l = [] ∨ 1 < r.val ∧ l = places P (r.val - 1)) :
      sealed.Plan.passed_loop ⟨0#usize, n⟩ P r g ⦃ b => (b = true ↔ g = true ∧ ∀ p ∈ l, (step P p).kind ≠ .Kept) ⦄ := by
    unfold sealed.Plan.passed_loop
    refine list_loop l _ (fun l (b : Bool) => b = true ↔ g = true ∧ ∀ p ∈ l, (step P p).kind ≠ .Kept) _ _ _ hn (by simp) ?_ ?_
    · intro i it it' b hi e hb _
      obtain ⟨c, rfl⟩ := hl.resolve_left fun x => by simp [x] at hi
      simp only [sealed.Plan.passed_loop.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      refine spec_bind (places_at a (r := r.val - 1) (by omega) (by omega) (by omega)) fun v hv => spec_bind (nats_at hv i hi) fun p hp => ?_
      refine spec_bind (step_at p ((h.mem_places (by omega) (by omega)).1 (hp ▸ List.getElem_mem hi)).1) ?_
      rintro _ rfl
      simp only [notKept_eq, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, ← and_assoc, ← hb, ← hp]
      simp
    · intro it it' b e hb
      simp only [sealed.Plan.passed_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hb⟩
  unfold AfterVerdict
  cases g
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
    exact spec_mono (loop _ [] rfl (.inl rfl)) fun b hb => by rw [hb, ← and_assoc, ← hg]; simp
  · have c := hg.1 rfl
    simp only [if_true, bind_assoc_eq, bind_tc_ok]
    step as ⟨a, ha⟩
    refine spec_bind (places_at a (r := r.val - 1) (by omega) (by omega) (by omega)) fun v hv => ?_
    exact spec_mono (loop _ _ (len_nats hv) (.inr ⟨c.1, rfl⟩)) fun b hb => by rw [hb]; simp [c]
theorem free_spec (h : Framed P) (S : sealed.Seals) (s : Step) (h2 : s.round.val ≤ rounds P) : sealed.Plan.free P S s ⦃ b => (b = true ↔
    (¬ SendsLists s ∧ s.packed = none ∧ S.guards.val &&& s.senders.val = S.guards.val) ∨
      if P.run then s.kind = .Open ∧ AfterVerdict P s.round.val else S.lean ∧ s.packed.isSome ∨ s.round.val = 1) ⦄ := by
  unfold sealed.Plan.free
  simp only [listed_eq, isOpen_eq, bind_tc_ok, ← inside_iff]
  refine spec_bind (Pₘ := fun x : sealed.Seals × Bool => x.1 = S ∧
    (x.2 = true ↔ ¬ SendsLists s ∧ s.packed = none ∧ S.guards &&& ~~~s.senders = 0#u32)) ?_ ?_
  · by_cases a : SendsLists s <;> cases s.packed <;> simp [a, lift]
  rintro ⟨S', w⟩ ⟨e, hw⟩
  dsimp only at e hw
  simp only [← hw, e, uncurry_apply_pair]
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ S.lean ∧ s.packed.isSome) (by cases S.lean <;> simp) fun l hl => ?_
  simp only [← hl]
  cases P.run <;> cases w <;> simp
  · cases l <;> simp [UScalar.eq_equiv]
  · split
    · exact spec_mono (passed_spec h _ h2) fun b hb => by simp [*]
    · simp [*]
theorem sealers_at_spec (h : Framed P) (p : Usize) (hp : p.val < P.steps.val.length) :
    sealed.Plan.sealers_at P p ⦃ U => U.val = if Sealed P p.val then (step P p.val).senders.val else 0 ⦄ := by
  unfold sealed.Plan.sealers_at Sealed guards
  cases P.seals with
  | none => simp
  | some S =>
    refine spec_bind (step_at p hp) ?_
    rintro _ rfl
    refine spec_bind (free_spec h S _ (h.steps p hp).2.2.2.2.1) fun b hb => ?_
    have m : p ∈ S.forced.val ↔ p.val ∈ nats S.forced.val := by
      simp only [nats, List.mem_map]; exact ⟨fun x => ⟨p, x, rfl⟩, fun ⟨q, x, e⟩ => UScalar.eq_of_val_eq e ▸ x⟩
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Option.elim_some, ← hb, ← m]
    rw [contains_eq _ (fun x y => by simp [core.cmp.impls.PartialEqUsize.eq])]
    cases b <;> by_cases c : p ∈ S.forced.val <;> simp [c]
theorem listers_at_spec (p : Usize) (hp : p.val < P.steps.val.length) :
    sealed.Plan.listers_at P p ⦃ U => U.val = if SendsLists (step P p.val) then (step P p.val).senders.val else 0 ⦄ := by
  unfold sealed.Plan.listers_at
  refine spec_bind (step_at p hp) ?_
  rintro _ rfl
  simp only [listed_eq, bind_tc_ok, decide_eq_true_eq]
  split
  · exact spec_bind (step_at p hp) fun s e => by simp [e]
  · simp
theorem sendersAt_filter (q : ℕ → Prop) (l : List ℕ) (p : ℕ) : sendersAt P ((l ++ [p]).filter q) =
    sendersAt P (l.filter q) ||| if q p then (step P p).senders.val else 0 := by
  by_cases c : q p <;> simp [List.filter_append, c, sendersAt_append]
@[step] theorem sealers_spec (r : Usize) (h : Framed P) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) :
    sealed.Plan.sealers P r ⦃ a b => a.val = sealers P r.val ∧ b.val = listers P r.val ⦄ := by
  unfold sealed.Plan.sealers
  dsimp only
  split
  · have e : P.seals = none := by rename_i c; simpa using c
    exact (spec_ok _).2 ⟨(sealers_none e _).symm, (listers_none e _).symm⟩
  step as ⟨i, hi⟩
  refine spec_bind (places_at i hi h1 h2) fun v hv => ?_
  unfold sealed.Plan.sealers_among
  refine spec_bind (Pₘ := fun x : U32 × U32 => x.1.val = sealers P r.val ∧
    x.2.val = sendersAt P ((places P r.val).filter fun p => SendsLists (step P p))) ?_ ?_
  · unfold sealed.Plan.sealers_among_loop
    refine list_loop (places P r.val) _ (fun l (x : U32 × U32) => x.1.val = sendersAt P (l.filter (Sealed P)) ∧
      x.2.val = sendersAt P (l.filter fun p => SendsLists (step P p))) _ _ _ (by simp [← hv]) ⟨rfl, rfl⟩ ?_ ?_
    · rintro k it it' ⟨a, b⟩ hk e ⟨ha, hb⟩ _
      have lk : k.val < v.val.length := by rwa [← hv, nats_length] at hk
      simp only [sealed.Plan.sealers_among_loop.body, e, bind_tc_ok]
      have at' : Slice.index_usize v.deref k ⦃ p => p = v.val[k.val] ⦄ :=
        spec_mono (Slice.index_usize_spec _ _ (by simpa using lk)) fun p hp => by simpa using hp
      refine spec_bind at' fun p hp => ?_
      have ep : (places P r.val)[k.val] = p.val := by simp [← hv, hp, nats]
      have lp := ((h.mem_places h1 h2).1 (ep ▸ List.getElem_mem hk)).1
      refine spec_bind (sealers_at_spec h p lp) fun x hx => ?_
      step as ⟨y, hy⟩
      refine spec_bind at' fun p' hp' => ?_
      obtain rfl : p' = p := hp'.trans hp.symm
      refine spec_bind (listers_at_spec p' lp) fun z hz => ?_
      step as ⟨w, hw⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [sendersAt_filter, ep, ← ha, ← hx, hy, UScalar.val_or]
      · rw [sendersAt_filter (fun p => SendsLists (step P p)), ep, ← hb, ← hz, hw, UScalar.val_or]
    · rintro it it' ⟨a, b⟩ e hb
      simp only [sealed.Plan.sealers_among_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hb⟩
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  step as ⟨c, hc⟩
  exact ⟨ha, by rw [hc, UScalar.val_and, listers, ← ha, ← hb]⟩
@[step] theorem tags_sent_spec (r j : Usize) (h : Framed P) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) (hj : j.val < 32) :
    sealed.Plan.tags_sent P r j ⦃ x => x.val = tagBytes P r.val j.val ⦄ := by
  unfold sealed.Plan.tags_sent
  step with sealers_spec r h h1 h2 as ⟨U, _, hU, _⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨G, hG⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  step as ⟨f, hf⟩
  have hf : f.val = ((guards P).testBit j.val).toNat := by rw [hf, U32.cast_Usize_val_eq, ← hG]; exact bit_one hd (by rw [he])
  have := Bool.toNat_le ((guards P).testBit j.val)
  step as ⟨g, hg⟩
  step as ⟨n, hn⟩
  step as ⟨m, hm⟩
  have hm : m.val = (besides (sealers P r.val) j.val).length := by
    rw [hm, U32.cast_Usize_val_eq, hn, without_eq hj ha hb hc, besides_length, hU]
  have := Nat.mul_le_mul (show g.val ≤ 32 by omega) (hm ▸ besides_le _ _)
  step as ⟨x, hx⟩
  rw [hx, hg, hf, hm, tagBytes]
  cases (guards P).testBit j.val <;> simp
@[step] theorem sum_replied_spec (r v : Usize) (h : Framed P) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) (hv : v.val < 32) :
    sealed.Plan.sum_replied P r v ⦃ x => x.val = sumBytes P r.val v.val ⦄ := by
  unfold sealed.Plan.sum_replied
  step with sealers_spec r h h1 h2 as ⟨_, U, _, hU⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  step as ⟨f, hf⟩
  have hf : f.val = ((listers P r.val).testBit v.val).toNat := by rw [hf, U32.cast_Usize_val_eq, ← hU]; exact bit_one hd (by rw [he])
  have := Bool.toNat_le ((listers P r.val).testBit v.val)
  step as ⟨x, hx⟩
  rw [hx, hf, sumBytes]
  cases (listers P r.val).testBit v.val <;> simp
theorem sealSizes_holds : SealSizes := fun P => ⟨guards_spec P, guarded_as_spec P, fun h r h1 h2 =>
  ⟨sealers_spec r h h1 h2, fun j hj => ⟨tags_sent_spec r j h h1 h2 hj, sum_replied_spec r j h h1 h2 hj⟩⟩⟩

end Refine.SeedEngine.Batch.Proof
