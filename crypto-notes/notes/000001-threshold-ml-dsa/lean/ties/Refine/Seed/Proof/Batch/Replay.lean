import Refine.Seed.Proof.Batch.ReplayResults

/-! # The replay of a void batch -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Rust Result ControlFlow
open Refine.Seed.Proof hiding slice_val
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}
  {r : varve_keys.batch.Member}

open _root_.Seed.Phase (recorded keyPair trueDeal trueSlices replay)

/-- The lists hold active parties, and the named and the silent ones each once. -/
structure Small (A : Finset F) (f : varve_keys.blame.Found) : Prop where
  named : f.named.val.Nodup ∧ ∀ j ∈ f.named.val, j.val ∈ numbers A
  silent : f.silent.val.Nodup ∧ ∀ j ∈ f.silent.val, j.val ∈ numbers A
  absent : f.absent.val.length ≤ 2 ^ 20 ∧ ∀ j ∈ f.absent.val, j.val ∈ numbers A
/-- The lists hold the parties that the machine finds. -/
def FoundIs (f : varve_keys.blame.Found) (y : _root_.Seed.Phase.Found F) : Prop :=
  (pts f.named.val, pts f.silent.val, pts f.absent.val) = y

/-- A noted join, dealing or post of slices has the digest of the one that the seeds sd give, and is another. -/
def MimicsAt (H : Calls) (γ : Ground) (n : Member F (types st)) (u : Trail) (sd : F → Option Key) : Prop :=
  let q := planOf H st γ n
  ∃ j, (∃ s ∈ sd j, let ek := (keyPair q (tables H st) (nameOf q n) j s).1
      Differs st n u .join j (Log.idOf H.S.toCalls (nameOf q n) j.val 17 ek []) (.name (nameOf q n), .join ek)) ∨
    (∃ d ∈ trueDeal q (tables H st) n sd j, Differs st n u .deal j (q.id (runOf q n) j d) (.run (runOf q n), .deal d)) ∨
    let y r := q.slice (trueSlices q (tables H st) n sd j r)
    Differs st n u .spread j (spreadId H st (recorded q n) j y) (.counted (recorded q n), .spread y)


/-! ## The seeds, as the machine sees them -/

section Link
variable (hI : Inv H st γ π c m t) (hr : Ready H st)
include hI hr

omit hr in
theorem seen_none {s j} : m.seen s j = none ↔ t.first s j = none := by
  constructor
  · intro e; by_contra c
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 c
    obtain ⟨-, k, a, -⟩ := hI.first s j y hy
    rw [a] at e; cases e
  · exact hI.unseen s j

/-- The first stage: the seeds and the joins. -/
theorem join_stage {xp : F → Option Log.Message} (hnm : ¬ MimicsAt H γ m t (seedsOf xp)) :
    let q := planOf H st γ m
    let first := _root_.Seed.Phase.compare q m .join (.name (nameOf q m))
      fun j => (seedsOf xp j).map fun s => .join (keyPair q (tables H st) (nameOf q m) j s).1
    (activeOf st m).filter (ShownBad H t.first xp (nameOf q m)) = {j ∈ active q m | ∃ y ∈ xp j, y.twice} ∪
        {j ∈ active q m | ∃ c u, m.seen .join j = some (c, .malformed .join u)} ∪ first.1 ∧
      (activeOf st m).filter (ShownLacks t.first xp) = first.2.1 ∧ first.2.1 = first.2.2 := by
  intro q first
  have ha : active q m = activeOf st m := active_planOf (H := H) (γ := γ) m m
  have n128 := hr.2.1.2.1
  refine ⟨?_, ?_, rfl⟩
  · ext j
    simp only [first, _root_.Seed.Phase.compare, mem_filter, mem_union, ShownBad, ha]
    by_cases jA : j ∈ activeOf st m
    swap
    · simp [jA, ha]
    simp only [jA, true_and, ha]
    -- the seen join, if any
    have un : ∀ z, t.first .join j = some z → m.seen .join j = some (.name (nameOf q m), (bodyOf H st π m .join j z).1) ∧
        Noted H st t.read .join (.name (nameOf q m)) j z := fun z hz => by
      obtain ⟨-, k, a1, a2, a3⟩ := hI.first .join j z hz
      simp only [Under] at a3
      subst a3
      exact ⟨a1, a2⟩
    have F1 : (∃ y ∈ t.first .join j, ¬ H.S.kemValid y.body) ↔ ∃ c u, m.seen .join j = some (c, .malformed .join u) := by
      constructor
      · rintro ⟨z, hz, v⟩
        obtain ⟨a1, -⟩ := un z hz
        refine ⟨.name (nameOf q m), z.id, a1.trans ?_⟩
        simp only [bodyOf]
        rw [if_neg fun k => v k.2]
      · rintro ⟨c', u, e⟩
        cases hz : t.first .join j with
        | none => rw [hI.unseen .join j hz] at e; cases e
        | some z =>
          obtain ⟨a1, -⟩ := un z hz
          rw [a1] at e
          refine ⟨z, rfl, fun v => ?_⟩
          have := (Prod.mk.inj (Option.some.inj e)).2
          simp only [bodyOf] at this
          rw [if_pos ⟨hr.2.2.2.2.1 _ v, v⟩] at this
          cases this
    cases hx : xp j with
    | none =>
      simp only [Option.mem_def] at F1
      simpa [seedsOf, hx] using F1
    | some y =>
      have sd : seedsOf xp j = some (if y.body.length = 32 then keyIn y.body 0 else 0) := by rw [seedsOf, hx]; rfl
      generalize (if y.body.length = 32 then keyIn y.body 0 else 0) = s at sd
      have nm : ¬ Differs st m t .join j (Log.idOf H.S.toCalls (nameOf q m) j.val 17 (keyPair q (tables H st) (nameOf q m) j s).1 [])
          (.name (nameOf q m), .join (keyPair q (tables H st) (nameOf q m) j s).1) :=
        fun d => hnm ⟨j, .inl ⟨s, sd, d⟩⟩
      simp only [sd, Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left', Option.getD_some]
      have ek : (keyPair q (tables H st) (nameOf q m) j s).1 = H.S.kemKey (H.S.drawWide s j.val (nameOf q m) 0 0) := rfl
      rw [ek] at nm ⊢
      generalize H.S.kemKey (H.S.drawWide s j.val (nameOf q m) 0 0) = e at nm ⊢
      have F2 : (∃ x, m.seen .join j = some x ∧ x ≠ (.name (nameOf q m), .join e)) ↔
          ∃ z ∈ t.first .join j, z.id ≠ Log.idOf H.S.toCalls (nameOf q m) j.val 17 e [] := by
        constructor
        · rintro ⟨x, hx', ne⟩
          cases hz : t.first .join j with
          | none => rw [hI.unseen .join j hz] at hx'; cases hx'
          | some z =>
            refine ⟨z, rfl, fun idz => nm ⟨z, hz, idz, ?_⟩⟩
            rw [hx']; exact fun k => ne (Option.some.inj k)
        · rintro ⟨z, hz, ne⟩
          obtain ⟨a1, a2⟩ := un z hz
          refine ⟨_, a1, fun k => ne ?_⟩
          have kb := (Prod.mk.inj k).2
          simp only [bodyOf] at kb
          split_ifs at kb with c1
          have eb := Body.join.inj kb
          have hp : z.parts = [] := by
            obtain ⟨hd, -, -, -, -, e2, e3⟩ := a2
            by_contra np
            have : z.body = [] := by
              rw [e3]; split_ifs with c2
              · exfalso; rw [e2, if_pos c2.1] at np
                rcases c2.2 with c3 | c3
                · simp [number] at c3
                · exact np (by rw [c3]; simp [Log.digestsIn])
              · rfl
            rw [this] at c1; simp at c1
          rw [noted_id hr.2.1 a2 (.inl hp), hp, eb]
          simp [contextOf, Log.idOf, Log.headOf, number, Nat.mod_eq_of_lt (show j.val < 256 by
            have := (mem_committee' hr.2.1.2.1).1 (active_sub m jA); omega)]
      simp only [Option.mem_def] at F1 F2
      rw [← F2, F1]
      exact Iff.of_eq (by ac_rfl)
  · ext j
    simp only [first, _root_.Seed.Phase.compare, mem_filter, ShownLacks, ha, seen_none hI, seedsOf, Option.map_eq_none_iff]
    tauto

omit hr in
/-- A stage that compares noted posts with true ones goes by their digests. -/
theorem compare_stage (s : Step) (k : Ctx (types st)) (b : F → Option (Body F (types st))) (D : F → Dig)
    (h : ∀ j ∈ activeOf st m, ∃ y, b j = some y ∧ ¬ Differs st m t s j (D j) (k, y) ∧
      ∀ z, t.first s j = some z → m.seen s j = some (k, y) → z.id = D j) {P : F → Prop} (hP : ∀ j, P j ↔ ∃ z ∈ t.first s j, z.id ≠ D j) :
    _root_.Seed.Phase.compare (planOf H st γ m) m s k b = ((activeOf st m).filter P,
      (activeOf st m).filter (Absent t.first s), (activeOf st m).filter (Absent t.first s)) := by
  have l : ∀ j, j ∈ activeOf st m ∧ (m.seen s j = none ∨ b j = none) ↔ j ∈ activeOf st m ∧ Absent t.first s j := fun j =>
    and_congr_right fun a => by
      obtain ⟨y, e, -⟩ := h j a
      simp [e, Absent, seen_none hI]
  simp only [_root_.Seed.Phase.compare, active_planOf, Prod.mk.injEq, Finset.ext_iff, mem_filter, l, implies_true, and_true]
  refine fun j => and_congr_right fun a => ?_
  obtain ⟨y, e, n1, n2⟩ := h j a
  rw [hP, e]
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
  constructor
  · rintro ⟨x, hx, ne⟩
    cases hz : t.first s j with
    | none => rw [hI.unseen s j hz] at hx; cases hx
    | some z => exact ⟨z, rfl, fun d => n1 ⟨z, hz, d, by rw [hx]; exact fun u => ne (Option.some.inj u)⟩⟩
  · rintro ⟨z, hz, ne⟩
    obtain ⟨-, k', a1, -⟩ := hI.first s j z hz
    exact ⟨_, a1, fun u => ne (n2 z hz (u ▸ a1))⟩

theorem deal_stage (hA : Many st (activeOf st m)) (r2 : (runOf (planOf H st γ m) m).2 = activeOf st m) {sd : F → Option Key}
    {sk : F → Key} (hsd : ∀ i ∈ activeOf st m, sd i = some (sk i)) (hn : ¬ MimicsAt H γ m t sd) :
    _root_.Seed.Phase.compare (planOf H st γ m) m .deal (.run (runOf (planOf H st γ m) m))
      (fun i => (trueDeal (planOf H st γ m) (tables H st) m sd i).map .deal) =
      ((activeOf st m).filter (DealBad H st γ m t.first sk), (activeOf st m).filter (Absent t.first .deal),
        (activeOf st m).filter (Absent t.first .deal)) :=
  compare_stage hI _ _ _ _ (fun j a => ⟨_, by rw [trueDeal, hsd j a]; rfl,
    fun d => hn ⟨j, .inr (.inl ⟨_, by rw [trueDeal, hsd j a]; rfl, d⟩)⟩, fun z hz e => by
      obtain ⟨-, k, u1, u2, -⟩ := hI.first .deal j z hz
      obtain ⟨rfl, u3⟩ := Prod.mk.inj (Option.some.inj (u1.symm.trans e))
      exact noted_deal hr.2.1 hA a u2 r2 u3 _ _⟩) fun _ => Iff.rfl

omit hr in
theorem state_stage (sd : F → Option Key) : _root_.Seed.Phase.statements (planOf H st γ m) (tables H st) m sd =
    ((activeOf st m).filter (StateNamed H st γ m sd), (activeOf st m).filter (StateSilent H st γ m sd),
      (activeOf st m).filter (Absent t.first .state)) := by
  simp only [_root_.Seed.Phase.statements, active_planOf, Prod.mk.injEq, Finset.ext_iff, mem_filter, StateNamed, StateSilent,
    Absent, seen_none hI, implies_true, and_self]

theorem spread_stage {sd : F → Option Key} (hn : ¬ MimicsAt H γ m t sd) :
    _root_.Seed.Phase.compare (planOf H st γ m) m .spread (.counted (recorded (planOf H st γ m) m))
      (fun j => some (.spread fun r => (planOf H st γ m).slice (trueSlices (planOf H st γ m) (tables H st) m sd j r))) =
      ((activeOf st m).filter (SpreadBad H st γ m t.first sd), (activeOf st m).filter (Absent t.first .spread),
        (activeOf st m).filter (Absent t.first .spread)) :=
  compare_stage hI _ _ _ (spreadOf H st γ m sd) (fun j _ => ⟨_, rfl, fun d => hn ⟨j, .inr (.inr d)⟩, fun z hz e => by
    obtain ⟨-, k, u1, u2, -⟩ := hI.first .spread j z hz
    obtain ⟨rfl, u3⟩ := Prod.mk.inj (Option.some.inj (u1.symm.trans e))
    exact noted_spread hr.2.1 u2 u3⟩) fun _ => Iff.rfl

omit hI hr in
theorem result_stage (sd : F → Option Key) : _root_.Seed.Phase.results (planOf H st γ m) (tables H st) m sd =
    ((activeOf st m).filter (ResultNamed H st γ m sd), (activeOf st m).filter (ResultSilent H st γ m sd),
      (activeOf st m).filter (ResultAbsent H st γ m sd)) := by
  have p : ∀ {a b c : Prop}, (a ∧ ¬ (a ∧ b)) ∧ c ↔ a ∧ ¬ b ∧ c := by tauto
  simp only [_root_.Seed.Phase.results, active_planOf, Prod.mk.injEq, Finset.ext_iff, mem_filter, mem_sdiff, mem_union,
    ResultNamed, ResultSilent, ResultAbsent, resultOf, implies_true, and_true]
  exact ⟨fun j => p, fun j => and_or_left.symm⟩
end Link

theorem stages {α : Type} (e s1 s2 s3 s4 s5 : α) {a w : Prop} {_ : Decidable a} {_ : Decidable w} (p : α → Bool)
    (hp : ∀ x, p x = true ↔ x ≠ e) : (([s1] ++ if a then [] else [s2, s3] ++ if w then [] else [s4, s5]).find? p).getD e =
      if s1 ≠ e ∨ a then s1 else if s2 ≠ e then s2 else if s3 ≠ e then s3 else if w then e else if s4 ≠ e then s4 else s5 := by
  obtain rfl : p = fun x => decide (x ≠ e) := funext fun x => by rw [Bool.eq_iff_iff, hp, decide_eq_true_iff]
  by_cases c1 : s1 = e <;> by_cases c0 : a <;> by_cases c2 : s2 = e <;> by_cases c3 : s3 = e <;> by_cases c : w <;>
    by_cases c4 : s4 = e <;> by_cases c5 : s5 = e <;> simp [List.find?_cons, *]

/-- The replay stops at the first stage that finds a party. -/
theorem replay_eq (q T) (sd : F → Option Key) (two : Finset F) : replay q T m sd two =
    let first := _root_.Seed.Phase.compare q m .join (.name (nameOf q m)) fun j => (sd j).map fun s => .join (keyPair q T (nameOf q m) j s).1
    let s1 : _root_.Seed.Phase.Found F :=
      (m.twice ∪ two ∪ {j ∈ active q m | ∃ c u, m.seen .join j = some (c, .malformed .join u)} ∪ first.1, first.2)
    let s2 := _root_.Seed.Phase.compare q m .deal (.run (runOf q m)) fun i => (trueDeal q T m sd i).map .deal
    let s3 := _root_.Seed.Phase.statements q T m sd
    let s4 := _root_.Seed.Phase.compare q m .spread (.counted (recorded q m)) fun j =>
      some (.spread fun r => q.slice (trueSlices q T m sd j r))
    if s1 ≠ (∅, ∅, ∅) ∨ m.joins = none then s1 else if s2 ≠ (∅, ∅, ∅) then s2 else if s3 ≠ (∅, ∅, ∅) then s3
    else if ¬ ∀ j ∈ active q m, ∀ i ∈ active q m, (_root_.Seed.Phase.trueShare q T m sd j i).isSome then (∅, ∅, ∅)
    else if s4 ≠ (∅, ∅, ∅) then s4 else _root_.Seed.Phase.results q T m sd := by
  unfold replay
  dsimp only
  refine (stages _ _ _ _ _ _ _ fun _ => ?_).trans ?_
  · simp only [decide_eq_true_eq]
  · congr!

theorem Rep.out {A f N S Ab} (h : Rep A f N S Ab) (hl : f.absent.val.length ≤ 2 ^ 20) {P : Prop} {y}
    (e : P → y = (N, S, Ab)) : Small A f ∧ (P → FoundIs f y) :=
  ⟨⟨⟨h.named.1, fun _ => h.named_mem⟩, ⟨h.silent.1, fun _ => h.silent_mem⟩, hl, fun _ => h.absent_mem⟩,
    fun a => by rw [FoundIs, e a, h.named.2, h.silent.2, h.absent]⟩

variable [varve_keys.Ext]

set_option maxRecDepth 4000 in
theorem replay_model (w : World H st γ π c m t r) (hl : m.last = some .reveal) {b : Slice U8} (ps : Slice log.Post) {x}
    (hp : Sees st (activeOf st m) b ps.val x) :
    varve_keys.blame.replay st r.base r.active.slice r.frame r.record ps b ⦃ f => Small (activeOf st m) f ∧
      (¬ MimicsAt H γ m t (seedsOf x) → FoundIs f
        (replay (planOf H st γ m) (tables H st) m (seedsOf x) {j ∈ activeOf st m | ∃ y ∈ x j, y.twice})) ⦄ := by
  have hI := w.inv
  have hr := w.ready
  have hH := w.calls
  have hR : Rec st t.first m.twice r.record := rec_iff.1 w.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hf : ∀ s j y, t.first s j = some y → j ∈ committee st := fun s j y hy => w.many.1 (hI.first s j y hy).1
  obtain ⟨a1, a2, a3, a4, a5⟩ := w.many.sizes w.ok
  have la := w.active_length
  have ha : nats r.active.slice.val = numbers (activeOf st m) := w.active
  have ne : ∀ {N S : Finset F}, (N, S, S) ≠ (∅, ∅, ∅) ↔ N ≠ ∅ ∨ S ≠ ∅ := by simp [imp_iff_not_or]
  rw [replay_eq]
  unfold varve_keys.blame.replay
  refine spec_bind (named_twice (N := ∅) (S := ∅) (Ab := ∅) w.ok (fun s j y hy => (hI.first s j y hy).1) hR
    ⟨⟨List.nodup_nil, rfl⟩, ⟨List.nodup_nil, rfl⟩, rfl, by simp⟩) fun f0 ⟨r0, l0⟩ => ?_
  replace l0 : f0.absent.val.length = 0 := by rw [l0]; rfl
  refine spec_bind (seeds_spec hH w.laws w.ok w.many.1 hf hR r0 r.base r.active.slice ha ps b hp (by
    rw [slice_val]; omega)) ?_
  rintro ⟨f1, seeds⟩ ⟨r1, l1, l2, l3⟩
  simp only [empty_union, slice_val, w.base] at r1 l1 l2 l3
  simp only [uncurry_apply_pair]
  generalize hN1 : m.twice ∪ _ = N1 at r1
  generalize hS1 : (activeOf st m).filter (ShownLacks t.first x) = S1 at r1
  generalize e1 : (m.twice ∪ _ ∪ _ ∪ _, _) = s1
  replace e1 : ¬ MimicsAt H γ m t (seedsOf x) → s1 = (N1, S1, S1) := fun hn => by
    obtain ⟨u1, u2, u3⟩ := join_stage hI hr hn
    rw [← e1, ← hN1, ← hS1, u1, u2, active_planOf]
    refine Prod.ext (by simp only [union_assoc]) (Prod.ext rfl u3.symm)
  cases hj : m.joins with
  | none =>
    rw [w.frame.1 hj]
    exact ret (r1.out (by omega) fun hn => by rw [if_pos (.inr rfl), e1 hn])
  | some J =>
  obtain ⟨fr, ef, h⟩ := w.frame.2 (by rw [hj]; rfl)
  have hm : nats fr.members.val = numbers (activeOf st m) := h.members
  have em : fr.members.val = r.active.val := nats_injective (hm.trans ha.symm)
  have lm : fr.members.val.length = #(activeOf st m) := em ▸ la
  rw [ef]
  refine spec_bind (any_spec r1) fun b1 hb1 => ?_
  split
  · exact ret (r1.out (by omega) fun hn => by rw [e1 hn, if_pos (.inl (ne.2 (hb1.1 ‹_›)))])
  rename_i c1
  obtain ⟨rfl, rfl⟩ : N1 = ∅ ∧ S1 = ∅ := by simpa using mt hb1.2 c1
  have hsd : ∀ i ∈ activeOf st m, seedsOf x i = some ((seedsOf x i).getD 0) := fun i hi => by
    have : ¬ ShownLacks t.first x i := fun k => by simpa [hS1] using mem_filter.2 ⟨hi, k⟩
    cases e : x i with
    | none => exact absurd (.inl e) this
    | some y => simp [seedsOf, e]
  have hs2 : ∀ k (h1 : k < seeds.val.length) (h2 : k < fr.members.val.length), sourceOf seeds.val[k] =
      ((seedsOf x (pt fr.members.val[k])).getD 0, fr.members.val[k].val, nameOf (planOf H st γ m) m) := fun k h1 h2 => by
    obtain ⟨s, u1, u2, -⟩ := l3 k (by omega)
    rw [List.getElem?_eq_getElem h1] at u1
    rw [Option.some.inj u1, u2]; simp only [em]
  simp only [wraps]
  refine spec_bind (dealings_spec hH hr h hf hR r1 seeds.slice (fun i => (seedsOf x i).getD 0) (by rw [slice_val]; omega)
    (fun k h1 h2 => ⟨congrArg Prod.fst (hs2 k h1 h2), UScalar.eq_of_val_eq (congrArg (·.2.1) (hs2 k h1 h2))⟩) (by omega)) ?_
  rintro ⟨⟨dealt, ids⟩, f2⟩ ⟨d1, d2, d3, r2, l4⟩
  simp only [empty_union] at d1 d2 d3 r2 l4
  simp only [uncurry_apply_pair]
  have e2 := deal_stage hI hr w.many (h.facts hr).choose_spec.choose_spec.2.2.2.2 hsd
  refine spec_bind (any_spec r2) fun b2 hb2 => ?_
  split
  · exact ret (r2.out (by omega) fun hn => by rw [e1 hn, if_neg (by simp), e2 hn, if_pos (ne.2 (hb2.1 ‹_›))])
  rename_i c2
  obtain ⟨z1, z2⟩ := by simpa only [not_or, not_not] using mt hb2.2 c2
  rw [z1, z2] at r2 e2
  rw [if_neg (by scalar_tac)]
  have hd : Dealings H st γ m fr (fun i => (seedsOf x i).getD 0) dealt.slice.val := ⟨d1, fun k h1 h3 => (d3 k h1 (by omega) h3).1⟩
  refine spec_bind (statements_spec hH hr h hI hR hsd hd (ids := ids.slice) d2 (fun k h1 h3 => by
    rw [_root_.Seed.Phase.trueId, trueDeal, hsd _ ((mem_members hm).2 ⟨k, h3, rfl⟩)]
    exact congrArg some (d3 k (by omega) h1 h3).2.symm) r2 seeds (by omega) hs2 (by omega)) ?_
  rintro ⟨f3, fr'⟩ ⟨rfl, r3, l5⟩
  simp only [empty_union] at r3 l5
  dsimp only at *
  simp only [uncurry_apply_pair]
  have e3 := state_stage hI (seedsOf x)
  refine spec_bind (any_spec r3) fun b3 hb3 => ?_
  split
  · exact ret (r3.out (by omega) fun hn => by
      rw [e1 hn, if_neg (by simp), e2 hn, if_neg (by simp), e3, if_pos fun k => by
        obtain ⟨k1, k2⟩ := Prod.mk.inj k
        exact (hb3.1 ‹_›).elim (· k1) (· (Prod.mk.inj k2).1)])
  rename_i c3
  obtain ⟨z3, z4⟩ := by simpa only [not_or, not_not] using mt hb3.2 c3
  have z5 : (activeOf st m).filter (Absent t.first .state) = ∅ := filter_eq_empty_iff.2 fun j a k => by
    obtain ⟨i, iA⟩ : (activeOf st m).Nonempty := ⟨j, a⟩
    exact filter_eq_empty_iff.1 z4 a ⟨i, iA, by simp [_root_.Seed.Phase.entry, hI.unseen _ _ k]⟩
  rw [z3, z4, z5] at r3 e3
  refine spec_bind (counted_model w.ok hI hH h hR) fun cn hc => ?_
  refine spec_mono (squares_spec hH hr h hI hR hsd hd hl seeds.slice (by rw [slice_val]; omega) hs2 cn hc r3 (by omega))
    fun g ⟨l6, r4⟩ => ?_
  have e4 := spread_stage hI hr (sd := seedsOf x)
  have e5 := result_stage (H := H) (γ := γ) (m := m) (seedsOf x)
  have ew : (∀ j ∈ active (planOf H st γ m) m, ∀ i ∈ active (planOf H st γ m) m,
      (_root_.Seed.Phase.trueShare (planOf H st γ m) (tables H st) m (seedsOf x) j i).isSome) ↔
      ∀ j ∈ activeOf st m, Whole H st γ m (seedsOf x) j := by simp only [active_planOf, Whole]
  dsimp only at r4
  split at r4
  · exact r4.out l6 fun hn => by
      rw [e1 hn, if_neg (by simp), e2 hn, if_neg (by simp), e3, if_neg (by simp), if_pos (mt ew.1 ‹_›)]
  rename_i c4
  split at r4
  · exact r4.out l6 fun hn => by
      rw [e1 hn, if_neg (by simp), e2 hn, if_neg (by simp), e3, if_neg (by simp), if_neg (mt (mt ew.2) c4), e4 hn,
        if_pos (ne.2 ‹_›)]
  · exact r4.out l6 fun hn => by
      rw [e1 hn, if_neg (by simp), e2 hn, if_neg (by simp), e3, if_neg (by simp), if_neg (mt (mt ew.2) c4), e4 hn,
        if_neg (mt ne.1 ‹_›), e5]

end Refine.Seed.Batch.Proof
