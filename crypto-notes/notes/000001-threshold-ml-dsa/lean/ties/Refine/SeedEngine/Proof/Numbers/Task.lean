import Refine.SeedEngine.Proof.Numbers.Keep
import Refine.SeedEngine.Proof.Numbers.Narrow
import Refine.SeedEngine.Proof.Numbers.Wide
/-! # The task of a region and its copies -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

variable {k : keys.Keys} {P : Plan} {T : ℕ → Prop}

/-- The wires that read region r, rising, if it is among those in T. -/
def readers (P : Plan) (T : ℕ → Prop) (r : ℕ) : List ℕ := (List.range P.nodes.val.length).filter fun w =>
  T r ∧ ∃ r' a, r'.val = r ∧ ((node P w).op = .Drawn r' a ∨ (node P w).op = .Second r' a)
/-- Region r and its copies, unless it holds plain strings. -/
def copiesOf (P : Plan) (r : ℕ) : List ℕ := if (region P r).unit = .Prime then [] else
  (List.range P.regions.val.length).filter fun c => r ≤ c ∧ (c = r ∨ (region P c).copy.map (·.val) = some r)
/-- The wires of region c of one kind, with their places and lengths. -/
def Marked (P : Plan) (T : ℕ → Prop) (c : ℕ) (second : Bool) (l : Marks) : Prop :=
  l.map (·.1.val) = (readers P T c).filter (fun w => (placeOf P second w).isSome) ∧
    ∀ x ∈ l, placeOf P second x.1.val = some x.2.1 ∧ x.2.2.val = units (node P x.1.val)
/-- The wires of one kind in region c lie in order within len units. -/
def InOrder (P : Plan) (T : ℕ → Prop) (c : ℕ) (second : Bool) : Prop := ∀ w ∈ readers P T c, ∀ w' ∈ readers P T c, ∀ a ∈ placeOf P second w,
  ∀ a' ∈ placeOf P second w', w < w' → a.val + units (node P w) ≤ a'.val
def Within (P : Plan) (T : ℕ → Prop) (c len : ℕ) : Prop := ∀ w ∈ readers P T c, 0 < (node P w).count.val ∧ (node P w).count.val < cap ∧
  ∀ second, ∀ a ∈ placeOf P second w, a.val + units (node P w) ≤ len

theorem readers_lt {r w : ℕ} (h : w ∈ readers P T r) : w < P.nodes.val.length := List.mem_range.1 (List.mem_filter.1 h).1
theorem units_pos {n : Node} (h : 0 < n.count.val) : 0 < units n := by unfold units; split <;> omega
/-- New parts, or some of them, before the first run. -/
theorem spread_fresh {α : Type} [Inhabited α] {c len planes : ℕ} {second own : Bool} {d : α} {parts : List (draw.Part α)}
    (hw : Within P T c len) (hm : ∀ p ∈ parts, p.wire.val ∈ readers P T c ∧ Fresh P second planes own d p)
    (ho : parts.Pairwise fun p p' => p.at.val + p.len.val ≤ p'.at.val) (G : ℕ → ℕ → α → Prop) :
    Spread planes own len G (marks parts) 0 0 parts := by
  have room : ∀ p ∈ parts, 0 < p.len.val ∧ p.at.val + p.len.val ≤ len := fun p hp => by
    obtain ⟨m, f1, f2, -⟩ := hm p hp
    rw [f2]
    exact ⟨units_pos (hw _ m).1, (hw _ m).2.2 second _ f1⟩
  refine ⟨rfl, by rwa [marks, List.pairwise_map], fun p hp => ?_, fun _ _ _ _ h => absurd h (by omega), by omega, fun i hi => ?_⟩
  · obtain ⟨-, -, -, f3, f4⟩ := hm p hp
    exact ⟨(room p hp).1, (room p hp).2, by simp [f3], by simp [f4]⟩
  · have := (room _ (List.getElem_mem hi)).1
    omega
theorem parts_wide (W : Words64) {α : Type} [Inhabited α] (inst : core.marker.Copy α) (dflt : core.default.Default α) {d : α}
    (hd : dflt.default = ok d) (hc : inst.cloneInst.clone d = ok d) (wires : Slice Usize) {c len : ℕ} (e : nats wires.val = readers P T c)
    (hw : Within P T c len) (second : Bool) (planes : Usize) (h8 : planes.val ≤ 8) (own : Bool) :
    draw.parts inst dflt P wires second planes own ⦃ v => Marked P T c second (marks v.val) ∧
      (∀ p ∈ v.val, p.wire.val ∈ readers P T c ∧ Fresh P second planes.val own d p) ∧
      (InOrder P T c second → v.val.Pairwise fun p p' => p.at.val + p.len.val ≤ p'.at.val) ⦄ := by
  refine spec_mono (parts_any W inst dflt hd hc wires second planes h8 own fun w m => ⟨readers_lt (e ▸ m), (hw w (e ▸ m)).2.1⟩) fun v ⟨h1, h2⟩ => ?_
  rw [e] at h1
  have mem : ∀ p ∈ v.val, p.wire.val ∈ readers P T c := fun p hp => (List.mem_filter.1 (h1 ▸ List.mem_map_of_mem hp)).1
  refine ⟨⟨by rw [← h1, marks, List.map_map]; rfl, fun x hx => ?_⟩, fun p hp => ⟨mem p hp, h2 p hp⟩, fun o => ?_⟩
  · obtain ⟨p, m, rfl⟩ := List.mem_map.1 hx
    exact ⟨(h2 p m).1, (h2 p m).2.1⟩
  · have s : ((readers P T c).filter fun w => (placeOf P second w).isSome).Pairwise (· < ·) := (List.pairwise_lt_range.filter _).filter _
    rw [← h1, List.pairwise_map] at s
    exact s.imp_of_mem fun {p p'} m m' lt => (h2 p m).2.1 ▸ o _ (mem p m) _ (mem p' m') _ (h2 p m).1 _ (h2 p' m').1 lt

theorem held_sets (G : Region) (hG : ∀ p V, G.family = .Known p V → p.val < 32) : draw.numbers.held k G ⦃ v => nats v.val = heldOf k G ⦄ := by
  unfold draw.numbers.held draw.numbers.held_loop
  refine index_loop _ (fun j (v : alloc.vec.Vec Usize) => nats v.val = (List.range j).filter fun i => InFamily G.family (setAt k i)) _ _ _ _
    (by simp) (by simp [nats]) ?_ ?_
  · rintro i it it' v hi ee h
    have hi : i.val < k.sets.val.length := by simpa using hi
    simp only [draw.numbers.held_loop.body, ee, bind_tc_ok]
    step as ⟨U, hU⟩
    step with holds_spec _ _ hG as ⟨b, hb⟩
    rw [hU, ← setAt_eq hi] at hb
    have l : v.val.length ≤ i.val := by rw [← nats_length, h]; exact (List.length_filter_le ..).trans (by simp)
    have := k.sets.property
    split
    · step as ⟨v', hv'⟩
      exact ⟨_, rfl, by rw [hv', nats_append, h, List.range_succ, List.filter_append]; simp [nats, hb.1 ‹_›]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [h, List.range_succ, List.filter_append]; simp [mt hb.2 ‹_›]⟩
  · rintro it it' v ee h
    simp only [draw.numbers.held_loop.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem copies_spec (r : Usize) (hr : r.val < P.regions.val.length) : draw.numbers.copies P r ⦃ v => nats v.val = copiesOf P r.val ⦄ := by
  unfold draw.numbers.copies
  refine spec_bind (region_at r hr) ?_
  rintro _ rfl
  rw [unitEq, bind_tc_ok, copiesOf]
  have key : ∀ b : Usize, r.val ≤ b.val → b.val ≤ P.regions.val.length → draw.numbers.copies_loop ⟨r, b⟩ P.regions r (.new _) ⦃ v =>
      nats v.val = (List.range b.val).filter fun c => r.val ≤ c ∧ (c = r.val ∨ (region P c).copy.map (·.val) = some r.val) ⦄ := fun b h1 h2 => by
    unfold draw.numbers.copies_loop
    refine index_loop _ (fun j (v : alloc.vec.Vec Usize) => r.val ≤ j ∧ nats v.val =
      (List.range j).filter fun c => r.val ≤ c ∧ (c = r.val ∨ (region P c).copy.map (·.val) = some r.val)) _ _ _ _ h1
      ⟨le_rfl, by rw [List.filter_eq_nil_iff.2 fun c hc => by have := List.mem_range.1 hc; simp; omega]; rfl⟩ ?_ ?_
    · rintro c it it' v hc ee ⟨le, h⟩
      simp only [draw.numbers.copies_loop.body, ee, bind_tc_ok, uncurry_apply_pair]
      have l : v.val.length ≤ c.val := by rw [← nats_length, h]; exact (List.length_filter_le ..).trans (by simp)
      have := P.regions.property
      have yes (y : c.val = r.val ∨ (region P c.val).copy.map (·.val) = some r.val) : (do
          let out1 ← alloc.vec.Vec.push v c
          ok (ControlFlow.cont (it', out1)) : Result (ControlFlow _ (alloc.vec.Vec Usize))) ⦃ x => ∃ s', x = .cont (it', s') ∧ r.val ≤ c.val + 1 ∧
            nats s'.val = (List.range (c.val + 1)).filter fun c => r.val ≤ c ∧ (c = r.val ∨ (region P c).copy.map (·.val) = some r.val) ⦄ := by
        step as ⟨v', hv'⟩
        exact ⟨_, rfl, by omega, by rw [hv', nats_append, h, List.range_succ, List.filter_append, List.filter_singleton, decide_eq_true ⟨le, y⟩]; rfl⟩
      split
      · exact yes (.inl (by rw [‹c = r›]))
      · rename_i ne
        refine spec_bind (region_at c (by omega)) ?_
        rintro _ rfl
        have eq : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize (region P c.val).copy (some r) =
            ok (decide ((region P c.val).copy.map (·.val) = some r.val)) := by
          cases (region P c.val).copy <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, UScalar.eq_equiv]
        rw [eq, bind_tc_ok]
        split
        · exact yes (.inr (of_decide_eq_true ‹_›))
        · rename_i no
          have ne : c.val ≠ r.val := fun e => ne (UScalar.eq_of_val_eq e)
          refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
          rw [h, List.range_succ, List.filter_append, List.filter_singleton, decide_eq_false (by simp only [decide_eq_true_eq] at no; tauto)]
          simp
    · rintro it it' v ee h
      simp only [draw.numbers.copies_loop.body, ee, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h.2⟩
  split
  · rw [if_pos (by simpa using ‹decide _ = true›), bind_tc_ok]
    refine spec_mono (key r le_rfl hr.le) fun v hv => ?_
    rw [hv, List.filter_eq_nil_iff.2 fun c hc => by have := List.mem_range.1 hc; simp; omega]
  · rw [if_neg (by simpa using ‹¬ decide _ = true›), bind_tc_ok]
    exact key _ hr.le (by simp)
theorem weights_spec (W : Words64) (hk : Keyed k) (regions : Slice Region) (e : regions.val = P.regions.val) (these : Slice Usize)
    (h : ∀ c ∈ nats these.val, c < P.regions.val.length ∧ (region P c).slot.val < k.terms.slots.val) :
    draw.numbers.weights k regions these ⦃ v => v.val.length = these.val.length ∧
      ∀ i < these.val.length, WeighsG k (region P (nats these.val)[i]!).slot.val v.val[i]! ⦄ := by
  unfold draw.numbers.weights draw.numbers.weights_loop
  refine index_loop _ (fun j (v : alloc.vec.Vec draw.numbers.Weights) => v.val.length = j ∧
    ∀ i < j, WeighsG k (region P (nats these.val)[i]!).slot.val v.val[i]!) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro i it it' v hi ee ⟨l, p⟩
    have hi : i.val < these.val.length := by simpa using hi
    simp only [draw.numbers.weights_loop.body, ee, bind_tc_ok]
    step as ⟨c, hc⟩
    obtain ⟨h1, h2⟩ := h c.val (hc ▸ List.mem_map_of_mem (List.getElem_mem hi))
    refine spec_bind (Residue.slice_at_spec regions c (e ▸ h1)) fun G hG => ?_
    have hG : G = region P c.val := by rw [hG, e]; rfl
    refine spec_bind (weightsG_new W hk G.slot (hG ▸ h2)) fun w hw => ?_
    have := these.property
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by simp [hv', l], fun j hj => ?_⟩
    rw [hv']
    by_cases q : j = i.val
    · subst q
      rw [List.getElem!_append_right _ _ _ (by omega), l, Nat.sub_self, Residue.nats_get, getElem!_pos these.val _ hi, ← hc, ← hG]
      exact hw
    · rw [List.getElem!_append_left _ _ _ (by omega)]; exact p j (by omega)
  · rintro it it' v ee h
    simp only [draw.numbers.weights_loop.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem ring_parts_spec (W : Words64) (wires : Slice (alloc.vec.Vec Usize)) (these : Slice Usize) (second : Bool) (m : Usize) (hm : m.val ≤ 8)
    {len : ℕ} (h : ∀ c ∈ nats these.val, c < wires.val.length ∧ nats (wires.val[c]!).val = readers P T c ∧ Within P T c len ∧ InOrder P T c second)
    (G : ℕ → ℕ → ℕ → U64 → Prop) : draw.numbers.ring_parts P wires these second m ⦃ v => v.val.length = these.val.length ∧
      ∀ i < these.val.length, Marked P T (nats these.val)[i]! second (marks (v.val[i]!).val) ∧
        Spread m.val false len (G i) (marks (v.val[i]!).val) 0 0 (v.val[i]!).val ⦄ := by
  unfold draw.numbers.ring_parts draw.numbers.ring_parts_loop
  refine index_loop _ (fun j (v : alloc.vec.Vec (alloc.vec.Vec (draw.Part U64))) => v.val.length = j ∧
    ∀ i < j, Marked P T (nats these.val)[i]! second (marks (v.val[i]!).val) ∧
      Spread m.val false len (G i) (marks (v.val[i]!).val) 0 0 (v.val[i]!).val) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro i it it' v hi ee ⟨l, p⟩
    have hi : i.val < these.val.length := by simpa using hi
    simp only [draw.numbers.ring_parts_loop.body, ee, bind_tc_ok]
    step as ⟨c, hc⟩
    obtain ⟨h1, h2, h3, h4⟩ := h c.val (hc ▸ List.mem_map_of_mem (List.getElem_mem hi))
    refine spec_bind (Residue.slice_at_spec wires c h1) fun u hu => ?_
    refine spec_bind (parts_wide W core.marker.CopyU64 core.default.DefaultU64 rfl rfl u.deref (by rw [deref_val, hu, h2]) h3 second m hm false)
      fun w ⟨w1, w2, w3⟩ => ?_
    have := these.property
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by simp [hv', l], fun j hj => ?_⟩
    rw [hv']
    by_cases q : j = i.val
    · subst q
      rw [List.getElem!_append_right _ _ _ (by omega), l, Nat.sub_self, Residue.nats_get, getElem!_pos these.val _ hi, ← hc]
      exact ⟨w1, spread_fresh h3 w2 (w3 h4) _⟩
    · rw [List.getElem!_append_left _ _ _ (by omega)]; exact p j (by omega)
  · rintro it it' v ee h
    simp only [draw.numbers.ring_parts_loop.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

/-- What numbers::draw needs of region r. Points modulo 2^n are held in max n c₀ bits. -/
structure Shaped (P : Plan) (T : ℕ → Prop) (r c₀ : ℕ) : Prop where
  terms : Valid P.terms
  lt : r < P.regions.val.length ∧ P.regions.val.length < 2 ^ 32
  unit : let u := (region P r).unit; (∃ s, u = .Number s ∧ (s.val = 2 ∨ s.val = 4 ∨ s.val = 8)) ∨ u = .Up ∨ u = .Small ∨ u = .Prime ∨ u = .Down
  family : ((region P r).unit ≠ .Prime → (region P r).family = .All) ∧ ∀ p V, (region P r).family = .Known p V → p.val < 32
  held : c₀ ≤ 48 ∧ ∀ n : Usize, Plan.held P n ⦃ x => x.val = max n.val c₀ ⦄
  within : Within P T r (region P r).len.val
  order : InOrder P T r false ∧ ((region P r).unit = .Up → InOrder P T r true)
  copies : ∀ c ∈ copiesOf P r, (region P c).slot.val < P.terms.slots.val ∧ Within P T c (region P r).len.val ∧
    InOrder P T c ((region P r).unit = .Down) ∧ ∀ w ∈ readers P T c, (c ≠ r → (placeOf P ((region P r).unit = .Down) w).isSome) ∧
      ((placeOf P ((region P r).unit = .Down) w).isSome → ∃ n, ((node P w).ring = .Z n ∨ (node P w).ring = .L n) ∧ 1 ≤ n.val ∧ n.val ≤ 48 ∧
        n.val ≤ 8 * unitSize (region P r).unit)
  primes : ∀ w ∈ readers P T r, let u := (region P r).unit
    (u = .Prime ∨ u = .Down → (placeOf P false w).isSome → (node P w).ring = .P ∨ (node P w).ring = .Six) ∧
    (u = .Up → (placeOf P true w).isSome → (node P w).ring = .P) ∧ ((∃ s, u = .Number s) ∨ u = .Prime → placeOf P true w = none)
  small : (region P r).unit = .Small → ∃ w w', (readers P T r).filter (fun w => (placeOf P true w).isSome) = [w, w'] ∧
    (node P w).ring = .P ∧ (node P w').ring = .Residue ∧ ∀ a ∈ placeOf P true w', a.val + units (node P w') = (region P r).len.val
/-- The marks of the wires modulo P and q. -/
def PrimeMarks (P : Plan) (T : ℕ → Prop) (r : ℕ) (lp lq : Marks) : Prop := match (region P r).unit with
  | .Up => Marked P T r true lp ∧ lq = []
  | .Prime | .Down => Marked P T r false lp ∧ lq = []
  | .Small => Marked P T r true (lp ++ lq) ∧ lp.length = 1
  | _ => lp = [] ∧ lq = []
variable {r c₀ : ℕ}

theorem two_marks {α : Type} {v : List (draw.Part α)} {w w' : ℕ} (h : Marked P T r true (marks v))
    (e : (readers P T r).filter (fun w => (placeOf P true w).isSome) = [w, w']) : ∃ p p', v = [p, p'] ∧ p.wire.val = w ∧ p'.wire.val = w' := by
  have := h.1
  rw [e, marks, List.map_map] at this
  match v, this with
  | [p, p'], h => exact ⟨p, p', rfl, by simpa using h⟩
theorem mark_eq {second} {l l' : Marks} (h : Marked P T r second l) (h' : Marked P T r second l') : l = l' := by
  have e := h.1.trans h'.1.symm
  refine List.ext_getElem (by simpa using congrArg List.length e) fun i h1 h2 => ?_
  have e1 : l[i].1 = l'[i].1 := UScalar.eq_of_val_eq (by simpa [h1, h2] using congrArg (·[i]?) e)
  obtain ⟨a1, a2⟩ := h.2 _ (List.getElem_mem h1)
  obtain ⟨b1, b2⟩ := h'.2 _ (List.getElem_mem h2)
  rw [e1] at a1 a2
  exact Prod.ext e1 (Prod.ext (Option.some.inj (a1.symm.trans b1)) (UScalar.eq_of_val_eq (a2.trans b2.symm)))
theorem spread_empty {α : Type} [Inhabited α] {planes own len} (G : ℕ → ℕ → α → Prop) : Spread planes own len G [] 0 0 [] :=
  ⟨rfl, .nil, by simp, by simp, by simp⟩
theorem second_parts (W : Words64) (S : Shaped P T r c₀) (wires : Slice Usize) (e : nats wires.val = readers P T r) (own : Bool)
    (ho : own = true → (region P r).unit = .Prime) (G G') {β : Type} {f : _ → _ → Result β} {post : β → Prop}
    (hf : ∀ u v, PrimeMarks P T r (marks u.val) (marks v.val) → (∀ x ∈ marks v.val, x.2.1.val + x.2.2.val = (region P r).len.val) →
      Spread 1 own (region P r).len.val G (marks u.val) 0 0 u.val → Spread 1 false (region P r).len.val G' (marks v.val) 0 0 v.val → f u v ⦃ post ⦄) :
    (do let u ← draw.numbers.prime_parts P wires (region P r).unit own
        let v ← draw.numbers.residue_parts P wires (region P r).unit
        f u v) ⦃ post ⦄ := by
  have no (h : (region P r).unit ≠ .Prime) : own = false := by simpa using mt ho h
  have p64 := fun second own => parts_wide W core.marker.CopyU64 core.default.DefaultU64 rfl rfl wires e S.within second 1#usize (by simp) own
  have p32 := parts_wide W core.marker.CopyU32 core.default.DefaultU32 rfl rfl wires e S.within true 1#usize (by simp) false
  unfold draw.numbers.prime_parts draw.numbers.residue_parts
  rw [unitEq]
  rcases S.unit with ⟨s, u, -⟩ | u | u | u | u <;> simp only [PrimeMarks, u, reduceCtorEq, decide_false, decide_true, bind_tc_ok, bind_assoc,
    Bool.false_eq_true, if_false, if_true] at hf ⊢
  · exact hf _ _ ⟨rfl, rfl⟩ (by simp [marks]) (spread_empty _) (spread_empty _)
  · obtain rfl := no (by simp [u])
    exact spec_bind (p64 true false) fun v ⟨h1, h2, h3⟩ =>
      hf _ _ ⟨h1, rfl⟩ (by simp [marks]) (spread_fresh S.within h2 (h3 (S.order.2 u)) _) (spread_empty _)
  · obtain rfl := no (by simp [u])
    obtain ⟨w, w', e', -, -, last⟩ := S.small u
    refine spec_bind (p64 true false) fun v ⟨h1, h2, _⟩ => ?_
    obtain ⟨p, p', ev, -⟩ := two_marks h1 e'
    step as ⟨v1, hv1⟩
    refine spec_bind p32 fun z ⟨g1, g2, _⟩ => ?_
    obtain ⟨x, x', ez, -, rfl⟩ := two_marks g1 e'
    have same := mark_eq h1 g1
    rw [ev] at hv1 h2 same
    rw [ez] at g2 same
    have hv1 : v1.val = [p] := hv1
    obtain ⟨z1, ez1, hz1⟩ : ∃ z1, alloc.vec.Vec.swap_remove Global z 0#usize = ok (x, z1) ∧ z1.val = [x'] := by
      simp [alloc.vec.Vec.swap_remove, ez]
    simp only [ez1, bind_tc_ok, uncurry_apply_pair]
    refine hf v1 z1 ⟨?_, by simp [hv1, marks]⟩ (fun y hy => ?_) (hv1 ▸ spread_fresh S.within (fun y hy => h2 y (by simp_all)) (by simp) _)
      (hz1 ▸ spread_fresh S.within (fun y hy => g2 y (by simp_all)) (by simp) _)
    · convert g1 using 1
      simp only [marks, List.map_cons, List.map_nil, List.cons.injEq, and_true] at same
      simp [hv1, hz1, ez, marks, same.1]
    · obtain rfl : y = (x'.wire, x'.at, x'.len) := by simpa [hz1, marks] using hy
      obtain ⟨-, f1, f2, -⟩ := g2 x' (by simp)
      exact f2 ▸ last _ f1
  all_goals
    exact spec_bind (p64 false own) fun v ⟨h1, h2, h3⟩ =>
      hf _ _ ⟨h1, rfl⟩ (by simp [marks]) (spread_fresh S.within h2 (h3 S.order.1) _) (spread_empty _)

theorem copies_lt {c : ℕ} (h : c ∈ copiesOf P r) : c < P.regions.val.length := by
  unfold copiesOf at h
  split at h
  · simp at h
  · exact List.mem_range.1 (List.mem_filter.1 h).1
theorem task_spec (W : Words64) {aes streams} (hk : Keyed k) (ht : k.terms = P.terms) (r : Usize) (S : Shaped P T r.val c₀)
    (wires : Slice (alloc.vec.Vec Usize)) (hl : wires.val.length = P.regions.val.length)
    (hw : ∀ c, c = r.val ∨ c ∈ copiesOf P r.val → nats (wires.val[c]!).val = readers P T c) (own : Bool)
    (ho : own = true → (region P r.val).unit = .Prime) (b : ℕ) :
    draw.numbers.task k P r wires own ⦃ t => ∃ L : Layout, L.Ok k (region P r.val) ∧ L.own = own ∧
      L.slots = (copiesOf P r.val).map (fun c => (region P c).slot.val) ∧ PrimeMarks P T r.val L.primes L.residues ∧
      (∀ s < L.slots.length, Marked P T (copiesOf P r.val)[s]! ((region P r.val).unit = .Down) (L.rings s)) ∧
      Tabled k (region P r.val) L t.seeds t.weights.val ∧ Filling aes k streams (region P r.val) L b 0 t.wires ⦄ := by
  have um := umax W
  unfold draw.numbers.task
  refine spec_bind (region_at r S.lt.1) ?_
  rintro _ rfl
  refine spec_bind (copies_spec r S.lt.1) fun all ha => ?_
  refine spec_bind (small_spec _ hk.valid) fun e he => ?_
  have m8 := he.1.bounds
  have few : all.val.length < 2 ^ 32 := by
    rw [← nats_length, ha, copiesOf]
    split
    · simp
    · exact (List.length_filter_le ..).trans_lt (by simpa using S.lt.2)
  refine spec_bind (weights_spec (P := P) W hk _ (by simp) all.deref fun c hc => ?_) fun ws ⟨w1, w2⟩ => ?_
  · rw [deref_val, ha] at hc
    exact ⟨copies_lt hc, ht ▸ (S.copies c hc).1⟩
  rw [unitEq, bind_tc_ok]
  refine spec_bind (ring_parts_spec (T := T) W wires all.deref _ e.m (by rw [he.2.1]; omega) (len := (region P r.val).len.val) (fun c hc => ?_)
    fun s => RingSum b (inFamily k (region P r.val)) (wordG k (region P (copiesOf P r.val)[s]!).slot.val)
      fun i => pieceZ aes k.terms.long (region P r.val) (keyAt streams i)) fun rings ⟨r1, r2⟩ => ?_
  · rw [deref_val, ha] at hc
    exact ⟨hl ▸ copies_lt hc, hw c (.inr hc), (S.copies c hc).2.1, (S.copies c hc).2.2.1⟩
  rw [deref_val] at w1 w2 r1 r2
  rw [ha] at w2 r2
  have la : (copiesOf P r.val).length = all.val.length := by rw [← ha, nats_length]
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (Residue.slice_at_spec wires r (hl ▸ S.lt.1))
  simp only [ev, bind_tc_ok]
  refine second_parts W S v.deref (by rw [deref_val, hv]; exact hw _ (.inl rfl)) own ho
    (PrimeSum (inFamily k (region P r.val)) (weightP k) fun i => pieceP aes k.terms.long (region P r.val) (keyAt streams i))
    (StringSum (inFamily k (region P r.val)) (Draw.weightQ k 0) (fun i => pieceP aes k.terms.long (region P r.val) (keyAt streams i)) 0)
    fun u z h1 h2 h3 h4 => ?_
  refine spec_bind (region_at r S.lt.1) ?_
  rintro _ rfl
  refine spec_bind (held_sets _ S.family.2) fun held hh => ?_
  refine spec_bind (primes_new W hk) fun p hp => ?_
  step as ⟨i, hi⟩
  step with fromElem_spec as ⟨next, hn⟩
  have slot (s) (hs : s < all.val.length) : ((copiesOf P r.val).map fun c => (region P c).slot.val)[s]! = (region P (copiesOf P r.val)[s]!).slot.val := by
    rw [getElem!_pos _ s (by simpa [la] using hs), List.getElem_map, getElem!_pos (copiesOf P r.val) s (la ▸ hs)]
  have zero (s : ℕ) : (next.val[s]!).val = 0 := by rw [hn]; exact Residue.replicate_zero rfl _ _
  refine ⟨⟨_, fun s => marks (rings.val[s]!).val, marks u.val, marks z.val, own⟩, ⟨fun s hs => ?_, by simpa [la] using few, fun ⟨s, c⟩ => ?_,
    fun c => by simp [copiesOf, c], fun c => ?_, h2, fun o => .inl (ho o)⟩, rfl, rfl, h1, fun s hs => (r2 s (by simpa [la] using hs)).1,
    ⟨hh, hp, by simp [w1, la], fun s hs => ?_⟩, ⟨by simp [r1, la], by simp [hn, hi, la]⟩, fun s hs => ?_, by rw [zero]; exact h3, _, h4⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs
    exact ht ▸ (S.copies c hc).1
  · simp only [PrimeMarks, c] at h1; exact h1.1
  · unfold PrimeMarks at h1
    split at h1 <;> first | exact h1.2 | contradiction
  · dsimp only at hs ⊢
    rw [slot s (w1 ▸ hs)]; exact w2 s (w1 ▸ hs)
  · have hs : s < all.val.length := by simpa [la] using hs
    dsimp only
    rw [zero, slot s hs, ← he.2.1]; exact (r2 s hs).2

/-- The bits in which the sums of this many bytes are right. -/
def bitsOf (width : ℕ) : ℕ := if width = 2 then 16 else if width = 4 then 32 else 48
theorem width_spec (W : Words64) (S : Shaped P T r c₀) : draw.numbers.width P (region P r).unit ⦃ x => (x.val = 2 ∨ x.val = 4 ∨ x.val = 8) ∧
    unitSize (region P r).unit ≤ x.val ∧ if (region P r).unit = .Small then x.val = 4 else c₀ ≤ bitsOf x.val ⦄ := by
  have um := umax W
  have := S.held.1
  unfold draw.numbers.width
  rw [unitEq, bind_tc_ok]
  refine spec_bind (show _ ⦃ (h : Usize) => h.val = if (region P r).unit = .Small then 17 else max 1 c₀ ⦄ from ?_) fun h hh => ?_
  · split
    · exact (spec_ok _).2 (by rw [if_pos (by simpa using ‹decide _ = true›)]; rfl)
    · exact spec_mono (S.held.2 _) fun x hx => by rw [if_neg (by simpa using ‹¬ decide _ = true›)]; exact hx
  refine spec_bind (show _ ⦃ (x : Usize) => x.val = if 32 < h.val then 8 else if 16 < h.val then 4 else 2 ⦄ from ?_) fun x hx => ?_
  · split
    · exact (spec_ok _).2 (by rw [if_pos (show 32 < h.val from ‹h > 32#usize›)]; rfl)
    · rw [if_neg (show ¬ 32 < h.val from ‹¬ h > 32#usize›)]
      step as ⟨i, hi⟩
      have hi : i.val = if 16 < h.val then 1 else 0 := by rw [hi]; split <;> simp_all
      have : i.val ≤ 1 := by rw [hi]; split <;> omega
      step as ⟨j, hj⟩
      step as ⟨l, hl⟩
      rw [hl, hj, hi]; split <;> rfl
  refine spec_bind (show _ ⦃ (y : Usize) => y.val = unitSize (region P r).unit ⦄ from ?_) fun y hy => ?_
  · rcases S.unit with ⟨s, u, hs⟩ | u | u | u | u <;> simp only [u, program.Unit.bytes, unitSize] <;> step <;> simp [*]
  step as ⟨z, hz⟩
  have hz : z.val = max y.val x.val := by rw [hz]; simp
  rw [hz, hy, hx, hh, bitsOf]
  rcases S.unit with ⟨s, u, hs⟩ | u | u | u | u <;> simp only [u, unitSize, reduceCtorEq, if_false, if_true] <;> split_ifs <;> omega
theorem fill_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) {G : Region} {L : Layout} (streams : Slice (Array U8 64#usize))
    (C : Scene k streams.val G) (hL : L.Ok k G) (x : Usize) (hx : x.val = 2 ∨ x.val = 4 ∨ x.val = 8) (hs : unitSize G.unit ≤ x.val)
    (hu : (∃ s, G.unit = .Number s ∧ (s.val = 2 ∨ s.val = 4 ∨ s.val = 8)) ∨ G.unit = .Up ∨ G.unit = .Small ∨ G.unit = .Prime ∨ G.unit = .Down)
    (h4 : G.unit = .Small → x.val = 4) (t : draw.numbers.Task) (h1 : Tabled k G L t.seeds t.weights.val)
    (h2 : Filling aes k streams.val G L (bitsOf x.val) 0 t.wires) (reader : long.Reader) (hr : Reads reader k.terms.long) :
    draw.numbers.Task.fill t k G streams reader x L.own ⦃ t' reader' => Reads reader' k.terms.long ∧
      ∃ upto, G.len.val ≤ upto ∧ Filling aes k streams.val G L (bitsOf x.val) upto t'.wires ⦄ := by
  unfold draw.numbers.Task.fill
  refine spec_bind (small_spec _ C.fit.valid) fun e he => ?_
  have em := he.2.1
  have short (h : x.val ≤ 4) : (∃ s, G.unit = .Number s ∧ (s.val = 2 ∨ s.val = 4)) ∨ G.unit = .Up ∨ G.unit = .Small := by
    rcases hu with ⟨s, u, c⟩ | u | u | u | u <;> rw [u] at hs
    exacts [.inl ⟨s, u, by have : s.val ≤ x.val := hs; omega⟩, .inr (.inl u), .inr (.inr u), absurd (hs.trans h) (by decide),
      absurd (hs.trans h) (by decide)]
  rcases hx with hx | hx | hx <;> rw [hx] at h2 hs ⊢ <;> rcases he.1 with hm | hm | hm <;> simp only [em, hm]
  iterate 3
    refine narrow_spec W A streams C hL _ (by exact hm.symm) _ narrow_holds.1 _ (by decide +revert) (by decide) (short (by omega))
      (show _ ≤ 16 by omega) t h1 h2 reader hr
  iterate 3
    refine narrow_spec W A streams C hL _ (by exact hm.symm) _ narrow_holds.2.1 _ (by decide +revert) (by decide) (short (by omega))
      (show _ ≤ 32 by omega) t h1 h2 reader hr
  all_goals
    refine wide_spec W A streams C hL _ (by exact hm.symm) (hu.imp_right (.imp_right fun c => c.resolve_left (mt h4 (by omega)))) t h1 h2 reader hr

end Refine.SeedEngine.Batch.Proof.Num
