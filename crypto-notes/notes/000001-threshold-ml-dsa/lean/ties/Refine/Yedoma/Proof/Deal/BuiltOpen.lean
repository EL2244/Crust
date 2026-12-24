import Refine.Yedoma.Proof.Deal.BuiltRun
/-! # Entries and bins open -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Rust yedoma Builder
open _root_.seed_engine.program (Wire)

theorem pairs_get {α β : Type} [Inhabited α] [Inhabited β] {R : α → β → Prop} {l m} (h : List.Forall₂ R l m) {i} (hi : i < l.length) :
    R l[i]! m[i]! := by
  have := h.length_eq
  rw [getElem!_pos l i hi, getElem!_pos m i (by omega)]
  exact h.get hi (by omega)
theorem pairs_mem {α β : Type} {R : α → β → Prop} {l m} (h : List.Forall₂ R l m) {y} (hy : y ∈ m) : ∃ x ∈ l, R x y := by
  induction h with
  | nil => cases hy
  | cons a _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, by simp, a⟩
    · obtain ⟨x, hx, h⟩ := ih hy
      exact ⟨x, by simp [hx], h⟩
theorem pairs_map {α β : Type} {f : α → β} {l m} (h : List.Forall₂ (fun x y => f y = f x) l m) : m.map f = l.map f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [a, ih]
theorem cost_sum {α : Type} (p : α → Prop) [DecidablePred p] (c : ℕ) (l : List α) :
    (l.map fun x => if p x then c else 0).sum = c * l.countP (p ·) := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih, Nat.mul_add, Nat.add_comm]

/-- Sides, bits and inputs do not bear on the rules. -/
theorem Dealt.reshape {D : Dealing} {n : Net} (h : Dealt D n) {l m}
    (hl : List.Forall₂ (fun x y : Entry => y = { x with side := y.side, bits := y.bits }) D.entries l)
    (hm : List.Forall₂ (fun x y : Bin => y = { x with inputs := y.inputs }) D.bins m) : Dealt { D with entries := l, bins := m } n := by
  have l1 := hl.length_eq
  have l2 := hm.length_eq
  have count : ∀ k : ℕ, l[k]!.count = D.entries[k]!.count := fun k => by
    by_cases c : k < D.entries.length
    · rw [pairs_get hl c]
    · rw [getElem!_neg l k (by omega), getElem!_neg D.entries k c]
  have before : ∀ b i k, Dealing.before { D with entries := l, bins := m } { b with inputs := i } k = D.before b k := fun b i k => by
    simp only [Dealing.before, count]
  have e1 (late) : l.map (·.binned late) = D.entries.map (·.binned late) := pairs_map (hl.imp fun _ _ e => by rw [e]; rfl)
  have e2 : m.map (·.late) = D.bins.map (·.late) := pairs_map (hm.imp fun _ _ e => by rw [e])
  have e3 : l.map (·.count) = D.entries.map (·.count) := pairs_map (hl.imp fun _ _ e => by rw [e])
  refine ⟨h.sets, ⟨l1 ▸ h.small.1, l1 ▸ h.small.2.1, by simpa only [Dealing.load, e3] using h.small.2.2.1, fun late => ?_⟩,
    fun i hi => ?_, fun i hi => ?_⟩
  · have a := congrArg (List.countP id) (e1 late)
    have b := congrArg (List.countP (· = late)) e2
    simp only [List.countP_map, Function.comp_def, id] at a b
    simpa only [a, b] using h.small.2.2.2 late
  · have hi : i < D.entries.length := l1 ▸ hi
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.entries i hi
    dsimp only
    rw [pairs_get hl hi]
    refine ⟨a1, a2, a3, a4, a5, fun j b a e => ?_⟩
    obtain ⟨b1, b2⟩ := a6 j b a e
    rw [pairs_get hm b1]
    exact ⟨l2 ▸ b1, by simpa only [before] using b2⟩
  · have hi : i < D.bins.length := l2 ▸ hi
    obtain ⟨a1, a2, a3, a4, a5⟩ := h.bins i hi
    dsimp only
    rw [pairs_get hm hi]
    refine ⟨a1, a2, by simpa only [before] using a3, a4, fun k hk => ?_⟩
    rw [pairs_get hl (a5 k hk).1]
    exact ⟨l1 ▸ (a5 k hk).1, (a5 k hk).2⟩

/-- The entries of the early or late bins are distinct, and early or late too. -/
theorem Dealt.bins_sum {D : Dealing} {n : Net} (h : Dealt D n) (late : Bool) (f : Entry → ℕ) :
    (D.bins.map fun b => if b.late = late then (b.entries.map (f D.entries[·]!)).sum else 0).sum ≤
      (D.entries.map fun e => if e.binned late then f e else 0).sum := by
  have nd : (D.bins.flatMap (·.entries)).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun b hb => ?_, List.pairwise_iff_getElem.2 fun i j hi hj ij k a b => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_get hb; exact (h.bins i hi).2.2.2.1
    · obtain ⟨-, -, -, x, e⟩ := (h.bins i hi).2.2.2.2 k (by simpa [hi] using a)
      obtain ⟨-, -, -, y, e'⟩ := (h.bins j hj).2.2.2.2 k (by simpa [hj] using b)
      rw [e] at e'; have := (Owner.dealer.inj e').2.1; omega
  refine le_trans (le_of_eq ?_) (sum_places (fun e => if e.binned late then f e else 0) D.entries nd fun k hk => ?_)
  · rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    refine congrArg _ (List.map_congr_left fun b hb => ?_)
    obtain ⟨i, hi, rfl⟩ := mem_get hb
    have key (k) (hk : k ∈ D.bins[i]!.entries) : D.entries[k]!.binned late = decide (D.bins[i]!.late = late) := by
      obtain ⟨-, -, a, x, e⟩ := (h.bins i hi).2.2.2.2 k hk
      simp only [Entry.binned, e, a]
    rw [Function.comp, List.map_congr_left (f := fun k : ℕ => if D.entries[k]!.binned late then f D.entries[k]! else 0)
      (g := fun k : ℕ => if D.bins[i]!.late = late then f D.entries[k]! else 0) fun k hk => by simp only [key k hk, decide_eq_true_eq]]
    split <;> simp only [List.map_const', List.sum_replicate, smul_zero]
  · obtain ⟨b, hb, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨i, hi, rfl⟩ := mem_get hb
    exact ((h.bins i hi).2.2.2.2 k hk).1
/-- The price of all entries and bins that open. -/
theorem Dealt.open_cost {D : Dealing} {n : Net} (h : Dealt D n) (late : Bool) :
    (D.entries.map fun e => if e.late = late then (if e.binned late then 128 else 1536) else 0).sum +
      (D.bins.map fun b => if b.late = late then 2176 + (b.entries.length + 25 * b.count) else 0).sum ≤
      (D.entries.map fun e => if e.late = late then 2305 + 25 * e.count else 0).sum := by
  have a := h.bins_sum late fun e => 1 + 25 * e.count
  have b := h.small.2.2.2 late
  have c : (D.bins.map fun b => if b.late = late then 2176 + (b.entries.length + 25 * b.count) else 0).sum =
      2176 * D.bins.countP (·.late = late) + (D.bins.map fun b => if b.late = late then (b.entries.map fun k => 1 + 25 * D.entries[k]!.count).sum else 0).sum := by
    rw [← cost_sum, ← List.sum_map_add]
    refine congrArg _ (List.map_congr_left fun b hb => ?_)
    obtain ⟨i, hi, rfl⟩ := mem_get hb
    rw [(h.bins i hi).2.2.1]
    split <;> simp [Dealing.before, List.sum_map_add, List.sum_map_mul_left]
  have d := cost_sum (fun e : Entry => e.binned late = true) 2176 D.entries
  simp only [Bool.decide_eq_true] at d
  have e : ∀ l : List Entry, (l.map fun e => if e.late = late then (if e.binned late then 128 else 1536) else 0).sum +
      (l.map fun e => if e.binned late then 2176 else 0).sum + (l.map fun e => if e.binned late then 1 + 25 * e.count else 0).sum ≤
      (l.map fun e => if e.late = late then 2305 + 25 * e.count else 0).sum := fun l => by
    rw [← List.sum_map_add, ← List.sum_map_add]
    refine List.sum_le_sum fun x _ => ?_
    have : x.binned late → x.late = late := fun y => by unfold Entry.binned at y; split at y <;> simp_all
    by_cases y : x.binned late <;> by_cases z : x.late = late <;> simp_all <;> omega
  have := e D.entries
  have := Nat.mul_le_mul_left 2176 b
  omega

/-- What Opened says of one entry and of one bin. -/
def Entry.Open (e : Entry) (n : Net) (late : Bool) (r : ℕ) : Prop := match e.owner with
  | .outside _ => e.side = none ∧ e.bits.length = width e.long ∧ ∀ w ∈ e.bits, e.Holds n w .Bit (r - 1) .ofSet ∧ r - 1 ≤ n.last
  | _ => e.bits = [] ∧ if late then ∃ w ∈ e.side, e.Holds n w (ringOf e.long) (r - 1) .given else e.side = e.source
def Bin.Open (b : Bin) (n : Net) (r : ℕ) : Prop := b.inputs.length = width b.long ∧ r ≤ n.last ∧
  ∀ w ∈ b.inputs, ∃ y ∈ n.node w, y.ring = .Bit ∧ y.count = b.count ∧ y.ready = r ∧ y.made = .input ∧ y.known = word32 (2 ^ b.owner)
theorem Entry.Open.within {e : Entry} {n n' late r} (h : e.Open n late r) (a : n.Within n') (l : e.late = late) : e.Open n' late r :=
  (Opened.within (D := ⟨.leaders 0, 0#u32, 0, [e], []⟩) (r := r - 1 + 1)
    ⟨by omega, fun x hx _ => by cases List.mem_singleton.1 hx; exact h, nofun⟩ a).2.1 e (by simp) l
theorem Bin.Open.within {b : Bin} {n n' r} (h : b.Open n r) (a : n.Within n') : b.Open n' r :=
  ⟨h.1, h.2.1.trans a.last, fun w hw => by
    obtain ⟨y, hy, hh⟩ := h.2.2 w hw
    obtain ⟨o, ho, -⟩ := a.node hy
    exact ⟨_, ho, hh⟩⟩
theorem built_width_le (long : Bool) : width long ≤ 23 := by cases long <;> decide

variable [X : Engine] {E : Sight} {V : Values} {u : Built} {D : Dealing} (B : Builds E) (C : Clear Builder.gates (reading E V))
include C in
/-- mapM, where the item x costs c x. -/
theorem gives_mapM {β γ : Type} {g : γ → Makes β} (Q : γ → β → Built → Prop) (c : γ → ℕ) {l : List γ}
    (keep : ∀ x b u u' k, (reading E V).Later k [] u u' → Q x b u → Q x b u')
    (hs : ∀ x ∈ l, ∀ u' k, (reading E V).Later k [] u u' → (reading E V).Gives (c x) u' (g x) (Q x)) :
    (reading E V).Gives (l.map c).sum u (l.mapM g) fun m u' => List.Forall₂ (Q · · u') l m := by
  induction l generalizing u with
  | nil => exact C.pure .nil
  | cons x l ih =>
    rw [List.mapM_cons]
    refine C.bind (hs x (by simp) u 0 (C.same u 0)) (by simp) fun b u' l1 h => ?_
    refine C.bind (ih fun y hy u'' k l2 => hs y (by simp [hy]) u'' _ (C.next l1 l2)) (by simp) fun m u'' l2 h' => C.pure ?_
    exact .cons (keep _ _ _ _ _ l2 h) h'

include B C
theorem gives_openEntry {r} {e : Entry} (hc : e.count < lanes) (hs : e.bitSlot < u.net.terms.slots.val ∧ e.slot < u.net.terms.slots.val)
    (hn : u.net.terms.n.val ≤ 31) (he : e.side = none ∧ e.bits = []) (hr : r ≤ u.net.last + 8) (ho : ∀ U, e.owner = .outside U → r ≤ u.net.last + 1) :
    ∀ k, k = (if e.binned e.late then 128 else 1536) → (reading E V).Gives k u (Dealing.openEntry r e) fun x u' => x = { e with side := x.side, bits := x.bits } ∧ x.Open u'.net e.late r := by
  intro k hk
  refine gives_sound fun s _ => ?_
  have hl : r - 1 < late := by have := s.small; have := late_big; omega
  unfold Dealing.openEntry
  split
  · next U c =>
    rw [if_neg (by simp [Entry.binned, c])] at hk
    refine C.bind (gives_turnTo B hs.1) (by omega) fun _ u1 l1 _ => ?_
    refine C.bind (C.mapM (k := 64) (fun _ w u' => e.Holds u'.net w .Bit (r - 1) .ofSet) (fun _ _ _ _ _ l h => h.within (later_within l))
      fun i _ u2 l2 => (gives_ofSet B hc hl).imp fun w u3 l3 a => ⟨_, a.1.node, rfl, rfl, rfl, rfl, fun _ me hme => ?_⟩)
      (by have := built_width_le e.long; simp; omega) fun m u2 l2 ⟨m1, m2⟩ => C.pure ⟨by rw [he.1], ?_⟩
    · have t := ((later_within l1).trans (later_within l2)).terms
      simp only [Entry.Knows, c]
      exact outside_bit (t ▸ hn) ((later_within l3).terms ▸ hme)
    · simp only [Entry.Open, c]
      refine ⟨he.1, by simpa using m1, fun w hw => ⟨?_, ?_⟩⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        simpa only [Entry.Holds, Entry.Knows, c] using m2 i hi
      · have := ((later_within l1).trans (later_within l2)).last
        have := ho U c
        omega
  · next c =>
    have form : ∀ x : Entry, x.owner = e.owner → ∀ n, x.bits = [] ∧ (if e.late then ∃ w ∈ x.side, x.Holds n w (ringOf x.long) (r - 1) .given
        else x.side = x.source) → x.Open n e.late r := fun x o n h => by
      unfold Entry.Open
      split
      · next U d => exact (c U (o ▸ d)).elim
      · exact h
    refine Reading.Gives.more (k := 128) ?_ (by split at hk <;> omega)
    split
    · next d =>
      refine C.bind (gives_turnTo B hs.2) (by omega) fun _ u1 l1 _ => ?_
      refine C.bind (gives_given B hc hl (ring_small _)) (by omega) fun w u2 l2 a => C.pure ⟨rfl, form { e with side := some w } rfl _ ⟨he.2, ?_⟩⟩
      rw [if_pos d]
      exact ⟨w, rfl, _, a.1.node, rfl, rfl, rfl, rfl, nofun⟩
    · next d => exact C.pure ⟨rfl, form { e with side := e.source } rfl _ ⟨he.2, by rw [if_neg d]⟩⟩

theorem gives_openBin {r} {b : Bin} (hc : b.count < lanes ∧ b.entries.length < lanes) (hs : b.slot < u.net.terms.slots.val) (hj : b.owner < 32)
    (hr : r ≤ u.net.last + 8) (he : ∀ k ∈ b.entries, k < D.entries.length ∧ ∀ w ∈ D.entries[k]!.side, u.net.Has w ∧ u.net.count w = D.entries[k]!.count)
    (hb : (b.entries.map (D.entries[·]!.count)).sum = b.count) :
    (reading E V).Gives (2176 + (b.entries.length + 25 * b.count)) u (D.openBin r b) fun x u' => x = { b with inputs := x.inputs } ∧ x.Open u'.net r ∧
      ∃ t, u'.net.tie t = some (D.sides b, [(b.owner, x.inputs)]) := by
  refine gives_sound fun s _ => ?_
  have small := s.small
  have wl := built_width_le b.long
  unfold Dealing.openBin
  refine C.bind (gives_turnTo B hs) (by omega) fun _ u1 l1 _ => ?_
  refine C.bind (C.mapM (k := 64 + (b.count + b.count / 64)) (fun _ w u' => r ≤ u'.net.last ∧
      ∃ y ∈ u'.net.node w, y.ring = .Bit ∧ y.count = b.count ∧ y.ready = r ∧ y.made = .input ∧ y.known = word32 (2 ^ b.owner))
    (fun _ w _ _ _ l h => ?_) fun i _ u2 l2 => (gives_input B hj hc.1 ?_).imp fun w u3 l3 a => ⟨?_, _, a.1.node, rfl, rfl, rfl, rfl, rfl⟩)
    (by rw [List.length_range]; exact (Nat.mul_le_mul_right _ wl).trans (by omega)) fun m u2 l2 ⟨m1, m2⟩ => ?_
  · obtain ⟨h1, y, hy, hh⟩ := h
    obtain ⟨o, ho, -⟩ := (later_within l).node hy
    exact ⟨h1.trans (later_within l).last, _, ho, hh⟩
  · have := later_calls l1
    have := later_calls l2
    omega
  · rw [(a.1.step nofun).last]; exact le_max_right ..
  simp only [List.length_range] at m1 ⊢
  have op : Bin.Open { b with inputs := m } u2.net r :=
    ⟨m1, (m2 0 (by rw [m1]; cases b.long <;> decide)).1, fun w hw => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw; exact (m2 i hi).2⟩
  refine C.bind (k₁ := 0) ((gives_mapM C (fun k x _ => x = D.entries[k]!) (fun _ => 0) (fun _ _ _ _ _ _ h => h) fun k hk u3 _ _ =>
    (C.entry (he k hk).1).imp fun x _ _ h => h.1.trans (getElem!_pos D.entries k (he k hk).1).symm).more (by simp)) (by omega) fun all u3 l3 h3 => ?_
  have e : all.filterMap (·.side) = D.sides b := by
    have : all = b.entries.map (D.entries[·]!) := by
      clear he hc
      generalize b.entries = k at h3
      induction h3 with
      | nil => rfl
      | cons a _ ih => rw [a, ih]; rfl
    rw [this, List.filterMap_map]; rfl
  have op := op.within (later_within l3)
  have w3 := ((later_within l1).trans (later_within l2)).trans (later_within l3)
  have cost : (D.sides b).length ≤ b.entries.length ∧ ((D.sides b).map u3.net.count).sum ≤ b.count := by
    refine ⟨List.length_filterMap_le .., hb ▸ ?_⟩
    unfold Dealing.sides
    clear hb h3 e hc
    generalize b.entries = k at he
    induction k with
    | nil => simp
    | cons a k ih =>
      have := ih fun x m => he x (by simp [m])
      have y := (he a (by simp)).2
      cases z : D.entries[a]!.side with
      | none => simp only [List.filterMap_cons, z, List.map_cons, List.sum_cons]; omega
      | some w => simp only [List.filterMap_cons, z, List.map_cons, List.sum_cons, w3.count (y w z).1, (y w z).2]; omega
  have := Nat.mul_le_mul_right (64 + (b.count + b.count / 64)) wl
  suffices (reading E V).Gives (640 + b.entries.length + b.count) u3 ((on (Build.tieParts (all.filterMap (·.side))) >>= fun t => [(b.owner, m)].forM fun y =>
      on (Build.numbers y.1 y.2 t)) >>= fun _ => (pure { b with inputs := m } : Makes Bin)) fun x u' => x = { b with inputs := x.inputs } ∧
        x.Open u'.net r ∧ ∃ t, u'.net.tie t = some (D.sides b, [(b.owner, x.inputs)]) by simpa [List.forM] using this.more (by omega)
  refine C.bind (gives_tied B (u := u3) (l := all.filterMap (·.side)) (all := [(b.owner, m)]) (.inl rfl)
      ((List.length_filterMap_le ..).trans_lt (h3.length_eq ▸ hc.2)) (fun w hw => ?_) ?_) (by rw [e]; simp; omega)
    fun _ u4 l4 h4 => C.pure ⟨rfl, op.within (later_within l4), e ▸ h4⟩
  · obtain ⟨x, hx, hw⟩ := List.mem_filterMap.1 hw
    obtain ⟨k, hk, rfl⟩ := pairs_mem h3 hx
    exact (((later_within l1).trans (later_within l2)).trans (later_within l3)).has ((he k hk).2 w hw).1
  · simp only [List.forall_mem_singleton]
    refine ⟨hj, List.ne_nil_of_length_pos (by rw [m1]; cases b.long <;> decide), by omega, fun w hw => ?_⟩
    obtain ⟨y, hy, -⟩ := op.2.2 w hw
    exact Net.has_of hy

theorem gives_open {late r} (h : Dealt D u.net) (sh : Shut D late) (h1 : 1 ≤ r) (h8 : r ≤ u.net.last + 8)
    (ho : r ≤ u.net.last + 1 ∨ D.code.leadersOf = 0) :
    (reading E V).Gives (D.entries.map fun e => if e.late = late then 2305 + 25 * e.count else 0).sum u (D.open late r) fun D' u' =>
      Dealt D' u'.net ∧ Opened D' u'.net late r ∧ Extends D D' ∧ D'.entries.length = D.entries.length ∧ (Shut D (!late) → Shut D' (!late)) ∧
        (∀ r', Opened D u.net (!late) r' → Opened D' u'.net (!late) r') ∧ Bound D' u'.net late ∧
        (Bound D u.net (!late) → Bound D' u'.net (!late)) := by
  refine gives_sound fun s _ => ?_
  have small := h.isSmall s.calls_lt
  have fewer := h.open_cost late
  unfold Dealing.open
  refine C.bind (k₁ := 0) (C.need h1) (by omega) fun _ u0 _ e => ?_
  subst e
  refine C.bind (gives_mapM C (fun (e x : Entry) u' => x = { e with side := x.side, bits := x.bits } ∧ (e.late = late → x.Open u'.net late r) ∧
      (e.late ≠ late → x = e)) (fun e => if e.late = late then (if e.binned late then 128 else 1536) else 0)
    (fun e x _ _ _ l h => ⟨h.1, fun c => (h.2.1 c).within (later_within l) (by rw [h.1]; exact c), h.2.2⟩) fun e he u1 _ l1 => ?_)
    (by omega) fun es u1 l1 hes => ?_
  · by_cases c : e.late = late
    · obtain ⟨i, hi, rfl⟩ := mem_get he
      obtain ⟨a1, a2, -, -, a5, -⟩ := h.entries i hi
      have t := (later_within l1).terms
      have := (later_within l1).last
      rw [if_pos c, if_pos (c := _ ∧ _) ⟨c, sh.1 _ he c⟩]
      exact (gives_openEntry B C ((Dealt.entry_le D hi).trans_lt h.small.2.2.1) (t ▸ ⟨a1, a2⟩) (t ▸ h.sets.2.2.2) (sh.1 _ he c) (by omega)
        (fun U o => by have := a5 U o; omega) _ (by rw [c])).imp fun x _ _ hx => ⟨hx.1, fun _ => c ▸ hx.2, fun d => (d c).elim⟩
    · rw [if_neg c, if_neg fun d => c d.1]
      exact C.pure ⟨rfl, fun d => (c d).elim, fun _ => rfl⟩
  dsimp only
  refine C.bind (gives_mapM C (fun (b x : Bin) u' => x = { b with inputs := x.inputs } ∧ (b.late = late → x.Open u'.net r ∧
      ∃ t, u'.net.tie t = some (Dealing.sides { D with entries := es } b, [(b.owner, x.inputs)])) ∧ (b.late ≠ late → x = b))
    (fun b => if b.late = late then 2176 + (b.entries.length + 25 * b.count) else 0) (fun b x _ _ _ l h => ⟨h.1, fun c => have ⟨a, t, a1⟩ := h.2.1 c
      ⟨a.within (later_within l), t, (later_within l).tie a1⟩, h.2.2⟩)
    fun b hb u2 _ l2 => ?_) (by omega) fun bs u2 l2 hbs => C.pure ?_
  · by_cases c : b.late = late
    · obtain ⟨i, hi, rfl⟩ := mem_get hb
      obtain ⟨a1, a2, a3, -, a5⟩ := h.bins i hi
      have w := (later_within l1).trans (later_within l2)
      have := w.last
      rw [if_pos c, if_pos ⟨c, sh.2 _ hb c⟩]
      refine (gives_openBin B C (small.2.2.2 _ hb) (w.terms ▸ a2) a1 (by omega) (fun k hk => ?_) ?_).imp
        fun x _ _ hx => ⟨hx.1, fun _ => hx.2, fun d => (d c).elim⟩
      swap
      · rw [a3, Dealing.before, List.take_length]
        exact congrArg _ (List.map_congr_left fun k hk => by rw [(pairs_get hes (a5 k hk).1).1])
      obtain ⟨b1, -, b3, a, b4⟩ := a5 k hk
      obtain ⟨c1, c2, -⟩ := pairs_get hes b1
      refine ⟨hes.length_eq ▸ b1, fun v hv => ?_⟩
      have o := c2 (b3.trans c)
      have : es[k]!.owner = .dealer D.bins[i]!.owner i a := by rw [c1]; exact b4
      simp only [Entry.Open, this] at o
      have o := o.2
      split at o
      · obtain ⟨v', hv', y, hy, -, z, -⟩ := o
        cases Option.mem_unique hv hv'
        exact ⟨(later_within l2).has (Net.has_of hy), by rw [(later_within l2).count (Net.has_of hy), ← z]; simp [Net.count, Option.mem_def.1 hy]⟩
      · obtain ⟨y, hy, -, z, -⟩ := (h.entries k b1).2.2.2.1 v (by rw [c1] at o; exact o ▸ hv)
        exact ⟨w.has (Net.has_of hy), by rw [w.count (Net.has_of hy), c1, ← z]; simp [Net.count, Option.mem_def.1 hy]⟩
    · rw [if_neg c, if_neg fun d => c d.1]
      exact C.pure ⟨rfl, fun d => (c d).elim, fun _ => rfl⟩
  · have keepE : ∀ x ∈ es, x.late = !late → x ∈ D.entries := fun x hx c => by
      obtain ⟨e, he, a, -, b⟩ := pairs_mem hes hx
      rwa [b (by rw [a] at c; simp at c; simp [c])]
    have keepB : ∀ x ∈ bs, x.late = !late → x ∈ D.bins := fun x hx c => by
      obtain ⟨e, he, a, -, b⟩ := pairs_mem hbs hx
      rwa [b (by rw [a] at c; simp at c; simp [c])]
    have w := (later_within l1).trans (later_within l2)
    refine ⟨((h.later l1).later l2).reshape (hes.imp fun _ _ h => h.1) (hbs.imp fun _ _ h => h.1), ⟨h1, fun x hx c => ?_, fun x hx c => ?_⟩,
      ⟨rfl, rfl, hes.length_eq.le, fun i hi => (pairs_get hes hi).1⟩, hes.length_eq.symm,
      fun a => ⟨fun x hx c => a.1 x (keepE x hx c) c, fun x hx c => a.2 x (keepB x hx c) c⟩,
      fun r' a => have a := a.within w; ⟨a.1, fun x hx c => a.2.1 x (keepE x hx c) c, fun x hx c => a.2.2 x (keepB x hx c) c⟩,
      fun x hx c => ?_, fun a x hx c => ?_⟩
    · obtain ⟨e, he, a, b, -⟩ := pairs_mem hes hx
      exact (b (by rw [a] at c; exact c)).within (later_within l2) c
    · obtain ⟨e, he, a, b, -⟩ := pairs_mem hbs hx
      exact (b (by rw [a] at c; exact c)).1
    · obtain ⟨e, he, a, b, -⟩ := pairs_mem hbs hx
      obtain ⟨t, b1⟩ := (b (by rw [a] at c; exact c)).2
      exact ⟨t, by rw [a]; exact b1⟩
    · have m := keepB x hx c
      obtain ⟨t, b1⟩ := a x m c
      refine ⟨t, ?_⟩
      obtain ⟨i, hi, rfl⟩ := mem_get m
      have : Dealing.sides { D with entries := es, bins := bs } D.bins[i]! = D.sides D.bins[i]! := List.filterMap_congr fun k hk => by
        obtain ⟨b1, -, b3, -⟩ := (h.bins i hi).2.2.2.2 k hk
        show es[k]!.side = _
        rw [(pairs_get hes b1).2.2 (by rw [b3, c]; simp)]
      exact this ▸ w.tie b1
end Refine.Yedoma.Deal
