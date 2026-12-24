import Refine.Yedoma.Proof.Layout.FollowGates
import Refine.Yedoma.Proof.Sorting.Shapes
/-! # The code follows step 3 -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma.Proof.Laying
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open _root_.seed_engine.program (Wire Public Place Picks Family Ring Tie)
open Builder (on Makes)
open Deal (IsDealing Dealing pairs)
open Refine.Yedoma.Pure
variable [X : Engine] {c : gates.Builder} {b : Builder} {p : profile.Profile} {o : items.Order} {d : deal.Dealing} {D : Dealing}

/-- A lot has its two digits, each of four to six bits. -/
def Dig (x : Lot) : Prop := x.digits.length = 2 ∧ ∀ d ∈ x.digits, 4 ≤ d.bits ∧ d.bits ≤ 6
def Fine (x : Lot) : Prop := 0 < x.count ∧ x.first + x.count ≤ 64
abbrev flagsOf (l : List (Wire × alloc.vec.Vec Wire)) : List Program.Flagged := l.map fun x => (x.1, x.2.val)
theorem same_vec {α : Type} {I : core.clone.Clone α} (h : ∀ x, I.clone x = ok x) (l : Slice α) :
    alloc.slice.Slice.to_vec I l ⦃ v => v.val = l.val ⦄ :=
  spec_mono (alloc.slice.Slice.to_vec_spec _ l fun x _ => h x) fun v h => by rw [h]; rfl
theorem kind_ne (k : profile.Kind) : core.cmp.PartialEq.ne.trait_default profile.Kind.Insts.CoreCmpPartialEqKind k .Low ⦃ r =>
    (r = true ↔ k ≠ .Low) ⦄ := by
  cases k <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, profile.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant,
    profile.Kind.read_discriminant]

/-- The round of a public vector, as a program tells it. -/
noncomputable def roundOf (s : Builder) (u : Public) : Option ℕ := (on (Build.readyPublic u) s).map (·.1)
theorem ready_same {s t : Builder} {u k} (r : on (Build.readyPublic u) s = some (k, t)) : t = s := by
  obtain ⟨⟨a, q⟩, e, e'⟩ := Option.map_eq_some_iff.1 r
  obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e
  cases e; cases e'; rfl
theorem latest_iff (s : Builder) (l : List Public) (a : ℕ) : ∀ r, l.foldlM (fun r u => max r <$> on (Build.readyPublic u)) a s = some r ↔
    (∀ u ∈ l, roundOf s u ≠ none) ∧ r = (l.foldl (fun r u => max r ((roundOf s u).getD 0)) a, s) := by
  induction l generalizing a with
  | nil => simp [eq_comm]
  | cons u l ih =>
    intro r
    rw [run_foldlM_cons]
    constructor
    · rintro ⟨z, t, e, rest⟩
      obtain ⟨k, t', e, e'⟩ := run_map.1 e
      cases e'; cases ready_same e
      have := (ih _ _).1 rest
      simpa [roundOf, e] using this
    · rintro ⟨h, rfl⟩
      obtain ⟨⟨k, t⟩, e⟩ := Option.ne_none_iff_exists'.1 (show on (Build.readyPublic u) s ≠ none by simpa [roundOf] using h u (by simp))
      cases ready_same e
      exact ⟨_, s, run_map.2 ⟨k, s, e, rfl⟩, (ih _ _).2 ⟨fun v hv => h v (by simp [hv]), by simp [roundOf, e]⟩⟩
theorem foldl_max_le {α : Type} (g : α → ℕ) (l : List α) (a k : ℕ) :
    l.foldl (fun r u => max r (g u)) a ≤ k ↔ a ≤ k ∧ ∀ u ∈ l, g u ≤ k := by
  induction l generalizing a with
  | nil => simp
  | cons u l ih => simp [ih, and_assoc]

variable (H : Deps)
include H
theorem last_bits_f {L : List Lot} {a} (run : Pieces.latest (L.flatMap fun y => y.digits.flatMap (·.rest)) (.of c) = some (a, b))
    {l : Slice layout.Sort} (e : l.val.map Lot.of = L) (h3 : L.length ≤ 3) (hd : ∀ x ∈ L, Dig x) :
    layout.last_bits c l ⦃ r => r.val = a ∧ Builder.of c = b ⦄ := by
  subst e
  obtain ⟨h1, h2⟩ := (latest_iff _ _ _ _).1 run
  cases h2
  have := big
  simp only [List.length_map] at h3
  unfold layout.last_bits
  step as ⟨n, hn⟩
  unfold layout.last_bits_loop
  have two (i : ℕ) (h : i < l.val.length) : l.val[i].digits.val.length = 2 := by
    simpa [Lot.of] using (hd _ (List.mem_map_of_mem (List.getElem_mem h))).1
  refine range_loop _ n.val (fun i (out : Usize) => ∀ k, out.val ≤ k ↔ ∀ j < i, ∀ (h : j / 2 < l.val.length) (h' : j % 2 < l.val[j / 2].digits.val.length),
    ∀ u ∈ l.val[j / 2].digits.val[j % 2].rest.val, (roundOf (.of c) u).getD 0 ≤ k) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · intro i it it' out hi e h
    simp only [layout.last_bits_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have hn' : n.val = 2 * l.val.length := by simpa using hn
    step as ⟨i1, e1⟩
    step as ⟨s, es⟩
    step as ⟨i2, e2⟩
    have t2 := two i1.val (by omega)
    have : i2.val < s.digits.val.length := by rw [es, t2]; omega
    step as ⟨g, eg⟩
    have mem : ∀ u ∈ g.rest.val, roundOf (.of c) u ≠ none := fun u hu => h1 u (by
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨_, ⟨s, es ▸ List.getElem_mem _, rfl⟩, .of g, List.mem_map_of_mem (eg ▸ List.getElem_mem _), hu⟩)
    step with latest_f H ((latest_iff _ _ _ _).2 ⟨mem, rfl⟩) (l := alloc.vec.Vec.deref g.rest) (dv _) as ⟨r, er, _, _⟩
    have key : ∀ k, max out.val r.val ≤ k ↔ ∀ j < i.val + 1, ∀ (h : j / 2 < l.val.length) (h' : j % 2 < l.val[j / 2].digits.val.length),
        ∀ u ∈ l.val[j / 2].digits.val[j % 2].rest.val, (roundOf (.of c) u).getD 0 ≤ k := fun k => by
      rw [max_le_iff, h, er, foldl_max_le, Nat.forall_lt_succ_right]
      refine and_congr_right fun _ => ⟨fun x _ _ => ?_, fun x => ⟨by omega, ?_⟩⟩
      · simpa only [eg, es, e1, e2] using x.2
      · simpa only [eg, es, e1, e2] using x (by omega) (by rw [two _ (by omega)]; omega)
    split
    · exact spec_of_eq rfl ⟨_, rfl, by rwa [max_eq_right (by scalar_tac)] at key⟩
    · exact spec_of_eq rfl ⟨_, rfl, by rwa [max_eq_left (by scalar_tac)] at key⟩
  · intro it out e h
    simp only [layout.last_bits_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have hn' : n.val = 2 * l.val.length := by simpa using hn
    refine spec_of_eq rfl ⟨_, rfl, eq_of_forall_ge_iff fun k => ?_⟩
    rw [h, foldl_max_le]
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro x
      refine ⟨by omega, ?_⟩
      rintro u ⟨_, ⟨s, hs, rfl⟩, g, hg, hu⟩
      replace hg := List.mem_map.1 hg
      obtain ⟨g, hg, rfl⟩ := hg
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
      have := two i hi
      have a1 : (2 * i + j) / 2 = i := by omega
      have a2 : (2 * i + j) % 2 = j := by omega
      have := x (2 * i + j) (by omega) (by omega) (by simp only [a1, a2]; exact hj) u
      simp only [a1, a2] at this
      exact this hu
    · exact fun x j _ h h' u hu => x.2 u ⟨_, ⟨_, List.getElem_mem h, rfl⟩, _, List.mem_map_of_mem (List.getElem_mem h'), hu⟩

theorem digits_of_f {A B N R a} (run : Program.digitsOf A B N R (.of c) = some (a, b)) {all : Slice Wire} {bits n r : Usize}
    (out : alloc.vec.Vec Wire) (ea : all.val = A) (eb : bits.val = B) (en : n.val = N) (er : r.val = R) (ho : out.val.length ≤ 6) :
    layout.digits_of c all (bits, n, r) out ⦃ x c' out' =>
      Digits.of x = a.1 ∧ Builder.of c' = b ∧ out'.val = out.val ++ a.2 ∧ a.2.length ≤ 6 ∧ a.1.bits = B ⦄ := by
  subst ea eb en er
  have := big
  replace run := run_bind.1 run
  obtain ⟨picks, u1, r1, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨has, u2, r2, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨⟨low, rest⟩, u3, r3, run⟩ := run
  cases run
  unfold layout.digits_of
  dsimp only
  step with picks_f r1 (n := n) (r := r) rfl rfl as ⟨picks', p1, g1, g2⟩
  subst g1 g2
  step with given_public_f (c := { c with program := p1 }) r2 (n := n) (r := r) rfl rfl as ⟨has', p2, g3, g4⟩
  subst g3 g4
  have loop' : layout.digits_of_loop ⟨0#usize, 6#usize⟩ { c with program := p2 } all bits r out picks' (alloc.vec.Vec.new _) ⦃ c' o t =>
      Builder.of c' = b ∧ o.val = out.val ++ low ∧ t.val = rest ∧ low.length ≤ 6 ⦄ := by
    unfold layout.digits_of_loop
    refine range_follows _ _ (fun k x y u => Builder.of x.1 = u ∧ x.2.1.val = out.val ++ y.1 ∧ x.2.2.val = y.2 ∧ y.1.length ≤ k ∧
      y.2.length ≤ k) _ _ _ (n := 6) rfl r3 ⟨rfl, by simp, rfl, le_rfl, le_rfl⟩ ?_ ?_
    · rintro i it it' ⟨c1, o, t⟩ ⟨y1, y2⟩ u z u' hi e ⟨rfl, h1, h2, h3, h4⟩ r
      simp only [layout.digits_of_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      dsimp only at h1 h2 h3 h4 r
      replace r := run_bind.1 r
      obtain ⟨w, _, r4, r⟩ := r
      obtain ⟨hw, e4⟩ := run_entry.1 r4
      cases e4
      replace r := run_bind.1 r
      obtain ⟨w', u5, r5, r⟩ := r
      step as ⟨x, hx⟩
      step as ⟨s, hs⟩
      step with pick_f (c := c1) r5 (s := s) (by simp [hs, hx]) as ⟨y, q, g5, g6⟩
      subst g5 g6
      rw [run_ite] at r
      have : o.val.length < 100 := by simp [h1]; omega
      have : t.val.length < 100 := by simp [h2]; omega
      split
      · rw [if_pos (by scalar_tac)] at r
        cases r
        step as ⟨o', ho'⟩
        exact ⟨_, rfl, rfl, by simp [ho', h1], h2, by simp; omega, by omega⟩
      · rw [if_neg (by scalar_tac)] at r
        replace r := run_bind.1 r
        obtain ⟨v, u6, r6, r⟩ := r
        cases r
        step with open_f H (c := { c1 with program := q }) r6 rfl as ⟨v', c2, g7, g8⟩
        step as ⟨t', ht'⟩
        exact ⟨_, rfl, g8, h1, by simp [ht', h2, g7], by omega, by simp; omega⟩
    · rintro it it' ⟨c1, o, t⟩ e h
      simp only [layout.digits_of_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact spec_of_eq rfl ⟨_, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  step with loop' as ⟨c', o, t, g5, g6, g7, g8⟩
  refine ⟨by simp [Digits.of, g7, nats], g5, g6, ?_⟩
  simpa using g8

theorem digits_f {A R a} {x : layout.Sort} (run : Program.lotDigits A R (.of x) (.of c) = some (a, b)) {all : Slice Wire} {r : Usize}
    (ea : all.val = A) (er : r.val = R) (hx : Fine (.of x)) : layout.digits c x all r ⦃ out c' x' =>
      out.val = a.2 ∧ Builder.of c' = b ∧ Lot.of x' = a.1 ∧ Fine a.1 ∧ Dig a.1 ⦄ := by
  replace run := run_bind.1 run
  obtain ⟨⟨inner, l1⟩, u1, r1, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨⟨outer, l2⟩, u2, r2, run⟩ := run
  cases run
  have hc : x.count.val ≤ 64 := by have := hx.2; simp only [Lot.of] at this; omega
  unfold layout.digits
  step with shape_spec as ⟨sh, hsh⟩
  step as ⟨n, hn⟩
  step with digits_of_f H r1 (alloc.vec.Vec.new _) ea (bits := sh.inner) (congrArg Shape.inner hsh) hn er (by simp) as ⟨d1, c1, o1, g1, g2, g3, g4, g5⟩
  subst g2
  step with digits_of_f H r2 o1 ea (bits := sh.outer) (congrArg Shape.outer hsh) hn er (by simpa [g3] using g4) as ⟨d2, c2, o2, g6, g7, g8, g9, g10⟩
  step as ⟨y, hy⟩
  refine ⟨by simp [g8, g3], g7, by simp [Lot.of, hy, alloc.slice.Slice.into_vec, Array.make, g1, g6], hx, rfl, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, g5, g10, Lot.of]
  cases x.kind <;> decide

theorem flagged_f {A R u1 picks picked u2 a} {x : layout.Sort} (r1 : on (Build.picks ((Lot.of x).count * (Lot.of x).size) R) (.of c) = some (picks, u1))
    (r2 : Program.pickEach A picks u1 = some (picked, u2)) (r3 : Builder.gates.flag picked u2 = some (a, b)) {all : Slice Wire} {r : Usize}
    (ea : all.val = A) (er : r.val = R) (hx : Fine (.of x)) : layout.flagged c x all r ⦃ f c' x' =>
      (f.1, f.2.val) = a ∧ Builder.of c' = b ∧ Lot.of x' = { Lot.of x with places := some picks } ⦄ := by
  have hc : x.count.val ≤ 64 := by have := hx.2; simp only [Lot.of] at this; omega
  have := big
  unfold layout.flagged
  step with shape_spec as ⟨sh, hsh⟩
  have e : sh.places.val = (shape x.kind).places := congrArg Shape.places hsh
  have : x.count.val * sh.places.val ≤ 64 * 1536 := Nat.mul_le_mul hc (by rw [e]; cases x.kind <;> decide)
  step as ⟨n, hn⟩
  step with picks_f r1 (n := n) (by rw [hn, e]; rfl) er as ⟨v, q, g1, g2⟩
  subst g1 g2
  step with pick_each_f (c := { c with program := q }) r2 ea as ⟨w, c1, g3, g4⟩
  subst g3 g4
  step with flag_f H r3 (dv w) as ⟨f, c2, g5, g7⟩
  exact ⟨g5, g7, rfl⟩

variable (hd : IsDealing d D) {code : profile.Code} {K : Code} (hc : IsCode code K) (hk : K.Known)
include hd hc hk
theorem nonces_f {l : layout.Slot} {a} (run : Program.nonces K D (.of l) (.of c) = some (a, b)) (hs : SmallLots (Slot.of l).lots) :
    layout.nonces c d code l ⦃ x c' l' =>
      flagsOf x.1.val = a.2.1 ∧ x.2.val = a.2.2 ∧ Builder.of c' = b ∧ Slot.of l' = a.1 ∧ SmallLots a.1.lots ∧ a.2.1.length ≤ 3 ∧ a.2.2 < late ⦄ := by
  have := big
  replace run := run_bind.1 run
  obtain ⟨words, u1, r1, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨⟨digits, top⟩, u2, r2, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨ready, u3, r3, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨all, u4, r4, run⟩ := run
  cases run
  rw [show (Slot.of l).lots = l.sorts.val.map Lot.of from rfl] at r4
  have h3 : l.sorts.val.length ≤ 3 := by simpa [Slot.of] using hs.1
  have len : all.length = l.sorts.val.length := by simpa [Slot.of] using mapM_length r4
  unfold layout.nonces
  step with words_f H hd r1 (l := l.nonces) rfl as ⟨w, c1, g1, g2, g3⟩
  subst g1 g2
  step with nonce_f H hc hk w g3 r2 as ⟨made, c2, g4, g5, g6⟩
  subst g6
  step as ⟨s1, e1⟩
  step with same_vec (I := seed_engine.program.Public.Insts.CoreCloneClone) (fun _ => rfl) s1 as ⟨v, ev⟩
  have ev : v.val = top := by simp [ev, e1, g5]
  step with latest_f H r3 ((dv v).trans ev) as ⟨r, er, hr, g7⟩
  subst g7
  have loop' : layout.nonces_loop ⟨0#usize, alloc.vec.Vec.len l.sorts⟩ c2 l.sorts (alloc.vec.Vec.new _) made.digits r ⦃ c' s f =>
      Builder.of c' = b ∧ s.val.map Lot.of = all.map (·.1) ∧ flagsOf f.val = all.filterMap (·.2) ∧ ∀ z ∈ all, Fine z.1 ⦄ := by
    unfold layout.nonces_loop
    refine map_follows _ _ _ (fun x y u => Builder.of x.1 = u ∧ Upto Lot.of l.sorts.val y.length x.2.1.val (y.map (·.1)) ∧
      flagsOf x.2.2.val = y.filterMap (·.2) ∧ ∀ z ∈ y, Fine z.1) _ _ _ (by simp [Slot.of]) r4 ⟨rfl, .start, rfl, by simp⟩ ?_ ?_
    · rintro i it it' ⟨c1, s, f⟩ y u z u' hi e hy ⟨rfl, h1, h2, h4⟩ r
      simp only [layout.nonces_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      rw [List.getElem_map] at r
      replace hi : i.val < l.sorts.val.length := by simpa using hi
      dsimp only at h1 h2
      rw [hy] at h1
      have hl := h1.length hi.le
      have fine : Fine (.of l.sorts.val[i.val]) := hs.2 _ (List.mem_map_of_mem (List.getElem_mem hi))
      have : f.val.length ≤ 3 := by
        have := congrArg List.length h2; have := List.length_filterMap_le (·.2) y; simp only [List.length_map] at *; omega
      step as ⟨x, hx⟩
      rw [h1.get hi] at hx
      step with kind_ne as ⟨k, hk⟩
      rw [run_ite] at r
      split
      · next t =>
        rw [if_neg (by simpa [Lot.of, ← hx] using hk.1 t)] at r
        replace r := run_bind.1 r
        obtain ⟨picks, u5, r5, r⟩ := r
        replace r := run_bind.1 r
        obtain ⟨picked, u6, r6, r⟩ := r
        replace r := run_bind.1 r
        obtain ⟨fl, u7, r7, r⟩ := r
        cases r
        step as ⟨x1, back, hx1, hb⟩
        rw [h1.get hi] at hx1
        subst hx1
        step with flagged_f H r5 r6 r7 ((dv made.digits).trans g4) er fine as ⟨fl', c3, x3, g8, g9, g10⟩
        step as ⟨f', hf'⟩
        refine ⟨_, rfl, g9, ?_, by simp [hf', h2, g8], List.forall_mem_append.2 ⟨h4, List.forall_mem_singleton.2 fine⟩⟩
        simpa [hb, hy, g10] using h1.set hi x3
      · next t =>
        rw [if_pos (by simpa [Lot.of, ← hx] using mt hk.2 t)] at r
        cases r
        exact spec_of_eq rfl ⟨_, rfl, rfl, by simpa [hy] using h1.keep hi, by simp [h2],
          List.forall_mem_append.2 ⟨h4, List.forall_mem_singleton.2 fine⟩⟩
    · rintro it it' ⟨c1, s, f⟩ e ⟨h1, h2, h3, h4⟩
      simp only [layout.nonces_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact spec_of_eq rfl ⟨_, rfl, h1, h2.done len, h3, h4⟩
  step with loop' as ⟨c3, s, f, g8, g9, g10, g11⟩
  exact ⟨g10, er, g8, by simp [Slot.of, g9, ev], ⟨by simp; omega, List.forall_mem_map.2 g11⟩,
    (List.length_filterMap_le _ _).trans (by omega), hr⟩

theorem all_digits_f {l : layout.Slot} {a} (run : Program.allDigits K D (.of l) (.of c) = some (a, b)) (hs : SmallLots (Slot.of l).lots) :
    layout.all_digits c d code l ⦃ x c' l' => columnsOf x.1.val = a.2.1 ∧ x.2.val = a.2.2 ∧ a.2.2 < late ∧ Builder.of c' = b ∧
      Slot.of l' = a.1 ∧ SmallLots a.1.lots ∧ ∀ z ∈ a.1.lots, Dig z ⦄ := by
  have := big
  replace run := run_bind.1 run
  obtain ⟨words, u1, r1, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨⟨digits, top⟩, u2, r2, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨ready, u3, r3, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨all, u4, r4, run⟩ := run
  cases run
  rw [show (Slot.of l).lots = l.sorts.val.map Lot.of from rfl] at r4
  have h3 : l.sorts.val.length ≤ 3 := by simpa [Slot.of] using hs.1
  have len : all.length = l.sorts.val.length := by simpa [Slot.of] using mapM_length r4
  unfold layout.all_digits
  step with words_f H hd r1 (l := l.digits) rfl as ⟨w, c1, g1, g2, g3⟩
  subst g1 g2
  step as ⟨s0, e0⟩
  have e0 : s0.val = [] := by simp [e0, Std.Array.empty]
  step with digit_f H hc hk w g3 r2 e0 as ⟨made, c2, g4, g5, g6⟩
  subst g6
  step as ⟨s1, e1⟩
  step with same_vec (I := seed_engine.program.Public.Insts.CoreCloneClone) (fun _ => rfl) s1 as ⟨v, ev⟩
  have ev : v.val = top := by simp [ev, e1, g5]
  step with latest_f H r3 ((dv v).trans ev) as ⟨r, er, hr, g7⟩
  subst g7
  have loop' : layout.all_digits_loop ⟨0#usize, alloc.vec.Vec.len l.sorts⟩ c2 l.sorts (alloc.vec.Vec.new _) made.digits r ⦃ c' s f =>
      Builder.of c' = b ∧ s.val.map Lot.of = all.map (·.1) ∧ columnsOf f.val = all.map (·.2) ∧ ∀ z ∈ all, Fine z.1 ∧ Dig z.1 ⦄ := by
    unfold layout.all_digits_loop
    refine map_follows _ _ _ (fun x y u => Builder.of x.1 = u ∧ Upto Lot.of l.sorts.val y.length x.2.1.val (y.map (·.1)) ∧
      columnsOf x.2.2.val = y.map (·.2) ∧ ∀ z ∈ y, Fine z.1 ∧ Dig z.1) _ _ _ (by simp [Slot.of]) r4 ⟨rfl, .start, rfl, by simp⟩ ?_ ?_
    · rintro i it it' ⟨c1, s, f⟩ y u z u' hi e hy ⟨rfl, h1, h2, h4⟩ r
      simp only [layout.all_digits_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      rw [List.getElem_map] at r
      replace hi : i.val < l.sorts.val.length := by simpa using hi
      dsimp only at h1 h2
      rw [hy] at h1
      have hl := h1.length hi.le
      have fine : Fine (.of l.sorts.val[i.val]) := hs.2 _ (List.mem_map_of_mem (List.getElem_mem hi))
      have : f.val.length ≤ 3 := by have := congrArg List.length h2; simp only [columnsOf, List.length_map] at this; omega
      step as ⟨x1, back, hx1, hb⟩
      rw [h1.get hi] at hx1
      subst hx1
      step with digits_f H r ((dv made.digits).trans g4) er fine as ⟨o, c3, x3, g8, g9, g10, g11, g12⟩
      step as ⟨f', hf'⟩
      refine ⟨_, rfl, g9, by simpa [hb, hy, g10] using h1.set hi x3, by simpa [hf', columnsOf, g8] using h2, fun z hz => ?_⟩
      rcases List.mem_append.1 hz with h | h
      exacts [h4 z h, List.mem_singleton.1 h ▸ ⟨g11, g12⟩]
    · rintro it it' ⟨c1, s, f⟩ e ⟨h1, h2, h3, h4⟩
      simp only [layout.all_digits_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact spec_of_eq rfl ⟨_, rfl, h1, h2.done len, h3, h4⟩
  step with loop' as ⟨c3, s, f, g8, g9, g10, g11⟩
  exact ⟨g10, er, hr, g8, by simp [Slot.of, g9, ev], ⟨by simp; omega, List.forall_mem_map.2 fun z h => (g11 z h).1⟩,
    List.forall_mem_map.2 fun z h => (g11 z h).2⟩
end Refine.Yedoma.Proof.Laying
