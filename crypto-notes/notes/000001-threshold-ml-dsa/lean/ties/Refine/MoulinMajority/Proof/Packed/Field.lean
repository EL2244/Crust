import Refine.MoulinMajority.Proof.Engine.FoldSpec
import Refine.MoulinMajority.Proof.Packed.Layout
import Refine.MoulinMajority.Proof.Packed.Told
import Refine.MoulinMajority.Proof.Prepare.Program
import Refine.MoulinMajority.Proof.Wire.Field
open MoulinMajority.Packed
/-! # layout.rs: the sides of a packed deal and its field -/
noncomputable section
namespace Refine.Moulin.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : MoulinMajority.Setup} {t : MoulinMajority.Task G} {l : packed.layout.Layout} {g : group.Group} {j : MoulinMajority.Party G}

@[step] theorem runs_spec : plain.RUNS ⦃ r => r.val = 22 ⦄ := by
  unfold plain.RUNS dist.SIGNS dist.BITS; step as ⟨a, ha⟩; step as ⟨r, e⟩; simp at ha; omega
theorem word_of (hw : Usize.max = 2 ^ 64 - 1) {n : ℕ} (h : n < 2 ^ 40) : ∃ u : Usize, u.val = n :=
  ⟨UScalar.ofNatCore n (by have : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by scalar_tac
                           have : 0 < 2 ^ UScalarTy.Usize.numBits := by positivity
                           omega), by simp⟩
/-- The layout of a packed task. -/
theorem of_spec {c : committee.Task} {parts} (hc : BatchTaskIs c t parts) (hk : t.slots ≠ 0) :
    packed.layout.Layout.of c ⦃ l => LayoutIs l t ⦄ := by
  have hg := hc.group; have s := hg.sound; have m := s.max
  have ok : Ok t := ⟨s.setup, s.task, hk⟩
  have F := ok.facts
  have a1 := F.k63; have a2 := F.c_le; have a3 := F.c_pos; have a4 := F.T_le; have a5 := F.B_le; have a6 := F.width_le
  have a7 := F.cands_le; have a8 := F.counts; have a9 := F.K32; have b1 := F.k2; have b2 := F.products; have b3 := F.old; have b4 := F.old128
  have b5 := MoulinMajority.Plan.k_le _ b2.1 b2.2
  have ek := hg.k; have ef := hg.f; have ea := hc.attempts; have eu := hc.audits; have N := n_val; have C := coordinates_val; have cb := coin_bits
  have D : suite.D.val = 8 := by unfold suite.D; rfl
  have DQ : suite.DQ.val = 16 := by unfold suite.DQ; rfl
  have eo : c.group.old.val.length = #t.parties := by rw [hg.old_length, MoulinMajority.Task.partyList, length_sort]
  have ec : t.candidates = t.attempts + t.audits := rfl
  have ed : deg t = t.f + t.slots - 1 := rfl
  unfold packed.layout.Layout.of rounding.candidates
  step as ⟨cands, h0⟩
  refine spec_bind (per_spec _ _ (by omega)) fun c' h1 => spec_bind (per_spec _ _ (by omega)) fun T h2 => ?_
  replace h1 : c'.val = polysPerUnit t := by rw [h1, N, ek]; rfl
  replace h2 : T.val = attemptGroups t := by rw [h2, ea, ek]; rfl
  have : c.group.f.val ≤ c.group.old.val.length := by omega
  step as ⟨w, h3⟩
  replace h3 : w.val = width t := by rw [h3, width, ← eo, ef]; simp
  step as ⟨i1, e1⟩
  have p1 : i1.val * c.attempts.val = polysPerVector t := by rw [e1, h1, ea]; rfl
  step as ⟨B, h4⟩
  step as ⟨i2, e2⟩
  have p2 : i2.val * B.val = 22 * polysPerVector t := by rw [e2, h4, p1]
  have p3 : coins.COIN_BITS.val * T.val = 764 * attemptGroups t := by rw [cb, h2]
  step as ⟨i3, e3⟩; step as ⟨i4, e4⟩; step as ⟨roots, h5⟩; step as ⟨i5, e5⟩
  refine spec_bind (per_spec _ _ (by omega)) fun i6 e6 => ?_
  have p4 : c'.val * i6.val = MoulinMajority.Packed.mixing t := by rw [h1, e6, e5, ea, h3]; rfl
  have p5 : MoulinMajority.Packed.mixing t ≤ 128 * 352 := Nat.mul_le_mul a2 ((per_le_self _ _ (by omega)).trans (by omega))
  step as ⟨mixing, h6⟩; step as ⟨i7, e7⟩
  have p6 : i7.val * cands.val = 11 * polysPerUnit t * t.candidates := by rw [e7, h1, h0, ea, eu]; rfl
  have p7 : 11 * polysPerUnit t * t.candidates ≤ 11 * 128 * 40 := Nat.mul_le_mul (by omega) a7.1
  step as ⟨i8, e8⟩; step as ⟨i9, e9⟩; step as ⟨i10, e10⟩
  have p8 : i10.val * T.val = 242 * attemptGroups t := by rw [e10, e9, h2]
  step as ⟨i11, e11⟩; step as ⟨i12, e12⟩
  refine spec_bind (per_spec _ _ (by omega)) fun tied h7 => ?_
  replace h7 : tied.val = MoulinMajority.Packed.tied t := by rw [h7, e12, e8, e11, p6, p8, h3]; rfl
  step as ⟨i13, e13⟩; step as ⟨i14, e14⟩; step as ⟨i15, e15⟩; step as ⟨i16, e16⟩; step as ⟨first, e17⟩
  have p9 : dist.COORDINATES.val * c.attempts.val = 2816 * t.attempts := by rw [C, ea]
  step as ⟨second, e18⟩
  refine spec_bind (Pₘ := fun x : Usize => x.val = (plan t).products) ?_ fun most e19 => ?_
  · have : (plan t).products = max first.val second.val := by show max _ _ = _; congr 1 <;> omega
    split <;> rw [spec_ok, this] <;> scalar_tac
  refine spec_bind (Eng.pieces_spec (plan t) ⟨b2.1, by omega⟩ most e19) fun pieces h8 => ?_
  replace h8 : nats pieces.val = [(plan t).k1, (plan t).k2] := h8
  step as ⟨i17, f1⟩; step as ⟨d, h9⟩
  obtain ⟨u0, v0⟩ := word_of m (n := (count t false).1) (by omega)
  obtain ⟨u1, v1⟩ := word_of m (n := (count t true).1) (by omega)
  obtain ⟨u2, v2⟩ := word_of m (n := (count t true).2) (by omega)
  have L (a : Array Usize 3#usize) (ha : nats a.val = [(count t false).1, (count t true).1, (count t true).2]) :
      LayoutIs ⟨c.group.k, d, c', T, B, w, roots, mixing, tied, cands, pieces, a⟩ t :=
    ⟨ok, s.wide, ek, by dsimp only; omega, h1, h2, by dsimp only; omega, h3, by dsimp only [MoulinMajority.Packed.roots]; omega, by dsimp only; omega, h7,
      by dsimp only; omega, h8, ha⟩
  have L0 := L (Array.make 3#usize [u0, u1, u2]) (by simp [nats, v0, v1, v2])
  have k1 := congrArg (·[0]?) h8; have k2 := congrArg (·[1]?) h8; have x1 := congrArg (·[0]?) hc.extra; have x2 := congrArg (·[1]?) hc.extra
  rw [nats_at (by simp)] at k1 k2 x1 x2
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at k1 k2 x1 x2
  step as ⟨i18, g1⟩
  replace g1 : i18.val = (plan t).k1 := by rw [g1]; exact k1
  step as ⟨i19, g2⟩; step as ⟨i20, g3⟩; step as ⟨i21, g4⟩
  replace g4 : i21.val = (plan t).k2 := by rw [g4]; exact k2
  step as ⟨i22, g5⟩; step as ⟨i23, g6⟩
  have q1 : suite.D.val * i23.val = 8 * i23.val := by rw [D]
  step as ⟨check, g7⟩
  have c1 : (count t true).1 = rest t true + 2856 + 256 * t.attempts + 16 * (plan t).k1 + 16 * (plan t).k2 := rfl
  have c2 : (count t true).2 = 2816 * t.candidates + 32 := rfl
  have c3 : (count t false).1 = rest t false + MoulinMajority.Packed.start t 11 + 24 := rfl
  refine spec_bind (L0.rest_spec true) fun i24 g8 => ?_
  have q2 : ntt.N.val * c.attempts.val = 256 * t.attempts := by rw [N, ea]
  step as ⟨i25, g9⟩; step as ⟨i26, g10⟩; step as ⟨i27, g11⟩; step as ⟨i28, g12⟩; step as ⟨i29, g13⟩
  replace g13 : i29.val = 0 := by rw [g13]; exact x1
  step as ⟨i30, g14⟩; step as ⟨kept, g15⟩
  refine spec_bind (L0.rest_spec false) fun i31 g16 => spec_bind (L0.start_spec 11#usize (by simp) (by simp)) fun i32 g17 => ?_
  replace g17 : i32.val = MoulinMajority.Packed.start t 11 := g17
  have q3 : dist.COORDINATES.val * cands.val = 2816 * t.candidates := by rw [C, h0, ea, eu]; rfl
  step as ⟨i33, g18⟩; step as ⟨i34, g19⟩; step as ⟨i35, g20⟩; step as ⟨i36, g21⟩; step as ⟨i37, g22⟩
  replace g22 : i37.val = 0 := by rw [g22]; exact x2
  step as ⟨i38, g23⟩; step as ⟨i39, g24⟩; step as ⟨i40, g25⟩
  have z0 : i35.val = (count t false).1 := by rw [g20, g18, g19, g16, g17, D, c3]
  have z1 : kept.val = (count t true).1 := by omega
  have z2 : i40.val = (count t true).2 := by omega
  exact L _ (by simp [nats, z0, z1, z2])
theorem idxOf_places (hj : j ∈ partyList t) : ∀ {L : List (MoulinMajority.Party G)}, L ⊆ partyList t → (placesOf t L).idxOf (placeOf t j) = L.idxOf j
  | [], _ => rfl
  | a :: L, h => by
    have ih := idxOf_places hj (L := L) fun x hx => h (List.mem_cons_of_mem _ hx)
    rw [placesOf, List.map_cons, List.idxOf_cons, List.idxOf_cons, ← placesOf, ih]
    by_cases e : a = j
    · simp [e]
    · have : placeOf t a ≠ placeOf t j := fun c => e (placeOf_inj (h List.mem_cons_self) c)
      simp [beq_false_of_ne e, beq_false_of_ne this]
theorem parties_sub (t : MoulinMajority.Task G) (b : Bool) : holders t b ⊆ partyList t := fun x hx => List.mem_append_left _ (mem_olds.2 (by
  cases b
  exacts [mem_plain.1 hx, MoulinMajority.Task.keepers_subset t (mem_kept.1 hx)]))
/-- The position of a party's place among the places of a side. -/
theorem idxOf_side (b : Bool) (hj : j ∈ partyList t) : (placesOf t (holders t b)).idxOf (placeOf t j) = pos t b j :=
  idxOf_places hj (parties_sub t b)
theorem side_nodup (t : MoulinMajority.Task G) (b : Bool) : (placesOf t (holders t b)).Nodup :=
  (seats_nodup b).map_on fun _ hx _ _ e => placeOf_inj (parties_sub t b hx) e
theorem side_size (F : Facts t) (b : Bool) : degree t b + 2 ≤ (holders t b).length ∧ (holders t b).length ≤ 128 := by
  have := F.old; have := F.old128; have := F.keep; have := F.f1; have := F.k2; have := card_le_card F.keepOld
  cases b <;> simp only [degree, holders, length_sort, deg, Bool.false_eq_true, if_false, if_true] at * <;> omega
theorem vecOf_fst (n : ℕ) {v : ℕ} (hv : v < 3) : (vecOf t n v).1 = decide (v ≠ 0) ∧ (vecOf t n v).2.1 = decide (v = 2) := by
  interval_cases v <;> exact ⟨rfl, rfl⟩
theorem vecOf_le (F : Facts t) (n v : ℕ) : (vecOf t n v).2.2 ≤ 2 ^ 22 := by
  have c := F.counts
  have testVal (b : Bool) : gives t b n ≤ 2 ^ 22 := by
    have := place_succ t b n; have := place_mono t b (show n + 1 ≤ max (n + 1) 11 by omega)
    have := place_late t b (show 11 ≤ max (n + 1) 11 by omega); have := c.2.2.2.2.2.2 b
    omega
  rcases v with _ | _ | _ | v <;> simp only [vecOf, MoulinMajority.vectors, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  exacts [testVal _, testVal _, by split <;> omega, by omega]
theorem vector_spec (v n : Usize) (hv : v.val < 3) : packed.layout.vector v n ⦃ r => FormIs r (decide (v.val = 2), n.val) ⦄ := by
  unfold packed.layout.vector
  split
  · rw [show decide (v.val = 2) = false by scalar_tac]; exact values_spec n
  · rw [show decide (v.val = 2) = true by scalar_tac]; exact values_q_spec n
def Same (c c' : wire.Field) : Prop := c'.route = c.route ∧ c'.from = c.from ∧ c'.to = c.to
/-- The forms by place: done before place i, mid at it, and base after it. -/
def Rows (t : MoulinMajority.Task G) (L : List (alloc.vec.Vec pack.Vector)) (i : ℕ) (done mid base : MoulinMajority.Party G → MoulinMajority.Form) : Prop :=
  List.Forall₂ (fun (e : alloc.vec.Vec pack.Vector) j => List.Forall₂ FormIs e.val
    (if placeOf t j < i then done j else if placeOf t j = i then mid j else base j)) L (partyList t)
section
variable (s : Sound t) {L : List (alloc.vec.Vec pack.Vector)} {i : ℕ} {done mid mid' base : MoulinMajority.Party G → MoulinMajority.Form} (R : Rows t L i done mid base)
  (hi : i < (partyList t).length)
include s R hi
theorem Rows.at : ∃ h : i < L.length, List.Forall₂ FormIs L[i].val (mid (partyList t)[i]) := by
  have := List.Forall₂.get R (i := i) (by rw [R.length_eq]; exact hi) hi
  simp only [List.get_eq_getElem, s.placeOf_at hi, lt_irrefl, if_false, if_true] at this
  exact ⟨_, this⟩
theorem Rows.put {x : alloc.vec.Vec pack.Vector} (hx : List.Forall₂ FormIs x.val (mid' (partyList t)[i])) : Rows t (L.set i x) i done mid' base := by
  refine List.forall₂_of_length_eq_of_get (by simpa using R.length_eq) fun k k1 k2 => ?_
  have := List.Forall₂.get R (i := k) (by simpa using k1) k2
  simp only [List.get_eq_getElem, s.placeOf_at k2, List.getElem_set] at this ⊢
  by_cases e : i = k
  · subst e; simpa using hx
  · simpa only [if_neg e, if_neg (Ne.symm e)] using this
theorem Rows.next (e : mid (partyList t)[i] = done (partyList t)[i]) : Rows t L (i + 1) done base base := by
  refine List.forall₂_of_length_eq_of_get R.length_eq fun k k1 k2 => ?_
  have := List.Forall₂.get R k1 k2
  simp only [List.get_eq_getElem, s.placeOf_at k2, ite_self] at this ⊢
  by_cases a : k < i
  · rw [if_pos a] at this; rwa [if_pos (by omega)]
  · by_cases b : k = i
    · subst b; rw [if_neg a, if_pos rfl, e] at this; rwa [if_pos (by omega)]
    · rw [if_neg a, if_neg b] at this; rwa [if_neg (by omega)]
end
namespace LayoutIs
variable (h : LayoutIs l t) (hg : GroupIs g t)
include h hg
theorem side_spec (v : Usize) : l.side g v ⦃ z => nats z.1.val = placesOf t (holders t (v.val ≠ 0)) ∧ z.2.val = opens t (v.val ≠ 0) ⦄ := by
  unfold packed.layout.Layout.side
  refine spec_bind (Pₘ := fun z : alloc.vec.Vec Usize × Usize => nats z.1.val = placesOf t (holders t (v.val ≠ 0)) ∧
    z.2.val = degree t (v.val ≠ 0)) ?_ fun ⟨s, d⟩ ⟨e1, e2⟩ => ?_
  · split
    · rw [show decide (v.val ≠ 0) = false by scalar_tac]
      exact spec_bind hg.olds_spec fun o e => (spec_ok _).2 ⟨e, h.d⟩
    · rw [show decide (v.val ≠ 0) = true by scalar_tac, vec_clone' _ (fun _ => rfl), bind_tc_ok]
      exact (spec_ok _).2 ⟨hg.holders, hg.f⟩
  · have := side_size h.facts (v.val ≠ 0)
    have : s.val.length = (holders t (v.val ≠ 0)).length := by simpa [placesOf] using congrArg List.length e1
    dsimp only at *
    step as ⟨a, ha⟩; step as ⟨b, hb⟩
    exact ⟨e1, by rw [opens]; scalar_tac⟩
/-- The side of vector v, and the party's position in it. -/
theorem at_spec {s : alloc.vec.Vec Usize} {b : Bool} (e : nats s.val = placesOf t (holders t b)) (p : Usize) (hj : j ∈ partyList t) (hp : p.val = placeOf t j) :
    group.position s.deref p ⦃ a => a.val = pos t b j ∧ s.val.length = (holders t b).length ∧
      (a.val < s.val.length ↔ j ∈ holders t b) ∧ a.val ≤ s.val.length ⦄ := by
  have l1 : s.val.length = (holders t b).length := by simpa [placesOf] using congrArg List.length e
  refine spec_mono (position_spec _ p (by rw [deref_val, e]; exact side_nodup t b)) fun a ha => ?_
  rw [deref_val, e, hp, idxOf_side b hj] at ha
  rw [ha, l1]
  exact ⟨rfl, rfl, List.idxOf_lt_length_iff, List.idxOf_le_length⟩
theorem got_spec (n v p : Usize) (h2 : 2 ≤ n.val) (h11 : n.val ≤ 11) (hv : v.val < 3) (hj : j ∈ partyList t) (hp : p.val = placeOf t j) :
    l.got g n v p ⦃ r => nats r.val = MoulinMajority.gotAt t j n.val (vecOf t n.val v.val) ⦄ := by
  have sz := side_size h.facts (v.val ≠ 0); have m := h.max; have w := h.facts.width_le; have ew := h.width; have le := vecOf_le h.facts n.val v.val
  unfold packed.layout.Layout.got
  refine spec_bind (h.side_spec hg v) fun ⟨s, o⟩ ⟨e1, e2⟩ => spec_bind (h.at_spec hg e1 p hj hp) fun a ⟨a1, a2, a3, a4⟩ => ?_
  refine spec_bind (Pₘ := fun x : Usize => x.val = if j ∈ holders t (v.val ≠ 0) then (vecOf t n.val v.val).2.2 else 0) ?_ fun x hx => ?_
  · split
    · rw [if_pos (a3.1 (by scalar_tac))]; exact h.gives_spec n v h2 h11 hv
    · rw [if_neg (a3.not.1 (by scalar_tac))]; exact (spec_ok _).2 rfl
  have hx' : x.val ≤ 2 ^ 22 := by rw [hx]; split <;> omega
  dsimp only at e2 a2 a3 a4
  unfold packed.layout.Layout.got_loop
  refine Circ.span_loop _ (fun k (z : packed.layout.Layout × group.Group × alloc.vec.Vec Usize) => z.1 = l ∧ z.2.1 = g ∧ nats z.2.2.val =
    (List.range k).filter fun y => Takes t (v.val ≠ 0) n.val (pos t (v.val ≠ 0) j) (y / if n.val = 2 then MoulinMajority.Packed.width t else 1)) _ _ _ _
    (by simp) ⟨rfl, rfl, rfl⟩ (fun k it it' ⟨l', g', z⟩ _ hk e ⟨i1, i2, i3⟩ => ?_) fun it it' ⟨l', g', z⟩ e ⟨i1, i2, i3⟩ => ?_
  · obtain rfl : l' = l := i1
    obtain rfl : g' = g := i2
    have len : z.val.length ≤ k.val := by
      have := congrArg List.length i3; have := List.length_filter_le (fun y => decide (Takes t (v.val ≠ 0) n.val (pos t (v.val ≠ 0) j)
        (y / if n.val = 2 then MoulinMajority.Packed.width t else 1))) (List.range k.val); simp at *; omega
    unfold packed.layout.Layout.got_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (Pₘ := fun y : packed.layout.Layout × group.Group × Bool => y.1 = l' ∧ y.2.1 = g' ∧
      (y.2.2 = true ↔ Takes t (v.val ≠ 0) n.val (pos t (v.val ≠ 0) j) (k.val / if n.val = 2 then MoulinMajority.Packed.width t else 1))) ?_ fun ⟨l2, g2, b⟩ ⟨y1, y2, y3⟩ => ?_
    · unfold Takes
      split
      · simp only [if_pos (show n.val = 2 by scalar_tac)]
        step as ⟨q, hq⟩; step as ⟨r, hr⟩
        rw [← ew, ← hq, ← a1, ← a2, ← e2, decide_eq_true_eq]; simp at hr; rw [← hr]; rfl
      · simp only [if_neg (show n.val ≠ 2 by scalar_tac)]
        step as ⟨r, hr⟩
        rw [Nat.div_one, ← a1, ← a2, ← hg.f, decide_eq_true_eq]; simp at hr; rw [← hr]; rfl
    · dsimp only at y1 y2 y3 ⊢
      rw [List.range_succ, List.filter_append, ← i3]
      show spec (if b = true then _ else _) _
      by_cases hb : b = true
      · rw [if_pos hb]
        step as ⟨z', hz⟩
        exact ⟨_, rfl, y1, y2, by rw [List.filter_singleton, decide_eq_true (y3.1 hb)]; simp [nats, hz]⟩
      · rw [if_neg hb]
        exact (spec_ok _).2 ⟨_, rfl, y1, y2, by rw [List.filter_singleton, decide_eq_false (y3.not.1 hb)]; simp⟩
  · unfold packed.layout.Layout.got_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [gotAt_eq, (vecOf_fst n.val hv).1, i3, hx]
    by_cases c : j ∈ holders t (v.val ≠ 0)
    · rw [if_pos c, if_pos c]
    · rw [if_neg c, if_neg c]; rfl
theorem got_count_spec (n v p : Usize) (h2 : 2 ≤ n.val) (h11 : n.val ≤ 11) (hv : v.val < 3) (hj : j ∈ partyList t) (hp : p.val = placeOf t j) :
    l.got_count g n v p ⦃ r => r.val = (MoulinMajority.gotAt t j n.val (vecOf t n.val v.val)).length ⦄ := by
  have sz := side_size h.facts (v.val ≠ 0); have m := h.max; have w := h.facts.width_le; have ew := h.width; have le := vecOf_le h.facts n.val v.val
  unfold packed.layout.Layout.got_count
  refine spec_bind (h.side_spec hg v) fun ⟨s, o⟩ ⟨e1, e2⟩ => spec_bind (h.gives_spec n v h2 h11 hv) fun all ha =>
    spec_bind (h.at_spec hg e1 p hj hp) fun a ⟨a1, a2, a3, a4⟩ => ?_
  refine spec_bind (Pₘ := fun x : Usize => x.val = if n.val = 2 then MoulinMajority.Packed.width t else 1) ?_ fun u hu => ?_
  · split
    · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 ew
    · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  have u1 : 0 < u.val ∧ u.val ≤ 128 := by rw [hu]; split <;> omega
  step as ⟨whole, hw⟩
  have : whole.val ≤ all.val := by rw [hw]; exact Nat.div_le_self _ _
  dsimp only at e2 a2 a3 a4
  refine spec_bind (Pₘ := fun x : Usize => x.val = if j ∈ holders t (v.val ≠ 0) then s.val.length else 0) ?_ fun x hx => ?_
  · split
    · rw [if_pos (a3.1 (by scalar_tac))]; exact (spec_ok _).2 (by simp)
    · rw [if_neg (a3.not.1 (by scalar_tac))]; exact (spec_ok _).2 rfl
  let f (c : ℕ) := if Takes t (v.val ≠ 0) n.val (pos t (v.val ≠ 0) j) c then
    u.val * ((all.val / u.val + s.val.length - 1 - c) / s.val.length) + (if all.val / u.val % s.val.length = c then all.val % u.val else 0) else 0
  unfold packed.layout.Layout.got_count_loop
  refine Circ.span_loop _ (fun k (z : group.Group × Usize) => z.1 = g ∧ z.2.val = ∑ c ∈ range k, f c ∧ z.2.val ≤ 2 ^ 31 * k) _ _ _ _
    (by simp) ⟨rfl, rfl, by simp⟩ (fun k it it' ⟨g', z⟩ _ hk e ⟨i1, i2, i3⟩ => ?_) fun it it' ⟨g', z⟩ e ⟨i1, i2, i3⟩ => ?_
  · obtain rfl : g' = g := i1
    have hk' : k.val < s.val.length := by rw [hx] at hk; split at hk <;> omega
    unfold packed.layout.Layout.got_count_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (Pₘ := fun y : group.Group × Bool => y.1 = g' ∧
      (y.2 = true ↔ Takes t (v.val ≠ 0) n.val (pos t (v.val ≠ 0) j) k.val)) ?_ fun ⟨g2, b⟩ ⟨y1, y3⟩ => ?_
    · unfold Takes
      split
      · simp only [if_pos (show n.val = 2 by scalar_tac)]
        step as ⟨r, hr⟩
        rw [← a1, ← a2, ← e2, decide_eq_true_eq]; simp at hr; rw [← hr]; rfl
      · simp only [if_neg (show n.val ≠ 2 by scalar_tac)]
        step as ⟨r, hr⟩
        rw [← a1, ← a2, ← hg.f, decide_eq_true_eq]; simp at hr; rw [← hr]; rfl
    · dsimp only at y1 y3 i2 i3 ⊢
      rw [Finset.sum_range_succ, ← i2]
      show spec (if b = true then _ else _) _
      by_cases hb : b = true
      · rw [if_pos hb]
        step as ⟨b1, c1⟩; step as ⟨b2, c2⟩; step as ⟨b3, c3⟩; step as ⟨b4, c4⟩
        have : b4.val ≤ b3.val := by rw [c4]; exact Nat.div_le_self _ _
        have : u.val * b4.val ≤ 128 * (2 ^ 22 + 128) := Nat.mul_le_mul u1.2 (by scalar_tac)
        step as ⟨b5, c5⟩; step as ⟨b6, c6⟩
        refine spec_bind (Pₘ := fun y : Usize => y.val = if all.val / u.val % s.val.length = k.val then all.val % u.val else 0) ?_ fun b7 c7 => ?_
        · split
          · step as ⟨y, hy⟩; rw [if_pos (by rw [← hw]; scalar_tac), hy]
          · rw [if_neg (by rw [← hw]; scalar_tac)]; exact (spec_ok _).2 rfl
        have : b7.val ≤ 128 := by rw [c7]; have := Nat.mod_lt all.val u1.1; split <;> omega
        step as ⟨b8, c8⟩; step as ⟨b9, c9⟩
        refine ⟨_, rfl, y1, ?_, by dsimp only; omega⟩
        simp only [f, if_pos (y3.1 hb)]
        rw [c9, c8, c5, c4, c3, c2, c1, c7, hw]; simp
      · rw [if_neg hb]
        exact (spec_ok _).2 ⟨_, rfl, y1, by simp only [f, if_neg (y3.not.1 hb)]; rfl, by dsimp only; omega⟩
  · unfold packed.layout.Layout.got_count_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [gotAt_eq, (vecOf_fst n.val hv).1, show z.val = _ from i2, hx]
    by_cases c : j ∈ holders t (v.val ≠ 0)
    · rw [if_pos c, if_pos c, ← List.countP_eq_length_filter, ← count_by_class all.val u.val s.val.length u1.1 (by omega), ha, ← hu, a2]
      simp only [takes_mod]
    · rw [if_neg c, if_neg c]; rfl
/-- The field of round n is the model's packed field. -/
theorem field_spec (n : Usize) (h2 : 2 ≤ n.val) (h11 : n.val ≤ 11) {L : MoulinMajority.Link G} (ht : L.task = t) :
    l.field g n ⦃ c => FieldIs L c (.packed n.val) ⦄ := by
  subst ht
  have s := hg.sound; have F := h.facts; have m := h.max; have w := F.width_le; have cs := F.counts; have k2 := F.k2; have k63 := F.k63
  have so : partyList L.task = L.task.partyList := by rw [partyList, MoulinMajority.Task.receiverList, F.new, sort_empty, List.append_nil]
  have size : g.old.val.length = (partyList L.task).length := by rw [hg.old_length, so]
  let base (_ : MoulinMajority.Party G) : MoulinMajority.Form := if n.val = 2 then [] else [(false, openedIn L.task n.val)]
  let told (j : MoulinMajority.Party G) : MoulinMajority.Form := (MoulinMajority.vectors L.task 2).map fun x => (x.2.1, (MoulinMajority.toldAt L.task j x).length)
  let entry (j : MoulinMajority.Party G) : MoulinMajority.Form := (MoulinMajority.packing L.task j n.val {}).map (·.1)
  let given (j : MoulinMajority.Party G) : MoulinMajority.Form := ((MoulinMajority.Field.packed n.val : MoulinMajority.Field G).pieceAt L.task j).1
  unfold packed.layout.Layout.field
  refine spec_bind (Pₘ := fun x : Usize => n.val ≠ 2 → x.val = openedIn L.task n.val) ?_ fun i hi => ?_
  · split
    · exact (spec_ok _).2 fun c => absurd (by scalar_tac) c
    · exact spec_mono (h.shown_spec n (by scalar_tac) h11) fun _ e _ => e
  refine spec_bind (values_spec i) fun v hv => spec_bind hg.olds_spec fun o ho => ?_
  refine spec_bind (Pₘ := fun x : Usize => x.val = if n.val = 2 then 0 else 1) ?_ fun i1 h1 => ?_
  · split
    · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 rfl
    · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  have : i1.val ≤ 1 := by rw [h1]; split <;> omega
  step as ⟨s1, e1⟩
  have b1 (j) : List.Forall₂ FormIs s1.val (base j) := by
    rw [e1, h1]; simp only [base]
    split
    · simp [List.slice]
    · simpa [List.slice, ← hi ‹_›] using hv
  refine spec_bind (plain_fresh hg _ _ s1) fun c0 C => ?_
  have start (E : List (alloc.vec.Vec pack.Vector)) (y) (f d : MoulinMajority.Party G → MoulinMajority.Form) (e : E.map (·.val) = List.replicate (partyList L.task).length y)
      (hy : ∀ j, List.Forall₂ FormIs y (f j)) : Rows L.task E 0 d f f := by
    refine List.forall₂_of_length_eq_of_get (by simpa using congrArg List.length e) fun k k1 k2 => ?_
    have := congrArg (·[k]?) e
    simp only [List.getElem?_map, List.getElem?_eq_getElem k1, Option.map_some, List.getElem?_replicate, if_pos k2, Option.some.injEq] at this
    simp only [List.get_eq_getElem, this, Nat.not_lt_zero, if_false, ite_self]; exact hy _
  unfold packed.layout.Layout.field_loop0
  refine Circ.span_loop _ (fun k (z : packed.layout.Layout × wire.Field) => z.1 = l ∧ Same c0 z.2 ∧
    Rows L.task z.2.entry.val k entry base base ∧ Rows L.task z.2.given.val k given (fun _ => []) fun _ => []) _ _ _ _ (by simp)
    ⟨rfl, ⟨rfl, rfl, rfl⟩, start _ _ _ _ C.entry b1, start _ _ _ _ C.given fun _ => .nil⟩
    (fun p it it' ⟨l', c⟩ _ hp e ⟨i1, i2, i3, i4⟩ => ?_) fun it it' ⟨l', c⟩ e ⟨i1, i2, i3, i4⟩ => ?_
  · obtain rfl : l' = l := i1
    have hp : p.val < (partyList L.task).length := by simpa [size] using hp
    have hj := List.getElem_mem hp
    unfold packed.layout.Layout.field_loop0.body packed.layout.Layout.field_loop0_loop0
    simp only [e, bind_tc_ok]
    refine spec_bind (Circ.span_loop _ (fun v (c : wire.Field) => Same c0 c ∧
      Rows L.task c.entry.val p.val entry (fun j => if n.val = 2 then (told j).take v else base j) base ∧
      Rows L.task c.given.val p.val given (fun j => (given j).take v) fun _ => [])
      (fun z : packed.layout.Layout × wire.Field => z.1 = l' ∧ Same c0 z.2 ∧
      Rows L.task z.2.entry.val p.val entry (fun j => if n.val = 2 then told j else base j) base ∧
      Rows L.task z.2.given.val p.val given given fun _ => []) _ _ _ (by simp) ⟨i2, ?_, i4⟩
      (fun v jt jt' c _ hv e ⟨j1, j2, j3⟩ => ?_) fun jt jt' c e ⟨j1, j2, j3⟩ => ?_) fun ⟨l2, c2⟩ ⟨y1, y2, y3, y4⟩ => ?_
    · convert i3 using 2; simp only [base]; split <;> rfl
    · have hv : v.val < 3 := by simpa using hv
      have sz := side_size F (v.val ≠ 0); have le := vecOf_le F 2 v.val
      unfold packed.layout.Layout.field_loop0_loop0.body
      simp only [e, bind_tc_ok]
      refine spec_bind (h.side_spec hg v) fun ⟨sd, op⟩ ⟨e1, e2⟩ => ?_
      have cv := congrArg (·[v.val]?) h.counts
      rw [nats_at (by simpa using hv)] at cv
      step as ⟨cnt, hc⟩
      have hc' : cnt.val = (vecOf L.task 2 v.val).2.2 := by
        rw [← hc] at cv; clear hc; generalize v.val = u at *; interval_cases u <;> simpa [vecOf, MoulinMajority.vectors, gives] using cv
      refine spec_bind (per_spec _ _ (by rw [h.width]; omega)) fun d hd => spec_bind (h.at_spec hg e1 p hj (s.placeOf_at hp).symm) fun a ⟨a1, a2, a3, a4⟩ => ?_
      dsimp only at e2 a2 a3 a4
      step as ⟨b, hb⟩
      have hb' : b.val = if (partyList L.task)[p.val] ∈ holders L.task (v.val ≠ 0) then 1 else 0 := by
        rw [hb]; by_cases c : a.val < sd.val.length
        · rw [if_pos (a3.1 c), decide_eq_true (by scalar_tac)]; rfl
        · rw [if_neg (a3.not.1 c), decide_eq_false (by scalar_tac)]; rfl
      have : b.val ≤ 1 ∧ 1 ≤ op.val ∧ op.val ≤ 128 := ⟨by rw [hb']; split <;> omega, by rw [e2, opens]; omega⟩
      step as ⟨u, hu⟩
      have : d.val * u.val ≤ 2 ^ 22 * 128 := Nat.mul_le_mul (by rw [hd]; exact (per_le_self _ _ (by rw [h.width]; omega)).trans (by omega)) (by omega)
      step as ⟨tl, ht⟩
      have et : (told (partyList L.task)[p.val]).take (v.val + 1) = (told (partyList L.task)[p.val]).take v.val ++ [(decide (v.val = 2), tl.val)] := by
        rw [List.take_succ_eq_append_getElem (by simpa [told, MoulinMajority.vectors] using hv), ht, hu, hd, hb', e2, hc', h.width, ← (vecOf_fst 2 hv).1,
          ← toldAt_length, ← (vecOf_fst (t := L.task) 2 hv).2]
        simp [told, vecOf, List.getElem?_eq_getElem (show v.val < (MoulinMajority.vectors L.task 2).length from hv)]
      refine spec_bind (Pₘ := fun c' : wire.Field => Same c0 c' ∧ c'.given = c.given ∧
        Rows L.task c'.entry.val p.val entry (fun j => if n.val = 2 then (told j).take (v.val + 1) else base j) base) ?_ fun c1 ⟨z1, z3, z2⟩ => ?_
      · split
        · have n2 : n.val = 2 := by scalar_tac
          obtain ⟨q1, q2⟩ := j2.at s hp
          simp only [if_pos n2] at q2 ⊢
          have := q2.length_eq
          step as ⟨x, back, hx, hb⟩
          refine spec_bind (vector_spec v tl hv) fun y hy => ?_
          have : x.val.length ≤ 3 := by rw [hx]; simp at this; omega
          step as ⟨x', hx'⟩
          refine ⟨j1, ?_⟩
          rw [hb, alloc.vec.Vec.set_val_eq]
          exact j2.put s hp (mid' := fun j => (told j).take (v.val + 1)) (by rw [hx', et, hx]; exact List.rel_append q2 (.cons hy .nil))
        · have n2 : n.val ≠ 2 := by scalar_tac
          simp only [if_neg n2] at j2 ⊢
          exact (spec_ok _).2 ⟨j1, rfl, j2⟩
      rw [← z3] at j3
      obtain ⟨q1, q2⟩ := j3.at s hp
      have := q2.length_eq
      step as ⟨x, back, hx, hb⟩
      refine spec_bind (h.got_count_spec hg n v p h2 h11 hv hj (s.placeOf_at hp).symm) fun gc hgc => spec_bind (vector_spec v gc hv) fun y hy => ?_
      have : x.val.length ≤ 3 := by rw [hx]; simp at this; omega
      step as ⟨x', hx'⟩
      refine ⟨_, rfl, z1, z2, ?_⟩
      simp only [hb, alloc.vec.Vec.set_val_eq]
      refine j3.put s hp (mid' := fun j => (given j).take (v.val + 1)) ?_
      rw [hx', hx, List.take_succ_eq_append_getElem (by simpa [given, MoulinMajority.Field.pieceAt, MoulinMajority.vectors] using hv)]
      refine List.rel_append q2 (.cons ?_ .nil)
      rw [hgc, ← (vecOf_fst (t := L.task) n.val hv).2] at hy
      simpa [given, MoulinMajority.Field.pieceAt, vecOf, List.getElem?_eq_getElem (show v.val < (MoulinMajority.vectors L.task n.val).length from hv)] using hy
    · unfold packed.layout.Layout.field_loop0_loop0.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, j1, j2, j3⟩
    · obtain rfl : l2 = l' := y1
      show spec (if n = 2#usize then _ else _) _
      split
      · have n2 : n.val = 2 := by scalar_tac
        obtain ⟨q1, q2⟩ := y3.at s hp
        simp only [if_pos n2] at q2 y3
        have := q2.length_eq
        have := h.k
        step as ⟨x, back, hx, hb⟩
        step as ⟨a, ha⟩
        refine spec_bind h.coverings_spec fun b hb' => ?_
        have : a.val * b.val ≤ 64 * 2 ^ 21 := Nat.mul_le_mul (by omega) (by omega)
        step as ⟨u, hu⟩
        refine spec_bind (values_spec u) fun y hy => ?_
        have : x.val.length ≤ 3 := by rw [hx]; simp [told, MoulinMajority.vectors] at *; omega
        step as ⟨x', hx'⟩
        refine ⟨_, rfl, rfl, y2, ?_, y4.next s hp rfl⟩
        simp only [hb, alloc.vec.Vec.set_val_eq]
        refine (y3.put s hp (mid' := entry) ?_).next s hp rfl
        rw [hx', hx]
        simp only [entry, MoulinMajority.packing, n2, ne_eq, not_true_eq_false, if_false, List.map_append, List.map_map]
        exact List.rel_append q2 (.cons (by rwa [hu, ha, hb', h.k] at hy) .nil)
      · have n2 : n.val ≠ 2 := by scalar_tac
        exact (spec_ok _).2 ⟨_, rfl, rfl, y2, y3.next s hp (by simp [entry, base, MoulinMajority.packing, n2]), y4.next s hp rfl⟩
  · unfold packed.layout.Layout.field_loop0.body
    simp only [e, bind_tc_ok]
    have last {E d a b} (R : Rows L.task E (alloc.vec.Vec.len g.old).val d a b) :
        List.Forall₂ (fun (e : alloc.vec.Vec pack.Vector) j => ShapesAre e.val ((d j).map .inl)) E (partyList L.task) :=
      List.forall₂_of_length_eq_of_get R.length_eq fun k k1 k2 => by
        have := List.Forall₂.get R k1 k2
        simp only [List.get_eq_getElem, s.placeOf_at k2] at this ⊢
        rw [if_pos (by simpa [size] using k2)] at this
        exact shapes_form.2 this
    refine (spec_ok _).2 ⟨_, rfl, i2.1.trans C.route, trivial, by rw [show c.from = _ from i2.2.1]; exact (congrArg nats (C.senders.trans (deref_val o))).trans ho,
      (last i3).imp fun e j u => by simpa [entry, entryShape, Function.comp_def] using u, ?_, last i4⟩
    rw [show c.to = _ from i2.2.2]
    have := C.targets
    refine List.forall₂_of_length_eq_of_get (by simpa using congrArg List.length this) fun k k1 k2 => ?_
    have := congrArg (·[k]?) this
    simpa [List.getElem?_eq_getElem k1, k2, nats, MoulinMajority.Field.targets, placesOf] using this
end LayoutIs
end Refine.Moulin.Packed
