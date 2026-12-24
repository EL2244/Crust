import Refine.Seed.Proof.Batch.Inv
import Refine.Seed.Proof.Batch.Pair
import Refine.Seed.Proof.Keys

/-! # The dealings of a batch are the machine's -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising

open _root_.Seed.Phase (dealing parts sharing checked slices maskedOf extract valuesOf Point nodes degree capsule streamTo)
open _root_.Refine.Seed.Session (vals)

variable {H : Calls} {st : setup.Setup} {γ : Ground} {m : Member F (types st)}

/-! ## Points as lists -/

theorem len_most (κ : Bool) (a : ℕ) : len st κ a ≤ keys st * 8268 := by
  have y : 1 ≤ yield st a := le_max_left ..
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul y).2 ?_)
  have : keys st * (if κ then 8224 else 8268) ≤ keys st * 8268 := Nat.mul_le_mul_left _ (by split <;> omega)
  have := Nat.le_mul_of_pos_right (keys st * 8268) y
  rw [Nat.succ_mul]; omega

/-- The coordinates of a point with n places. -/
noncomputable def axes (st : setup.Setup) (n : ℕ) : List (Point F (types st) →ₗ[F] F) :=
  (List.ofFn fun c : Places st => .proj c ∘ₗ .fst F _ _).take n ++ List.ofFn fun i : Fin 36 => .proj i ∘ₗ .snd F _ _
theorem pointList_axes (n : ℕ) (y : Point F (types st)) : pointList n y = vals (axes st n) y := by
  rw [axes, vals_append, vals, List.map_take, ← vals, vals_ofFn]
  exact congrArg₂ (· ++ ·) rfl (vals_ofFn (n := 36) (fun i => .proj i ∘ₗ .snd F _ _) y).symm
theorem places_length {n : ℕ} (hn : n ≤ keys st * 8268) (y : Places st → F) : ((List.ofFn y).take n).length = n := by
  rw [List.length_take, List.length_ofFn]; omega
theorem point_len {n : ℕ} (hn : n ≤ keys st * 8268) (y : Point F (types st)) : (pointList n y).length = n + 36 := by
  rw [pointList, List.length_append, places_length hn]; exact congrArg _ (List.length_ofFn (n := 36))
theorem axes_length {n : ℕ} (hn : n ≤ keys st * 8268) : (axes st n).length = n + 36 := by
  rw [← point_len hn 0, pointList_axes, vals_length]
theorem places_of {n : ℕ} (hn : n ≤ keys st * 8268) (l : List F) (hl : n ≤ l.length) :
    (List.ofFn (pointOf st n l).1).take n = l.take n := by
  refine List.ext_getElem (by rw [places_length hn, List.length_take]; omega) fun i h1 h2 => ?_
  rw [places_length hn] at h1
  rw [List.getElem_take, List.getElem_take, List.getElem_ofFn]
  exact (if_pos h1).trans (List.getD_eq_getElem _ _ _)
theorem list_point {n : ℕ} (hn : n ≤ keys st * 8268) (l : List F) (hl : l.length = n + 36) :
    pointList n (pointOf st n l) = l := by
  conv_rhs => rw [← List.take_of_length_le hl.le, List.take_add]
  exact congrArg₂ _ (places_of hn l (by omega)) (ofFn_getD _ _ _ hl.ge)

/-- The random sum at a point is the machine's check. -/
theorem sumAt_check (M : Finset F) (κ : Bool) (g : List F) (y : Point F (types st)) :
    sumAt g (pointList (len st κ #M) y) (len st κ #M) =
      List.ofFn (n := 36) (y.2 + check st M κ (fun c => g.getD c.val 0) y.1) := by
  have hn := len_most (st := st) κ #M
  refine congrArg List.ofFn (funext fun i => ?_)
  refine congrArg₂ _ ?_ ?_
  · rw [← getD_drop, pointList, List.drop_left' (places_length hn _), ← List.append_nil (List.ofFn _)]; exact getD_ofFn' _ _ i
  · show _ = ∑ j : Places st, (if h : i.val + j.val < keys st * 8268 + 36 then g.getD (i.val + j.val) 0 else 0) *
      (if j.val < len st κ #M then (LinearMap.proj j : (Places st → F) →ₗ[F] F) else 0) y.1
    rw [Finset.sum_congr rfl (g := fun j : Places st => (fun k => g.getD (i.val + k) 0 *
      if k < len st κ #M then (pointList (len st κ #M) y).getD k 0 else 0) j.val) fun j _ => ?_,
      Fin.sum_univ_eq_sum_range (fun k => g.getD (i.val + k) 0 *
        if k < len st κ #M then (pointList (len st κ #M) y).getD k 0 else 0)]
    · refine (Finset.sum_congr rfl fun k hk => by rw [if_pos (mem_range.1 hk)]).trans
        (Finset.sum_subset (range_subset_range.2 (hn.trans (Nat.le_succ _))) fun k _ hk => by rw [if_neg fun c => hk (mem_range.2 c), mul_zero])
    · refine congrArg₂ _ (dif_pos (by have := i.isLt; omega)) ?_
      split
      · rename_i c
        rw [pointList, List.getD_append _ _ _ _ (by rwa [places_length hn]),
          List.getD_eq_getElem (List.take _ _) _ (by rwa [places_length hn]), List.getElem_take, List.getElem_ofFn]
        rfl
      · rfl

theorem mix_zero (w y : List F) (ys : List (List F)) (n : ℕ) (h : ∀ i, y.getD i 0 = 0) :
    mix (w.drop 1) ys n = mix w (y :: ys) n := by
  refine congrArg List.ofFn (funext fun i => ?_)
  refine Eq.symm ((Fin.sum_univ_succ (n := ys.length) _).trans ?_)
  simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, h, mul_zero, zero_add, Fin.val_succ, List.getElem_cons_succ,
    getD_drop, Nat.add_comm 1]

/-- The code's values at x of the polynomials through values at the nodes. A sharing of zero has no row for 0. -/
theorem carried_two {M : Type} [AddCommGroup M] [Module F M] (fs : List (M →ₗ[F] F)) {s : deal.Sharing} {l : List F}
    (hn : (0 :: l).Nodup) (y : F → M) (h0 : s.zero = true → y 0 = 0) (x : F) :
    carried s (((0 :: l).map ZMod.val).map Nat.cast) ((if s.zero then l else 0 :: l).map fun j => vals fs (y j)) fs.length x =
      vals fs (through (0 :: l).toFinset y x) := by
  cases hz : s.zero
  · exact carried_vals fs hz hn y x
  · rw [carried, skip, hz, cast_vals, if_pos rfl, if_pos rfl, mix_zero _ (vals fs (y 0)) _ _ fun i => by
      rw [vals_getD, h0 hz, map_zero]]
    exact (mix_vals fs hn y x le_rfl).trans (List.take_of_length_le (vals_length ..).le)

theorem nodes_list {A : Finset F} {fr : _root_.Seed.Phase.Frame F (types st)} (h : fr.active = A) (a w : ℕ) (κ : Bool) (i : F) :
    nodes (plan H st γ a w) fr κ i = (0 :: following (degree (types st) κ) A i).toFinset := by
  ext j; simp [nodes, plan, h]

theorem nodup_nodes (hs : SetupOk st) {A : Finset F} (hA : Many st A) {i : F} (hi : i ∈ A) (κ : Bool) :
    (0 :: following (degree (types st) κ) A i).Nodup ∧ ∀ j ∈ following (degree (types st) κ) A i, j ∈ A ∧ j ≠ i := by
  obtain ⟨a1, a2, a3, a4, -⟩ := hA.sizes hs
  obtain ⟨b1, b2⟩ := following_spec hi (f := degree (types st) κ) (by unfold degree; split <;> dsimp only <;> omega)
  refine ⟨List.nodup_cons.2 ⟨fun c => ?_, b1⟩, b2⟩
  have := (mem_committee' a3).1 (hA.1 (b2 _ c).1)
  simp at this

theorem shownAt_eq (A : Finset F) (i : F) (κ : Bool) : shownAt st A i κ =
    if κ then following (degree (types st) κ) A i else 0 :: following (degree (types st) κ) A i := by
  cases κ <;> rfl

/-- The rest of one sharing at the start of the bytes, with the number of bytes that it takes. -/
noncomputable def restAt (st : setup.Setup) (n : ℕ) (node : Prop) (rest : List ℕ) : Option (Option (Point F (types st)) × ℕ) :=
  if node then some (none, 0) else if rest.length < packedLen (n + 36) then none else
    (unpackF (rest.take (packedLen (n + 36))) (n + 36)).map fun l => (some (pointOf st n l), packedLen (n + 36))

theorem ofFn_vals (y : Fin 36 → F) : List.ofFn y = vals (List.ofFn fun i : Fin 36 => .proj i) y :=
  (vals_ofFn (n := 36) (fun i => .proj i) y).symm

theorem pointL_model (hs : SetupOk st) {A : Finset F} (hA : Many st A) {i j : F} (hi : i ∈ A) (hj : j ≠ 0) (κ : Bool)
    {s : deal.Sharing} (h1 : s.degree.val = degree (types st) κ) (h2 : s.len.val = len st κ #A) (h3 : s.zero = κ)
    (run : Dig) (D : List Dig) (d : F → Fin 36 → F) (k : Key) (rest : List ℕ)
    (hS : (H.S.stream run κ.toNat i.val j.val k (len st κ #A + 36)).length = len st κ #A + 36) :
    pointL H.S run κ.toNat i.val j.val s (nodesL (numbers A) ((numbers A).idxOf i.val) s.degree.val) D
      ((shownAt st A i κ).map fun x => List.ofFn (d x)) k rest =
    (restAt st (len st κ #A) (j ∈ shownAt st A i κ) rest).bind fun r =>
      let p := pointOf st (len st κ #A) (H.S.stream run κ.toNat i.val j.val k (len st κ #A + 36)) + r.1.getD 0
      if through (0 :: following (degree (types st) κ) A i).toFinset (fun x => if κ ∧ x = 0 then 0 else d x) j =
        p.2 + check st A κ (fun c => (H.S.weigh run κ.toNat i.val D (len st κ #A + 35)).getD c.val 0) p.1
      then some ((List.ofFn p.1).take (len st κ #A), r.2) else none := by
  have hn := len_most (st := st) κ #A
  obtain ⟨nd, -⟩ := nodup_nodes hs hA hi κ
  have rows : ((shownAt st A i κ).map fun x => List.ofFn (d x)) =
      (if s.zero then following (degree (types st) κ) A i else 0 :: following (degree (types st) κ) A i).map fun x =>
        vals (List.ofFn fun i : Fin 36 => .proj i) (if κ ∧ x = 0 then 0 else d x) := by
    rw [shownAt_eq, h3]
    refine List.map_congr_left fun x hx => ?_
    rw [← ofFn_vals, if_neg]
    rintro ⟨c, rfl⟩
    rw [if_pos c] at hx
    exact (List.nodup_cons.1 nd).1 hx
  have car := carried_two (s := s) (List.ofFn fun i : Fin 36 => .proj i) nd (fun x => if κ ∧ x = 0 then 0 else d x)
    (fun c => if_pos ⟨h3 ▸ c, rfl⟩) j
  rw [List.length_ofFn, ← ofFn_vals, ← rows] at car
  have nd' : j.val ∈ (0 :: following (degree (types st) κ) A i).map ZMod.val ↔ j ∈ shownAt st A i κ := by
    rw [mem_vals, shownAt_eq]; cases κ <;> simp [hj]
  unfold pointL restAt
  dsimp only
  rw [nodes_eq hi, h1, h2, cast_val, car]
  generalize H.S.weigh run κ.toNat i.val D (len st κ #A + 35) = g
  generalize through (0 :: following (degree (types st) κ) A i).toFinset (fun x => if κ ∧ x = 0 then 0 else d x) j = T
  generalize H.S.stream run κ.toNat i.val j.val k (len st κ #A + 36) = y at *
  have tail : ∀ (p : Point F (types st)) (u : ℕ) {z}, z = pointList (len st κ #A) p →
      (if sumAt g z (len st κ #A) = List.ofFn T then some (z.take (len st κ #A), u) else none) =
      if T = p.2 + check st A κ (fun c => g.getD c.val 0) p.1 then some ((List.ofFn p.1).take (len st κ #A), u) else none := by
    rintro p u _ rfl
    rw [sumAt_check, pointList, List.take_left' (places_length hn _)]
    exact if_congr ⟨fun e => (List.ofFn_injective e).symm, fun e => congrArg _ e.symm⟩ rfl rfl
  by_cases c : j ∈ shownAt st A i κ
  · rw [if_pos (nd'.2 c), if_pos c]
    exact tail _ 0 (by rw [Option.getD_none, add_zero, list_point hn y hS])
  · rw [if_neg (mt nd'.1 c), if_neg c]
    split
    · rfl
    · cases hu : unpackF (rest.take (packedLen (len st κ #A + 36))) (len st κ #A + 36) with
      | none => rfl
      | some l =>
        refine tail _ _ ?_
        rw [Option.getD_some, pointList_axes, vals_add, ← pointList_axes, ← pointList_axes, list_point hn y hS,
          list_point hn l (unpackF_some hu).2.1]

theorem restAt_some {n : ℕ} {node : Prop} {rest : List ℕ} {r} : restAt st n node rest = some r ↔
    r.2 = (if node then 0 else packedLen (n + 36)) ∧ r.2 ≤ rest.length ∧
      (node ∨ (unpackF (rest.take r.2) (n + 36)).isSome) ∧
      r.1 = if node then none else (unpackF (rest.take r.2) (n + 36)).map (pointOf st n) := by
  obtain ⟨y, u⟩ := r
  unfold restAt
  by_cases c : node
  · simp only [if_pos c, Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun ⟨a, b⟩ => ⟨b.symm, by omega, .inl c, a.symm⟩, fun ⟨a, _, _, b⟩ => ⟨b.symm, a.symm⟩⟩
  · simp only [if_neg c]
    constructor
    · intro h
      split_ifs at h with d
      obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨rfl, by omega, .inr (by rw [hl]; rfl), by rw [hl]; rfl⟩
    · rintro ⟨rfl, a, b, rfl⟩
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (b.resolve_left c)
      rw [if_neg (by omega), hl]; rfl

/-- The rests of the two sharings in turn are the machine's reading of a part. -/
theorem part_rests (a : ℕ) (N : Bool → Prop) (b : List ℕ) (P : Bool → List ℕ → Option (Point F (types st)) → Point F (types st))
    (C : Bool → Point F (types st) → Prop) :
    (if b.length < 1568 then none else Option.map (List.map residues)
      (((restAt st (len st false a) (N false) (b.drop 1568)).bind fun r => if C false (P false (b.take 1568) r.1) then
          some ((List.ofFn (P false (b.take 1568) r.1).1).take (len st false a), r.2) else none).bind fun x =>
        ((restAt st (len st true a) (N true) ((b.drop 1568).drop x.2)).bind fun r => if C true (P true (b.take 1568) r.1) then
          some ((List.ofFn (P true (b.take 1568) r.1).1).take (len st true a), r.2) else none).bind fun y =>
          if x.2 + y.2 = (b.drop 1568).length then some [x.1, y.1] else none)) =
      ((partOf st a N b).bind fun y => if ∀ κ, (y.2 κ = none ↔ N κ) ∧ C κ (P κ y.1 (y.2 κ)) then
        some fun κ => (P κ y.1 (y.2 κ)).1 else none).map (sharesList st a) := by
  unfold partOf
  dsimp only
  obtain ⟨S, eS⟩ : ∃ S : Bool → ℕ, ∀ κ, (if N κ then 0 else packedLen (len st κ a + 36)) = S κ := ⟨_, fun _ => rfl⟩
  simp only [eS]
  by_cases W : b.length = 1568 + S false + S true ∧ ∀ κ, N κ ∨ (unpackF ((b.drop (1568 + if κ then S false else 0)).take (S κ))
    (len st κ a + 36)).isSome
  · have w0 := W.2 false
    have w1 := W.2 true
    have nn : ∀ κ, (if N κ then none else (unpackF ((b.drop (1568 + if κ then S false else 0)).take (S κ))
        (len st κ a + 36)).map (pointOf st (len st κ a))) = none ↔ N κ := fun κ => by
      by_cases c : N κ
      · simp [c]
      · have := (W.2 κ).resolve_left c
        rw [if_neg c, Option.map_eq_none_iff]
        exact iff_of_false (Option.isSome_iff_ne_none.1 this) c
    obtain ⟨Y, hY⟩ : ∃ Y : Bool → Option (Point F (types st)), Y = fun κ => if N κ then none else
      (unpackF ((b.drop (1568 + if κ then S false else 0)).take (S κ)) (len st κ a + 36)).map (pointOf st (len st κ a)) := ⟨_, rfl⟩
    have r0 : restAt st (len st false a) (N false) (b.drop 1568) = some (Y false, S false) :=
      restAt_some.2 ⟨(eS _).symm, by simp; omega, w0, by rw [hY]; rfl⟩
    have r1 : restAt st (len st true a) (N true) ((b.drop 1568).drop (S false)) = some (Y true, S true) := by
      rw [List.drop_drop]
      exact restAt_some.2 ⟨(eS _).symm, by simp; omega, w1, by rw [hY]; rfl⟩
    replace nn : ∀ κ, Y κ = none ↔ N κ := hY ▸ nn
    rw [if_neg (by omega), if_neg (show ¬ b = [] by rintro rfl; simp at W), if_pos W, ← hY, r0, Option.bind_some,
      Option.bind_some]
    split
    · rename_i c0
      rw [Option.bind_some, r1, Option.bind_some]
      split
      · rename_i c1
        rw [Option.bind_some, if_pos (by simp; omega), if_pos fun κ => ⟨nn κ, by cases κ; exacts [c0, c1]⟩]; rfl
      · rename_i c1
        rw [if_neg fun x => c1 (x true).2]; rfl
    · rename_i c0
      rw [if_neg fun x => c0 (x false).2]; rfl
  · refine Eq.trans (b := none) ?_ (Eq.symm ?_)
    · split
      · rfl
      · rw [Option.map_eq_none_iff, Option.eq_none_iff_forall_ne_some]
        intro z hz
        obtain ⟨x', hx, hz⟩ := Option.bind_eq_some_iff.1 hz
        obtain ⟨y', hy, hz⟩ := Option.bind_eq_some_iff.1 hz
        obtain ⟨x, gx, ex⟩ := Option.bind_eq_some_iff.1 hx
        obtain ⟨y, gy, ey⟩ := Option.bind_eq_some_iff.1 hy
        obtain rfl := Option.some.inj (Option.ite_none_right_eq_some.1 ex).2
        obtain rfl := Option.some.inj (Option.ite_none_right_eq_some.1 ey).2
        obtain ⟨c, -⟩ := Option.ite_none_right_eq_some.1 hz
        obtain ⟨x1, -, x3, -⟩ := restAt_some.1 gx
        obtain ⟨y1, -, y3, -⟩ := restAt_some.1 gy
        dsimp only at c y3
        rw [eS] at x1 y1
        rw [x1] at x3 y3
        rw [y1, List.drop_drop] at y3
        rw [List.length_drop] at c
        exact W ⟨by omega, fun κ => by cases κ; exacts [x3, y3]⟩
    · split
      · rfl
      · rw [Option.bind_some, if_neg]; · rfl
        intro x
        have all : ∀ κ, N κ := fun κ => by
          by_contra c
          exact c ((x κ).1.1 (if_neg fun e => c e.2))
        have e : b.length = 1568 := by
          by_contra c
          cases ((x false).1.2 (all _)).symm.trans (if_pos ⟨c, all _⟩)
        exact W ⟨by rw [← eS, ← eS, if_pos (all _), if_pos (all _)]; omega, fun κ => .inl (all κ)⟩

/-- The code's frame holds the machine's run, members, keys and sharings. -/
structure Framed (H : Calls) (st : setup.Setup) (γ : Ground) (m : Member F (types st)) (fr : deal.Frame) : Prop where
  many : Many st (activeOf st m)
  joined : ∃ J ∈ m.joins, Joined H (activeOf st m) J ∧ fr.keys.val.map octets = (present (rising (activeOf st m)) J).map (·.2)
  run : dig fr.run = (runOf (planOf H st γ m) m).1
  n : fr.n = st.n
  members : words fr.members = numbers (activeOf st m)
  sharings : fr.sharings.val.map (fun s => (s.degree.val, s.len.val, s.zero)) =
    [(st.f.val, len st false #(activeOf st m), false), (2 * st.f.val, len st true #(activeOf st m), true)]

/-- The two responses that a body of 3f + 1 rows of 36 values gives, as the machine reads them. -/
noncomputable def sumsOf (st : setup.Setup) (M : Finset F) (i : F) (l : List F) : Bool → F → Fin 36 → F := fun κ y c =>
  if y ∈ shownAt st M i κ then
    l.getD (36 * ((if κ then st.f.val + 1 else 0) + (shownAt st M i κ).idxOf y) + c.val) 0 else 0

theorem responses_sumsOf (hs : SetupOk st) {A : Finset F} (hA : Many st A) {i : F} (hi : i ∈ A) (d : F → Dig) {l : List F}
    (hl : l.length = (3 * st.f.val + 1) * 36) : responses (st := st) A i (d, sumsOf st A i l) = chunks l (3 * st.f.val + 1) := by
  have one : ∀ (L : List F) (o : ℕ), L.Nodup → o + L.length ≤ 3 * st.f.val + 1 →
      (L.map fun x => List.ofFn fun c : Fin 36 => if x ∈ L then l.getD (36 * (o + L.idxOf x) + c.val) 0 else 0) =
        (List.range L.length).map fun k => (l.drop (36 * (o + k))).take 36 := fun L o nd ho => by
    refine List.ext_getElem (by simp) fun k h1 _ => ?_
    have hk : k < L.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_mem, if_true, nd.idxOf_getElem]
    exact ofFn_getD _ _ _ (by omega)
  have n0 := (nodup_nodes hs hA hi false).1
  have n1 := (List.nodup_cons.1 (nodup_nodes hs hA hi true).1).2
  have e0 := one (shownAt st A i false) 0 n0 (by simp [shownAt, following_length]; omega)
  have e1 := one (shownAt st A i true) (st.f.val + 1) n1 (by simp [shownAt, following_length]; omega)
  rw [show (shownAt st A i false).length = st.f.val + 1 by simp [shownAt, following_length]] at e0
  rw [show (shownAt st A i true).length = 2 * st.f.val by simp [shownAt, following_length]] at e1
  rw [chunks, show 3 * st.f.val + 1 = (st.f.val + 1) + 2 * st.f.val by omega, List.range_add, List.map_append, List.map_map]
  simp only [Nat.zero_add] at e0
  refine Eq.trans ?_ (congrArg₂ (· ++ ·) e0 e1)
  simp only [responses, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  unfold sumsOf
  simp only [Bool.false_eq_true, if_false, if_true, Nat.zero_add]

section
variable [varve_keys.Ext] (hH : CallsAre H) (hr : Ready H st) {fr : deal.Frame}
include hH hr

omit [varve_keys.Ext] hH in
theorem sharings_spec (fr : deal.Frame) {A : Finset F} (hA : Many st A) (h1 : fr.members.val.length = #A)
    (h2 : fr.sharings.val = []) :
    varve_keys.batch.sharings st fr ⦃ x => x = { fr with sharings := x.sharings } ∧
      x.sharings.val.map (fun s => (s.degree.val, s.len.val, s.zero)) =
        [(st.f.val, len st false #A, false), (2 * st.f.val, len st true #A, true)] ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hA.sizes hr.2.1
  have big := hr.1
  have hk : st.plan.count.val ≤ 2 ^ 14 := hr.2.1.2.2.2.2.2.2.2.1
  have dg : varve_keys.secret.DIGITS.val = 44 := by unfold varve_keys.secret.DIGITS; rfl
  unfold varve_keys.batch.sharings
  step as ⟨rows, e1⟩
  step as ⟨i1, e2⟩
  step as ⟨i2, e3⟩
  step as ⟨i3, e4⟩
  step as ⟨i4, e5⟩
  step as ⟨v, e6⟩
  step as ⟨i5, e7⟩
  step as ⟨i6, e8⟩
  step as ⟨i7, e9⟩
  step as ⟨i8, e10⟩
  step as ⟨v1, e11⟩
  have r : rows.val = yield st #A := by rw [a5, ← h1]; simpa using e1
  rw [e11, e6, h2]
  simp only [List.nil_append, List.cons_append, List.map_cons, List.map_nil, e5, e10, e7, e4, e9, e3, e2, e8, dg, r, len, keys]
  simp

omit [varve_keys.Ext] hH hr in
theorem two_of (h : Framed H st γ m fr) : ∃ s0 s1 : deal.Sharing, fr.sharings.val = [s0, s1] ∧
    s0.degree.val = st.f.val ∧ s0.len.val = len st false #(activeOf st m) ∧ s0.zero = false ∧
    s1.degree.val = 2 * st.f.val ∧ s1.len.val = len st true #(activeOf st m) ∧ s1.zero = true := by
  obtain ⟨s0, r, hv, e0, er⟩ := List.map_eq_cons_iff.1 h.sharings
  obtain ⟨s1, r', hr', e1, er'⟩ := List.map_eq_cons_iff.1 er
  obtain rfl := List.map_eq_nil_iff.1 er'
  simp only [Prod.mk.injEq] at e0 e1
  exact ⟨s0, s1, by rw [hv, hr'], e0.1, e0.2.1, e0.2.2, e1.1, e1.2.1, e1.2.2⟩

omit [varve_keys.Ext] hH in
theorem count_rows (h : Framed H st γ m fr) :
    deal.Frame.sums_loop0 { start := 0#usize, «end» := alloc.vec.Vec.len fr.sharings } fr.run fr.n fr.members fr.keys
      fr.sharings 0#usize ⦃ c => c.val = 3 * st.f.val + 1 ⦄ := by
  obtain ⟨a1, a2, a3, a4, -⟩ := hr.2.1
  obtain ⟨s0, s1, hv, d0, l0, z0, d1, l1, z1⟩ := two_of h
  unfold deal.Frame.sums_loop0
  refine index_loop _ (fun k (c : Usize) => c.val = if k = 0 then 0 else if k = 1 then st.f.val + 1 else 3 * st.f.val + 1)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' c hk e a
    have hk2 : k.val < 2 := by simpa [hv] using hk
    unfold deal.Frame.sums_loop0.body deal.Frame.node_rows
    simp only [e, bind_tc_ok, bind_assoc]
    rcases (by omega : k.val = 0 ∨ k.val = 1) with k0 | k1
    · (try dsimp only); refine spec_bind (sharing_at (fr := fr) (kind := k) (s := s0) (by simp [hv, k0])) ?_; rintro s rfl
      rw [z0]
      simp only [Bool.false_eq_true, if_false]
      step as ⟨i1, hi1⟩
      rw [if_pos k0] at a
      step as ⟨c2, hc2⟩
      exact ⟨_, rfl, by rw [if_neg (by omega), if_pos (by omega)]; omega⟩
    · (try dsimp only); refine spec_bind (sharing_at (fr := fr) (kind := k) (s := s1) (by simp [hv, k1])) ?_; rintro s rfl
      rw [z1]
      simp only [if_true]
      rw [if_neg (by omega), if_pos k1] at a
      step as ⟨c2, hc2⟩
      exact ⟨_, rfl, by rw [if_neg (by omega), if_neg (by omega)]; omega⟩
  · rintro it it' c e a
    unfold deal.Frame.sums_loop0.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [hv] using a⟩

omit [varve_keys.Ext] hH in
theorem sums_model (h : Framed H st γ m fr) (b : Slice U8) :
    fr.sums b ⦃ r => r.map (·.val.map words) =
      (unpackF (nats b.val) ((3 * st.f.val + 1) * 36)).map fun l => (chunks l (3 * st.f.val + 1)).map residues ⦄ := by
  have big := usize_big
  have := rows36
  obtain ⟨a1, a2, a3, a4, -⟩ := hr.2.1
  unfold deal.Frame.sums
  (try dsimp only); refine spec_bind (count_rows hr h) ?_; rintro c hc
  rw [← show c.val = 3 * st.f.val + 1 from hc]
  have cl : c.val ≤ 129 := by omega
  step as ⟨i, hi⟩
  have ei : i.val = c.val * 36 := by rw [hi, this]
  (try dsimp only); refine spec_bind (unpack_is b i (by unfold packedLen; omega)) ?_; rintro o ho
  rw [ei] at ho
  cases hu : unpackF (nats b.val) (c.val * 36) with
  | none => rw [hu] at ho; subst ho; simp only [wraps, bind_tc_ok, uncurry_apply_pair]; exact ret rfl
  | some l =>
    rw [hu] at ho
    obtain ⟨v, rfl, hv⟩ := ho
    have ll := (unpackF_some hu).2.1
    have lv := hv.len
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    unfold deal.Frame.sums_loop1
    refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U16)) => Are x.val (chunks l k))
      (fun x => Are x.val (chunks l c.val)) _ _ _ (by simp) rfl ?_ ?_) fun x hx => ret ?_
    · rintro k it it' x hk e a
      have := a.len
      rw [chunks, List.length_map, List.length_range] at this
      unfold deal.Frame.sums_loop1.body
      simp only [e, bind_tc_ok]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have e1 : i.val = 36 * k.val := by rw [hi, ‹deal.ROWS.val = 36›]; omega
      have e2 : i2.val = 36 * k.val + 36 := by rw [hi2, hi1, ‹deal.ROWS.val = 36›]; omega
      step as ⟨s1, hs1, hs1'⟩
      (try dsimp only); refine spec_bind (to_vec16 s1) ?_; rintro w hw
      step as ⟨x1, hx1⟩
      refine ⟨_, rfl, ?_⟩
      rw [hx1, chunks, List.range_succ, List.map_append]
      refine a.concat ?_
      rw [hw, hs1]
      simpa [e1, e2] using hv.slice i.val i2.val
    · rintro it it' x e a
      unfold deal.Frame.sums_loop1.body
      simp only [e, bind_tc_ok]
      exact ⟨_, rfl, a⟩
    · simp only [Option.map_some]
      congr 1

omit [varve_keys.Ext] hH in
/-- What the calls of deal.rs ask of a frame. -/
theorem Framed.facts (h : Framed H st γ m fr) : ∃ s0 s1, Double fr s0 s1 ∧
    (∀ κ : Bool, (if κ then s1 else s0).degree.val = degree (types st) κ ∧
      (if κ then s1 else s0).len.val = len st κ #(activeOf st m) ∧ (if κ then s1 else s0).zero = κ) ∧
    (∀ j ∈ fr.members.val, 1 ≤ j.val ∧ j.val ≤ st.n.val) ∧ fr.members.val.length = #(activeOf st m) ∧
    (runOf (planOf H st γ m) m).2 = activeOf st m := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.many.sizes hr.2.1
  obtain ⟨s0, s1, hv, d0, l0, z0, d1, l1, z1⟩ := two_of h
  have hk : keys st ≤ 2 ^ 14 := hr.2.1.2.2.2.2.2.2.2.1
  have k0 := len_most (st := st) false #(activeOf st m)
  have k1 := len_most (st := st) true #(activeOf st m)
  have rg : ∀ j ∈ fr.members.val, 1 ≤ j.val ∧ j.val ≤ st.n.val := fun j hj =>
    numbers_range a3 (committee_eq a3 ▸ h.many.1) _ (h.members ▸ List.mem_map_of_mem hj)
  have lm : fr.members.val.length = #(activeOf st m) := by rw [← numbers_length, ← h.members, Session.words, Rust.nats_length]
  refine ⟨s0, s1, ⟨hv, by omega, by omega, by omega, by omega, by omega, fun j hj => by have := rg j hj; omega, hr.1⟩,
    fun κ => by cases κ <;> exact ⟨‹_›, ‹_›, ‹_›⟩, rg, lm, ?_⟩
  obtain ⟨J, hJ, ⟨b, -⟩, -⟩ := h.joined
  ext j
  have : (runOf (planOf H st γ m) m).2 = {j ∈ committee st | (J j).isSome} := by
    unfold runOf frameOf; rw [Option.mem_def.1 hJ]; rfl
  rw [this, mem_filter, b]
  exact ⟨fun c => c.2, fun c => ⟨h.many.1 c, c⟩⟩

omit hr in
theorem stream_len (run : Std.Array U8 48#usize) (κ : Bool) {i j : ℕ} (hi : i < 256) (hj : j < 256) (k : Key) {n : ℕ}
    (hm : n < 2 ^ 32) : (H.S.stream (dig run) κ.toNat i j k n).length = n := by
  have hn := small_fits hm
  obtain ⟨a, rfl⟩ := exists_key k
  obtain ⟨v, -, h1, h2⟩ := spec_imp_exists (CallsAre.stream_is hH.1 run (Rust.unbyte ⟨κ.toNat, by cases κ <;> decide⟩)
    (Rust.unbyte ⟨i, hi⟩) (Rust.unbyte ⟨j, hj⟩) a ⟨BitVec.ofNat _ n⟩ (by rw [usize_mk_val n hn]; omega))
  rw [usize_mk_val n hn] at h1 h2
  exact (Is.len h2).symm.trans h1

omit [varve_keys.Ext] hH hr in
theorem party_of {A : Finset F} (hA : Many st A) (hn : st.n.val ≤ 128) {i : U16} (hi : i.val ∈ numbers A) :
    pt i ∈ A ∧ (pt i).val = i.val ∧ 1 ≤ i.val ∧ i.val ≤ st.n.val := by
  have := numbers_range hn (committee_eq hn ▸ hA.1) _ hi
  exact ⟨(mem_numbers (by omega)).1 hi, val_cast (by omega), this⟩

/-- The dealing that a seed gives is the machine's. -/
theorem deal_model (h : Framed H st γ m fr) (i : U16) (hi : i.val ∈ numbers (activeOf st m)) (seed : source.Source)
    (ho : seed.owner = i) :
    varve_keys.batch.deal fr i seed ⦃ o => ∃ d, o = some d ∧
      let q := planOf H st γ m
      let s := key seed.seed.val
      octets d.body = packF (responses (activeOf st m) (pt i) (dealing q (tables H st) (frameOf q m) (pt i) s)).flatten ∧
      d.parts.val.map octets = (parties st).map (fun j =>
        partBytes #(activeOf st m) (parts q (tables H st) (frameOf q m) (pt i) s j)) ∧
      sharesV d.own = sharesList st #(activeOf st m) (fun κ => (sharing q (tables H st) (frameOf q m) (pt i) s κ (pt i)).1) ∧
      d.body.val.length ≤ 2 ^ 50 ∧ ∀ p ∈ d.parts.val, p.val.length ≤ 2 ^ 50 ⦄ := by
  obtain ⟨s0, s1, hD, hs, rg, lm, r2⟩ := h.facts hr
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.many.sizes hr.2.1
  obtain ⟨iA, iv, i1, i2⟩ := party_of h.many a3 hi
  obtain ⟨J, hJ, ⟨j1, j2⟩, ek⟩ := h.joined
  have big := hr.1
  have hL := hr.2.2.2.1
  have hk : keys st ≤ 2 ^ 14 := hr.2.1.2.2.2.2.2.2.2.1
  have em : nats fr.members.val = numbers (activeOf st m) := h.members
  have tot := present_total (rising (activeOf st m)) J (fun j => (J j).getD []) fun j c => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((j1 j).2 (mem_rising.1 c))
    rw [hx]; rfl
  rw [tot, List.map_map] at ek
  have hv : ∀ k ∈ fr.keys.val, H.S.kemValid (octets k) := fun k hk => by
    obtain ⟨j, c, e⟩ := List.mem_map.1 (ek ▸ List.mem_map_of_mem hk : octets k ∈ List.map _ _)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((j1 j).2 (mem_rising.1 c))
    rw [← e, Function.comp, hx]; exact (j2 j x hx).2
  have kj : ∀ j, ∀ k ∈ J j, (fr.keys.val.map octets).getD ((nats fr.members.val).idxOf j.val) [] = k := fun j k hk => by
    have mem : j ∈ rising (activeOf st m) := mem_rising.2 ((j1 j).1 (by rw [hk]; rfl))
    rw [ek, em, idxOf_numbers, List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem mem), List.getElem_map,
      List.getElem_idxOf, Function.comp, hk]; rfl
  unfold varve_keys.batch.deal source.Source.under source.Source.new
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (sharing_at (fr := fr) (kind := 0#usize) (s := s0) (by simp [hD.two])) ?_; rintro s0' rfl
  (try dsimp only); refine spec_bind (source_values_spec H.S hH.1 _ 4#u8 0#u16 s0'.len (by dsimp only; rw [ho]; omega)
    (by have := hD.len0; omega)) ?_; rintro u ⟨u1, u2⟩
  have l0 : s0'.len.val = len st false #(activeOf st m) := (hs false).2.1
  refine spec_mono (deal_two hH.1 fr i _ _ hD (hs true).2.2 (em ▸ hi) (h.n ▸ a3) (em ▸ (numbers_rise _).imp ne_of_lt)
    (h.n ▸ rg) hL (by rw [lm, ← rising_length]; simpa using congrArg List.length ek) hv (by dsimp only; rw [ho]; omega)
    (c0 := u) (c1 := ⟨alloc.vec.Vec.new U16⟩) (by simp) u2 (by rw [← Is.len u2]; exact u1) rfl) ?_
  rintro _ ⟨d, rfl, b1, b2, b3, b4, b5, b6⟩
  refine ⟨d, rfl, ?_⟩
  suffices main : _ ∧ _ ∧ _ from ⟨main.1, main.2.1, main.2.2, b5, b6⟩
  have ll := ((Is.len u2).symm.trans u1).trans l0
  simp only [sourceOf, ho, h.n] at b1 b2 b3 b4 ll
  clear b5 b6 u1 u2 tot
  set q := planOf H st γ m with hq
  set A := activeOf st m
  set T := tables H st
  set fm := frameOf q m
  generalize key seed.seed.val = s at *
  have eJ : fm.joins = J := by show m.joins.getD _ = J; rw [Option.mem_def.1 hJ]; rfl
  have eA : fm.active = A := active_eq ..
  generalize hg : capsuleL H.S (nats fr.members.val) (fr.keys.val.map octets) i.val (s, i.val, dig fr.run) = g at *
  have gM : ∀ j ∈ A, j ≠ pt i → capsule q T fm (pt i) s j = some (g j.val) ∧ (g j.val).1.length = 1568 := fun j hj c => by
    obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 ((j1 j).2 hj)
    rw [← hg, capsuleL, if_pos ⟨fun a => c (by rw [← cast_val j, a]; rfl), by
      rw [em, mem_numbers (ZMod.val_lt _), cast_val]; exact hj⟩, kj j k e, capsule, eJ, e, h.run, ← iv]
    exact ⟨rfl, hL.2.1 _ _ (j2 j k e).2⟩
  have kM : ∀ j ∈ A, ((List.range' 1 st.n.val).map fun j => (g j).2).getD (j.val - 1) 0 = (g j.val).2 := fun j hj => by
    obtain ⟨c1, c2⟩ := (mem_committee' a3).1 (h.many.1 hj)
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range']
    congr 2; omega
  have sM : ∀ κ, ∀ j ∈ A, j ≠ pt i → H.S.stream (dig fr.run) κ.toNat i.val j.val (g j.val).2 (len st κ #A + 36) =
      pointList (len st κ #A) (streamTo q T fm (pt i) s κ j) := fun κ j hj c => by
    obtain ⟨c1, c2⟩ := (mem_committee' a3).1 (h.many.1 hj)
    have := len_most (st := st) κ #A
    rw [streamTo, (gM j hj c).1, ← list_point this _ (stream_len hH fr.run κ (i := i.val) (j := j.val) (by omega) (by omega) _
      (by omega)), h.run, ← iv]
    conv_lhs => rw [← r2]
    conv_rhs => rw [← r2]
    rfl
  obtain ⟨Y, hY⟩ : ∃ Y : Bool → F → Point F (types st), Y = fun κ j => if j = 0 then
    (if κ then 0 else (T.values (fm.run q) (pt i) s, T.blind (fm.run q) (pt i) s)) else streamTo q T fm (pt i) s κ j := ⟨_, rfl⟩
  have en : ∀ κ, nodes q fm κ (pt i) = (0 :: following (degree (types st) κ) A (pt i)).toFinset :=
    fun κ => nodes_list eA _ _ κ _
  have sh : ∀ κ x, sharing q T fm (pt i) s κ x = through (0 :: following (degree (types st) κ) A (pt i)).toFinset (Y κ) x :=
    fun κ x => by
      rw [hY, sharing, en]
      exact congrArg (through _ · _) (funext fun x => by congr)
  have ns : ∀ κ, nodesL (nats fr.members.val) ((nats fr.members.val).idxOf i.val) (if κ then s1 else s0').degree.val =
      (0 :: following (degree (types st) κ) A (pt i)).map ZMod.val := fun κ => by
    rw [em, (hs κ).1, ← iv]; exact nodes_eq iA _
  generalize hlc : H.S.drawValues s i.val (dig fr.run) (4#u8 : U8).val (0#u16 : U16).val s0'.len.val = lc at *
  have ey : ∀ κ : Bool, rowsL H.S (dig fr.run) κ.toNat i.val ((0 :: following (degree (types st) κ) A (pt i)).map ZMod.val)
      ((List.range' 1 st.n.val).map fun j => (g j).2) (if κ then s1 else s0') (if κ then [] else lc) (s, i.val, dig fr.run) =
      (if (if κ then s1 else s0').zero then following (degree (types st) κ) A (pt i) else
        0 :: following (degree (types st) κ) A (pt i)).map fun j => vals (axes st (len st κ #A)) (Y κ j) := fun κ => by
    obtain ⟨nd, fl⟩ := nodup_nodes hr.2.1 h.many iA κ
    have tl : (((0 :: following (degree (types st) κ) A (pt i)).map ZMod.val).drop 1).map (fun j => H.S.stream (dig fr.run)
        κ.toNat i.val j (((List.range' 1 st.n.val).map fun j => (g j).2).getD (j - 1) 0) (len st κ #A + 36)) =
        (following (degree (types st) κ) A (pt i)).map fun j => vals (axes st (len st κ #A)) (Y κ j) := by
      rw [List.map_cons, List.drop_one, List.tail_cons, List.map_map]
      refine List.map_congr_left fun j hj => ?_
      obtain ⟨c1, c2⟩ := fl j hj
      have : j ≠ 0 := fun a => (List.nodup_cons.1 nd).1 (a ▸ hj)
      rw [Function.comp, kM j c1, sM κ j c1 c2, ← pointList_axes, hY]
      simp only [if_neg this]
    rw [rowsL, (hs κ).2.1, tl, (hs κ).2.2]
    cases κ
    · have e0 := b1 (lc ++ H.S.drawValues s i.val (dig fr.run) 2 0 36)
        (by rw [rowsL, show s0'.zero = false from (hs false).2.2]; exact List.mem_append_left _ (List.mem_singleton_self _))
      rw [List.length_append] at e0
      refine congrArg₂ List.cons ?_ rfl
      show lc ++ H.S.drawValues s i.val (dig fr.run) 2 0 36 = vals _ (Y false 0)
      rw [← pointList_axes, hY]
      simp only [if_true, Bool.false_eq_true, if_false]
      refine congrArg₂ (· ++ ·) ?_ ?_
      · refine Eq.trans ?_ (congrArg (fun y => (List.ofFn y).take _) (?_ : (pointOf st (len st false #A) lc).1 = _))
        · rw [places_of (len_most ..) lc ll.ge, List.take_of_length_le ll.le]
        · rw [← hlc, l0, h.run, ← iv]; conv_lhs => rw [← r2]
          rfl
      · have := ofFn_getD (H.S.drawValues s i.val (dig fr.run) 2 0 36) 0 36 (by omega)
        simp only [Nat.zero_add, List.drop_zero] at this
        rw [List.take_of_length_le (by omega), h.run, ← iv] at this
        rw [h.run, ← iv]; exact this.symm
    · rfl
  have car : ∀ (κ : Bool) x, carried (if κ then s1 else s0') (((0 :: following (degree (types st) κ) A (pt i)).map ZMod.val).map
      Nat.cast) ((if (if κ then s1 else s0').zero then following (degree (types st) κ) A (pt i) else
        0 :: following (degree (types st) κ) A (pt i)).map fun j => vals (axes st (len st κ #A)) (Y κ j)) (len st κ #A + 36) x =
      pointList (len st κ #A) (sharing q T fm (pt i) s κ x) := fun κ x => by
    rw [← axes_length (len_most ..), carried_two _ (nodup_nodes hr.2.1 h.many iA κ).1 _ fun c => by
      rw [(hs κ).2.2] at c; rw [hY]; simp [c], sh, pointList_axes]
  have xt : ∀ (κ : Bool) (j : F), j ∈ A → j ≠ pt i → extra H.S (dig fr.run) κ.toNat i.val
      ((0 :: following (degree (types st) κ) A (pt i)).map ZMod.val) ((List.range' 1 st.n.val).map fun j => (g j).2)
      (if κ then s1 else s0') ((if (if κ then s1 else s0').zero then following (degree (types st) κ) A (pt i) else
        0 :: following (degree (types st) κ) A (pt i)).map fun j => vals (axes st (len st κ #A)) (Y κ j)) j.val =
      ((if j ∈ nodes q fm κ (pt i) then none else some (sharing q T fm (pt i) s κ j - streamTo q T fm (pt i) s κ j)).map
        fun y => packF (pointList (len st κ #A) y)).getD [] := fun κ j c1 c2 => by
    rw [extra, en]
    by_cases n : j ∈ 0 :: following (degree (types st) κ) A (pt i)
    · rw [if_neg fun a => a.2 (mem_vals.2 n), if_pos (List.mem_toFinset.2 n)]; rfl
    · rw [if_pos ⟨fun a => c2 (by rw [← cast_val j, a]; rfl), fun a => n (mem_vals.1 a)⟩,
        if_neg fun a => n (List.mem_toFinset.1 a), (hs κ).2.1, cast_val, car, kM j c1, sM κ j c1 c2]
      simp only [Option.map_some, Option.getD_some, pointList_axes, vals_sub]
  have n0 := ns false
  have n1 := ns true
  have y0 := ey false
  have y1 := ey true
  have c0 := car false
  have c1 := car true
  have x0 := xt false
  have x1 := xt true
  have l1 : s1.len.val = len st true #A := (hs true).2.1
  rw [if_neg Bool.false_ne_true] at n0 c0 x0
  rw [if_pos rfl] at n1 c1 x1
  rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true] at y0
  rw [if_pos rfl, if_pos rfl] at y1
  rw [show false.toNat = 0 from rfl] at y0 x0
  rw [show true.toNat = 1 from rfl] at y1 x1
  rw [n0, n1, y0, y1] at b2 b3 b4
  have ep : d.parts.val.map octets = (parties st).map fun j => partBytes #A (parts q T fm (pt i) s j) := by
    rw [b2, parties, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range'_1.1 hj
    have jv : (j : F).val = j := val_cast (by omega)
    rw [Function.comp, _root_.Seed.Phase.parts, em, eA]
    by_cases c : (j : F) ∈ A ∧ (j : F) ≠ pt i
    · obtain ⟨g1, g2⟩ := gM _ c.1 c.2
      have e0 := x0 _ c.1 c.2
      have e1 := x1 _ c.1 c.2
      rw [jv] at g1 g2 e0 e1
      refine Eq.trans ?_ (congrArg (partBytes #A) (if_pos (by simp only [mem_erase]; exact ⟨c.2, c.1⟩)).symm)
      rw [if_pos ((mem_numbers (by omega)).2 c.1), g1, Option.map_some, partBytes, if_pos g2, e0, e1]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr
    · refine Eq.trans ?_ (congrArg (partBytes #A) (if_neg (by simp only [mem_erase]; exact fun a => c ⟨a.2, a.1⟩)).symm)
      have ne : j ∈ numbers A → ¬ j ≠ i.val := fun n a => c ⟨(mem_numbers (by omega)).1 n, fun b => a (by rw [← jv, b, iv])⟩
      rw [← hg, capsuleL, em, if_neg fun a => ne a.2 a.1]
      by_cases n : j ∈ numbers A
      · rw [if_pos n, extra, extra, if_neg fun a => ne n a.1, if_neg fun a => ne n a.1]; rfl
      · rw [if_neg n]; rfl
  have sm : ∀ κ : Bool, ((if (if κ then s1 else s0').zero then following (degree (types st) κ) A (pt i) else
        0 :: following (degree (types st) κ) A (pt i)).map fun j => vals (axes st (len st κ #A)) (Y κ j)).flatMap
      (sumAt (H.S.weigh (dig fr.run) κ.toNat i.val ((d.parts.val.map octets).map H.S.part) (len st κ #A + 35)) · (len st κ #A)) =
      ((shownAt st A (pt i) κ).map fun x => List.ofFn (n := 36) ((dealing q T fm (pt i) s).2 κ x)).flatten := fun κ => by
    rw [(hs κ).2.2, ← shownAt_eq, List.flatMap_map]
    refine Eq.trans (List.flatMap_congr fun x hx => ?_) List.flatMap_def
    have hx' : x ∈ (0 :: following (degree (types st) κ) A (pt i)).toFinset := by
      rw [shownAt_eq] at hx; rw [List.mem_toFinset]; cases κ; exacts [hx, List.mem_cons_of_mem _ hx]
    rw [← pointList_axes, sumAt_check, ← through_at_node (Y κ) hx', ← sh, ep, List.map_map, h.run, ← iv]
    refine congrArg List.ofFn (Eq.symm ((if_pos (en κ ▸ hx')).trans ?_))
    rw [eA]
    show _ + check st A κ (fun c => (H.S.weigh _ _ _ _ (len st κ #(runOf q m).2 + 35)).getD c.val 0) _ = _
    rw [r2]; rfl
  have m0 := sm false
  have m1 := sm true
  rw [if_neg Bool.false_ne_true, show false.toNat = 0 from rfl] at m0
  rw [if_pos rfl, show true.toNat = 1 from rfl] at m1
  rw [← b2, l0, l1, m0, m1, ← List.flatten_append] at b3
  refine ⟨b3.trans (by simp only [responses, List.flatMap_cons, List.flatMap_nil, List.append_nil]), ep, b4.trans ?_⟩
  rw [l0, l1, c0, c1, pointList, pointList, List.take_left' (places_length (len_most ..) _),
    List.take_left' (places_length (len_most ..) _)]
  rfl

/-- Member j's check of its part of dealer i's post d is the machine's. -/
theorem receive_model (h : Framed H st γ m fr) (i j : U16) (hi : i.val ∈ numbers (activeOf st m))
    (hj : j.val ∈ numbers (activeOf st m)) (d : _root_.Seed.Phase.Dealing F (types st))
    (digests : Slice (Std.Array U8 48#usize)) (sums : Slice (alloc.vec.Vec U16)) (dk part : Slice U8) (s : Key)
    (h1 : digests.val.map dig = (parties st).map d.1) (h2 : Are sums.val (responses (activeOf st m) (pt i) d))
    (h3 : nats dk.val = H.S.kemExpanded (H.S.drawWide s j.val (nameOf (planOf H st γ m) m) 0 0)) :
    fr.receive i j digests sums dk part ⦃ r => r.map sharesV =
      ((partOf st #(activeOf st m) (fun κ => pt j ∈ shownAt st (activeOf st m) (pt i) κ) (nats part.val)).bind
        (checked (planOf H st γ m) (tables H st) (frameOf (planOf H st γ m) m) (pt i) d (pt j) s)).map
        (sharesList st #(activeOf st m)) ⦄ := by
  obtain ⟨s0, s1, hD, hs, rg, lm, r2⟩ := h.facts hr
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.many.sizes hr.2.1
  obtain ⟨iA, iv, i1, i2⟩ := party_of h.many a3 hi
  obtain ⟨jA, jv, j1, j2⟩ := party_of h.many a3 hj
  have j0 : pt j ≠ 0 := fun c => by rw [c] at jv; simp at jv; omega
  have big := hr.1
  have hk : keys st ≤ 2 ^ 14 := hr.2.1.2.2.2.2.2.2.2.1
  have em : nats fr.members.val = numbers (activeOf st m) := h.members
  have ln : ∀ κ, ((shownAt st (activeOf st m) (pt i) κ).map fun x => List.ofFn (n := 36) (d.2 κ x)).length +
      skip (if κ then s1 else s0) = (if κ then s1 else s0).degree.val + 1 := fun κ => by
    rw [skip, (hs κ).1, (hs κ).2.2, shownAt_eq]; cases κ <;> simp [following_length]
  refine spec_mono (receive_two hH.1 fr i j digests sums dk part hD (em ▸ hi) (by omega)
    (y0 := (shownAt st (activeOf st m) (pt i) false).map fun x => List.ofFn (n := 36) (d.2 false x))
    (y1 := (shownAt st (activeOf st m) (pt i) true).map fun x => List.ofFn (n := 36) (d.2 true x))
    (by simpa only [responses, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h2) (ln false) (ln true)
    (fun y hy => by
      rcases List.mem_append.1 hy with c | c <;> obtain ⟨x, -, rfl⟩ := List.mem_map.1 c <;> exact List.length_ofFn.ge) h3) ?_
  intro r hr'
  refine hr'.trans ?_
  clear hr' ln
  rw [← Rust.nats_length part.val]
  generalize nats part.val = b
  generalize hK : H.S.decaps (H.S.kemExpanded (H.S.drawWide s j.val (nameOf (planOf H st γ m) m) 0 0)) = K
  obtain ⟨P, hP⟩ : ∃ P : Bool → List ℕ → Option (Point F (types st)) → Point F (types st), P = fun κ c y =>
    pointOf st (len st κ #(activeOf st m)) (H.S.stream (dig fr.run) κ.toNat i.val j.val (K c) (len st κ #(activeOf st m) + 36)) +
      y.getD 0 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Bool → Point F (types st) → Prop, C = fun κ p =>
    through (0 :: following (degree (types st) κ) (activeOf st m) (pt i)).toFinset (fun x => if κ ∧ x = 0 then 0 else d.2 κ x) (pt j) =
      p.2 + check st (activeOf st m) κ (fun c => (H.S.weigh (dig fr.run) κ.toNat i.val ((parties st).map d.1)
        (len st κ #(activeOf st m) + 35)).getD c.val 0) p.1 := ⟨_, rfl⟩
  have ck : ∀ y, checked (planOf H st γ m) (tables H st) (frameOf (planOf H st γ m) m) (pt i) d (pt j) s y =
      if ∀ κ, (y.2 κ = none ↔ pt j ∈ shownAt st (activeOf st m) (pt i) κ) ∧ C κ (P κ y.1 (y.2 κ)) then
        some fun κ => (P κ y.1 (y.2 κ)).1 else none := fun y => by
    have e1 : ∀ κ, (tables H st).stream ((frameOf (planOf H st γ m) m).run (planOf H st γ m)) κ (pt i) (pt j)
        ((planOf H st γ m).kem.decaps (_root_.Seed.Phase.keyPair (planOf H st γ m) (tables H st)
          (frameOf (planOf H st γ m) m).name (pt j) s).2 y.1) + (y.2 κ).getD 0 = P κ y.1 (y.2 κ) := fun κ => by
      rw [hP, ← hK, h.run, ← r2, ← iv, ← jv]; rfl
    have e2 : ∀ κ, nodes (planOf H st γ m) (frameOf (planOf H st γ m) m) κ (pt i) = _ :=
      fun κ => nodes_list (active_eq ..) _ _ κ (pt i)
    have e3 : ∀ κ, (tables H st).weigh ((frameOf (planOf H st γ m) m).run (planOf H st γ m)) κ (pt i) d.1 = fun c =>
        (H.S.weigh (dig fr.run) κ.toNat i.val ((parties st).map d.1) (len st κ #(activeOf st m) + 35)).getD c.val 0 := fun κ => by
      rw [h.run, ← r2, ← iv]; rfl
    unfold checked
    simp only [e1, e2, e3]
    refine if_congr (forall_congr' fun κ => and_congr (iff_congr .rfl ?_) ?_) rfl rfl
    · rw [List.mem_toFinset, shownAt_eq]; cases κ <;> simp [j0]
    · rw [hC, show (frameOf (planOf H st γ m) m).active = activeOf st m from active_eq ..]
      exact Eq.congr (congrArg (through _ · _) (funext fun x => if_congr .rfl rfl rfl)) rfl
  have pm : ∀ κ c rest, pointL H.S (dig fr.run) κ.toNat i.val j.val (if κ then s1 else s0)
      (nodesL (numbers (activeOf st m)) ((numbers (activeOf st m)).idxOf i.val) (if κ then s1 else s0).degree.val)
      ((parties st).map d.1) ((shownAt st (activeOf st m) (pt i) κ).map fun x => List.ofFn (n := 36) (d.2 κ x)) (K c) rest =
      (restAt st (len st κ #(activeOf st m)) (pt j ∈ shownAt st (activeOf st m) (pt i) κ) rest).bind fun r =>
        if C κ (P κ c r.1) then some ((List.ofFn (P κ c r.1).1).take (len st κ #(activeOf st m)), r.2) else none := fun κ c rest => by
    have := pointL_model (H := H) hr.2.1 h.many iA j0 κ (hs κ).1 (hs κ).2.1 (hs κ).2.2 (dig fr.run)
      ((parties st).map d.1) (d.2 κ) (K c) rest (stream_len hH fr.run κ (by omega) (by omega) _ (by
        have := len_most (st := st) κ #(activeOf st m); omega))
    rw [iv, jv] at this
    rw [this]
    exact Option.bind_congr fun r _ => if_congr (by rw [hC, hP]) (by rw [hP]) rfl
  have p0 := pm false
  have p1 := pm true
  rw [show false.toNat = 0 from rfl, if_neg Bool.false_ne_true] at p0
  rw [show true.toNat = 1 from rfl, if_pos rfl] at p1
  unfold points2
  simp only [em, h1, p0, p1, ck]
  convert part_rests #(activeOf st m) (fun κ => pt j ∈ shownAt st (activeOf st m) (pt i) κ) b P C
end

end Refine.Seed.Batch.Proof
