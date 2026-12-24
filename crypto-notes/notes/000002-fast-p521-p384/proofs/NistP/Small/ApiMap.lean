import NistP.Small.Check.Api
import NistP.Small.Natural
/-! # The trees of the functions commute with homomorphisms; paths -/
namespace NistP.Small.Expect
open NistP.SmallBase NistP.SmallBase.Trace
variable {α δ β ε : Type} {S : Sig α δ} {T : Sig β ε} {φ : α → β} {g : δ → ε} (K : Consts)

def pairs (g : δ → ε) (l : List (ℕ × δ)) : List (ℕ × ε) := l.map fun x => (x.1, g x.2)
abbrev onNeeds (g : δ → ε) (n : Needs δ) : Needs ε := n.map fun x => (x.1, x.2.map g)

theorem with_hom (H : SigHom S T φ g) (l) {r r'} (h : ∀ i, g (r i) = r' i) : SigHom (with' S l r) (with' T (pairs g l) r') φ g :=
  ⟨H.toHom, H.cast, H.get, H.call, H.num, fun n => by
    show g ((l.lookup n).getD _) = ((pairs g l).lookup n).getD _
    induction l with
    | nil => exact h n
    | cons a l ih => simp only [pairs, List.map_cons, List.lookup]; split; exacts [rfl, ih]⟩
theorem cap_hom (H : SigHom S T φ g) : SigHom (cap S) (cap T) φ g :=
  ⟨H.toHom, H.cast, H.get, H.call, H.num, fun n => by simp only [cap]; split; exacts [H.inp n, H.num 0]⟩
theorem vals_map (t : RTree δ) : vals (t.map g) = (vals t).map g := by cases t <;> rfl
theorem needs_map (t : RTree δ) : needs (t.map g) = onNeeds g (needs t) := by cases t <;> rfl

section
variable (H : SigHom S T φ g)
include H
theorem nth_map (v j) : nth T (v.map g) j = g (nth S v j) := by
  simp only [nth, List.getD_eq_getElem?_getD, List.getElem?_map]; cases v[j]? <;> simp [H.num]
theorem kept_map (v j) : kept T (v.map g) j = g (kept S v j) := by simp [kept, f_map H, nth_map H]
theorem status_map (n) : (status S n).map g = status T n := by simp [status, RTree.map, H.num]
theorem digest_map (n) : g (digest S K n) = digest T K n := by unfold digest; split <;> simp [f_map H, H.call, H.inp, H.num, Function.comp_def]
theorem run_map (i l) {r r'} (h : ∀ i, g (r i) = r' i) : program (with' T (pairs g l) r') K i = (program (with' S l r) K i).map g := (natural K i (with_hom H l h)).symm

theorem seeded_map (b) : g (seeded S b) = seeded T b := by cases b <;> simp [seeded, f_map H, H.call, H.inp, H.num, Function.comp_def]

theorem pointAt_map {x y on bad go bad' go'} (hb : RTree.map g bad = bad') (hg : ∀ l, (go l).map g = go' (pairs g l)) : (pointAt S K x y on bad go).map g = pointAt T K (g x) (g y) on bad' go' := by
  have a := run_map K H 9 [(10, x), (11, y), (13, S.num K.b)] H.inp
  have b (v : List δ) := run_map K H 10 ((12, seeded S on) :: (List.range 4).map fun j => (40 + j, kept S v (4 + j))) H.inp
  simp only [program, pairs, List.map_cons, List.map_nil, load_map H, H.num, seeded_map H, List.map_map, Function.comp_def] at a b
  simp only [pointAt, a, vals_map, kept_map H, b, needs_map, nth_map H, RTree.map, hb, isZero, f_map H, List.map_cons, List.map_nil, load_map H, H.num]
  congr 3
  have e (F G : ℕ → δ) (x y z w : δ) : [(26, g x), (27, g y), (24, g z), (25, g w), (100, f T "table" ((List.range 32).map fun e => g (F e))), (101, f T "table" ((List.range 32).map fun e => g (G e)))] =
      pairs g [(26, x), (27, y), (24, z), (25, w), (100, f S "table" ((List.range 32).map F)), (101, f S "table" ((List.range 32).map G))] := by simp [pairs, f_map H, Function.comp_def]
  rw [e, ← hg]
  cases go _ <;> simp [RTree.map]
theorem point_map {on bad go bad' go'} (hb : RTree.map g bad = bad') (hg : ∀ l, (go l).map g = go' (pairs g l)) : (point S K on bad go).map g = point T K on bad' go' := by
  rw [point, point, pointAt_map K H hb hg, load_map H, load_map H]

theorem windowPoint_map {bad go bad' go'} (hb : RTree.map g bad = bad') (hg : ∀ l, (go l).map g = go' (pairs g l)) : (windowPoint S K bad go).map g = windowPoint T K bad' go' := by
  have a := run_map K H 9 [(10, load S K 3), (11, load S K 4), (13, S.num K.b)] H.inp
  have b (v : List δ) := (windowTables_map (with_hom H ((12, seeded S true) :: (List.range 4).map fun j => (40 + j, kept S v (4 + j))) H.inp) K).symm
  simp only [program, pairs, List.map_cons, List.map_nil, load_map H, H.num, seeded_map H, List.map_map, Function.comp_def] at a b
  simp only [windowPoint, a, vals_map, kept_map H, b, needs_map, nth_map H, RTree.map, hb, isZero, f_map H, List.map_cons, List.map_nil, load_map H, H.num]
  congr 3
  generalize windowTables _ K = c
  have e : [(11, T.num (K.extra 0)), (16, T.num (K.extra 1)), (17, T.num (K.extra 2)), (24, g (kept S (vals c) 65)), (25, g (kept S (vals c) 66))] ++ (List.range (2 * K.chain.tables)).map (fun j => (100 + j, f T "table" ((List.range (32 / K.chain.tables)).map fun e =>
      g (nth S (vals c) (1 + (2 * (windowPlaces K).idxOf (j / 2, e) + j % 2)))))) = pairs g ([(11, S.num (K.extra 0)), (16, S.num (K.extra 1)), (17, S.num (K.extra 2)), (24, kept S (vals c) 65), (25, kept S (vals c) 66)] ++ (List.range (2 * K.chain.tables)).map fun j =>
      (100 + j, f S "table" ((List.range (32 / K.chain.tables)).map fun e => nth S (vals c) (1 + (2 * (windowPlaces K).idxOf (j / 2, e) + j % 2))))) := by simp [pairs, H.num, f_map H, Function.comp_def]
  rw [e, ← hg]
  cases go _ <;> simp [RTree.map]

theorem comparing_map (n r x z) : (comparing S K n r x z).map g = comparing T K (onNeeds g n) (g r) (g x) (g z) := by
  have a (r) := run_map K H 8 [(10, r), (20, x), (22, z)] H.inp
  simp only [program, pairs, List.map_cons, List.map_nil] at a
  have b (r) : f T "add" [g r, T.num K.n] = g (f S "add" [r, S.num K.n]) := by simp [f_map H, H.num]
  simp only [comparing, b, a, vals_map, needs_map, nth_map H, RTree.map, status_map H, isZero, List.map_nil, List.map_cons]
  simp [f_map H, H.num]

theorem fetched_map (t d h) : g (fetched S K t d h) = fetched T K t (g d) h := by
  simp only [fetched]; split_ifs <;> simp [f_map H, H.inp, H.get, H.cast, H.toHom.mul]
theorem picking_map (ds n h) : g (picking S K ds n h) = picking T K (ds.map g) n h := by
  simp only [picking]; split_ifs <;> simp [fetched_map K H, H.inp, nth_map H]
theorem pickNeeds_map (ds n top) : onNeeds g (pickNeeds S K ds n top) = pickNeeds T K (ds.map g) n top := by
  simp [pickNeeds, List.map_flatMap, H.inp, nth_map H]

theorem scalars_map (n) {go go' bad bad'} (hb : RTree.map g bad = bad') (hg : ∀ N a b c, (go N a b c).map g = go' (onNeeds g N) (g a) (g b) (g c)) : (scalars' S K n go bad).map g = scalars' T K n go' bad' := by
  have a := run_map K H 3 [(0, S.inp 5), (1, S.inp 6), (12, digest S K n)] H.inp
  simp only [program, pairs, List.map_cons, List.map_nil, H.inp, digest_map K H] at a
  simp only [scalars', a, vals_map, needs_map, nth_map H, RTree.map, hb, hg, List.map_append, opening_map H, fine_map H, List.filter_map, Function.comp_def]

theorem apart_map (l r u2 u1) : (apart S K l r u2 u1).map g = apart T K (pairs g l) (g r) (g u2) (g u1) := by
  have a (u) := run_map K H 6 ((11, u) :: l) H.inp
  have d := run_map K H 11 [(12, u1)] H.inp
  have s (v ds m) := run_map K H 7 ((List.range 4).map fun j => (20 + j, kept S v (1 + j))) (picking_map K H ds m)
  simp only [program, pairs, List.map_cons, List.map_nil, List.map_map, Function.comp_def] at a d s
  have b : f T "add" [g u2, g u2] = g (f S "add" [u2, u2]) := by simp [f_map H]
  simp only [apart, pairs, b, ← reduce_map H, a, d, vals_map, ← List.map_tail, kept_map H, s, needs_map, nth_map H, RTree.map, status_map H, comparing_map K H, isZero, List.map_append,
    List.map_cons, List.map_nil, pickNeeds_map K H, H.num]
  simp only [f_map H, List.map_cons, List.map_nil]

theorem verifyOnce_map (n) {bad bad'} (hb : RTree.map g bad = bad') : (verifyOnce S K n bad).map g = verifyOnce T K n bad' := by
  refine point_map K H hb fun l => scalars_map K H n hb fun N r u2 u1 => ?_
  have d := run_map K H 13 [(12, u1), (11, u2)] H.inp
  have s (ds m q) := run_map K H 14 ((11, u2) :: (13, q) :: l) (picking_map K H ds m)
  simp only [program, pairs, List.map_cons, List.map_nil] at d s
  simp only [pairs, d, vals_map, ← List.map_tail, ← List.map_take, kept_map H, nth_map H, s, needs_map, RTree.map, comparing_map K H, apart_map K H, isZero, List.map_append, f_map H,
    List.map_cons, List.map_nil, pickNeeds_map K H]

theorem located_map {bad go bad' go'} (hb : RTree.map g bad = bad') (hg : ∀ l, (go l).map g = go' (pairs g l)) : (located S K bad go).map g = located T K bad' go' := by
  have a := (pointCheck_map (with_hom H [(13, S.num K.b), (16, load S K 3), (17, load S K 4)] H.inp)).symm
  simp only [pairs, List.map_cons, List.map_nil, load_map H, H.num] at a
  simp only [located, a, vals_map, needs_map, nth_map H, RTree.map, hb, hg, pairs, f_map H, List.map_cons, List.map_nil, load_map H, H.num]

theorem summedBy_map (l u2 u1) : (summedBy S K l u2 u1).map g = summedBy T K (pairs g l) (g u2) (g u1) := by
  unfold summedBy
  split
  · have a := (openPair_map (with_hom H ((11, u2) :: (12, u1) :: (18, S.num 1) :: l) H.inp) K).symm
    have s (v) := (openSum_map (with_hom H ([44, 45, 46, 16, 17, 18].zipIdx.map fun h => (h.1, nth S v (1 + h.2))) H.inp) K).symm
    simp only [pairs, List.map_cons, List.map_map, Function.comp_def, H.num] at a s
    simp only [pairs, a, vals_map, nth_map H, s, needs_map, RTree.map, List.map_append]
  split
  · simpa only [pairs, List.map_cons, H.num] using routineSum_map (with_hom H ((11, u2) :: (12, u1) :: (18, S.num 1) :: l) H.inp) K
  have a := (timesKey_map (with_hom H ((11, u2) :: (18, S.num 1) :: l) H.inp) K).symm
  have d := run_map K H 11 [(12, u1)] H.inp
  have s (v ds m) := run_map K H 7 ((List.range 4).map fun j => (20 + j, kept S v (1 + j))) (picking_map K H ds m)
  simp only [program, pairs, List.map_cons, List.map_nil, List.map_map, Function.comp_def, H.num] at a d s
  simp only [pairs, a, d, vals_map, ← List.map_tail, kept_map H, s, needs_map, nth_map H, RTree.map, List.map_append, List.map_cons, List.map_nil, pickNeeds_map K H]

theorem verify_map (n) : (verify S K n).map g = verify T K n := by
  unfold verify
  split <;> [skip; exact verifyOnce_map K H n (status_map H 1)]
  refine located_map K H (status_map H 1) fun l => scalars_map K H n (status_map H 1) fun N r u2 u1 => ?_
  simp only [← summedBy_map K H, vals_map, kept_map H, nth_map H, needs_map, RTree.map, comparing_map K H, verifyOnce_map K H n (bad := .more) rfl, isZero, f_map H, List.map_cons, List.map_nil]

theorem api_map (a n early) : (api S K a n early).map g = api T K a n early := by
  unfold api
  split
  · split; exacts [rfl, natural K 0 H]
  · split
    · refine located_map K H (by simp [RTree.map, H.num]) fun l => ?_
      split; exacts [rfl, (whole_map K _ _ (with_hom H ((12, seeded S true) :: l) H.inp)).2.1.trans (by simp only [pairs, List.map_cons, seeded_map H])]
    split
    · refine point_map K H (by simp [RTree.map, H.num]) fun l => ?_
      split; exacts [rfl, times_map (with_hom H l H.inp) K ..]
    refine windowPoint_map K H (by simp [RTree.map, H.num]) fun l => ?_
    split; exacts [rfl, byMethod_map (with_hom H l H.inp) K]
  · split
    · rfl
    have a := run_map K H 2 [(12, digest S K n)] H.inp
    simp only [pairs, List.map_cons, List.map_nil, digest_map K H] at a
    rw [a]
    cases program _ K 2 <;> simp [RTree.map, fine_map H]
  · exact verify_map K H n
  · have := (run_map K H 12 [(12, seeded S true)] H.inp).symm
    simp only [program, pairs, List.map_cons, List.map_nil, seeded_map H] at this
    cases early <;> simp [RTree.map, H.call, H.inp, H.num, this]
  · have : ∀ go go', (∀ N a b c, RTree.map g (go N a b c) = go' (onNeeds g N) (g a) (g b) (g c)) →
        (RTree.fork [] (S.call "items" 0 [S.inp 7]) (scalars' S K n go) (status S 1)).map g = .fork [] (T.call "items" 0 [T.inp 7]) (scalars' T K n go') (status T 1) :=
      fun go go' h => by simp only [RTree.map, scalars_map K H n (status_map H 1) h, status_map H, H.call, H.inp, List.map_cons, List.map_nil]
    refine this _ _ fun N r u2 u1 => ?_
    have d := run_map K H 4 [(12, u1), (11, u2)] H.inp
    have s (ds m) := run_map K H 5 [] (picking_map K H ds m)
    simp only [program, pairs, List.map_cons, List.map_nil] at d s
    simp only [d, vals_map, ← List.map_tail, kept_map H, s, needs_map, nth_map H, RTree.map, comparing_map K H, isZero, List.map_append, f_map H, List.map_cons, List.map_nil,
      pickNeeds_map K H, verify_map K H]
end

theorem paths_map : ∀ t : RTree δ, paths (t.map g) = paths t
  | .ret .. | .more => rfl
  | .fork _ _ a b => by simp only [RTree.map, paths, paths_map a, paths_map b]

theorem along_map (w) : ∀ (t : RTree δ) π, (along w t π).map g = along w (t.map g) π
  | .ret .., [] => by cases w <;> rfl
  | .ret .., _ :: _ | .more, _ | .fork .., [] => by simp [along, RTree.map]
  | .fork n c a b, x :: π => by
    have := along_map w (if x then a else b) π
    simp only [along, RTree.map, ← apply_ite (RTree.map g), ← this]
    cases along w (if x then a else b) π <;> cases w <;> simp [RTree.map]
termination_by _ π => π.length

theorem along_ne (w) : ∀ (π) (t : RTree δ) n c a b, along w t π ≠ .fork n c a b := fun π => by
  induction π with
  | nil => intro t; cases t <;> cases w <;> simp [along]
  | cons x π ih => intro t; cases t <;> simp only [along] <;> intros <;> (try split) <;> simp_all

theorem lift_hom (H : SigHom S T φ g) : SigHom (lift S) (lift T) φ (Prod.map g (Option.map φ)) :=
  ⟨H.toHom, fun ⟨d, a⟩ => by cases a <;> simp [lift, H.cast], fun a => by simp [lift, H.get], fun f j l => by
    simp only [lift, Prod.map, H.call, List.map_map, List.length_map, Function.comp_def, Prod.mk.injEq, true_and]
    split
    · cases l <;> simp
    · rfl, fun n => by simp [lift, H.num], fun n => by simp [lift, H.inp]⟩

theorem expected_natural (w a n π) : Expected.Natural (expected · K w a n π) := fun H => by
  simp only [expected, ← api_map K (lift_hom (cap_hom H)), ← along_map]
  cases along w _ π <;> simp [lower, RTree.map, Function.comp_def]

theorem lower_real {p : ℕ} [NeZero p] {D : Ideal} (B : D.Basic) (ι w a n e π r) (h : (along w (api (real p D ι) K a n e) π).Holds D r) :
    (lower (along w (api (lift (real p D ι)) K a n e) π)).Holds D r := by
  let L := lift (real p D ι)
  let U : Sig (ZMod p) {x : List ℕ × Option (ZMod p) // ∀ a, x.2 = some a → x.1 = [a.val]} :=
    { L.toOps with
      cast := fun d => L.cast d.1, get := fun a => ⟨L.get a, by rintro _ ⟨⟩; rfl⟩, num := fun n => ⟨L.num n, nofun⟩, inp := fun n => ⟨L.inp n, nofun⟩
      call := fun f j l => ⟨L.call f j (l.map (·.1)), fun a e => by
        simp only [L, lift] at e ⊢
        split at e
        · rename_i c
          obtain ⟨rfl, rfl, c⟩ := c
          obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (show l.length = 1 by simpa using c)
          have := x.2 a (by simpa using e)
          simp [real, this, B.set]
        · cases e⟩ }
  have a1 : SigHom U L id (·.1) := ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have a2 : SigHom U (real p D ι) id (·.1.1) := ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun ⟨⟨d, a⟩, h⟩ => by
    cases a with
    | none => rfl
    | some a => obtain rfl : d = _ := h a rfl; simp [U, L, lift, real], fun _ => rfl, fun _ _ l => by simp [U, L, lift, Function.comp_def], fun _ => rfl, fun _ => rfl⟩
  rw [← api_map K a2, ← along_map] at h
  rw [← api_map K a1, ← along_map]
  revert h
  cases e' : along w (api U K a n e) π
  · simp [lower, RTree.map, Function.comp_def]
  · exact absurd e' (along_ne _ _ _ _ _ _ _)
  · exact id

/-- The tests had these outcomes. -/
def Outcomes (ks : List (List ℕ)) (π : List Bool) : Prop := List.Forall₂ (fun k b => ∃ v, k = [v] ∧ (v ≠ 0 ↔ b = true)) ks π

theorem holds_along {D : Ideal} {r} : ∀ {t : RTree (List ℕ)}, t.Holds D r → ∃ π ∈ paths t, ∃ ks, Outcomes ks π ∧ (along false t π).Holds D ks ∧ (along true t π).Holds D r
  | .ret .., h => ⟨[], by simp [paths], [], .nil, ⟨by simp, rfl⟩, h⟩
  | .more, h => h.elim
  | .fork n c a b, ⟨N, k, e, h⟩ => by
    have go (x : Bool) (hx : k ≠ 0 ↔ x = true) (q : ∃ π ∈ paths (if x then a else b), ∃ ks, Outcomes ks π ∧ (along false (if x then a else b) π).Holds D ks ∧ (along true (if x then a else b) π).Holds D r) :
        ∃ π ∈ paths (.fork n c a b), ∃ ks, Outcomes ks π ∧ (along false (.fork n c a b) π).Holds D ks ∧ (along true (.fork n c a b) π).Holds D r := by
      obtain ⟨π, m, ks, o, h1, h2⟩ := q
      refine ⟨x :: π, by cases x <;> simpa [paths] using m, [k] :: ks, .cons ⟨k, rfl, hx⟩ o, ?_, ?_⟩ <;> simp only [along]
      · cases e' : along false (if x then a else b) π <;> rw [e'] at h1
        exacts [⟨List.forall_mem_append.2 ⟨N, h1.1⟩, by simp [e, h1.2]⟩, absurd e' (along_ne _ _ _ _ _ _ _), h1.elim]
      · cases e' : along true (if x then a else b) π <;> rw [e'] at h2
        exacts [⟨List.forall_mem_append.2 ⟨N, h2.1⟩, h2.2⟩, absurd e' (along_ne _ _ _ _ _ _ _), h2.elim]
    split at h <;> rename_i z
    exacts [go true (by simpa using z) (holds_along h), go false (by simpa using z) (holds_along h)]

end NistP.Small.Expect
