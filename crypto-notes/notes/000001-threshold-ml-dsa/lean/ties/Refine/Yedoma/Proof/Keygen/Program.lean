import Refine.Yedoma.Proof.Keygen.First
import Refine.Yedoma.Proof.Keygen.Fourth
import Refine.Yedoma.Proof.Sets
import Refine.Yedoma.Proof.Builder.Clear
/-! # The program of key generation returns -/
namespace Refine.Yedoma.Keygen
open Aeneas Aeneas.Std Rust yedoma Deal Builder
open _root_.seed_engine.program (Wire Public Ring)
variable [X : Engine] {E : Sight} {V : Values} {u : Built} {p : Profile}

/-- What holds after step 1 in the first i slots. -/
structure Begun (p : Profile) (k : Code) (i : ℕ) (a : List First × Dealing) (n : Net) : Prop where
  count : a.1.map (·.count) = (List.range i).map (Pieces.size 2816 p.slots)
  laid : ∀ x ∈ a.1, x.Laid a.2 n
  few : ∀ x ∈ a.1, x.long.count ≤ 640
  dealt : Dealt a.2 n ∧ Shut a.2 false ∧ Shut a.2 true ∧ a.2.code = k
  size : a.2.entries.length ≤ 600 * i ∧ a.2.load ≤ 16000 * i ∧ (0 < i → 3 ≤ n.last)
  late : ∀ j < a.2.entries.length, a.2.entries[j]!.late → ∃ x ∈ a.1, j ∈ x.long.words[k.leadersOf]!.map (·.1)

theorem Fourths.later (C : Clear gates (reading E V)) {D tops x y k u'} (h : Fourths E V D p tops x y u)
    (l : (reading E V).Later k [] u u') : Fourths E V D p tops x y u' := by
  refine ⟨h.1, fun d m => ?_, fun n w => h.2.2.1 n ((within_of l).trans w), fun _ _ _ l' => h.2.2.2 _ _ _ (C.next l l')⟩
  obtain ⟨z, h1, h2⟩ := h.2.1 d m
  exact ⟨z, (within_of l).shown h1, h2.trans (within_of l).last⟩

theorem steps_gives (L : Laws E) (C : Clear gates (reading E V)) (hB : DealBuilt) (hP : Pieces.PiecesReturn) (hL : LinesHold)
    (hp : p.Valid) (hf : p.Fits u.net.terms) (ho : u.net.parties.outsiders = 0#u32) {k : Code} (hk : k.Known) :
    (reading E V).Gives 150000000 u (steps p k u.state.preparers) fun o u' => ∀ a ∈ o, a.Laid p u'.net ∧ a.Valued u'.net V := by
  have B := L.builds
  have sz := hp.sizes
  have sl : 1 ≤ p.slots ∧ p.slots ≤ 13 := by have := hp.packs; omega
  have fits : ∀ {k t v}, (reading E V).Later k t u v → p.Fits v.net.terms := fun l => (within_of l).terms ▸ hf
  unfold steps
  refine gives_sound fun S _ => seq C 148000000 (C.foldlM (k := 150000) (fun i a v => Begun p k i a v.net)
    ⟨rfl, nofun, nofun, ⟨(hB E V B u).1 k hk S (by rw [hf.2.1]; omega), ⟨nofun, nofun⟩, ⟨nofun, nofun⟩, rfl⟩, ⟨le_rfl, le_rfl, nofun⟩, nofun⟩ ?_)
    (by simp; omega) ?_
  · rintro i hi ⟨made, D⟩ v l h
    simp only [List.length_range] at hi
    rw [List.getElem_range]
    obtain ⟨d1, d2, d3, d4⟩ := h.dealt
    have := h.size
    dsimp only at d1 d2 d3 d4 this ⊢
    refine seq C 0 (first_gives L C hB hP hp (fits l) hi d1 d2 d3 (by omega)) (by omega) ?_
    rintro ⟨x, D'⟩ v' l' g
    obtain ⟨e1, e2, e3, e4⟩ := g.dealt
    have z := g.size
    dsimp only at e1 e2 e3 e4 z ⊢
    refine C.pure ⟨by simp [List.range_succ, ← h.count, ← g.count], fun y m => ?_, fun y m => ?_, ⟨e1, e2, e3, e4.1.trans d4⟩,
      ⟨by dsimp only; omega, by dsimp only; omega, fun _ => z.2.2.1⟩, fun j hj hl => ?_⟩
    · rcases List.mem_append.1 m with m | m
      · exact (h.laid y m).grow d1.sets.1 (within_of l') e4
      · cases List.mem_singleton.1 m; exact g.laid
    · rcases List.mem_append.1 m with m | m
      · exact h.few y m
      · cases List.mem_singleton.1 m; exact z.2.2.2
    · by_cases c : j < D.entries.length
      · dsimp only at hl
        rw [e4.2.2.2 _ c] at hl
        obtain ⟨y, m, hy⟩ := h.late j c hl
        exact ⟨y, List.mem_append_left _ m, hy⟩
      · exact ⟨x, by simp, d4 ▸ g.late j hj (by omega) hl⟩
  rintro ⟨made, D⟩ u1 l1 h
  simp only [List.length_range] at h
  obtain ⟨d1, d2, d3, d4⟩ := h.dealt
  have z := h.size
  have len : made.length = p.slots := by simpa using congrArg List.length h.count
  dsimp only at d1 d2 d3 d4 z ⊢
  refine seq C 124800000 (((hB E V B u1).2 D d1).2.1 false 1 d2 le_rfl (by omega) (.inl (by omega))) (by have := open_price D false; omega) ?_
  rintro D1 u2 l2 ⟨e1, o1, x1, n1, s1, -, b1, -⟩
  have t2 := (within_of l2).last
  refine seq C 101600000 (((hB E V B u2).2 D1 e1).2.1 true 4 (s1 d3) (by omega) (by omega) (.inl (by omega))) (by have := open_price D1 true; have := load_eq x1 n1; omega) ?_
  rintro D2 u3 l3 ⟨e2, o2, x2, n2, -, o3, b2, b3⟩
  have o1 := o3 1 (o1.within (.refl _))
  have l03 := C.next l1 (C.next l2 l3)
  have laid : ∀ x ∈ made, x.Laid D2 u3.net := fun x m =>
    (h.laid x m).grow d1.sets.1 ((within_of l2).trans (within_of l3)) (x1.trans x2)
  refine seq C 3900000 (C.foldlM (k := 7510064) (fun i a v => a.1.length = i ∧ a.2 ≤ v.net.last ∧ ∀ j (h : j < a.1.length) (h' : j < made.length),
    Folds E V D2 made[j] a.1[j] v ∧ ∀ d ∈ a.1[j].2, ∃ z ∈ v.net.shown d, z.ready ≤ a.2) ⟨rfl, Nat.zero_le _, nofun⟩ ?_) (by simp; omega) ?_
  · rintro i hi ⟨folded, tops⟩ v l ⟨f1, f2, f3⟩
    simp only [List.length_zipIdx] at hi
    simp only [List.getElem_zipIdx, zero_add] at f1 f2 f3 ⊢
    refine seq C 7510000 (gives_turnTo B (by rw [(fits (C.next l03 l)).2.2.2]; omega)) (by omega) ?_
    rintro _ v1 m1 -
    have w := (within_of l).trans (within_of m1)
    refine seq C 0 (folds_gives B C hB hL (e2.within w ((calls_of l).trans (calls_of m1))) (o1.within w) (o2.within w)
      ((laid _ (List.getElem_mem hi)).grow e2.sets.1 w (.refl _)) (h.few _ (List.getElem_mem hi))) (by omega) ?_
    rintro y v2 m2 g
    refine seq C 0 ((hP E V L.builds L.serves).1 v2 y.2 fun d m => ?_) (by omega) ?_
    · obtain ⟨z, z0, -, -, -, -, z5⟩ := g.2.1.2 d m
      exact ⟨z, z0, z5.1⟩
    rintro r _ - ⟨rfl, r1, r2, -⟩
    have m02 := C.next m1 m2
    refine C.pure ⟨by simp [f1], max_le (f2.trans (within_of m02).last) r1, fun j hj hj' => ?_⟩
    by_cases c : j < folded.length
    · simp only [List.getElem_append_left c]
      refine ⟨(f3 j c hj').1.later m02, fun d m => ?_⟩
      obtain ⟨z, z1, z2⟩ := (f3 j c hj').2 d m
      exact ⟨z, (within_of m02).shown z1, z2.trans (le_max_left _ _)⟩
    · have : j = folded.length := by simp at hj; omega
      subst this
      simp only [List.getElem_concat_length, f1]
      refine ⟨g, fun d m => ?_⟩
      obtain ⟨z, z0, -⟩ := g.2.1.2 d m
      exact ⟨z, z0, (r2 d m z z0).trans (le_max_right _ _)⟩
  rintro ⟨folded, tops⟩ u4 l4 ⟨f1, f2, f3⟩
  simp only [List.length_zipIdx] at f1
  dsimp only at f1 f2 f3 ⊢
  have l04 := C.next l03 l4
  have cnt : ∀ j (h : j < made.length), made[j].count ≤ 2816 := fun j hj => by
    have := congrArg (·[j]?) h.count
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_range (len ▸ hj), Option.map_some, Option.some.injEq] at this
    exact this ▸ share_le _ _ _ (len ▸ hj)
  refine gives_sound fun S4 _ => needs C (by have := late_big; have := S4.small; omega) ?_
  refine seq C 100000 (C.mapM (k := 240000) (fun j y v => ∃ h : j < made.length, Fourths E V D2 p tops made[j] y v)
    (fun _ _ _ _ _ l ⟨h, g⟩ => ⟨h, g.later C l⟩) ?_) (by simp; omega) ?_
  · intro j hj v l
    have hj' : j < made.length := by simp at hj; omega
    simp only [List.getElem_zipIdx, List.getElem_zip, zero_add]
    refine (fourth_gives B C (by omega) sl.2 (fits (C.next l04 l)).2.2.2 (cnt j hj') ((f3 j (by omega) hj').1.later l)
      (f2.trans (within_of l).last) fun d m z hz => ?_).imp fun _ _ _ g => ⟨hj', g⟩
    obtain ⟨z', z1, z2⟩ := (f3 j (by omega) hj').2 d m
    cases Option.mem_unique hz ((within_of l).shown z1); exact z2
  rintro slots u5 l5 ⟨g1, g2⟩
  have g1 : slots.length = made.length := by simp at g1; omega
  refine seq C 100000 (C.mapM (k := 0) (fun j r v => ∃ h : j < slots.length, ∀ d ∈ slots[j].digits, ∃ z ∈ v.net.shown d, z.ready ≤ r)
    (fun _ _ _ _ _ l ⟨h, g⟩ => ⟨h, fun d m => let ⟨z, z1, z2⟩ := g d m; ⟨z, (within_of l).shown z1, z2⟩⟩) ?_) (by simp) ?_
  · intro j hj v l
    obtain ⟨_, g⟩ := g2 j hj
    have g := (g.later C l).2.1
    refine ((hP E V L.builds L.serves).1 v _ g).imp ?_
    rintro r _ - ⟨rfl, -, r2, -⟩
    exact ⟨hj, fun d m => let ⟨z, z1, _⟩ := g d m; ⟨z, z1, r2 d m z z1⟩⟩
  rintro last u6 l6 ⟨r1, r2⟩
  split
  swap
  · exact C.pure nofun
  rename_i steady
  have l06 := C.next l04 (C.next l5 l6)
  have t6 := f2.trans (within_of (C.next l5 l6)).last
  refine gives_sound fun S6 _ => seq C 99900 (gives_turnTo B (by rw [(fits l06).2.2.2]; omega)) (by omega) ?_
  rintro _ u7 l7 -
  refine seq C 99800 (gives_source B (by decide) (.inl rfl)) (by simp [span]) ?_
  rintro w u8 l8 ⟨a8, -⟩
  have k8 := (calls_of l7).trans (calls_of l8)
  have := S6.small
  refine seq C 99000 (gives_open B ⟨by simp [Net.wires], by simp, by simpa [Net.wires] using Net.has_of a8.node⟩
    (by rw [kept_one a8.node]; dsimp only; omega)) (by rw [kept_one a8.node]; simp [Node.price, span]) ?_
  rintro rho u9 l9 ⟨a9, -⟩
  rw [kept_one a8.node] at a9
  have k9 := calls_of l9
  refine seq C 0 ((hP E V L.builds L.serves).2.1 u9 _ _ 1536 _ (by omega) (by omega) (by omega) (by decide) (by omega)) (by omega) ?_
  rintro t u10 l10 ⟨-, c10, t10⟩
  have l610 := C.next l7 (C.next l8 (C.next l9 l10))
  have l510 := C.next l6 l610
  have l310 := C.next l4 (C.next l5 l510)
  have w := within_of l310
  have firsts : slots.map (·.toFirst) = made := List.ext_getElem (by simpa using g1) fun j h1 h2 => by
    obtain ⟨_, g⟩ := g2 j (by simpa using h1)
    simpa using g.1
  have code : D2.code = k := (x1.trans x2).1.trans d4
  refine C.pure ?_
  rintro _ ⟨⟩
  refine ⟨⟨⟨hp, fits (C.next l03 l310), (within_of (C.next l03 l310)).parties ▸ ho⟩,
    ⟨code, e2.within w (calls_of l310), o1.within w, o2.within w⟩, fun i hi hl => ?_, ⟨?_, fun x m => ?_⟩,
    ⟨steady.1, t10, IsReply.within ⟨by decide, _, a9.shown, rfl, rfl, by dsimp only; omega, rfl⟩ (within_of l10), c10⟩,
    ⟨(b3 b1).within w, b2.within w⟩⟩, fun g x m => ?_⟩
  · dsimp only at hi hl ⊢
    rw [(x1.trans x2).2.2.2 i (by omega)] at hl
    obtain ⟨x, m, hx⟩ := h.late i (by dsimp only; omega) hl
    obtain ⟨y, m', rfl⟩ := List.mem_map.1 (show x ∈ slots.map (·.toFirst) by rw [firsts]; exact m)
    exact ⟨y, m', hx⟩
  · rw [← h.count, ← firsts, List.map_map]; rfl
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
    obtain ⟨hj', g⟩ := g2 j hj
    refine ⟨g.1 ▸ (laid _ (List.getElem_mem hj')).grow e2.sets.1 w (.refl _), g.2.2.1 _ (within_of l510) fun d m z hz => ?_⟩
    obtain ⟨_, r⟩ := r2 j (r1 ▸ hj)
    obtain ⟨z', z1, z2⟩ := r d m
    cases Option.mem_unique hz ((within_of l610).shown z1)
    exact z2.trans (steady.2 _ (List.getElem_mem _))
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
    obtain ⟨hj', g'⟩ := g2 j hj
    exact g'.2.2.2 _ _ _ l510 g

omit X in
theorem card_all {n : ℕ} (h : 0 < n) (h' : n ≤ 31) : 0 < card (word32 (2 ^ n - 1)) := by
  have a : 2 ^ n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) h'
  refine List.length_pos_of_mem (a := 0) (mem_listed.2 ⟨by omega, ?_⟩)
  rw [word32_val (by omega), Nat.testBit_two_pow_sub_one]; simpa using h

omit X in
theorem program_returns (hC : BuilderClear) (hB : DealBuilt) (hP : Pieces.PiecesReturn) (hL : LinesHold) : ProgramReturns := by
  intro X E V L p t
  have B := L.builds
  unfold program
  split
  swap
  · exact ⟨_, rfl, nofun⟩
  rename_i h
  obtain ⟨hp, hf⟩ := h
  cases e : Code.of p.f p.n with
  | none => exact ⟨_, rfl, nofun⟩
  | some k =>
    have sz := hp.sizes
    have sl : p.slots ≤ 13 := by have := hp.packs; omega
    generalize ha : word32 (2 ^ p.n - 1) = all
    have ca : 0 < card all := ha ▸ card_all (by omega) (by omega)
    obtain ⟨b, eb, u, hu, rfl, u2, u3, -, u5⟩ := holds_begin (V := V) (G := all) B hp hf ca
    have q1 : u.net.parties.preparers = all := by rw [u2]; rfl
    have q2 : u.state.preparers = all := hu.2.2.1.sets.1.trans q1
    have hs := steps_gives (u := u) L (hC E V B) hB hP hL hp hf (by rw [u2]; rfl) (.inl ⟨_, _, e⟩)
    obtain ⟨o, b', u', e2, h1, h2, h3⟩ := hs b hu (show 150000000 ≤ room - u.size by simp only [room]; omega)
    have e2 : steps p k all b = some (o, b') := q2 ▸ e2
    simp only [Option.elim, Option.mem_def.1 eb, Option.bind_eq_bind, Option.bind_some, e2]
    cases o with
    | none => exact ⟨_, rfl, nofun⟩
    | some a =>
      obtain ⟨o, e3, h4⟩ := B.finish _ _ _ h1.2.1
      refine ⟨o.map (·, a), by simp [Option.mem_def.1 e3], ?_⟩
      cases o with
      | error _ => nofun
      | ok P =>
        rintro _ ⟨⟩
        obtain ⟨R, h5⟩ := h4 P rfl
        exact ⟨_, R, h5, (within_of h2).terms, (h3 a rfl).1, (h3 a rfl).2, by rw [(within_of h2).parties]; exact q1, (within_of h2).run.trans (Prod.mk.inj u3).1,
          (within_of h2).guards.trans (Prod.mk.inj u3).2⟩

end Refine.Yedoma.Keygen
