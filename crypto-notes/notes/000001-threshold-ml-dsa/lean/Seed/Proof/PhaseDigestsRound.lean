import Seed.Proof.PhaseDigestsPiecesSteps
import Seed.Proof.PhaseDigestsPiecesAttach
/-! # One round on digests is the image of one round on objects -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  {kem : Kem Sd Cn EK DK Ct K} {x : Secrets F Bs Sd Cn EK f} {c : Code w.toCore Hs} {z : Oracles w.toCore} {e : Hashes w.toCore Hs}
  {h h' : In w.toCore Hs → Hs} {L L' : Finset (In w.toCore Hs)} {J J' : Finset Hs} {j : F} {m : Member F w.τ}

/-- A round reads a part or slice only if it has the digest that the post names. -/
theorem round_attach {τ : Types} {q : Plan F τ} {H : Tables F τ} {e : Env F τ} {m : Member F τ} {y y' : Inbox F τ}
    (_he : e.me ∈ q.committee) (hq : ∀ d, q.junky d → q.slice none = d) (h2 : y'.2 = y.2)
    (h1 : ∀ s, s ≠ .deal → s ≠ .spread → y'.1 s = y.1 s)
    (hd : ∀ i, y'.1 .deal i = y.1 .deal i ∨ ∃ v d p p' u, y.1 .deal i = some (v, .deal d, p, u) ∧
      y'.1 .deal i = some (v, .deal d, p', u) ∧ q.part p ≠ d.1 e.me ∧ q.part p' ≠ d.1 e.me)
    (hs : ∀ i, y'.1 .spread i = y.1 .spread i ∨ ∃ v d p u u', y.1 .spread i = some (v, .spread d, p, u) ∧
      y'.1 .spread i = some (v, .spread d, p, u') ∧ q.slice u ≠ d e.me ∧ q.slice u' ≠ d e.me) :
    round q H e m y' = round q H e m y ∧ catchUp q m y' = catchUp q m y := by
  have al : ∀ g : Step → Ctx τ, Alike q e (fun s => (under y (g s)).1 s) fun s => (under y' (g s)).1 s := fun g =>
    ⟨fun s a b => by simp only [under, h1 s a b], fun i => (hd i).elim (fun t => .inl (by simp only [under, t]))
      fun ⟨v, d, p, p', r, t, t', a⟩ => if b : v = g .deal then
        .inr ⟨d, p, p', r, under_some.2 (b ▸ t), under_some.2 (b ▸ t'), a⟩
        else .inl (by simp [under, t, t', Option.filter_some, b]),
    fun i => (hs i).elim (fun t => .inl (by simp only [under, t]))
      fun ⟨v, d, p, r, r', t, t', a⟩ => if b : v = g .spread then
        .inr ⟨d, p, r, r', under_some.2 (b ▸ t), under_some.2 (b ▸ t'), a⟩
        else .inl (by simp [under, t, t', Option.filter_some, b])⟩
  have hb : ∀ u s i, ((under y' u).1 s i).map (·.1) = ((under y u).1 s i).map (·.1) := fun u s i =>
    (al fun _ => u).body s i
  have hn : ∀ n u s, note q n y' u s = note q n y u s := fun n u s => by
    have e1 : ∀ i, ((under y' u).1 s i).map (fun a => (u, a.1)) = ((under y u).1 s i).map fun a => (u, a.1) :=
      fun i => by simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map (Prod.mk u)) (hb u s i)
    have e2 : ∀ i (p : Body F τ → Prop), (∃ a ∈ (under y' u).1 s i, p a.1) ↔ ∃ a ∈ (under y u).1 s i, p a.1 :=
      fun i p => by
        have := hb u s i
        cases t : (under y u).1 s i <;> cases t' : (under y' u).1 s i <;> rw [t, t'] at this <;> simp_all
    have e3 : (under y' u).2 = (under y u).2 := by simp only [under, h2]
    unfold note
    simp only [e1, e3]
    congr 2
    exact filter_iff fun i _ => e2 i fun b => (∃ b' ∈ (under y u).2 s i, b ≠ b') ∨ ∃ b' ∈ n.seen s i, (u, b) ≠ b'
  have hl : ∀ n u s, late q n y' u s = late q n y u s := fun n u s => by
    have : ∀ i, ((under y' u).1 s i).isSome = ((under y u).1 s i).isSome := fun i => by
      simpa only [Option.isSome_map] using congrArg Option.isSome (hb u s i)
    unfold late
    simp only [hn, this]
  have hj : ∀ n u, joinsIn q n (under y' u).1 = joinsIn q n (under y u).1 := fun n u => by
    unfold joinsIn
    rw [show (under y' u).1 .join = (under y u).1 .join from (al fun _ => u).rest _ nofun nofun]
  have hc : ∀ n, catchUp q n y' = catchUp q n y := fun n => by
    unfold catchUp
    simp only [hl, hj, hn]
  refine ⟨?_, hc m⟩
  have a : ∀ n, Alike q e (view q n y).1 (view q n y').1 := fun n => al (context q n)
  have v2 : ∀ n, (view q n y').2 = (view q n y).2 := fun n => by simp only [view, under, h2]
  have hbl : ∀ n, blame q H n y' = blame q H n y := fun n => by
    unfold blame seedsIn
    simp only [hc, v2, (a n).rest .reveal nofun nofun]
  have j1 := (a m).rest .join nofun nofun
  have j2 := (a m).rest .state nofun nofun
  have j3 := (a m).rest .gather nofun nofun
  have j4 := (a m).rest .decide nofun nofun
  have j6 := (a m).rest .digits nofun nofun
  have j7 := (a m).rest .spreadKeys nofun nofun
  have j8 := (a m).rest .gatherKeys nofun nofun
  have hv : ∀ n, votes q n (view q m y').1 = votes q n (view q m y).1 := fun n => by unfold votes; rw [j4]
  have hj' : ∀ n, joinsIn q n (view q m y').1 = joinsIn q n (view q m y).1 := fun n => by unfold joinsIn; rw [j1]
  have hf : ∀ n, follow q e n (view q m y').1 = follow q e n (view q m y).1 := fun n => by
    simp only [follow, hv, decoded, j3]
  unfold round
  split
  · rfl
  rename_i s _
  simp only [hn, (a m).lacking hq, hf]
  congr 1
  cases s <;> simp only [(a m).gather hq, deal, hj', state, spread, Phase.decide, decoded, hf, hbl, spreadKeys,
    gatherKeys, «show», (a m).receive, j2, j3, j6, j7, j8]

variable (h0 : (0 : F) ∉ w.base.committee) (hc : Set.InjOn e.1 L) (hm : Keeps e.1 c L (gO kem x z).plan m)
include h0 hm
theorem context_dg (s : Step) :
    context (gD kem x z e).plan (dgM e.1 c m) s = dgCtx e.1 c (context (gO kem x z).plan m s) :=
  context_tidy (hm.tidy h0) s
theorem countedOf_dg :
    countedOf (gD kem x z e).plan (dgM e.1 c m) = e.1 (inCounted e.1 c (countedOf (gO kem x z).plan m)) :=
  counted_tidy (hm.tidy h0)
variable {y : Inbox F w.τ} (hy : Heard e.1 c L j y) (hid : ∀ n, hidden e.1 c (gO kem x z) m y n ⊆ L)
include hc hid
theorem back_context (s : Step) : BackC e.1 c L (context (qO kem x z) m s) := by
  have r : .run (runOf (qO kem x z) m) ∈ L := hid 0 (by simp [hidden])
  have n := hm.neat r
  have t : inCounted e.1 c (countedOf (qO kem x z) m) ∈ L := hid 2 (mem_insert_self _ _)
  refine (Made.ok (J := ∅) h0 hc ?_).1
  cases s
  case deal | state => exact r
  case spread | gather => exact ⟨n, t⟩
  case digits | spreadKeys | gatherKeys => exact ⟨n, t, hid 3 (mem_insert_self _ _)⟩
  all_goals trivial
include hy
theorem view_dg : (view (gD kem x z e).plan (dgM e.1 c m) (dgX e.1 c y)).1 =
    fun s i => ((view (gO kem x z).plan m y).1 s i).map fun a => (dgB e.1 c a.1, a.2) := funext fun s => by
  show (under _ (context _ _ s)).1 s = _
  rw [context_dg h0 hm, under_dg hy (back_context h0 hc hm hid s)]
  rfl
omit h0 hc hm in
theorem read_view : Read e.1 c L j (view (qO kem x z) m y).1 :=
  have at' : attached y .part .slice ⊆ L := fun _ a => hid 0 (mem_union_left _ (mem_union_right _ a))
  ⟨fun s i a t => let b := hy.first s i _ (under_some.1 t); ⟨b.1, b.2.2⟩,
    fun i hi a t => at' (mem_biUnion.2 ⟨i, hi, by simp [under_some.1 t]⟩), fun i hi a t => t.elim
      (fun t => at' (mem_biUnion.2 ⟨i, hi, by simp [under_some.1 t]⟩))
      fun t => at' (mem_biUnion.2 ⟨i, hi, by simp [under_some.1 t]⟩)⟩
omit h0 hc hm hy in
theorem run_mid (hl : m.last ≠ some .join) : .run (runOf (qO kem x z) (mid (qO kem x z) m y)) ∈ L := by
  have e1 : nameOf (qO kem x z) (mid (qO kem x z) m y) = nameOf (qO kem x z) m := by
    unfold mid
    split_ifs
    · exact catchUp_name y
    · rfl
  have e2 : (gO kem x z).listed m y = (frameOf (qO kem x z) (mid (qO kem x z) m y)).joins := if_neg hl
  have : In.run (nameOf (qO kem x z) m, (gO kem x z).listed m y) ∈ L := hid 0 (by simp [hidden])
  rwa [e2, ← e1] at this
omit h0 hm hy in
theorem neat_mid (b0 : In.part none ∈ L) (hl : m.last ≠ some .join) {n : Member F w.τ} (hn : Seen e.1 c L n)
    (en : recorded (qO kem x z) n = recorded (qO kem x z) (mid (qO kem x z) m y)) :
    Neat e.1 c L (recorded (qO kem x z) n) ∧ inCounted e.1 c (recorded (qO kem x z) n) ∈ L := by
  have r : .run (recorded (qO kem x z) n).1 ∈ L := en ▸ run_mid hid hl
  refine ⟨⟨r, fun i a t => ?_⟩, en ▸ hid 2 (mem_insert_of_mem (mem_singleton_self _))⟩
  obtain ⟨a1, a2, a3⟩ := recorded_back hc b0 hn t
  refine ⟨a1, a2 ▸ r, a3, hid 1 (mem_biUnion.2 ⟨i, a1, mem_union_right _ ?_⟩)⟩
  exact Option.mem_toFinset.2 (Option.mem_map_of_mem _ (en ▸ t))
theorem catchUp_both (b0 : In.part none ∈ L) (hl : m.last = some .reveal) :
    catchUp (qD kem x z e) (dgM e.1 c m) (dgX e.1 c y) = dgM e.1 c (catchUp (qO kem x z) m y) ∧
      Seen e.1 c L (catchUp (qO kem x z) m y) := by
  have two : ∀ (n : Member F w.τ) l u s t, Seen e.1 c L n → BackC e.1 c L u →
      lates (qD kem x z e) (dgM e.1 c n) l (dgX e.1 c y) (dgCtx e.1 c u) s t =
        dgM e.1 c (lates (qO kem x z) n l y u s t) ∧ Seen e.1 c L (lates (qO kem x z) n l y u s t) :=
    fun n l u s t a b => by
      cases l
      · exact ⟨by rw [lates, late_dg hy b a, late_dg hy b (a.late hy b s)]; rfl, (a.late hy b s).late hy b t⟩
      · exact ⟨by rw [lates, late_dg hy b a, note_dg hy b (a.late hy b s)]; rfl, (a.late hy b s).note hy b t⟩
  have hl' : m.last ≠ some .join := by rw [hl]; nofun
  have em : mid (qO kem x z) m y = catchUp (qO kem x z) m y := if_pos hl
  have r := run_mid hid hl'
  have nm := fun n a b => neat_mid hc hid b0 hl' (n := n) a b
  rw [em] at r nm
  obtain ⟨d1, s1⟩ := two m true (.name (nameOf (qO kem x z) m)) .join .decide hm.seen rfl
  rw [catchUp_eq, catchUp_eq] at *
  dsimp only at *
  erw [d1]
  generalize lates (qO kem x z) m true y (.name (nameOf (qO kem x z) m)) .join .decide = n at *
  have ej : joinsIn (qD kem x z e) (dgM e.1 c n) (under (dgX e.1 c y) (.name (nameOf (qD kem x z e) (dgM e.1 c n)))).1 =
      joinsIn (qO kem x z) n (under y (.name (nameOf (qO kem x z) n))).1 :=
    (congrArg _ (under_dg hy (u := .name (nameOf (qO kem x z) n)) rfl)).trans joinsIn_dg
  have en : joined (qD kem x z e) (dgM e.1 c n) (dgX e.1 c y) = dgM e.1 c (joined (qO kem x z) n y) := by
    rw [joined, ej]; rfl
  rw [ej, en]
  by_cases a : n.joins = none ∧ ((qO kem x z).timely ∨ ∃ i ∈ active (qO kem x z) n,
    joinsIn (qO kem x z) n (under y (.name (nameOf (qO kem x z) n))).1 i = none)
  · rw [if_pos a, if_pos (by exact a)]
    exact ⟨rfl, s1⟩
  rw [if_neg a] at r nm ⊢
  rw [if_neg (by exact a)]
  have s2 : Seen e.1 c L (joined (qO kem x z) n y) := s1
  generalize joined (qO kem x z) n y = n at *
  obtain ⟨a1, b1, p1, -⟩ := lates_shape (q := qO kem x z) (m := n) false y (.run (runOf (qO kem x z) n)) .deal .state
  have r1 : runOf (qO kem x z) (lates (qO kem x z) n false y (.run (runOf (qO kem x z) n)) .deal .state) =
    runOf (qO kem x z) n := by rw [p1]; rfl
  generalize hn' : lates (qO kem x z) n false y (.run (runOf (qO kem x z) n)) .deal .state = n' at *
  obtain ⟨a2, b2, p2, q2⟩ :=
    lates_shape (q := qO kem x z) (m := n') true y (.counted (recorded (qO kem x z) n')) .spread .gather
  have r2 : .run (runOf (qO kem x z) n) ∈ L := by rw [p2] at r; exact r1 ▸ r
  obtain ⟨d3, s3⟩ := two n false (.run (runOf (qO kem x z) n)) .deal .state s2
    (Made.ok (J := ∅) h0 hc (u := .run _) r2).1
  rw [hn'] at d3 s3
  have k := nm n' s3 (by
    rw [p2]
    unfold recorded
    rw [show Member.seen { n' with seen := a2, twice := b2 } .deal = n'.seen .deal from q2 _ nofun nofun]
    rfl)
  erw [d3]
  rw [recorded_dg h0 s3, ← dgCtx_counted (k.1.zero h0)]
  exact two n' true _ _ _ s3 (Made.ok (J := ∅) h0 hc (u := .counted _) k).1
theorem catchUp_dg (b0 : In.part none ∈ L) (hl : m.last = some .reveal) :
    catchUp (gD kem x z e).plan (dgM e.1 c m) (dgX e.1 c y) = dgM e.1 c (catchUp (gO kem x z).plan m y) :=
  (catchUp_both h0 hc hm hy hid b0 hl).1
theorem mid_dg (b0 : In.part none ∈ L) :
    mid (qD kem x z e) (dgM e.1 c m) (dgX e.1 c y) = dgM e.1 c (mid (qO kem x z) m y) := by
  unfold mid
  by_cases a : m.last = some .reveal
  · rw [if_pos a, if_pos (by exact a), catchUp_dg h0 hc hm hy hid b0 a]
  · rw [if_neg a, if_neg (by exact a)]
theorem listed_dg (b0 : In.part none ∈ L) :
    (gD kem x z e).listed (dgM e.1 c m) (dgX e.1 c y) = (gO kem x z).listed m y := by
  refine if_congr Iff.rfl ?_ (congrArg (fun n => (frameOf (qD kem x z e) n).joins) (mid_dg h0 hc hm hy hid b0))
  rw [view_dg h0 hc hm hy hid]
  exact joinsIn_dg
theorem seedsIn_dg :
    seedsIn (gD kem x z e).plan (dgM e.1 c m) (view (gD kem x z e).plan (dgM e.1 c m) (dgX e.1 c y)).1 =
      seedsIn (gO kem x z).plan m (view (gO kem x z).plan m y).1 := by
  rw [view_dg h0 hc hm hy hid]
  exact seeds_dg
theorem tables_dg (b0 : In.part none ∈ L) (hl : m.last ≠ some .join) :
    (gD kem x z e).tablesOf (dgM e.1 c m) (dgX e.1 c y) = mD kem x z e (mid (qO kem x z) m y) := by
  have e1 : nameOf (qO kem x z) (mid (qO kem x z) m y) = nameOf (qO kem x z) m := by
    unfold mid
    split_ifs
    · exact catchUp_name y
    · rfl
  exact congrArg₂ (gD kem x z e).tables e1.symm ((listed_dg h0 hc hm hy hid b0).trans (if_neg hl))
/-- The parts of a replay. -/
theorem parts_dg (b0 : In.part none ∈ L) (ag : Agrees c L z e) (hl : m.last ≠ some .join) (i s) :
    parts (gD kem x z e).plan ((gD kem x z e).tablesOf (dgM e.1 c m) (dgX e.1 c y))
        (frameOf (gD kem x z e).plan (mid (gD kem x z e).plan (dgM e.1 c m) (dgX e.1 c y))) i s =
      parts (gO kem x z).plan ((gO kem x z).tablesOf m y)
        (frameOf (gO kem x z).plan (mid (gO kem x z).plan m y)) i s := by
  rw [tables_dg h0 hc hm hy hid b0 hl, mid_dg h0 hc hm hy hid b0]
  exact partsF_dg ag (run_mid hid hl)
theorem blame_dg (b0 : In.part none ∈ L) (ag : Agrees c L z e) (hl : m.last = some .reveal) :
    blame (qD kem x z e) ((gD kem x z e).tablesOf (dgM e.1 c m) (dgX e.1 c y)) (dgM e.1 c m) (dgX e.1 c y) =
      dgOut e.1 c (blame (qO kem x z) ((gO kem x z).tablesOf m y) m y) := by
  have hl' : m.last ≠ some .join := by rw [hl]; nofun
  have em : mid (qO kem x z) m y = catchUp (qO kem x z) m y := if_pos hl
  obtain ⟨d, s⟩ := catchUp_both h0 hc hm hy hid b0 hl
  have h1 : ∀ {a}, a ∈ hidden e.1 c (gO kem x z) m y 0 → a ∈ L := fun a => hid 0 a
  have k := neat_mid hc hid b0 hl' (em ▸ s) rfl
  have hr : Replays kem x c z e L (mid (qO kem x z) m y) (seedsIn (qO kem x z) m (view (qO kem x z) m y).1) :=
    ⟨h0, hc, ag, em ▸ s, run_mid hid hl', fun i hi s t l hl' =>
      h1 (mem_union_right _ (mem_biUnion.2 ⟨i, hi, mem_biUnion.2 ⟨l, hl', mem_insert_of_mem
        (Option.mem_toFinset.2 (Option.mem_map_of_mem _ t))⟩⟩)),
      fun i hi l hl' => h1 (mem_union_right _ (mem_biUnion.2 ⟨i, hi, mem_biUnion.2 ⟨l, hl', mem_insert_self _ _⟩⟩)),
      fun i hi u t => hid 1 (mem_biUnion.2 ⟨i, hi, mem_union_left _
        (Option.mem_toFinset.2 (Option.mem_map_of_mem _ t))⟩), k.1, k.2,
      hid 3 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))⟩
  have e2 : {i ∈ active (qD kem x z e) (dgM e.1 c m) |
      ∃ a ∈ (view (qD kem x z e) (dgM e.1 c m) (dgX e.1 c y)).1 .reveal i,
      ∃ b ∈ (view (qD kem x z e) (dgM e.1 c m) (dgX e.1 c y)).2 .reveal i, a.1 ≠ b} = {i ∈ active (qO kem x z) m |
      ∃ a ∈ (view (qO kem x z) m y).1 .reveal i, ∃ b ∈ (view (qO kem x z) m y).2 .reveal i, a.1 ≠ b} :=
    filter_iff fun i _ => twice_dg hy (u := .name _) (u' := .name _) rfl rfl
  unfold blame
  dsimp only
  rw [tables_dg h0 hc hm hy hid b0 hl', seedsIn_dg h0 hc hm hy hid, d, ← em]
  erw [e2, hr.replay]
  exact ite_out Iff.rfl (fun _ => rfl) fun _ => rfl
theorem round_dg (b0 : In.part none ∈ L) (ag : Agrees c L z e) (hj : j ∈ w.base.committee) {o}
    (ho : round (gO kem x z).plan ((gO kem x z).tablesOf m y) ((gO kem x z).env j) m y = o)
    (hp : ∀ m' u, o = some (m', some u) → ∀ i ∈ w.base.committee, .part (u.2.2.1 i) ∈ L) :
    round (gD kem x z e).plan ((gD kem x z e).tablesOf (dgM e.1 c m) (dgX e.1 c y)) ((gD kem x z e).env j)
      (dgM e.1 c m) (dgX e.1 c y) = dgOut e.1 c o := by
  subst ho
  have h1 : ∀ {a}, a ∈ hidden e.1 c (gO kem x z) m y 0 → a ∈ L := fun a => hid 0 a
  have hs : Sees kem x c z e L j m (view (qO kem x z) m y).1 := ⟨h0, hc, ag, hj, hm.held, read_view hy hid,
    h1 (by simp [hidden]), hid 2 (mem_insert_self _ _), hid 3 (mem_insert_of_mem (mem_insert_self _ _))⟩
  have hb := blame_dg h0 hc hm hy hid b0 ag
  have ht := tables_dg h0 hc hm hy hid b0
  have hj0 := listed_dg h0 hc hm hy hid b0
  unfold round at hp ⊢
  rw [show (dgM e.1 c m).last = m.last from rfl]
  cases hl : m.last with
  | none => exact ite_out Iff.rfl (fun _ => post_dg hs.tidy _ (.join _) _ _) fun _ => rfl
  | some s =>
    rw [hl] at hp
    dsimp only at hp ⊢
    rw [view_dg h0 hc hm hy hid, context_dg h0 hm, note_dg hy (back_context h0 hc hm hid s) hm.seen,
      ← apply_ite (dgM e.1 c)]
    obtain ⟨a, b, n, n'⟩ : ∃ a b, (if s.noted then note (qO kem x z) m y (context (qO kem x z) m s) s else m) =
        { m with seen := a, twice := b } ∧ (s = .reveal → { m with seen := a, twice := b } = m) := by
      split_ifs with t
      · exact ⟨_, _, rfl, fun a => by subst a; cases t⟩
      · exact ⟨_, _, rfl, fun _ => rfl⟩
    rw [n] at hp ⊢
    generalize hv : (view (qO kem x z) m y).1 = v at *
    have hn : Sees kem x c z e L j { m with seen := a, twice := b } v :=
      ⟨h0, hc, ag, hj, hs.held, hs.heard, hs.run, hs.counted, hs.go⟩
    refine ite_out (and_congr Iff.rfl (and_congr Iff.rfl (hn.lacking s))) (fun _ => hn.follow) fun c1 => ?_
    rw [if_neg (by exact c1)] at hp
    by_cases hj' : s = .join
    · subst hj'
      have e1 : (gO kem x z).listed m y = joinsIn (qO kem x z) m v := (if_pos hl).trans (by rw [hv])
      have e2 := joinsIn_dg (kem := kem) (x := x) (z := z) (e := e) (c := c) (m := m) (v := v)
      have e3 : (gD kem x z e).tablesOf (dgM e.1 c m) (dgX e.1 c y) = tD kem x z e (frameOf (qO kem x z)
          { m with joins := some (joinsIn (qO kem x z) m v) }) := congrArg ((gD kem x z e).tables _) (hj0.trans e1)
      have hr : .run (nameOf (qO kem x z) m, joinsIn (qO kem x z) m v) ∈ L := e1 ▸ h1 (by simp [hidden])
      rw [e3]
      refine ite_out (iff_of_eq (congrArg (fun J => ∃ i ∈ active (qO kem x z) m, J i = none) e2))
        (fun _ => void_dg hn.tidy) fun d1 => ?_
      refine ite_out ?_ (fun _ => rfl) fun d2 => ?_
      · exact iff_of_eq (congrArg (fun J : F → Option EK => J j ≠ some (myKey (qO kem x z) (mO kem x z m)
          ((gO kem x z).env j) m)) e2)
      have hp := hp _ _ ((if_neg d1).trans (if_neg d2))
      have e4 := dealing_dg (kem := kem) (x := x) (fr := frameOf (qO kem x z)
        { m with joins := some (joinsIn (qO kem x z) m v) }) ag hr hc sdiff_subset hp
      have e5 := partsF_dg (kem := kem) (x := x) (fr := frameOf (qO kem x z)
        { m with joins := some (joinsIn (qO kem x z) m v) }) (i := j) (s := x.1 (nameOf (qO kem x z) m) j) ag hr
      refine Eq.trans (congrArg (fun J => post (qD kem x z e) { dgM e.1 c { m with seen := a, twice := b } with
          joins := some J } .deal (.deal (dealing (qD kem x z e) _ ⟨_, _, J⟩ j _))
          (parts (qD kem x z e) _ ⟨_, _, J⟩ j _)) e2)
        (Eq.trans (congrArg₂ (fun d ps => post (qD kem x z e) _ .deal (.deal d) ps) e4 e5)
          (post_dg (m := { m with seen := a, twice := b, joins := some (joinsIn (qO kem x z) m v) })
            hs.tidy _ (.deal _) _ _))
    by_cases hr' : s = .reveal
    · subst hr'
      rw [n' rfl]
      exact hb hl
    rw [ht (by rw [hl]; exact fun t => hj' (Option.some.inj t)),
      show mid (qO kem x z) m y = m from if_neg (by rw [hl]; exact fun t => hr' (Option.some.inj t))]
    cases s
    case join => exact absurd rfl hj'
    case reveal => exact absurd rfl hr'
    case deal => exact hn.state
    case state => exact hn.spread
    case spread => exact hn.gather
    case gather => exact hn.decide
    case decide => exact hn.follow
    case digits => exact hn.spreadKeys
    case spreadKeys => exact hn.gatherKeys
    case gatherKeys => exact hn.show
    case «show» => rfl
end Seed.Phase.Real
