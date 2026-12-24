import Refine.FrazilRobust.Proof.Safe.Plans.Batch
/-! # The plan of a batch -/
noncomputable section
namespace Refine.RobustPlans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region Line)
open Refine.SeedEngine.Batch.Build (word vec snoc most card)
open Refine.SeedEngineFirm (span)
open Refine.SeedEngineFirm.Builder (Built May Call)
open frazil.batch (Builder Lift Kits)
open frazil_robust.batch (Layout)
open Refine.FrazilRobust (inSlotOf crew setOf IsSource Robust liftsOf)
open Refine.FrazilRobust.Proof (BatchPlan OnPlan InBy Sprung AllReplies)
open Refine.SeedEngine.Batch.Proof (listed_length)
variable {α β : Type} {g : frazil.key.Group} {t : seed_engine.keys.Terms} {s : frazil_robust.items.Source} {c : Program} {G : Plan}

theorem mapM_ok (l : List α) {f : α → Result β} {φ : α → β} (h : ∀ a, f a = ok (φ a)) : l.mapM f = ok (l.map φ) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, h, ih, bind_tc_ok, bind_tc_ok]; rfl
theorem mapM_some {l : List α} {f : α → Option β} {R : α → β → Prop} (h : ∀ a ∈ l, ∃ b, f a = some b ∧ R a b) : ∃ u, l.mapM f = some u ∧ List.Forall₂ R l u := by
  induction l with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons a l ih =>
    obtain ⟨b, e, r⟩ := h a (by simp)
    obtain ⟨u, e', r'⟩ := ih fun x m => h x (by simp [m])
    exact ⟨b :: u, by simp [e, e'], .cons r r'⟩
theorem Replies.all (h : Replies G) : AllReplies G := fun u hu =>
  let ⟨_, m, e⟩ := h u hu; let ⟨p, a, b⟩ := bang_of m; ⟨p, a, (congrArg (fun s : Step => s.public.map (·.val)) b).trans e⟩
theorem grows_of_keeps (K : Build.Keeps c G) : Grows c.plan G :=
  ⟨fun w h => let ⟨a, b⟩ := prefix_get K.lists.1 h; ⟨a, by rw [show node G w = node c.plan w from b]⟩, K.lists.2.1, K.lists.2.2.1,
    fun r h => ⟨h.trans_le K.regions.1, (K.regions.2 r h).1⟩⟩
theorem sprung_of (K : Build.Keeps c G) {w} (h : Sourced c.plan w) : Sprung G w :=
  let ⟨_, r, a, b, _, d⟩ := (grows_of_keeps K).sourced h; ⟨K.fixed.2.2 ▸ h.1, r, a, b, d⟩
theorem onPlan_of {k r l} (h : Lft G k r l) : OnPlan G k l :=
  ⟨h.2.1.imp fun _ q => ⟨q.1, fun u m => (q.2 u m).1⟩, fun u m => (h.2.2 u m).1⟩
/-- A wire that a place gives has its reply. -/
theorem reply_of (F : SeedEngineFirm.FirmOk G) (run : G.run = false) (also : ∀ s ∈ G.steps.val, s.also.val = []) {w : Wire} {k}
    (h : IsWire G w.val .Bit k ∧ (node G w.val).op = .Shown) : ∃ u, (G.steps.val.find? (·.out = some w)).bind (·.public) = some u ∧ IsShown G u.val .Bit k := by
  have B := F.mode
  rw [if_neg (by simp [run])] at B
  obtain ⟨x, m, q, -⟩ := B.flow.shown _ h.1.1 h.2
  obtain ⟨o, e, v⟩ := Option.map_eq_some_iff.1 (q.resolve_right (by simp [also x m]))
  obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun s : Step => s.out = some w)).2 ⟨x, m, decide_eq_true (e.trans (congrArg some (UScalar.eq_of_val_eq v)))⟩)
  have out : y.out = some w := by simpa using List.find?_some ey
  obtain ⟨p, hp, rfl⟩ := bang_of (List.mem_of_find?_eq_some ey)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, a, b, -, -, -, d⟩ := F.steps p hp
  change (step G p).out = _ at out
  have a := a w out
  obtain ⟨u, hu⟩ : ∃ u, (step G p).public = some u := by
    split at d <;> simp_all
  exact ⟨u, by rw [ey]; exact hu, h.1.2.1 ▸ h.1.2.2 ▸ a.2.1.symm ▸ a.2.2.symm ▸ (b u hu).1⟩
/-- The preparers of a source sit on these terms. -/
theorem seats (hp : Robust g.profile) (ht : Valid t) (hs : Frazil.Serves t g.profile) (h : IsSource g s) :
    Seats t s.birth.preparers ∧ 0 < s.slots.val ∧ s.slots.val ≤ t.slots.val ∧ t.slots.val < 12 ∧ s.slots.val + 2 * t.f.val = card s.birth.preparers := by
  obtain ⟨a, b, d, -⟩ := hp.sizes
  obtain ⟨x, y⟩ := h.crew
  have z := h.made.2
  have e : FrazilRobust.card (crew s) = card s.birth.preparers := listed_length _
  have le : card s.birth.preparers ≤ g.profile.n.val := (Finset.card_le_card (t := Finset.range g.profile.n.val) fun j m => Finset.mem_range.2 (by
    by_contra q
    have := Nat.testBit_lt_two_pow (x.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 q)))
    simp [members, crew] at m this; simp [m.2] at this)).trans (by simp)
  have := ht.2.2.1
  rw [e] at y z
  rw [← hs.1, ← hs.2.1, ← hs.2.2] at *
  exact ⟨⟨ht, a, d, x, by omega⟩, by omega, by omega, by omega, by omega⟩

theorem laid_out (E : Engine) (N : SeedEngineFirm.Named) (W : Words64) (hp : Robust g.profile) (ht : Valid t) (hs : Frazil.Serves t g.profile)
    (h : IsSource g s) : ∃ L G, FrazilRobust.laidOut g.profile t s = ok (.Ok (L, G)) ∧ BatchPlan t s L G := by
  obtain ⟨κ, hk, -⟩ := spec_imp_exists (Frazil.Tables.Proof.laws_holds g.profile.row)
  obtain ⟨S, k0, k1, k2, k3⟩ := seats hp ht hs h
  obtain ⟨o1, o2, -, o3⟩ := h.body.1
  obtain ⟨c₀, c, e0, e1, st, B, tm, pre, b1, b2⟩ := start_ok E W S
  have all : Frazil.Script.set (crew s) = s.birth.preparers := set_self _
  unfold FrazilRobust.laidOut
  rw [all, e0, bind_tc_ok, e1, bind_tc_ok]
  generalize hV : (if 1 < s.slots.val then crew s else setOf ((Frazil.rising (crew s)).take (g.profile.f.val + 1))) = V
  have sd : Sends c (Build.set V) False := by
    rw [← hV]
    split
    · rw [show Build.set (crew s) = _ from all]; exact st.sends _
    · have := S.1.1; have := S.2.2.2.2
      obtain ⟨a, b, d⟩ := first_set (U := s.birth.preparers) (k := g.profile.f.val + 1) (by rw [← hs.2.1]; omega)
        fun i => (or_bit _ 0 i).trans (by simp; rfl)
      exact ⟨a, pre ▸ b, by erw [Build.Panel, d, tm, hs.2.1]; simp⟩
  obtain ⟨⟨x, d⟩, ex, s1, g1, r1, l1⟩ := spec_imp_exists (slots_go E W hk (by simp [Frazil.Fixed, hp.kind]) ⟨o1, o2⟩ (List.range s.slots.val)
    (b := ⟨c, s.birth.preparers, false, Frazil.Script.vec []⟩) (fun k m => by have := List.mem_range.1 m; exact ⟨this, by rw [tm]; omega⟩) ⟨st, rfl, Frazil.Batch.vector_of nil_val⟩ sd
    (inSlot_sum (by omega) (by omega)) (inSlot_sum (by omega) (by omega)) rfl (by simp; omega))
  rw [List.length_range] at s1 g1
  rw [List.range_eq_range'] at r1
  obtain ⟨⟨n1, n0⟩, n2⟩ := flat_at (g := (·.1)) _ 0 (r1.imp fun _ _ q => q.1)
  obtain ⟨⟨m1, m0⟩, m2⟩ := flat_at (g := (·.2)) _ 0 (r1.imp fun _ _ q => q.2)
  have zip {γ : Type} {l : List γ} {y} (m : y ∈ l) : ∃ i, (y, i) ∈ l.zipIdx :=
    let ⟨i, hi, e⟩ := List.getElem_of_mem m; ⟨i, List.mem_zipIdx_iff_getElem?.2 (by simp [hi, e])⟩
  have ld := g1.loads
  dsimp only at ld s1
  obtain ⟨G, hG, En⟩ := finish_ok s1.1 (g1.same.2 ▸ B.same g1.same.1) (by omega) (l1 ⟨0, by simpa using k0, by omega⟩) (by
    by_cases z : 0 < s.order.attempts.val
    · obtain ⟨y, m⟩ := List.exists_mem_of_ne_nil _ (n0 k0 z)
      obtain ⟨i, m⟩ := zip m
      obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (n2 _ m).1
      obtain ⟨_, -, ⟨j, q, -⟩, -⟩ := (n2 _ m).2 0 (by omega) l hl
      exact ⟨_, bang_mem q.1, j, q.2.1⟩
    · obtain ⟨y, m⟩ := List.exists_mem_of_ne_nil _ (m0 k0 (by omega))
      obtain ⟨i, m⟩ := zip m
      exact ⟨_, bang_mem (m2 _ m).covered.1.1, _, (m2 _ m).covered.1.2.1⟩) (by omega)
  obtain ⟨j, hj, built⟩ := s1.1.built
  obtain ⟨F, run, -, K, -⟩ := E.closes _ j built (by omega) G hG
  have Gr := grows_of_keeps K
  obtain ⟨ns, a1, a2, a3⟩ := En.nodes
  obtain ⟨ss, d1, d2, d3⟩ := En.steps
  obtain ⟨u, eu, ru⟩ := mapM_some (l := (x.flatMap (·.2)).map fun l => l.verdicts.val.map fun w => (G.steps.val.find? (·.out = some w)).bind (·.public))
    (f := fun l : List (Option Public) => l.mapM id) (R := fun l v => List.Forall₂ (fun a b => a = some b) l v) fun l m => by
      obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
      obtain ⟨i, m⟩ := zip m'
      refine mapM_some fun a ha => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
      obtain ⟨v, q, -⟩ := reply_of F run (d1 ▸ List.forall_mem_append.2 ⟨fun s m => (s1.1.steps s m).1.kind.2, fun s m => (d3 s m).2.2.1⟩)
        ((Gr.kit (m2 (y, i) m)).verdicts w hw)
      exact ⟨v, q, q⟩
  refine ⟨⟨Frazil.Script.vec (x.flatMap (·.1)), Frazil.Script.vec (x.flatMap (·.2)), Frazil.Script.vec (u.map Frazil.Script.vec)⟩, G, by
    dsimp only
    rw [ex, bind_tc_ok, E.finishes W _ j built (by omega), hG, bind_tc_ok]
    dsimp only [Option.elim]
    rw [mapM_ok _ fun l : Kits => mapM_ok _ ((N W).2.1 G), bind_tc_ok, eu]
    rfl, ?_⟩
  have v1 : (Frazil.Script.vec (x.flatMap (·.1))).val = _ := vec_val (by omega)
  have v2 : (Frazil.Script.vec (x.flatMap (·.2))).val = _ := vec_val (by omega)
  have ul : u.length = (x.flatMap (·.2)).length := by rw [← ru.length_eq, List.length_map]
  have v3 : (Frazil.Script.vec (u.map Frazil.Script.vec)).val = _ := vec_val (by rw [List.length_map]; omega)
  have lf (k) (hk : k < (x.flatMap (·.1)).length) (a) (ha : a < 2) (l) (hl : l ∈ (x.flatMap (·.1))[k]?.elim [] fun x => (x.val[a]!).val) :
      ∃ r, Lft d.program.plan (Frazil.places a * inSlotOf s.order.attempts.val s.slots.val k) r l :=
    (n2 (_, k) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk))).2 a ha l (by rwa [List.getElem?_eq_getElem hk] at hl)
  have sz := s1.1.sizes
  refine ⟨⟨F, run, K.fixed.1.trans ((terms_eq g1.same.1).trans tm), (congrArg (·.preparers) K.fixed.2.1).trans
      ((congrArg (·.plan.parties.preparers) g1.same.1).trans pre), En.rest.2.2.1⟩, a1 ▸ List.forall_mem_append.2 ⟨fun y m => (s1.1.nodes y m).ring.imp_right
      fun ⟨j, q, _⟩ => .inr (.inl ⟨j, q⟩), fun y m => .inr ((a3 y m).1.imp_right .inr)⟩, ⟨?_, ?_⟩, En.rest.1.all,
    by simp only [liftsOf, v1]; exact fun k hk a ha l hl => let ⟨_, q⟩ := lf k hk a ha l hl; onPlan_of (Gr.lft q), ?_, ⟨En.rest.2.1, En.rest.2.2.2⟩,
    by simp only [liftsOf, v1]; exact fun k hk a ha l hl => let ⟨_, q⟩ := lf k hk a ha l hl; sprung_of K q.1, ?_, ?_⟩
  · have p : (d.program.plan.nodes.val.map (·.count.val)).sum ≤ _ := (List.sum_le_sum fun _ _ => Nat.le_succ _).trans sz.1
    have q : (ns.map (·.count.val)).sum ≤ _ := List.sum_le_card_nsmul _ 14 (List.forall_mem_map.2 fun y m => (a3 y m).2)
    rw [a1, List.map_append, List.sum_append]
    simp only [List.length_map, smul_eq_mul] at q; omega
  · have cut (y : Step) (hy : ∀ k, y.kind ≠ .Cut k) : Batch.size y = ringBytes y.ring y.count.val := by
      unfold Batch.size; split
      exacts [absurd ‹_› (hy _), rfl]
    have p : (d.program.plan.steps.val.map Batch.size).sum ≤ bitsOf d.program.plan.steps.val + 4 * wideOf d.program.plan.steps.val := by
      simp only [bitsOf, wideOf, ← List.sum_map_mul_left, ← List.sum_map_add]
      refine List.sum_le_sum fun y m => ?_
      have o := (s1.1.steps y m).1
      rw [cut y (by rcases o.kind.1 with e | e | ⟨_, e⟩ <;> simp [e])]
      rcases o.ring with e | ⟨j, e, l, -⟩ <;> simp only [e, ringBytes, if_true, reduceCtorEq, if_false]
      · omega
      · have := Nat.mul_le_mul_left y.count.val l; omega
    have q : (ss.map Batch.size).sum ≤ _ := List.sum_le_card_nsmul _ 9856 (List.forall_mem_map.2 fun y m => by
      obtain ⟨e, l, -, z⟩ := d3 y m
      rw [cut y z]
      rcases e with e | e <;> simp [e, ringBytes] <;> omega)
    rw [d1, List.map_append, List.sum_append]
    simp only [List.length_map, smul_eq_mul] at q; omega
  · rw [v2, v3]
    rintro ⟨l, i⟩ m
    have q := Gr.kit (m2 _ m)
    refine ⟨⟨q.covered.1, q.covered.2.1⟩, q.covered.2.2, fun a ha => onPlan_of (q.lifts.2 a ha), fun v hv => ?_⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 (show _[i]? = some l from List.mem_zipIdx_iff_getElem?.1 m)
    have f := (List.forall₂_iff_get.1 ru).2 i (by simpa using hi) (by omega)
    simp only [List.get_eq_getElem, List.getElem_map] at f
    have fl := f.length_eq
    rw [getElem!_pos _ i (by simp; omega), List.getElem_map, Frazil.Batch.toVec_le (by rw [← fl, List.length_map]; exact alloc.vec.Vec.property _)] at hv
    obtain ⟨_, y, z⟩ := mem_right f hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 y
    obtain ⟨v', y, z'⟩ := reply_of F run (d1 ▸ List.forall_mem_append.2 ⟨fun s m => (s1.1.steps s m).1.kind.2, fun s m => (d3 s m).2.2.1⟩) (q.verdicts w hw)
    cases y.symm.trans z; exact z'
  · rw [v2]
    intro l m a ha
    obtain ⟨i, m⟩ := zip m
    have q := Gr.kit (m2 _ m)
    obtain ⟨-, ⟨_, -, y⟩, z⟩ := q.lifts.2 a ha
    exact ⟨sprung_of K ((m2 _ m).lifts.2 a ha).1, List.forall_mem_append.2 ⟨fun v hv => (y v (Option.mem_toList.1 hv)).2.trans q.lifts.1,
      fun v hv => (z v (Option.mem_toList.1 hv)).2⟩⟩
  · rw [v2]
    exact fun l m w hw => let q := (Gr.kit (m2 _ m)).verdicts w hw; ⟨q.1, q.2, K.fixed.2.2 ▸ ((m2 _ m).verdicts w hw).1.1⟩

end Refine.RobustPlans
