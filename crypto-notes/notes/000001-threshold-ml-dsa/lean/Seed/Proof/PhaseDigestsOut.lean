import Seed.Proof.PhaseDigestsTame
/-! # Outside Collide, a round on digests reads what the translation's round reads -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  {kem : Kem Sd Cn EK DK Ct K} {c : Code w.toCore Hs} {h : In w.toCore Hs → Hs} {L : Finset (In w.toCore Hs)} {J : Finset Hs} {j : F}
  {ω : Om Sd Cn Hs w} {u : DCall w.toCore Hs} {a : St Hs w} {y : Inbox F (τ w.toCore Hs)} {σ' : Scene F (τ w.toCore Hs)}

variable (c) in
structure Match (h : In w.toCore Hs → Hs) (σ' : Scene F (τ w.toCore Hs)) (σ : Scene F w.τ) : Prop where
  corrupt : σ'.corrupt = σ.corrupt
  wiped : σ'.wiped = σ.wiped
  exposed : σ'.exposed = σ.exposed
  mem : ∀ j, σ'.mem j = dgM h c (σ.mem j)
  log : σ'.log = σ.log.map fun a => (a.1, dgCtx h c a.2.1, dgB h c a.2.2)
  board : ∀ n s, σ'.board n s = (σ.board n s).map fun b i => (b i).map (dgB h c)
  late : σ'.late = σ.late
  jammed : σ'.jammed = σ.jammed
  fixed : σ'.fixed = σ.fixed
  secret : σ'.secret = σ.secret
  final : ∀ n, σ'.final n = (σ.final n).map (dgX h c)

variable (kem c ω a L J u) in
/-- All that one call asks: ω holds the oracles of the game on digests, and L and J all inputs and named digests. -/
structure At : Prop where
  zero : (0 : F) ∉ w.base.committee
  tame : TameAt kem c ω a
  clear : Clear ω.2.1 L J
  subL : grown kem c ω a u ⊆ L
  subJ : barred ω a u ⊆ J
  hid : ∀ n, unseen kem c ω a n u ⊆ L
  agrees : Agrees c L ω.1.2 ω.2
abbrev gR (kem : Kem Sd Cn EK DK Ct K) (ω : Om Sd Cn Hs w) : Host F (τ w.toCore Hs) := gD kem ω.1.1 ω.1.2 ω.2

theorem upB_step (b : Body F (τ w.toCore Hs)) : (upB h c L b).step = b.step := by cases b <;> rfl
theorem alike_under {τ : Types} {q : Plan F τ} {e : Env F τ} {y y' : Inbox F τ}
    (h1 : ∀ s, s ≠ .deal → s ≠ .spread → y'.1 s = y.1 s)
    (hd : ∀ i, y'.1 .deal i = y.1 .deal i ∨ ∃ v d p p' u, y.1 .deal i = some (v, .deal d, p, u) ∧
      y'.1 .deal i = some (v, .deal d, p', u) ∧ q.part p ≠ d.1 e.me ∧ q.part p' ≠ d.1 e.me)
    (hs : ∀ i, y'.1 .spread i = y.1 .spread i ∨ ∃ v d p u u', y.1 .spread i = some (v, .spread d, p, u) ∧
      y'.1 .spread i = some (v, .spread d, p, u') ∧ q.slice u ≠ d e.me ∧ q.slice u' ≠ d e.me) (n : Member F τ) :
    Alike q e (view q n y).1 (view q n y').1 :=
  ⟨fun s a b => by simp only [view, under, h1 s a b],
    fun i => (hd i).elim (fun t => .inl (by simp only [view, under, t]))
      fun ⟨v, d, p, p', r, t, t', a⟩ => if b : v = context q n .deal then
        .inr ⟨d, p, p', r, under_some.2 (b ▸ t), under_some.2 (b ▸ t'), a⟩
        else .inl (by simp [view, under, t, t', Option.filter_some, b]),
    fun i => (hs i).elim (fun t => .inl (by simp only [view, under, t]))
      fun ⟨v, d, p, r, r', t, t', a⟩ => if b : v = context q n .spread then
        .inr ⟨d, p, r, r', under_some.2 (b ▸ t), under_some.2 (b ▸ t'), a⟩
        else .inl (by simp [view, under, t, t', Option.filter_some, b])⟩

section Any
variable (t : At kem c L J ω u a)
include t
theorem At.le : a.2.1 ⊆ L := le_grown.trans t.subL
theorem At.closed : Closed ω.2.1 a.2.1 (barred ω a u) := t.tame.closed.more subset_union_left
theorem At.lite : Lite ω.2.1 c (gOf kem ω).plan L J a.1 :=
  t.tame.toLite.mono t.clear t.le (subset_union_left.trans t.subJ) t.tame.closed
theorem At.base : In.part none ∈ L := t.le t.tame.base.1
variable (mt : Match c ω.2.1 σ' a.1)
include mt
theorem At.log {i v b} (hb : Parses ω.2.1 b) :
    (i, v, b) ∈ σ'.log ↔ (i, upCtx ω.2.1 c L v, upB ω.2.1 c L b) ∈ a.1.log := by
  rw [mt.log, List.mem_map]
  refine ⟨fun ⟨r, r1, r2⟩ => ?_, fun r => ⟨_, r, by simp only [dg_upCtx t.zero, dg_upB t.zero hb]⟩⟩
  cases r2
  rw [(t.lite.log r r1).2.1.1, (t.lite.log r r1).2.2.1]
  exact r1
theorem At.counts {v s i b} : (gR kem ω).Counts σ' v s i b ↔
    Parses ω.2.1 b ∧ (gOf kem ω).Counts a.1 (upCtx ω.2.1 c L v) s i (upB ω.2.1 c L b) := by
  unfold Host.Counts
  rw [upB_step, mt.exposed]
  exact ⟨fun ⟨r1, r2, r3⟩ => ⟨r2, r1, trivial, r3.imp_right (t.log mt r2).1⟩,
    fun ⟨r2, r1, _, r3⟩ => ⟨r1, r2, r3.imp_right (t.log mt r2).2⟩⟩
theorem At.read {n i} : (gR kem ω).Read σ' n i ↔ (gOf kem ω).Read a.1 n i :=
  or_congr (by rw [mt.exposed]) (t.log mt trivial)
theorem At.signed {i r} : Host.Signed σ' i r ↔ Host.Signed a.1 i r :=
  or_congr (by rw [mt.corrupt]) (t.log mt trivial)
omit mt in
theorem At.same {m : Member F w.τ} (hm : Holds ω.2.1 c (gOf kem ω).plan L J m) (hv : m.values.isSome) {i : F}
    (e : (a.1.mem i).values.isSome) : countedOf (gR kem ω).plan (dgM ω.2.1 c (a.1.mem i)) =
      countedOf (gR kem ω).plan (dgM ω.2.1 c m) ↔ countedOf (gOf kem ω).plan (a.1.mem i) = countedOf (gOf kem ω).plan m := by
  have hi := (t.lite.mem i).neat e
  rw [countedOf_dg t.zero (t.lite.mem i).keeps, countedOf_dg t.zero hm.keeps]
  exact ⟨fun r => Option.some.inj ((up_counted t.zero t.clear.1 hi.1 hi.2).symm.trans
    (r ▸ up_counted t.zero t.clear.1 (hm.neat hv).1 (hm.neat hv).2)), fun r => by rw [r]⟩
theorem At.through {m : Member F w.τ} (hm : Holds ω.2.1 c (gOf kem ω).plan L J m) (hv : m.values.isSome) :
    (gR kem ω).Through σ' (dgM ω.2.1 c m) = (gOf kem ω).Through a.1 m := by
  funext W
  refine propext (and_congr_right fun _ => forall_congr' fun i => ?_)
  rw [mt.mem]
  exact forall₂_congr fun v e => imp_congr_left (t.same hm hv (Option.isSome_of_mem e))
theorem At.family {m : Member F w.τ} (hm : Holds ω.2.1 c (gOf kem ω).plan L J m) (hv : m.values.isSome) :
    (gR kem ω).family σ' (dgM ω.2.1 c m) = (gOf kem ω).family a.1 m := by
  unfold Host.family
  simp only [mt.mem]
  refine congrArg₂ (Seed.through (F := F) (M := V → F)) ?_ rfl
  ext i
  simp only [mem_filter]
  exact and_congr_right fun _ => and_congr_right fun e => t.same hm hv e
end Any

variable (t : At kem c L J ω (.act (.round j y)) a) (mt : Match c ω.2.1 σ' a.1)
include t mt
theorem At.counts' {v s i b} (hk : i ∈ w.base.committee → ∀ δ ∈ namesC v ∪ names b,
    Known ω.2.1 a.2.1 (barred ω a (.act (.round j y))) δ) : (gR kem ω).Counts σ' v s i b ↔
      Parses ω.2.1 b ∧ (gOf kem ω).Counts a.1 (upCtx ω.2.1 c a.2.1 v) s i (upB ω.2.1 c a.2.1 b) := by
  rw [t.counts mt]
  refine and_congr_right fun hb => ?_
  by_cases hi : i ∈ w.base.committee
  · rw [upCtx_stable t.clear t.le t.subJ t.closed fun δ r => hk hi δ (mem_union_left _ r),
      upB_stable t.clear t.le t.subJ t.closed hb fun δ r => hk hi δ (mem_union_right _ r)]
  · exact iff_of_false (_root_.mt (counts_mem t.tame) hi) (_root_.mt (counts_mem t.tame) hi)
theorem At.first (s i) : (((gR kem ω).filtered σ' y).1 s i = none ∧ (inbox kem c ω a j y).1 s i = none) ∨
    ∃ b, y.1 s i = some b ∧ i ∈ w.base.committee ∧ Parses ω.2.1 b.2.1 ∧ b.2.1.step = s ∧
      ((gR kem ω).filtered σ' y).1 s i = some b ∧
      (inbox kem c ω a j y).1 s i = some (upCtx ω.2.1 c a.2.1 b.1, upGot ω.2.1 c a.2.1 j b.2) := by
  simp only [inbox, Host.filtered, upX]
  cases e : y.1 s i with
  | none => exact .inl ⟨rfl, rfl⟩
  | some b =>
    have k := t.counts' mt (s := s) fun hi => named_first hi e
    by_cases r : (gR kem ω).Counts σ' b.1 s i b.2.1
    · have r' := k.1 r
      exact .inr ⟨b, rfl, counts_mem t.tame r'.2, r'.1, r.1, by simp [Option.filter_some, r],
        by simp [Option.filter_some, r'.1, upGot_fst, r'.2, Prod.map]⟩
    · refine .inl ⟨by simp [Option.filter_some, r], ?_⟩
      by_cases r1 : Parses ω.2.1 b.2.1
      · simp [Option.filter_some, r1, upGot_fst, _root_.mt (fun r2 => k.2 ⟨r1, r2⟩) r]
      · simp [Option.filter_some, r1]
theorem At.second : ((gR kem ω).filtered σ' y).2 = (dgX ω.2.1 c (inbox kem c ω a j y)).2 := by
  funext s i
  simp only [inbox, Host.filtered, upX, dgX]
  cases e : y.2 s i with
  | none => simp only [Option.filter_none, Option.map_none]
  | some b =>
    have k := t.counts' mt (s := s) fun hi => named_second hi e
    by_cases r : (gR kem ω).Counts σ' b.1 s i b.2
    · have r' := k.1 r
      simp [Option.filter_some, r, r'.1, r'.2, Prod.map, dg_upCtx t.zero, dg_upB t.zero r'.1]
    · by_cases r1 : Parses ω.2.1 b.2
      · simp [Option.filter_some, r, r1, _root_.mt (fun r2 => k.2 ⟨r1, r2⟩) r]
      · simp [Option.filter_some, r, r1]
omit mt in
theorem At.heard (hj : j ∈ w.base.committee) : Heard ω.2.1 c L j (inbox kem c ω a j y) := by
  refine ⟨fun s i b e => ?_, fun s i b e => ?_⟩
  · obtain ⟨-, k1, k2, -⟩ := inbox_ok t.zero t.tame e
    obtain ⟨k3, ⟨v, b', p, r⟩, -, -, rfl⟩ := inbox_first e
    refine ⟨k3.1, (k1.mono t.clear t.le t.subJ t.closed).1, (k2.mono t.clear t.le t.subJ t.closed).1,
      fun d e1 e2 => ?_, fun d e1 e2 => ?_⟩ <;> cases b' <;> cases e1
    all_goals
      exact (upList_free hj).trans (if_neg fun r => by cases (if_pos r).symm.trans e2)
  · obtain ⟨e1, k⟩ := Option.filter_eq_some_iff.1 e
    obtain ⟨b', e2, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨e3, k'⟩ := Option.filter_eq_some_iff.1 e2
    have n := named_second (ω := ω) (a := a) (j := j) (counts_mem t.tame (of_decide_eq_true k)) e3
    exact ⟨((okC_up t.zero fun δ r => n δ (mem_union_left _ r)).mono t.clear t.le t.subJ t.closed).1,
      ((ok_up t.zero (of_decide_eq_true k') fun δ r => n δ (mem_union_right _ r)).mono t.clear t.le t.subJ t.closed).1⟩
omit mt in
theorem At.hidden (n : ℕ) : hidden ω.2.1 c (gO kem ω.1.1 ω.1.2) (a.1.mem j) (inbox kem c ω a j y) n ⊆ L :=
  subset_union_left.trans (t.hid n)
/-- The two deliveries differ only where a label took the place of a part or slice. -/
theorem At.attach (hj : j ∈ w.base.committee) :
    let y' := (gR kem ω).filtered σ' y; let y := dgX ω.2.1 c (inbox kem c ω a j y)
    (∀ s, s ≠ .deal → s ≠ .spread → y'.1 s = y.1 s) ∧
    (∀ i, y'.1 .deal i = y.1 .deal i ∨ ∃ v d p p' u, y.1 .deal i = some (v, .deal d, p, u) ∧
      y'.1 .deal i = some (v, .deal d, p', u) ∧ ω.2.1 (.part p) ≠ d.1 j ∧ ω.2.1 (.part p') ≠ d.1 j) ∧
    ∀ i, y'.1 .spread i = y.1 .spread i ∨ ∃ v d p u u', y.1 .spread i = some (v, .spread d, p, u) ∧
      y'.1 .spread i = some (v, .spread d, p, u') ∧ ω.2.1 (.slice u) ≠ d j ∧ ω.2.1 (.slice u') ≠ d j := by
  have key : ∀ s i, (((gR kem ω).filtered σ' y).1 s i = none ∧ (dgX ω.2.1 c (inbox kem c ω a j y)).1 s i = none) ∨
      ∃ b, y.1 s i = some b ∧ i ∈ w.base.committee ∧ Parses ω.2.1 b.2.1 ∧ b.2.1.step = s ∧
        ((gR kem ω).filtered σ' y).1 s i = some b ∧
        (dgX ω.2.1 c (inbox kem c ω a j y)).1 s i = some (b.1, b.2.1, (upGot ω.2.1 c a.2.1 j b.2).2) := fun s i =>
    (t.first mt s i).imp (fun r => ⟨r.1, by simp only [dgX, r.2, Option.map_none]⟩) fun ⟨b, r1, r2, r3, r4, r5, r6⟩ =>
      ⟨b, r1, r2, r3, r4, r5, by simp only [dgX, r6, Option.map_some, dg_upCtx t.zero, upGot_fst, dg_upB t.zero r3]⟩
  have a1 : attached y .part .slice ⊆ L := fun _ r => t.hid 0 (mem_union_right _ (mem_union_left _ r))
  have a2 : attached (upX ω.2.1 c a.2.1 j y) .part .slice ⊆ L :=
    fun _ r => t.hid 0 (mem_union_right _ (mem_union_right _ r))
  have up : ∀ s i b, y.1 s i = some b → Parses ω.2.1 b.2.1 → (upX ω.2.1 c a.2.1 j y).1 s i =
      some (upCtx ω.2.1 c a.2.1 b.1, upGot ω.2.1 c a.2.1 j b.2) := fun s i b r r' => by
    simp [upX, r, Option.filter_some, r', Prod.map]
  refine ⟨fun s s1 s2 => funext fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rcases key s i with r | ⟨⟨v, b, p⟩, -, -, -, r4, r5, r6⟩
    · rw [r.1, r.2]
    · rw [r5, r6]
      cases b <;> first | rfl | exact absurd r4.symm s1 | exact absurd r4.symm s2
  · rcases key .deal i with r | ⟨⟨v, b, p, l⟩, r1, r2, r3, r4, r5, r6⟩
    · exact .inl (by rw [r.1, r.2])
    cases b <;> try first | exact .inl (r5.trans r6.symm) | cases r4
    rename_i d
    by_cases e : pick ω.2.1 a.2.1 .part (d.1 j) = none
    swap
    · exact .inl (by rw [r5, r6, upGot, if_neg e])
    have e' := (pick_stable t.clear t.le t.subJ
      (named_first r2 r1 _ (mem_union_right _ (mem_image_of_mem _ hj)))).symm.trans e
    refine .inr ⟨v, d, _, p, l, r6, r5, pick_none.1 e' _ (a2 (mem_biUnion.2 ⟨i, r2, ?_⟩)),
      pick_none.1 e' _ (a1 (mem_biUnion.2 ⟨i, r2, by simp [r1]⟩))⟩
    simp [up _ _ _ r1 r3, upGot]
  · rcases key .spread i with r | ⟨⟨v, b, p, l⟩, r1, r2, r3, r4, r5, r6⟩
    · exact .inl (by rw [r.1, r.2])
    cases b <;> try first | exact .inl (r5.trans r6.symm) | cases r4
    rename_i d
    by_cases e : pick ω.2.1 a.2.1 .slice (d j) = none
    swap
    · exact .inl (by rw [r5, r6, upGot, if_neg e])
    have e' := (pick_stable t.clear t.le t.subJ
      (named_first r2 r1 _ (mem_union_right _ (mem_image_of_mem _ hj)))).symm.trans e
    refine .inr ⟨v, d, p, _, l, r6, r5, pick_none.1 e' _ (a2 (mem_biUnion.2 ⟨i, r2, ?_⟩)),
      pick_none.1 e' _ (a1 (mem_biUnion.2 ⟨i, r2, by simp [r1]⟩))⟩
    simp [up _ _ _ r1 r3, upGot]
end Seed.Phase.Real
