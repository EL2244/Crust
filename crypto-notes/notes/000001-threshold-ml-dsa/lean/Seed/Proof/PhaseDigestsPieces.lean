import Seed.Proof.PhasePoly
import Seed.Proof.PhaseDigestsDown
/-! # Dealings, contexts and deliveries on digests are the images of those on objects -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  {kem : Kem Sd Cn EK DK Ct K} {x : Secrets F Bs Sd Cn EK f} {c : Code w.toCore Hs} {z : Oracles w.toCore} {e : Hashes w.toCore Hs}
  {h h' : In w.toCore Hs → Hs} {L L' : Finset (In w.toCore Hs)} {J J' : Finset Hs} {j : F} {m : Member F w.τ}

/-- The plans, a frame on digests, and the tables for a frame. -/
abbrev qO (kem : Kem Sd Cn EK DK Ct K) (x : Secrets F Bs Sd Cn EK f) (z : Oracles w.toCore) : Plan F w.τ := (gO kem x z).plan
abbrev qD (kem : Kem Sd Cn EK DK Ct K) (x : Secrets F Bs Sd Cn EK f) (z : Oracles w.toCore) (e : Hashes w.toCore Hs) :
    Plan F (τ w.toCore Hs) := (gD kem x z e).plan
def dgF (Hs : Type) (fr : Frame F w.τ) : Frame F (τ w.toCore Hs) := ⟨fr.name, fr.active, fr.joins⟩
abbrev tO (kem : Kem Sd Cn EK DK Ct K) (x : Secrets F Bs Sd Cn EK f) (z : Oracles w.toCore) (fr : Frame F w.τ) :
    Tables F w.τ := (gO kem x z).tables fr.name fr.joins
abbrev tD (kem : Kem Sd Cn EK DK Ct K) (x : Secrets F Bs Sd Cn EK f) (z : Oracles w.toCore) (e : Hashes w.toCore Hs)
    (fr : Frame F w.τ) : Tables F (τ w.toCore Hs) := (gD kem x z e).tables fr.name fr.joins

section Dealing
variable {fr : Frame F w.τ} (ag : Agrees c L z e) (hr : .run (fr.name, fr.joins) ∈ L) {i : F} {s : Bs}
include ag hr
theorem streamTo_dg : streamTo (qD kem x z e) (tD kem x z e fr) (dgF Hs fr) i s =
    streamTo (qO kem x z) (tO kem x z fr) fr i s := by
  funext κ l
  unfold streamTo
  congr 2
  funext a
  exact congrFun (congrFun₃ (ag.stream _ hr) κ i l) _
theorem sharing_dg : sharing (qD kem x z e) (tD kem x z e fr) (dgF Hs fr) i s =
    sharing (qO kem x z) (tO kem x z fr) fr i s := by
  funext κ l
  rw [sharing, streamTo_dg ag hr]
  rfl
theorem partsF_dg : parts (qD kem x z e) (tD kem x z e fr) (dgF Hs fr) i s =
    parts (qO kem x z) (tO kem x z fr) fr i s := by
  funext l
  rw [parts, sharing_dg ag hr, streamTo_dg ag hr]
  rfl
theorem checked_dg {d : Dealing F w.τ} (hd : BackP e.1 c L d.1) :
    checked (qD kem x z e) (tD kem x z e fr) (dgF Hs fr) i (dgD e.1 c d) =
      checked (qO kem x z) (tO kem x z fr) fr i d := by
  funext l sl y
  have e1 : (tD kem x z e fr).stream ((dgF Hs fr).run (qD kem x z e)) =
      (tO kem x z fr).stream (fr.run (qO kem x z)) := ag.stream _ hr
  have e2 : ∀ κ, (tD kem x z e fr).weigh ((dgF Hs fr).run (qD kem x z e)) κ i (dgD e.1 c d).1 =
      (tO kem x z fr).weigh (fr.run (qO kem x z)) κ i d.1 := fun κ => ag.weigh _ hr κ i d.1 hd
  unfold checked
  simp only [e1, e2]
  rfl
omit ag hr in
theorem parts_plain (ha : fr.active ⊆ w.base.committee) :
    ∀ l ∉ w.base.committee, parts (qO kem x z) (tO kem x z fr) fr i s l = none :=
  fun _ hl => if_neg fun a => hl (ha (mem_of_mem_erase a))
omit ag hr in
theorem back_dealing (hc : Set.InjOn e.1 L) (ha : fr.active ⊆ w.base.committee)
    (hp : ∀ l ∈ w.base.committee, .part (parts (qO kem x z) (tO kem x z fr) fr i s l) ∈ L) :
    BackP e.1 c L (dealing (qO kem x z) (tO kem x z fr) fr i s).1 :=
  back_plain hc (fun _ _ => In.part.inj) (parts_plain ha) hp
theorem dealing_dg (hc : Set.InjOn e.1 L) (ha : fr.active ⊆ w.base.committee)
    (hp : ∀ l ∈ w.base.committee, .part (parts (qO kem x z) (tO kem x z fr) fr i s l) ∈ L) :
    dealing (qD kem x z e) (tD kem x z e fr) (dgF Hs fr) i s =
      dgD e.1 c (dealing (qO kem x z) (tO kem x z fr) fr i s) := by
  have e1 : (fun l => (qD kem x z e).part (parts (qD kem x z e) (tD kem x z e fr) (dgF Hs fr) i s l)) =
      dgList e.1 c .part c.read (parts (qO kem x z) (tO kem x z fr) fr i s) := by
    rw [partsF_dg ag hr, dgList_plain (parts_plain ha)]; rfl
  have e2 : ∀ κ, (tD kem x z e fr).weigh ((dgF Hs fr).run (qD kem x z e)) κ i
      (dgList e.1 c .part c.read (parts (qO kem x z) (tO kem x z fr) fr i s)) =
      (tO kem x z fr).weigh (fr.run (qO kem x z)) κ i (parts (qO kem x z) (tO kem x z fr) fr i s) :=
    fun κ => ag.weigh _ hr κ i _ (back_dealing hc ha hp)
  unfold dealing
  rw [e1, sharing_dg ag hr]
  simp only [e2]
  rfl
end Dealing

/-! ## Contexts -/
theorem dgId_of {a : w.τ.Id} (ha : a.2.2.1 0 = none) : dgId h c a = h (inId h c a) := by
  rw [dgId, ha]; rfl
/-- The posts that a member holds lie in the committee and carry no label at 0. -/
def Tidy (m : Member F w.τ) : Prop := ∀ i d, m.held i = some d → i ≠ 0 ∧ d.1 0 = none
theorem dgCtx_counted {a : w.τ.Counted} (ha : a.2 0 = none) :
    dgCtx h c (.counted a) = .counted (h (inCounted h c a)) := by simp only [dgCtx, ha]
theorem Keeps.tidy {q} (hm : Keeps h c L q m) (h0 : (0 : F) ∉ w.base.committee) : Tidy m :=
  fun i d a => ⟨fun b => h0 (b ▸ (hm.held i d a).1), (hm.held i d a).2.1.zero h0⟩
theorem Tidy.zero (hm : Tidy m) : (countedOf (qO kem x z) m).2 0 = none := by
  show (m.held 0).map _ = none
  cases a : m.held 0 with
  | none => rfl
  | some d => exact absurd rfl (hm 0 d a).1
theorem counted_tidy (hm : Tidy m) :
    countedOf (qD kem x z e) (dgM e.1 c m) = e.1 (inCounted e.1 c (countedOf (qO kem x z) m)) := by
  refine congrArg (fun t => e.1 (.counted (_, t))) (funext fun i => ?_)
  show ((m.held i).map _).map _ = ((m.held i).map _).map _
  cases a : m.held i with
  | none => simp only [Option.map_none]
  | some d => exact congrArg some (dgId_of (a := (runOf (qO kem x z) m, i, d)) (hm i d a).2).symm
theorem go_dg (hm : Tidy m) (y) : (qD kem x z e).go (countedOf (qD kem x z e) (dgM e.1 c m)) y =
    dgGo e.1 c ((qO kem x z).go (countedOf (qO kem x z) m) y) := by
  rw [counted_tidy hm, dgGo, show ((qO kem x z).go (countedOf (qO kem x z) m) y).1.2 0 = none from hm.zero]
  rfl
theorem read_dg (hm : Tidy m) (y) : (qD kem x z e).read (countedOf (qD kem x z e) (dgM e.1 c m))
    (fun i => (y i).map (dgList e.1 c .slice c.read')) =
      dgRead e.1 c ((qO kem x z).read (countedOf (qO kem x z) m) y) := by
  rw [counted_tidy hm, dgRead, show ((qO kem x z).read (countedOf (qO kem x z) m) y).1.2 0 = none from hm.zero]
  rfl
theorem context_tidy (hm : Tidy m) (s : Step) :
    context (qD kem x z e) (dgM e.1 c m) s = dgCtx e.1 c (context (qO kem x z) m s) := by
  cases s
  case spread | gather => exact (congrArg Ctx.counted (counted_tidy hm)).trans (dgCtx_counted hm.zero).symm
  case digits | spreadKeys | gatherKeys => exact congrArg Ctx.go (go_dg hm _)
  all_goals rfl
theorem post_dg (hm : Tidy m) (s : Step) (b ps sl) :
    post (qD kem x z e) (dgM e.1 c m) s (dgB e.1 c b) ps sl = dgOut e.1 c (post (qO kem x z) m s b ps sl) := by
  unfold post
  rw [context_tidy hm]
  rfl
theorem Keeps.neat (hm : Keeps h c L (qO kem x z) m) (hr : .run (runOf (qO kem x z) m) ∈ L) :
    Neat h c L (countedOf (qO kem x z) m) := ⟨hr, fun i y a => by
  obtain ⟨d, b, rfl⟩ := Option.map_eq_some_iff.1 a
  exact ⟨(hm.held i d b).1, hr, (hm.held i d b).2⟩⟩

/-! ## What is read back inside a body -/
theorem BackB.deal {d} : BackB h c L (.deal d) ↔ BackP h c L d.1 :=
  ⟨fun a => congrArg Prod.fst (Body.deal.inj a), fun a => congrArg (fun t => Body.deal (τ := w.τ) (t, d.2)) a⟩
theorem BackB.spread {d} : BackB h c L (.spread d) ↔ BackS h c L d :=
  ⟨Body.spread.inj, congrArg (Body.spread (τ := w.τ))⟩
theorem BackB.keys {d} (a : BackB h c L (.spreadKeys (some d))) : BackS h c L d :=
  Option.some.inj (Body.spreadKeys.inj a)
theorem BackB.state {y i b a} (hy : BackB h c L (.state y)) (hi : y i = some (b, a)) : upId h c L (dgId h c a) = a := by
  have := congrFun (Body.state.inj hy) i
  simp only [hi, Option.map_some] at this
  exact congrArg Prod.snd (Option.some.inj this)
theorem back_none : BackB h c L (.decide none) := by simp only [BackB, dgB, upB, Option.map_none]
/-- An entry of a statement names a post on digests if it names it on objects. -/
theorem entry_iff {o : Option (Bool × w.τ.Id)} (ho : ∀ b a, o = some (b, a) → upId h c L (dgId h c a) = a) {b a}
    (ha : upId h c L (dgId h c a) = a) : o.map (.map id (dgId h c)) = some (b, dgId h c a) ↔ o = some (b, a) := by
  refine ⟨fun t => ?_, fun t => by rw [t]; rfl⟩
  obtain ⟨⟨b', a'⟩, t1, t2⟩ := Option.map_eq_some_iff.1 t
  have t3 : b' = b := congrArg Prod.fst t2
  have t4 : dgId h c a' = dgId h c a := congrArg Prod.snd t2
  rw [t1, t3, ← ho _ _ t1, t4, ha]

theorem pair_inj {a b : Ctx w.τ × Body F w.τ} (ha : BackC h c L a.1 ∧ BackB h c L a.2)
    (hb : BackC h c L b.1 ∧ BackB h c L b.2) :
    Prod.map (dgCtx h c) (dgB h c) a = Prod.map (dgCtx h c) (dgB h c) b ↔ a = b :=
  ⟨fun t => Prod.ext ((ha.1.inj hb.1).1 (congrArg Prod.fst t)) ((ha.2.inj hb.2).1 (congrArg Prod.snd t)),
    congrArg _⟩
/-- Filters with equivalent tests, whatever their decision procedures. -/
theorem filter_iff {s : Finset F} {p p' : F → Prop} {i : DecidablePred p} {i' : DecidablePred p'}
    (a : ∀ l ∈ s, p l ↔ p' l) : @filter _ p i s = @filter _ p' i' s := filter_congr a

/-! ## The posts that a member reads -/
section Tools
variable {τ : Types} {q : Plan F τ} {n : Member F τ}
theorem came_iff (hq : ∀ d, q.junky d → q.slice none = d) {d a u} : Came q d a u ↔ q.slice u = d :=
  ⟨fun t => t.elim id fun t => t.1 ▸ hq d t.2.2, .inl⟩
theorem under_some {y : Inbox F τ} {u s i a} : (under y u).1 s i = some a ↔ y.1 s i = some (u, a) := by
  simp only [under, Option.map_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq]
  exact ⟨fun ⟨⟨_, _⟩, ⟨t, rfl⟩, rfl⟩ => t, fun t => ⟨_, ⟨t, rfl⟩, rfl⟩⟩
theorem under_some' {y : Inbox F τ} {u s i a} : (under y u).2 s i = some a ↔ y.2 s i = some (u, a) := by
  simp only [under, Option.map_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq]
  exact ⟨fun ⟨⟨_, _⟩, ⟨t, rfl⟩, rfl⟩ => t, fun t => ⟨_, ⟨t, rfl⟩, rfl⟩⟩
theorem masked_congr {A : Finset F} {sh sh' : F → Option (Shares F τ)} (a : ∀ i ∈ A, sh i = sh' i) :
    maskedOf q A sh = maskedOf q A sh' := by
  have : extract A sh = extract A sh' := funext₂ fun _ _ => sum_congr rfl fun i hi => by rw [a i hi]
  funext s
  simp only [maskedOf, valuesOf, this]
theorem results_congr {A : Finset F} {u u' : F → Option (Slice F τ)} (a : ∀ i ∈ A, u i = u' i) :
    result A u = result A u' := result_same a
end Tools

def dgV (h : In w.toCore Hs → Hs) (c : Code w.toCore Hs) (v : Step → F → Option (Got F w.τ)) :
    Step → F → Option (Got F (τ w.toCore Hs)) := fun s i => (v s i).map fun a => (dgB h c a.1, a.2)
/-- The posts that j reads are read back from their digests, and what came with them was hashed. -/
structure Read (h : In w.toCore Hs → Hs) (c : Code w.toCore Hs) (L : Finset (In w.toCore Hs)) (j : F) (v : Step → F → Option (Got F w.τ)) :
    Prop where
  first : ∀ s i a, v s i = some a → a.1.step = s ∧ BackB h c L a.1 ∧
    (∀ d, a.1 = .deal d → a.2.1 = none → d.1 (c.free j) = none) ∧
    ∀ d, a.1 = .spread d → a.2.2 = none → d (c.free j) = none
  part : ∀ i ∈ w.base.committee, ∀ a, v .deal i = some a → .part a.2.1 ∈ L
  slice : ∀ i ∈ w.base.committee, ∀ a, v .spread i = some a ∨ v .spreadKeys i = some a → .slice a.2.2 ∈ L

section Under
variable {y : Inbox F w.τ} (hy : Heard h c L j y) {u : Ctx w.τ} (hu : BackC h c L u)
include hy hu
theorem under_dg : (under (dgX h c y) (dgCtx h c u)).1 = dgV h c (under y u).1 := by
  funext s i
  simp only [under, dgX, dgV]
  cases t : y.1 s i with
  | none => simp only [Option.map_none, Option.filter_none]
  | some a =>
    simp only [Option.map_some, Option.filter_some, decide_eq_true_eq, (hy.first s i a t).2.1.inj hu]
    split_ifs <;> simp only [Option.map_some, Option.map_none]
theorem under_dg' (s i) : (under (dgX h c y) (dgCtx h c u)).2 s i = ((under y u).2 s i).map (dgB h c) := by
  simp only [under, dgX]
  cases t : y.2 s i with
  | none => simp only [Option.map_none, Option.filter_none]
  | some a =>
    simp only [Option.map_some, Option.filter_some, decide_eq_true_eq, Prod.map_fst, (hy.second s i a t).1.inj hu]
    split_ifs <;> simp only [Option.map_some, Option.map_none, Prod.map_snd]
omit hu in
/-- A second post differs from the first on digests if it does on objects. -/
theorem twice_dg {s i u'} (hu' : BackC h c L u') (hu : BackC h c L u) :
    (∃ a ∈ (under (dgX h c y) (dgCtx h c u)).1 s i, ∃ b ∈ (under (dgX h c y) (dgCtx h c u')).2 s i, a.1 ≠ b) ↔
      ∃ a ∈ (under y u).1 s i, ∃ b ∈ (under y u').2 s i, a.1 ≠ b := by
  rw [under_dg hy hu, under_dg' hy hu']
  refine ⟨fun ⟨_, a, _, b, ne⟩ => ?_, fun ⟨a', a, b', b, ne⟩ => ⟨_, Option.mem_map_of_mem _ a, _,
    Option.mem_map_of_mem _ b, fun t => ne (((hy.first s i _ (under_some.1 a)).2.2.1.inj
      (hy.second s i _ (under_some'.1 b)).2).1 t)⟩⟩
  obtain ⟨a', a1, rfl⟩ := Option.map_eq_some_iff.1 a
  obtain ⟨b', b1, rfl⟩ := Option.map_eq_some_iff.1 b
  exact ⟨_, a1, _, b1, fun t => ne (congrArg (dgB h c) t)⟩
end Under

/-- The posts that a member has noted are read back. -/
def Seen (h : In w.toCore Hs → Hs) (c : Code w.toCore Hs) (L : Finset (In w.toCore Hs)) (m : Member F w.τ) : Prop :=
  ∀ s i a, m.seen s i = some a → BackC h c L a.1 ∧ BackB h c L a.2
section Note
variable {y : Inbox F w.τ} (hy : Heard e.1 c L j y) {u : Ctx w.τ} (hu : BackC e.1 c L u)
  (hm : Seen e.1 c L m) (s : Step)
include hy hu hm
theorem note_dg : note (qD kem x z e) (dgM e.1 c m) (dgX e.1 c y) (dgCtx e.1 c u) s =
    dgM e.1 c (note (qO kem x z) m y u s) := by
  unfold note
  simp only [dgM, Member.mk.injEq, true_and, and_true]
  refine ⟨funext₂ fun t i => ?_, congrArg _ (filter_iff fun i _ => ?_)⟩
  · by_cases a : t = s
    · subst a
      rw [Function.update_self, Function.update_self, under_dg hy hu]
      cases m.seen t i with
      | some b => rfl
      | none =>
        show (if i ∈ active (qO kem x z) m then _ else _) = Option.map _ (if _ then _ else _)
        split_ifs
        · rw [dgV]; cases (under y u).1 t i <;> rfl
        · rfl
    · rw [Function.update_of_ne a, Function.update_of_ne a]
  · simp only [and_or_left, exists_or]
    refine or_congr (twice_dg hy hu hu) ?_
    rw [under_dg hy hu]
    refine ⟨fun ⟨_, a, _, b, ne⟩ => ?_, fun ⟨a', a, b', b, ne⟩ => ⟨_, Option.mem_map_of_mem _ a, _,
      Option.mem_map_of_mem _ b, fun t => ne ((pair_inj (a := (u, a'.1))
        ⟨hu, (hy.first s i _ (under_some.1 a)).2.2.1⟩ (hm s i _ b)).1 t)⟩⟩
    obtain ⟨a', a1, rfl⟩ := Option.map_eq_some_iff.1 a
    obtain ⟨b', b1, rfl⟩ := Option.map_eq_some_iff.1 b
    exact ⟨_, a1, _, b1, fun t => ne (congrArg (Prod.map (dgCtx e.1 c) (dgB e.1 c)) t)⟩
theorem Seen.note : Seen e.1 c L (note (qO kem x z) m y u s) := fun t i a b => by
  by_cases d : t = s
  · subst d
    simp only [Phase.note, Function.update_self] at b
    cases p : m.seen t i with
    | some a' => rw [p] at b; cases b; exact hm _ _ _ p
    | none =>
      rw [p] at b
      obtain ⟨-, b1⟩ := Option.ite_none_right_eq_some.1 (show (if _ then _ else none) = some a from b)
      obtain ⟨a', b2, rfl⟩ := Option.map_eq_some_iff.1 b1
      exact ⟨hu, (hy.first _ _ _ (under_some.1 b2)).2.2.1⟩
  · simp only [Phase.note, Function.update_of_ne d] at b
    exact hm _ _ _ b
theorem late_dg : late (qD kem x z e) (dgM e.1 c m) (dgX e.1 c y) (dgCtx e.1 c u) s =
    dgM e.1 c (late (qO kem x z) m y u s) := by
  unfold late
  rw [note_dg hy hu hm, under_dg hy hu, apply_ite (dgM e.1 c)]
  exact if_congr (or_congr Iff.rfl (forall₂_congr fun i _ => by
    simp only [dgV, dgM, Option.isSome_map])) rfl rfl
theorem Seen.late : Seen e.1 c L (late (qO kem x z) m y u s) := by
  unfold Phase.late
  split_ifs
  · exact hm.note hy hu s
  · exact hm
end Note

variable {v : Step → F → Option (Got F w.τ)}
theorem got_iff (hy : Read h c L j v) {s i b a} (hb : BackB h c L b) :
    dgV h c v s i = some (dgB h c b, a) ↔ v s i = some (b, a) := by
  refine ⟨fun t => ?_, fun t => by rw [dgV, t]; rfl⟩
  obtain ⟨⟨b', a'⟩, t1, t2⟩ := Option.map_eq_some_iff.1 t
  have t3 : b' = b := ((hy.first s i _ t1).2.1.inj hb).1 (congrArg Prod.fst t2)
  have t4 : a' = a := congrArg Prod.snd t2
  rw [t1, t3, t4]
theorem votes_dg (hy : Read e.1 c L j v) {g} (hg : BackB e.1 c L (.decide g)) :
    votes (qD kem x z e) (dgM e.1 c m) (dgV e.1 c v) (g.map (dgGo e.1 c)) = votes (qO kem x z) m v g :=
  congrArg card (filter_congr fun _ _ => exists_congr fun _ => got_iff hy hg)

section Tests
variable (hc : Set.InjOn h L) (hj : j ∈ w.base.committee) (hy : Read h c L j v) {i : F} (hi : i ∈ w.base.committee)
include hc hj hy hi
theorem part_test {d p u} (t : v .deal i = some (.deal d, p, u)) :
    h (.part p) = dgList h c .part c.read d.1 j ↔ p = d.1 j :=
  (BackB.deal.1 (hy.first _ _ _ t).2.1).test hc (fun _ _ => In.part.inj) hj (hy.part i hi _ t)
    ((hy.first _ _ _ t).2.2.1 d rfl)
theorem slice_test {d p u} (t : v .spread i = some (.spread d, p, u)) :
    h (.slice u) = dgList h c .slice c.read' d j ↔ u = d j :=
  (BackB.spread.1 (hy.first _ _ _ t).2.1).test hc (fun _ _ => In.slice.inj) hj (hy.slice i hi _ (.inl t))
    ((hy.first _ _ _ t).2.2.2 d rfl)
theorem keys_test {d p u} (t : v .spreadKeys i = some (.spreadKeys (some d), p, some u)) :
    h (.slice (some u)) = dgList h c .slice c.read' d j ↔ some u = d j :=
  (hy.first _ _ _ t).2.1.keys.test hc (fun _ _ => In.slice.inj) hj (hy.slice i hi _ (.inr t)) nofun
end Tests

theorem joinsIn_dg : joinsIn (qD kem x z e) (dgM e.1 c m) (dgV e.1 c v) = joinsIn (qO kem x z) m v := by
  funext i
  show (if i ∈ active (qO kem x z) m then _ else _) = if _ then _ else _
  split_ifs
  · rw [dgV]
    rcases v .join i with _ | ⟨b, a⟩
    · rfl
    · cases b <;> rfl
  · rfl
theorem headsIn_dg : headsIn (qD kem x z e) (dgM e.1 c m) (dgV e.1 c v) =
    fun i => (headsIn (qO kem x z) m v i).map (dgList e.1 c .slice c.read') := by
  funext i
  unfold headsIn
  show (if i ∈ active (qO kem x z) m then _ else _) = _
  split_ifs
  · rw [dgV]
    rcases v .spread i with _ | ⟨b, a⟩
    · rfl
    · cases b <;> rfl
  · rfl
theorem resultsIn_dg : resultsIn (qD kem x z e) (dgM e.1 c m) (dgV e.1 c v) = resultsIn (qO kem x z) m v := by
  funext i
  show (if i ∈ active (qO kem x z) m then _ else _) = if _ then _ else _
  split_ifs
  · rw [dgV]
    rcases v .gather i with _ | ⟨b, a⟩
    · rfl
    · rcases b with _ | _ | _ | _ | (_ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl
  · rfl
theorem digitsIn_dg : digitsIn (qD kem x z e) (dgM e.1 c m) (dgV e.1 c v) = digitsIn (qO kem x z) m v := by
  funext i
  show (if i ∈ active (qO kem x z) m then _ else _) = if _ then _ else _
  split_ifs
  · rw [dgV]
    rcases v .digits i with _ | ⟨b, a⟩
    · rfl
    · cases b <;> rfl
  · rfl
theorem keyResultsIn_dg : keyResultsIn (qD kem x z e) (dgM e.1 c m) (dgV e.1 c v) = keyResultsIn (qO kem x z) m v := by
  funext i
  show (if i ∈ active (qO kem x z) m then _ else _) = if _ then _ else _
  split_ifs
  · rw [dgV]
    rcases v .gatherKeys i with _ | ⟨b, a⟩
    · rfl
    · cases b <;> rfl
  · rfl
theorem seeds_dg : seedsIn (qD kem x z e) (dgM e.1 c m) (dgV e.1 c v) = seedsIn (qO kem x z) m v := by
  funext i
  show (if i ∈ active (qO kem x z) m then _ else _) = if _ then _ else _
  split_ifs
  · rw [dgV]
    rcases v .reveal i with _ | ⟨b, a⟩
    · rfl
    · cases b <;> rfl
  · rfl
end Seed.Phase.Real
