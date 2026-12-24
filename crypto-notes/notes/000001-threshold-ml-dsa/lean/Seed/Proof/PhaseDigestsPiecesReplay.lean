import Seed.Proof.PhaseDigestsPieces
/-! # The replay on digests is the replay on objects -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  {kem : Kem Sd Cn EK DK Ct K} {x : Secrets F Bs Sd Cn EK f} {c : Code w.toCore Hs} {z : Oracles w.toCore} {e : Hashes w.toCore Hs}
  {h h' : In w.toCore Hs → Hs} {L L' : Finset (In w.toCore Hs)} {J J' : Finset Hs} {j : F} {m : Member F w.τ}

/-- The tables of a member's run. -/
abbrev mO (kem : Kem Sd Cn EK DK Ct K) (x : Secrets F Bs Sd Cn EK f) (z : Oracles w.toCore) (m : Member F w.τ) :
    Tables F w.τ := tO kem x z (frameOf (qO kem x z) m)
abbrev mD (kem : Kem Sd Cn EK DK Ct K) (x : Secrets F Bs Sd Cn EK f) (z : Oracles w.toCore) (e : Hashes w.toCore Hs)
    (m : Member F w.τ) : Tables F (τ w.toCore Hs) := tD kem x z e (frameOf (qO kem x z) m)

variable (kem x c z e L m) in
/-- All that a replay on the seeds sd hashes was hashed with no collision. -/
structure Replays (sd : F → Option Bs) : Prop where
  zero : (0 : F) ∉ w.base.committee
  inj : Set.InjOn e.1 L
  agrees : Agrees c L z e
  keeps : Seen e.1 c L m
  run : .run (runOf (qO kem x z) m) ∈ L
  parts : ∀ i ∈ w.base.committee, ∀ s, sd i = some s → ∀ l ∈ w.base.committee,
    .part (parts (qO kem x z) (mO kem x z m) (frameOf (qO kem x z) m) i s l) ∈ L
  slices : ∀ i ∈ w.base.committee, ∀ l ∈ w.base.committee,
    .slice (trueSlices (qO kem x z) (mO kem x z m) m sd i l) ∈ L
  ids : ∀ i ∈ w.base.committee, ∀ a, trueId (qO kem x z) (mO kem x z m) m sd i = some a → inId e.1 c a ∈ L
  neat : Neat e.1 c L (recorded (qO kem x z) m)
  counted : inCounted e.1 c (recorded (qO kem x z) m) ∈ L
  read : inRead e.1 c (trueRead (qO kem x z) (mO kem x z m) m sd) ∈ L

/-- The names of the dealings that came. -/
theorem recorded_back (hc : Set.InjOn h L) (b0 : .part none ∈ L) (hm : Seen h c L m) {i a}
    (t : (recorded (qO kem x z) m).2 i = some a) :
    i ∈ w.base.committee ∧ a.1 = runOf (qO kem x z) m ∧ BackP h c L a.2.2.1 := by
  obtain ⟨hi, t1⟩ := Option.ite_none_right_eq_some.1 (show (if _ then _ else none) = some a from t)
  refine ⟨(mem_sdiff.1 hi).1, ?_⟩
  split at t1
  · cases t1; exact ⟨rfl, BackB.deal.1 (hm _ _ _ ‹_›).2⟩
  · cases t1; exact ⟨rfl, back_plain hc (fun _ _ => In.part.inj) (fun _ _ => rfl) fun _ _ => b0⟩
  · cases t1
theorem recorded_dg (h0 : (0 : F) ∉ w.base.committee) (hm : Seen e.1 c L m) :
    recorded (qD kem x z e) (dgM e.1 c m) = e.1 (inCounted e.1 c (recorded (qO kem x z) m)) := by
  refine congrArg (fun t => e.1 (.counted (_, t))) (funext fun i => ?_)
  show (if i ∈ active (qO kem x z) m then _ else _) = Option.map _ (if _ then _ else _)
  split_ifs
  swap
  · simp only [Option.map_none]
  rw [show (dgM e.1 c m).seen .deal i = (m.seen .deal i).map (.map (dgCtx e.1 c) (dgB e.1 c)) from rfl]
  rcases t : m.seen .deal i with _ | ⟨u, b⟩
  · simp only [Option.map_none]
  cases b
  case deal d => exact congrArg some (dgId_of (a := (runOf (qO kem x z) m, i, d))
      ((BackB.deal.1 (hm _ _ _ t).2).zero h0)).symm
  case malformed s v =>
    refine congrArg some (Eq.trans ?_ (dgId_of (a := (runOf (qO kem x z) m, i, fun _ => none, mark w.toCore i v)) rfl).symm)
    simp only [inId, dgD]
    rw [dgList_plain fun _ _ => rfl]
    rfl
  all_goals simp only [Option.map_some, Prod.map, dgB, Option.map_none]
theorem compare_dg (hm : Seen e.1 c L m) {s : Step} {u b b'} (hu : BackC e.1 c L u)
    (hb : ∀ i ∈ active (qO kem x z) m, b' i = (b i).map (dgB e.1 c) ∧ ∀ y, b i = some y → BackB e.1 c L y) :
    compare (qD kem x z e) (dgM e.1 c m) s (dgCtx e.1 c u) b' = compare (qO kem x z) m s u b := by
  have lack : ∀ i ∈ active (qO kem x z) m,
      (dgM e.1 c m).seen s i = none ∨ b' i = none ↔ m.seen s i = none ∨ b i = none := fun i hi => by
    rw [(hb i hi).1]
    exact or_congr Option.map_eq_none_iff Option.map_eq_none_iff
  refine Prod.ext (filter_iff fun i hi => ?_) (Prod.ext (filter_iff lack) (filter_iff lack))
  rw [(hb i hi).1]
  refine ⟨fun ⟨_, a, _, a', ne⟩ => ?_, fun ⟨v, a, v', a', ne⟩ => ⟨_, Option.mem_map_of_mem _ a, _,
    Option.mem_map_of_mem _ a', fun t => ne ((pair_inj (b := (u, v')) (hm s i _ a) ⟨hu, (hb i hi).2 _ a'⟩).1 t)⟩⟩
  obtain ⟨v, a1, rfl⟩ := Option.map_eq_some_iff.1 a
  obtain ⟨v', a2, rfl⟩ := Option.map_eq_some_iff.1 a'
  exact ⟨_, a1, _, a2, fun t => ne (congrArg (Prod.map (dgCtx e.1 c) (dgB e.1 c)) t)⟩
theorem entry_dg (l i : F) : entry (dgM h c m) l i = (entry m l i).map (.map id (dgId h c)) := by
  unfold entry
  rw [show (dgM h c m).seen .state l = (m.seen .state l).map (.map (dgCtx h c) (dgB h c)) from rfl]
  rcases m.seen .state l with _ | ⟨u, b⟩
  · simp only [Option.map_none]
  · cases b <;> simp only [Option.map_some, Prod.map, dgB, Option.map_none]
theorem Seen.entry (hm : Seen h c L m) {l i b a} (t : entry m l i = some (b, a)) :
    upId h c L (dgId h c a) = a := by
  unfold Phase.entry at t
  split at t
  · exact (hm _ _ _ ‹_›).2.state t
  · cases t
/-- A post with this body came on digests if it came on objects. -/
theorem Seen.came (hm : Seen h c L m) {s l b} (hb : BackB h c L b) :
    (∃ u, (dgM h c m).seen s l = some (u, dgB h c b)) ↔ ∃ u, m.seen s l = some (u, b) := by
  refine ⟨fun ⟨_, t⟩ => ?_, fun ⟨u, t⟩ => ⟨_, (congrArg (Option.map (Prod.map (dgCtx h c) (dgB h c))) t :)⟩⟩
  obtain ⟨a, t1, t2⟩ := Option.map_eq_some_iff.1 t
  exact ⟨a.1, by rw [t1, ← ((hm _ _ _ t1).2.inj hb).1 (congrArg Prod.snd t2)]⟩

variable {sd : F → Option Bs} (hr : Replays kem x c z e L m sd) {i : F}
include hr
theorem Replays.back (hi : i ∈ w.base.committee) {s} (a : sd i = some s) :
    BackP e.1 c L (dealing (qO kem x z) (mO kem x z m) (frameOf (qO kem x z) m) i s).1 :=
  back_dealing hr.inj sdiff_subset (hr.parts i hi s a)
theorem Replays.dealing (hi : i ∈ w.base.committee) {s} (a : sd i = some s) :
    dealing (qD kem x z e) (mD kem x z e m) (frameOf (qD kem x z e) (dgM e.1 c m)) i s =
      dgD e.1 c (dealing (qO kem x z) (mO kem x z m) (frameOf (qO kem x z) m) i s) :=
  dealing_dg hr.agrees hr.run hr.inj sdiff_subset (hr.parts i hi s a)
theorem Replays.deal (hi : i ∈ w.base.committee) : trueDeal (qD kem x z e) (mD kem x z e m) (dgM e.1 c m) sd i =
    (trueDeal (qO kem x z) (mO kem x z m) m sd i).map (dgD e.1 c) := by
  unfold trueDeal
  cases a : sd i with
  | none => simp only [Option.map_none]
  | some s => exact congrArg some (hr.dealing hi a)
theorem Replays.share (hi : i ∈ w.base.committee) (l : F) :
    trueShare (qD kem x z e) (mD kem x z e m) (dgM e.1 c m) sd l i =
      trueShare (qO kem x z) (mO kem x z m) m sd l i := by
  refine Option.bind_congr fun s a => Option.bind_congr fun s' _ => ?_
  rw [hr.dealing hi a]
  have e1 := sharing_dg (kem := kem) (x := x) (i := i) (s := s) hr.agrees hr.run
  have e2 := partsF_dg (kem := kem) (x := x) (i := i) (s := s) hr.agrees hr.run
  have e3 := checked_dg (kem := kem) (x := x) (i := i) hr.agrees hr.run (hr.back hi a)
  exact if_congr Iff.rfl (congrArg (fun t => some fun κ => (t κ i).1) e1)
    (congrArg₂ (fun t u => Option.bind (t l) (u l s')) e2 e3)
theorem Replays.lists : trueSlices (qD kem x z e) (mD kem x z e m) (dgM e.1 c m) sd =
    trueSlices (qO kem x z) (mO kem x z m) m sd := funext fun l =>
  congrArg (Phase.slices (τ := w.τ) (active (qO kem x z) m))
    (masked_congr (q := qO kem x z) fun _ hi => hr.share (mem_sdiff.1 hi).1 l)
theorem Replays.id (hi : i ∈ w.base.committee) {a} (t : trueId (qO kem x z) (mO kem x z m) m sd i = some a) :
    upId e.1 c L (dgId e.1 c a) = a ∧
      trueId (qD kem x z e) (mD kem x z e m) (dgM e.1 c m) sd i = some (dgId e.1 c a) := by
  have hL := hr.ids i hi a t
  obtain ⟨d, t1, rfl⟩ := Option.map_eq_some_iff.1 t
  obtain ⟨s, t2, rfl⟩ := Option.map_eq_some_iff.1 t1
  refine ⟨up_id hr.zero hr.inj hr.run (hr.back hi t2) hL, ?_⟩
  rw [trueId, hr.deal hi, t1, dgId_of ((hr.back hi t2).zero hr.zero)]
  rfl
theorem Replays.id' (hi : i ∈ w.base.committee) {δ}
    (t : trueId (qD kem x z e) (mD kem x z e m) (dgM e.1 c m) sd i = some δ) :
    ∃ a, trueId (qO kem x z) (mO kem x z m) m sd i = some a ∧ δ = dgId e.1 c a := by
  cases u : trueId (qO kem x z) (mO kem x z m) m sd i with
  | some a => exact ⟨a, rfl, Option.some.inj (t.symm.trans (hr.id hi u).2)⟩
  | none =>
    rw [trueId, hr.deal hi, Option.map_eq_none_iff.1 u] at t
    cases t
theorem Replays.entry (hi : i ∈ w.base.committee) {a} (t : trueId (qO kem x z) (mO kem x z m) m sd i = some a) {l b} :
    entry (dgM e.1 c m) l i = some (b, dgId e.1 c a) ↔ entry m l i = some (b, a) := by
  rw [entry_dg]
  exact entry_iff (fun _ _ => hr.keeps.entry) (hr.id hi t).1
theorem Replays.statements : statements (qD kem x z e) (mD kem x z e m) (dgM e.1 c m) sd =
    statements (qO kem x z) (mO kem x z m) m sd := by
  refine Prod.ext (filter_iff fun l _ => exists_congr fun i => and_congr_right fun hi => ?_)
    (Prod.ext (filter_iff fun l _ => exists_congr fun i => and_congr_right fun hi => forall_congr' fun b => ?_)
      (filter_iff fun l _ => Option.map_eq_none_iff)) <;>
    have hi := (mem_sdiff.1 hi).1
  · rw [hr.share hi]
    refine ⟨fun ⟨δ, t, u, v⟩ => ?_, fun ⟨a, t, u, v⟩ => ⟨_, (hr.id hi t).2, (hr.entry hi t).2 u, v⟩⟩
    obtain ⟨a, t', rfl⟩ := hr.id' hi t
    exact ⟨a, t', (hr.entry hi t').1 u, v⟩
  · refine ⟨fun u a t v => u _ (hr.id hi t).2 ((hr.entry hi t).2 v), fun u δ t v => ?_⟩
    obtain ⟨a, t', rfl⟩ := hr.id' hi t
    exact u a t' ((hr.entry hi t').1 v)
omit hr in
theorem slices_plain {A : Finset F} (hA : A ⊆ w.base.committee) (y : Slot w.τ → F) :
    ∀ l ∉ w.base.committee, Phase.slices A y l = none := fun _ hl => if_neg fun a => hl (hA a)
theorem Replays.backS (hi : i ∈ w.base.committee) : BackS e.1 c L (trueSlices (qO kem x z) (mO kem x z m) m sd i) :=
  back_plain hr.inj (fun _ _ => In.slice.inj) (slices_plain sdiff_subset _) (hr.slices i hi)
theorem Replays.plain (i : F) : dgList e.1 c .slice c.read' (trueSlices (qO kem x z) (mO kem x z m) m sd i) =
    fun l => e.1 (.slice (trueSlices (qO kem x z) (mO kem x z m) m sd i l)) :=
  dgList_plain (slices_plain sdiff_subset _)
theorem Replays.trueRead : trueRead (qD kem x z e) (mD kem x z e m) (dgM e.1 c m) sd =
    dgRead e.1 c (trueRead (qO kem x z) (mO kem x z m) m sd) := by
  rw [dgRead, show (Phase.trueRead (qO kem x z) (mO kem x z m) m sd).1.2 0 = none from hr.neat.zero hr.zero,
    Phase.trueRead, recorded_dg hr.zero hr.keeps, hr.lists]
  refine congrArg (fun t => e.1 (.read (_, t))) (funext fun l => ?_)
  show (if l ∈ active (qO kem x z) m then _ else _) = Option.map _ (if _ then _ else _)
  split_ifs
  · exact congrArg some (hr.plain l).symm
  · simp only [Option.map_none]
theorem Replays.gather (y) : BackB e.1 c L (.gather (some (Phase.trueRead (qO kem x z) (mO kem x z m) m sd, y))) := by
  have := up_read hr.zero hr.inj hr.neat hr.counted hr.read fun l u t => by
    obtain ⟨a, t⟩ := Option.ite_none_right_eq_some.1 t
    cases t
    exact ⟨(mem_sdiff.1 a).1, hr.backS (mem_sdiff.1 a).1⟩
  simp only [BackB, dgB, upB, Option.map_some, Prod.map, this, _root_.id]
theorem Replays.seen {l y} : (∃ u, (dgM e.1 c m).seen .gather l =
      some (u, .gather (some (Phase.trueRead (qD kem x z e) (mD kem x z e m) (dgM e.1 c m) sd, y)))) ↔
    ∃ u, m.seen .gather l = some (u, .gather (some (Phase.trueRead (qO kem x z) (mO kem x z m) m sd, y))) := by
  rw [hr.trueRead]
  exact hr.keeps.came (hr.gather y)
theorem Replays.results : results (qD kem x z e) (mD kem x z e m) (dgM e.1 c m) sd =
    results (qO kem x z) (mO kem x z m) m sd := by
  have ab : (Phase.results (qD kem x z e) (mD kem x z e m) (dgM e.1 c m) sd).2.2 =
      (Phase.results (qO kem x z) (mO kem x z m) m sd).2.2 :=
    filter_iff fun _ _ => or_congr Option.map_eq_none_iff (by rw [hr.lists]; rfl)
  refine Prod.ext ((congrArg (fun t => filter _ (_ \ t)) ab).trans
    (filter_iff fun l _ => ?_)) (Prod.ext (congrArg₂ (· ∪ ·) ab (filter_iff fun l _ => ?_)) ab)
  on_goal 1 => rw [hr.lists]; refine ⟨fun ⟨u, y, a, b⟩ => ?_, fun ⟨u, y, a, b⟩ => ?_⟩
  on_goal 3 => refine ⟨fun a u y b => ?_, fun a u y b => ?_⟩
  · exact let ⟨u', a'⟩ := hr.seen.1 ⟨u, a⟩; ⟨u', y, a', b⟩
  · exact let ⟨u', a'⟩ := hr.seen.2 ⟨u, a⟩; ⟨u', y, a', b⟩
  · exact let ⟨u', a'⟩ := hr.seen.2 ⟨u, b⟩; a u' y a'
  · exact let ⟨u', a'⟩ := hr.seen.1 ⟨u, b⟩; a u' y a'
theorem Replays.replay (two : Finset F) : replay (qD kem x z e) (mD kem x z e m) (dgM e.1 c m) sd two =
    replay (qO kem x z) (mO kem x z m) m sd two := by
  have e0 := compare_dg (kem := kem) (x := x) (z := z)
    (s := .join) (u := .name (nameOf (qO kem x z) m)) hr.keeps rfl
    (b := fun i => (sd i).map fun s => .join (keyPair (qO kem x z) (mO kem x z m) (nameOf (qO kem x z) m) i s).1)
    (b' := fun i => (sd i).map fun s => .join (keyPair (qD kem x z e) (mD kem x z e m)
      (nameOf (qD kem x z e) (dgM e.1 c m)) i s).1) fun i _ => ⟨by cases sd i <;> rfl, fun y a => by
      obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.1 a; rfl⟩
  have e1 := compare_dg (kem := kem) (x := x) (z := z)
    (s := .deal) (u := .run (runOf (qO kem x z) m)) hr.keeps
    (Made.ok (J := ∅) hr.zero hr.inj (u := .run _) hr.run).1
    (b := fun i => (trueDeal (qO kem x z) (mO kem x z m) m sd i).map .deal)
    (b' := fun i => (trueDeal (qD kem x z e) (mD kem x z e m) (dgM e.1 c m) sd i).map .deal)
    fun i hi => ⟨by rw [hr.deal (mem_sdiff.1 hi).1, Option.map_map, Option.map_map]; rfl, fun y a => by
      obtain ⟨d, a1, rfl⟩ := Option.map_eq_some_iff.1 a
      obtain ⟨s, a2, rfl⟩ := Option.map_eq_some_iff.1 a1
      exact BackB.deal.2 (hr.back (mem_sdiff.1 hi).1 a2)⟩
  have e3 := compare_dg (kem := kem) (x := x) (z := z)
    (s := .spread) (u := .counted (recorded (qO kem x z) m)) hr.keeps
    (Made.ok (J := ∅) hr.zero hr.inj (u := .counted _) ⟨hr.neat, hr.counted⟩).1
    (b := fun i => some (.spread fun r => (qO kem x z).slice (trueSlices (qO kem x z) (mO kem x z m) m sd i r)))
    (b' := fun i => some (.spread fun r => (qD kem x z e).slice
      (trueSlices (qD kem x z e) (mD kem x z e m) (dgM e.1 c m) sd i r))) fun i hi => ⟨by
      rw [hr.lists]
      exact congrArg (fun t => some (Body.spread (τ := τ w.toCore Hs) t)) (hr.plain i).symm,
      fun y a => by cases a; exact BackB.spread.2 (hr.backS (mem_sdiff.1 hi).1)⟩
  rw [dgCtx_counted (hr.neat.zero hr.zero), ← recorded_dg (kem := kem) (x := x) (z := z) hr.zero hr.keeps] at e3
  have e4 : (∀ l ∈ active (qD kem x z e) (dgM e.1 c m), ∀ i ∈ active (qD kem x z e) (dgM e.1 c m),
      (trueShare (qD kem x z e) (mD kem x z e m) (dgM e.1 c m) sd l i).isSome) ↔ ∀ l ∈ active (qO kem x z) m,
      ∀ i ∈ active (qO kem x z) m, (trueShare (qO kem x z) (mO kem x z m) m sd l i).isSome :=
    forall₂_congr fun l _ => forall₂_congr fun i hi => by rw [hr.share (mem_sdiff.1 hi).1]
  have e5 : {i ∈ active (qD kem x z e) (dgM e.1 c m) |
      ∃ u v, (dgM e.1 c m).seen .join i = some (u, .malformed .join v)} =
      {i ∈ active (qO kem x z) m | ∃ u v, m.seen .join i = some (u, .malformed .join v)} := filter_iff fun i _ =>
    exists_comm.trans ((exists_congr fun v => hr.keeps.came (b := .malformed .join v) rfl).trans exists_comm)
  unfold Phase.replay
  dsimp only
  rw [hr.statements, hr.results, e3, if_congr (not_congr e4) rfl rfl]
  simp only [dgCtx] at e0 e1
  erw [e0, e1, e5]
  rfl
end Seed.Phase.Real
