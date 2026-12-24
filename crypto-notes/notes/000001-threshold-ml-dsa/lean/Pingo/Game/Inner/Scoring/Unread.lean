import Pingo.Game.Inner.Scoring.Bits
import Pingo.Game.Inner.Ledger.Host
import Pingo.Game.Inner.Ledger.Lookup
import Common.Tools.Same

/-! # Pingo: what stage 13 does not read

Stage 13 reads no fair bit, no kept bit of a mask of a score, and no bit of a pool that has no layout yet. Stage 12 differs in the
calls coins and score alone. -/
noncomputable section
namespace Pingo.Game.Scoring
open Classical Finset Function
open Common Coin Relation
variable {Γ : Family} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {s : St Γ}

/-- The fair bits of the coins and the table of honest groups. -/
abbrev Unseen (Γ : Family) := Fair Γ × Hid Γ
def _root_.Pingo.Game.St.hiding (s : St Γ) (ω : Unseen Γ) : St Γ := { s with fair := ω.1, hid := ω.2 }
variable (C l) in
/-- The cells that stage 13 does not read. -/
def Free : Cell Γ → Spot Γ → Prop
  | .bit pid _ _ p _, u => ∀ L ∈ l.layout pid, Kept C L p u
  | _, _ => False
variable (C l) in
def Matches (H H' : Hid Γ) : Prop := ∀ c u, ¬ Free C l c u → H' c u = H c u

theorem stage_twelve {x : Inner Γ} (h : ∀ {pid}, x ≠ .coins pid) (h' : ∀ {pid b k j c}, x ≠ .score pid b k j c) :
    stage C key part 12 l x s = stage C key part 13 l x s := by
  cases x <;> first | exact (h rfl).elim | exact (h' rfl).elim | rfl

theorem map_elim {Q α β γ : Type} {R : Q → Type} (f : α → β) (o : Option γ) (p : Common.Prog Q R α) (k : γ → Common.Prog Q R α) :
    f <$> o.elim p k = o.elim (f <$> p) fun x => f <$> k x := by cases o <;> rfl
section
variable {ω : Unseen Γ} (a : Matches C l s.hid ω.2) {L : Layout Γ}
include a
theorem Matches.elem (x : Elem Γ) : cellsAt ((s.hiding ω).at C L) L (.elem x) = cellsAt (s.at C L) L (.elem x) := by
  funext U; simp only [St.at, St.hiding, cellsAt_merge, a (.elem x) _ id]
theorem Matches.blank (j : Place Γ) (x : Masked Γ) : blank C ((s.hiding ω).at C L) L j x = blank C (s.at C L) L j x := by
  unfold Pingo.blank piecesAt; simp only [St.at, St.hiding, cellsAt_merge, a (.piece x) _ id]
theorem Matches.known {pid : Dig} (h : l.layout pid = some L) (b k : Serial) (j : Place Γ) (m : Fin 13) :
    known C ((s.hiding ω).at C L) L pid b k j m = known C (s.at C L) L pid b k j m := by
  unfold Game.known others; congr 2; funext U
  split_ifs with e
  · rfl
  · have := a (.bit pid b k j m) (.inl U) fun f => let ⟨_, V, u, v⟩ := f L h; e (Sum.inl.inj u ▸ v)
    simp only [St.at, St.hiding, bitsAt, cellsAt_merge, this]
theorem set_point (lst j) : stage C key part 13 l (.point lst j) (s.hiding ω) =
    (fun r => (r.1, r.2.hiding ω)) <$> stage C key part 13 l (.point lst j) s := by
  simp only [stage, base, truth, layoutFor, map_pure]
  rcases (l.listed lst).bind l.layout with _ | L
  · rfl
  · simp only [Option.elim, a.elem]
theorem set_kappa (pid n j) : stage C key part 13 l (.kappa pid n j) (s.hiding ω) =
    (fun r => (r.1, r.2.hiding ω)) <$> stage C key part 13 l (.kappa pid n j) s := by
  simp only [stage, Nat.reduceLT, if_false, Functor.map_map, a.blank]
theorem set_prove (ct k j) : stage C key part 13 l (.prove ct k j) (s.hiding ω) =
    (fun r => (r.1, r.2.hiding ω)) <$> stage C key part 13 l (.prove ct k j) s := by
  simp only [stage, proves, Nat.reduceLT, if_false, Functor.map_map]
  rcases e : l.place ct with _ | ⟨pid, b, L⟩
  · simp only [Option.elim]
  · simp only [Option.elim, a.blank, a.known (Ledger.place_layout e)]
end
section
variable (ω : Unseen Γ)
theorem set_cells (pid b k j w) : (stage C key part 13 l (.cells pid b k j w) (s.hiding ω)).Same
    ((fun r => (r.1, r.2.hiding ω)) <$> stage C key part 13 l (.cells pid b k j w) s) := by
  simp only [stage, Nat.reduceLT, if_false, if_true, map_bind, Functor.map_map]
  rcases l.layout pid with _ | L
  · simp only [Option.elim, pure_bind]; exact .refl _
  have : (s.hiding ω).commit key part 13 L pid b k j w = (s.commit key part 13 L pid b k j w).map (·.hiding ω) := by
    simp only [St.commit, Nat.reduceLT, if_false, show (s.hiding ω).late = s.late from rfl]
    rcases s.late pid b k j with _ | y
    · exact (PMF.pure_map (·.hiding ω) s).symm
    · refine ext_mean fun φ => ?_
      simp only [Option.elim, mean_map, mean_map']; rfl
  simp only [Option.elim, this]
  exact .sample_map _ _ _
theorem set_opens (ct j last) : stage C key part 13 l (.opens ct j last) (s.hiding ω) =
    (fun r => (r.1, r.2.hiding ω)) <$> stage C key part 13 l (.opens ct j last) s := by
  simp only [stage, opens, Nat.reduceLT, if_false, if_true, map_elim, map_bind, map_pure, pure_bind]
  cases last <;> rfl
theorem set_score (pid b k j c) : stage C key part 13 l (.score pid b k j c) (s.hiding ω) =
    (fun r => (r.1, r.2.hiding ω)) <$> stage C key part 13 l (.score pid b k j c) s := by
  simp only [stage, scores, Nat.reduceLT, if_false, if_true, map_elim, map_bind, map_pure, pure_bind, apply_ite (Functor.map _),
    Functor.map_map]
  rfl
theorem set_part (vw j p) : stage C key part 13 l (.part vw j p) (s.hiding ω) =
    (fun r => (r.1, r.2.hiding ω)) <$> stage C key part 13 l (.part vw j p) s := by
  simp only [stage, parts, Nat.reduceLT, if_false, if_true, map_elim, map_bind, map_pure, pure_bind, apply_ite (Functor.map _),
    Functor.map_map]
  rfl
theorem set_respond (vw j) : stage C key part 13 l (.respond vw j) (s.hiding ω) =
    (fun r => (r.1, r.2.hiding ω)) <$> stage C key part 13 l (.respond vw j) s := by
  simp only [stage, responds, Nat.reduceLT, if_false, if_true, map_elim, map_bind, map_pure, pure_bind, Functor.map_map]
  rfl
end
theorem stage_set {ω : Unseen Γ} (a : Matches C l s.hid ω.2) (x : Inner Γ) :
    (stage C key part 13 l x (s.hiding ω)).Same ((fun r => (r.1, r.2.hiding ω)) <$> stage C key part 13 l x s) := by
  by_cases h : ∃ pid b k j w, x = .cells pid b k j w
  · obtain ⟨pid, b, k, j, w, rfl⟩ := h; exact set_cells ω pid b k j w
  suffices e : (fun r => (r.1, r.2.hiding ω)) <$> stage C key part 13 l x s = stage C key part 13 l x (s.hiding ω) from e ▸ .refl _
  cases x
  case point => exact (set_point a ..).symm
  case kappa => exact (set_kappa a ..).symm
  case prove => exact (set_prove a ..).symm
  case cells => exact (h ⟨_, _, _, _, _, rfl⟩).elim
  case opens => exact (set_opens ..).symm
  case score => exact (set_score ..).symm
  case part => exact (set_part ..).symm
  case respond => exact (set_respond ..).symm
  all_goals
    simp only [stage, base, truth, Nat.reduceLT, if_false, if_true, map_pure, Functor.map_map, apply_ite (Functor.map _)]
    try rfl

/-! ## What a call keeps -/
/-- The true score of an attempt. -/
def scoreAt (s : St Γ) (pid : Dig) (b k : Serial) (p : Place Γ) : ℤ := (s.late pid b k p).elim 0 (·.score)
structure Stays (x : Inner Γ) (s s' : St Γ) : Prop where
  tapes : s'.tapes = s.tapes
  hid : s'.hid = s.hid
  late : ∀ pid b k p, x = .leaf pid b k p ∨ s.late pid b k p ≠ none → s'.late pid b k p ≠ none
  score : ∀ pid b k p, x ≠ .leaf pid b k p → (∀ c, x ≠ .score pid b k p c) → scoreAt s' pid b k p = scoreAt s pid b k p
theorem Stays.of_eq {x : Inner Γ} {s' : St Γ} (h : ∀ {pid b k p}, x ≠ .leaf pid b k p) (e : s'.tapes = s.tapes ∧ s'.hid = s.hid ∧
    s'.late = s.late) : Stays x s s' :=
  ⟨e.1, e.2.1, fun _ _ _ _ o => e.2.2 ▸ o.resolve_left h, fun _ _ _ _ _ _ => by rw [scoreAt, e.2.2, scoreAt]⟩
theorem Stays.keep {x : Inner Γ} {pid b k j} (y : Late Γ) (h : ∀ {pid' b' k' p}, x = .leaf pid' b' k' p → (pid', b', k', p) = (pid, b, k, j))
    (e : x ≠ .leaf pid b k j → (∀ c, x ≠ .score pid b k j c) → y.score = scoreAt s pid b k j) : Stays x s (s.keep pid b k j y) := by
  refine ⟨rfl, rfl, fun pid' b' k' p o => ?_, fun pid' b' k' p n n' => ?_⟩ <;> simp only [scoreAt, St.keep] <;> split_ifs with q
  · simp
  · exact o.resolve_left fun o => q (h o)
  · cases q; exact e n n'
  · rfl
theorem stage_stays (x : Inner Γ) : Ends (fun r => Stays x s r.2) (stage C key part 13 l x s) := by
  cases x
  case leaf => exact .map_all _ fun _ => .keep _ (fun e => by cases e; rfl) fun e => (e rfl).elim
  case cells pid b k j w =>
    refine .bind (P := Stays _ s) (.elim (fun _ => .pure (.of_eq (fun h => by cases h) ⟨rfl, rfl, rfl⟩)) fun L _ => .sample ?_) fun _ h => .map_all _ fun _ => h
    simp only [St.commit, Nat.reduceLT, if_false]
    rcases e : s.late pid b k j with _ | y
    · intro _ h; cases (PMF.mem_support_pure_iff _ _).1 h; exact .of_eq (fun h => by cases h) ⟨rfl, rfl, rfl⟩
    · intro _ h; obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
      exact .keep _ (fun h => by cases h) fun _ _ => by simp [scoreAt, e]
  case score pid b k j c =>
    have (y : Late Γ) : Stays (.score pid b k j c) s (s.keep pid b k j y) := .keep _ (fun h => by cases h) fun _ e => (e c rfl).elim
    simp only [stage, scores, Nat.reduceLT, if_false]
    exact .elim (fun _ => .pure (.of_eq (fun h => by cases h) ⟨rfl, rfl, rfl⟩)) fun _ _ => .seq _ fun _ =>
      .ite (fun _ => .seq _ fun _ => .pure (this _)) fun _ => .map_all _ fun _ => this _
  all_goals
    refine .mono (P := fun r => r.2.tapes = s.tapes ∧ r.2.hid = s.hid ∧ r.2.late = s.late) ?_ fun _ => .of_eq (fun h => by cases h)
    simp only [stage, base, truth, opens, proves, parts, responds, Nat.reduceLT, if_false, if_true, map_pure, Functor.map_map, pure_bind]
  case opens ct j last =>
    exact .elim (fun _ => .pure ⟨rfl, rfl, rfl⟩) fun _ _ => .seq _ fun _ => .pure (by cases last <;> exact ⟨rfl, rfl, rfl⟩)
  case point => exact .pure (by cases (l.listed _).bind l.layout <;> exact ⟨rfl, rfl, rfl⟩)
  case part =>
    exact .elim (fun _ => .pure ⟨rfl, rfl, rfl⟩) fun _ _ => .ite (fun _ => .ite (fun _ => .seq _ fun _ => .pure ⟨rfl, rfl, rfl⟩)
      fun _ => .seq _ fun _ => .seq _ fun _ => .pure ⟨rfl, rfl, rfl⟩)
      fun _ => .map_all _ fun _ => ⟨rfl, rfl, rfl⟩
  case respond => exact .elim (fun _ => .pure ⟨rfl, rfl, rfl⟩) fun _ _ => .map_all _ fun _ => ⟨rfl, rfl, rfl⟩
  all_goals first | exact .pure ⟨rfl, rfl, rfl⟩ | exact .map_all _ fun _ => ⟨rfl, rfl, rfl⟩
end Pingo.Game.Scoring
