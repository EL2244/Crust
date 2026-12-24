import MoulinCores.Proof.Plan
import MoulinCores.Proof.Redraw

/-! # The unseen places of `w₁` may be drawn again when an attempt is settled -/
noncomputable section
namespace MoulinCores.Hash
open Common Common.KeyOnly Function Classical
open scoped ENNReal
variable {p : Profile} {α : Type} (N : Counts)

/-- The value `h` on the places of some slots, and `w` elsewhere. -/
def refill (slots : Finset p.Slot) (h w : High) : High := fun i => if p.slot i ∈ slots then h i else w i
theorem refill_refill {S S' : Finset p.Slot} (hS : S ⊆ S') (h w w' : High) :
    refill S' (refill S h w) w' = refill S h (refill S' w w') := funext fun i => by
  by_cases a : p.slot i ∈ S
  · simp [refill, a, hS a]
  · simp [refill, a]
theorem unif_refill (S : Finset p.Slot) : ((unif High).bind fun w => (unif High).map (refill S w)) = unif High := by
  let f (x : High × High) : High × High := (refill S x.1 x.2, refill S x.2 x.1)
  have inv : Involutive f := fun x => Prod.ext (funext fun i => by by_cases a : p.slot i ∈ S <;> simp [f, refill, a])
    (funext fun i => by by_cases a : p.slot i ∈ S <;> simp [f, refill, a])
  refine ext_mean fun g => ?_
  have := mean_unif_equiv inv.toPerm fun x => g x.1
  simp only [mean_unif_prod, mean_const] at this
  rw [mean_bind]; simp only [mean_map]; exact this

/-- The attempt is rounded and not settled. -/
def _root_.MoulinCores.Seen.AwaitsSettle (s : Seen p) (a : Name) : Prop := s.turn a ≠ none ∧ a ∉ s.settled
/-- The distribution of `w₁` of an attempt, given the record and the places that were shown. -/
def _root_.MoulinCores.Seen.arcAgain (s : Seen p) (a : Name) (h : High) : PMF High := if s.AwaitsSettle a then (unif High).map (refill (s.tops a) h) else .pure h
theorem again_again {s s' : Seen p} {a : Name} (hp : s'.AwaitsSettle a → s.AwaitsSettle a) (ht : s.tops a ⊆ s'.tops a) (h : High) :
    (s.arcAgain a h).bind (s'.arcAgain a) = s.arcAgain a h := by
  by_cases b : s'.AwaitsSettle a
  · have e : s'.arcAgain a = fun h => (unif High).map (refill (s'.tops a) h) := funext fun h => if_pos b
    rw [e, Seen.arcAgain, if_pos (hp b), PMF.bind_map]
    conv_rhs => rw [← unif_refill (s'.tops a), PMF.map_bind]
    refine congrArg _ (funext fun w => ?_)
    rw [PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun w' => refill_refill ht h w w')
  · have e : s'.arcAgain a = PMF.pure := funext fun h => if_neg b
    rw [e, PMF.bind_pure]

/-- The attempt whose `w₁` a call may read or set. -/
def _root_.MoulinCores.Ask.arcCell : Ask p → Name
  | .start a _ | .enter a .. | .round a .. | .spoilDither a | .top a _ | .settle a _ | .low a .. | .mask a _ | .check a _ | .truth a _
  | .verdict a _ => a
  | _ => 0
theorem again_congr {s s' : Seen p} {b : Name} (h1 : s'.turn b = s.turn b) (h2 : b ∈ s'.settled ↔ b ∈ s.settled)
    (h3 : s'.tops b = s.tops b) : s'.arcAgain b = s.arcAgain b := by
  have : s'.AwaitsSettle b = s.AwaitsSettle b := by simp only [Seen.AwaitsSettle, h1, h2]
  funext h; rw [Seen.arcAgain, Seen.arcAgain, this, h3]
theorem note_other (s : Seen p) (x : Ask p) (r : x.Reply) {b : Name} (hb : b ≠ x.arcCell) : (s.note x r).arcAgain b = s.arcAgain b := by
  cases x with
  | round => exact again_congr (update_of_ne hb ..) Iff.rfl rfl
  | top => exact again_congr rfl Iff.rfl (update_of_ne hb ..)
  | settle => exact again_congr rfl (Set.mem_insert_iff.trans (or_iff_right hb)) rfl
  | truth => simp only [Seen.note]; split_ifs; exacts [again_congr rfl Iff.rfl rfl, rfl]
  | _ => exact again_congr rfl Iff.rfl rfl
/-- The draw of the reply to an allowed call. -/
def replyOf (k : Public) (s : Seen p) (arc : Name → High) (x : Ask p) : PMF x.Reply :=
  s.reply k arc (fun a v => (modq ·.1) <$> given ((s.plan a).response (s.moves a)) (image k.1.2 · = s.coset k.2 a v)) x
def _root_.MoulinCores.Ask.IsRounding : Ask p → Prop | .round .. => True | _ => False
theorem blind_plain (k : Public) {x : Ask p} {s : Seen p} (m : Name → High) (h : s.Allows N x) (hx : ¬ x.IsRounding) :
    blind N k x (s, m) = (replyOf k s m x).map fun r => (r, s.note x r, m) := by
  rw [blind, if_pos h]
  cases x <;> first | exact (hx trivial).elim | exact PMF.pure_bind _ _
theorem blind_round (k : Public) {a J υ v} {s : Seen p} (m : Name → High) (h : s.Allows N (.round a J υ v)) :
    blind N k (.round a J υ v) (s, m) = (unif High).map fun w => ((), s.note (.round a J υ v) (), update m a w) := by
  rw [blind, if_pos h]
  simp only [Seen.reply, pure_bind, bind_map_left]; rfl
theorem blind_no (k : Public) {x : Ask p} {s : Seen p} (m : Name → High) (h : ¬ s.Allows N x) :
    blind N k x (s, m) = .pure (x.refuse, s, m) := by rw [blind, if_neg h]; rfl
theorem replyOf_cell (k : Public) (s : Seen p) {m m' : Name → High} (x : Ask p) (h : m x.arcCell = m' x.arcCell) :
    replyOf k s m x = replyOf k s m' x := by
  cases x <;> simp only [Ask.arcCell] at h <;> simp only [replyOf, Seen.reply, h]

/-- The blind vault that draws the unseen places again when it settles an attempt. -/
def refilled (k : Public) : (x : Ask p) → Seen p × (Name → High) → PMF (x.Reply × Seen p × (Name → High))
  | .settle a msg, s => if s.1.Allows N (.settle a msg) then
      (unif High).bind fun w => blind N k (.settle a msg) (s.1, update s.2 a (refill (s.1.tops a) (s.2 a) w))
    else blind N k (.settle a msg) s
  | x, s => blind N k x s
/-- The blind vault that draws them again at each call. -/
def restless (k : Public) (x : Ask p) (s : Seen p × (Name → High)) : PMF (x.Reply × Seen p × (Name → High)) :=
  (s.1.arcAgain x.arcCell (s.2 x.arcCell)).bind fun h => blind N k x (s.1, update s.2 x.arcCell h)
/-- What a call does on its cell. -/
def onCell (k : Public) (x : Ask p) (s : Seen p) (h : High) : PMF (x.Reply × Seen p × High) :=
  (blind N k x (s, fun _ => h)).map fun r => (r.1, r.2.1, r.2.2 x.arcCell)

theorem blind_reads (k : Public) (x : Ask p) (s : Seen p) (m : Name → High) :
    blind N k x (s, m) = (onCell N k x s (m x.arcCell)).map fun r => (r.1, r.2.1, update m x.arcCell r.2.2) := by
  rw [onCell, PMF.map_comp]
  by_cases h : s.Allows N x
  · by_cases hx : x.IsRounding
    · cases x <;> try exact hx.elim
      simp only [blind_round N k _ h, PMF.map_comp, comp_def, Ask.arcCell, update_self]
    · simp only [blind_plain N k _ h hx, PMF.map_comp, comp_def, update_eq_self]
      rw [replyOf_cell k s x (m' := fun _ => m x.arcCell) rfl]
  · simp only [blind_no N k _ h, PMF.pure_map, comp_def, update_eq_self]

/-- After an allowed call that is no rounding, the places that are still unseen were unseen before, and the reply does not read them. -/
theorem note_cell (k : Public) {x : Ask p} {s : Seen p} (h : s.Allows N x) (hx : ¬ x.IsRounding) : ∃ s' : Seen p,
    (∀ r, (s.note x r).arcAgain x.arcCell = s'.arcAgain x.arcCell) ∧ (s'.AwaitsSettle x.arcCell → s.AwaitsSettle x.arcCell) ∧ s.tops x.arcCell ⊆ s'.tops x.arcCell ∧
    ∀ a, ∀ a' ∈ (s'.arcAgain x.arcCell a).support, replyOf k s (fun _ => a') x = replyOf k s (fun _ => a) x := by
  have fixed {a : Name} {s' : Seen p} (ha : a ∈ s'.settled) (b b' : High) (hb : b' ∈ (s'.arcAgain a b).support) : b' = b := by
    rwa [Seen.arcAgain, if_neg fun e => e.2 ha, PMF.mem_support_pure_iff] at hb
  cases x with
  | round => exact (hx trivial).elim
  | top a slots =>
    refine ⟨s.note (.top a slots) 0, fun _ => rfl, id, by simp [Seen.note, Ask.arcCell], fun b b' hb => ?_⟩
    by_cases e : (s.note (.top a slots) 0).AwaitsSettle (Ask.top a slots).arcCell
    swap
    · rw [Seen.arcAgain, if_neg e, PMF.mem_support_pure_iff] at hb; rw [hb]
    · rw [Seen.arcAgain, if_pos e, PMF.mem_support_map_iff] at hb
      obtain ⟨w, -, rfl⟩ := hb
      refine congrArg PMF.pure (funext fun i => ?_)
      by_cases e : p.slot i ∈ slots <;> simp [onSlots, refill, Seen.note, Ask.arcCell, e]
  | settle a msg =>
    exact ⟨s.note (.settle a msg) 0, fun _ => rfl, fun e => (e.2 (Set.mem_insert ..)).elim, subset_rfl,
      fun b b' hb => by rw [fixed (Set.mem_insert ..) b b' hb]⟩
  | check a v => exact ⟨s, fun _ => rfl, id, subset_rfl, fun b b' hb => by rw [fixed h.1 b b' hb]⟩
  | truth a v =>
    exact ⟨s, fun r => by simp only [Seen.note]; split_ifs <;> rfl, id, subset_rfl, fun b b' hb => by rw [fixed h.1.1 b b' hb]⟩
  | _ => exact ⟨s, fun _ => rfl, id, subset_rfl, fun _ _ _ => rfl⟩

theorem cell_agrees (k : Public) (x : Ask p) (u : Seen p × (Name → High)) :
    (u.1.arcAgain x.arcCell (u.2 x.arcCell)).bind (onCell N k x u.1) =
      (restless N k x u).bind fun r => (r.2.1.arcAgain x.arcCell (r.2.2 x.arcCell)).map fun h => (r.1, r.2.1, h) := by
  obtain ⟨s, m⟩ := u
  simp only [restless, PMF.bind_bind]
  by_cases h : s.Allows N x
  · by_cases hx : x.IsRounding
    · cases x <;> try exact hx.elim
      rename_i a J υ v
      refine congrArg _ (funext fun b => ?_)
      simp only [onCell, blind_round N k _ h, PMF.map_comp, PMF.bind_map, comp_def, Ask.arcCell, update_self]
      have : (unif High).bind ((s.note (.round a J υ v) ()).arcAgain a) = unif High := by
        by_cases e : (s.note (.round a J υ v) ()).AwaitsSettle a
        · rw [show (s.note (.round a J υ v) ()).arcAgain a = _ from funext fun h => if_pos e, unif_refill]
        · rw [show (s.note (.round a J υ v) ()).arcAgain a = _ from funext fun h => if_neg e, PMF.bind_pure]
      conv_lhs => rw [← this, PMF.map_bind]
    · obtain ⟨s', e1, e2, e3, e4⟩ := note_cell N k h hx
      conv_lhs => rw [← again_again e2 e3, PMF.bind_bind]
      refine congrArg _ (funext fun b => ?_)
      have e5 : (s'.arcAgain x.arcCell b).bind (onCell N k x s) = (s'.arcAgain x.arcCell b).bind fun b' =>
          (replyOf k s (fun _ => b) x).map fun r => (r, s.note x r, b') := bind_congr_support _ fun b' hb => by
        rw [onCell, blind_plain N k _ h hx, PMF.map_comp, e4 b b' hb]; rfl
      simp only [e5, blind_plain N k _ h hx, PMF.bind_map, comp_def, update_self, e1]
      rw [replyOf_cell k s x (m := update m x.arcCell b) (m' := fun _ => b) (update_self ..)]
      simp only [PMF.map, comp_def]
      rw [PMF.bind_comm]
  · conv_lhs => rw [← again_again (s' := s) id subset_rfl, PMF.bind_bind]
    refine congrArg _ (funext fun b => ?_)
    have e : onCell N k x s = fun b' => .pure (x.refuse, s, b') := funext fun b' => by rw [onCell, blind_no N k _ h, PMF.pure_map]
    simp only [e, blind_no N k _ h, PMF.pure_bind, update_self]; rfl

theorem cell_others (k : Public) (x : Ask p) (u : Seen p × (Name → High)) :
    ∀ r ∈ (restless N k x u).support, ∀ b, b ≠ x.arcCell → r.2.1.arcAgain b (r.2.2 b) = u.1.arcAgain b (u.2 b) := by
  intro r hr b hb
  obtain ⟨h, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  rw [blind_reads, onCell, PMF.map_comp, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  simp only [comp_def, update_of_ne hb]
  refine congrFun ?_ _
  by_cases a : u.1.Allows N x
  · by_cases hx : x.IsRounding
    · cases x <;> try exact hx.elim
      rw [blind_round N k _ a, PMF.mem_support_map_iff] at hy
      obtain ⟨w, -, rfl⟩ := hy; exact note_other _ _ () hb
    · rw [blind_plain N k _ a hx, PMF.mem_support_map_iff] at hy
      obtain ⟨w, -, rfl⟩ := hy; exact note_other _ _ _ hb
  · rw [blind_no N k _ a, PMF.mem_support_pure_iff] at hy; rw [hy]

/-- **A second draw of the unseen places changes no result.** -/
theorem blind_refilled (k : Public) (D : Prog (Ask p) Ask.Reply α) :
    (lawWith (blind N k) D ({}, 0)).map (·.1) = (lawWith (refilled N k) D ({}, 0)).map (·.1) := by
  have start (a : Name) : (({} : Seen p).arcAgain a ((0 : Name → High) a)) = .pure ((0 : Name → High) a) := if_neg fun e => e.1 rfl
  have plain (x : Ask p) (u) : OneCell (restless N k) (blind N k) (·.1) (fun u a => u.1.arcAgain a (u.2 a)) x u x.arcCell (onCell N k x u.1) :=
    ⟨fun m => (blind_reads N k x u.1 m).trans (by congr!), cell_agrees N k x u, cell_others N k x u⟩
  refine (lawWith_late_start (L := restless N k) (pr := (·.1)) (post := fun u a => u.1.arcAgain a (u.2 a)) (fun _ => True)
    (fun _ _ _ _ _ => trivial) (fun x u _ => ⟨_, _, plain x u⟩) D ({}, 0) 0 trivial start).trans
    (lawWith_late_start (L := restless N k) (pr := (·.1)) (post := fun u a => u.1.arcAgain a (u.2 a)) (fun _ => True)
    (fun _ _ _ _ _ => trivial) (fun x u _ => ?_) D ({}, 0) 0 trivial start).symm
  cases x with
  | settle a msg =>
    by_cases h : u.1.Allows N (.settle a msg)
    · have e : u.1.arcAgain a = fun b => (unif High).map (refill (u.1.tops a) b) := funext fun b => if_pos ⟨h.1.1, h.2.1⟩
      refine ⟨a, fun b => (u.1.arcAgain a b).bind (onCell N k (.settle a msg) u.1), fun m => ?_, ?_, (plain _ u).others⟩
      · simp only [refilled, if_pos h, e, PMF.bind_map, PMF.map_bind, comp_def]
        refine congrArg _ (funext fun w => ?_)
        rw [blind_reads]; simp only [Ask.arcCell, update_self, update_idem]; congr!
      · rw [← PMF.bind_bind, again_again id subset_rfl]; exact (plain (.settle a msg) u).agrees
    · exact ⟨a, _, fun m => (if_neg h).trans ((plain (.settle a msg) u).reads m), (plain _ u).agrees, (plain _ u).others⟩
  | _ => exact ⟨_, _, (plain _ u).reads, (plain _ u).agrees, (plain _ u).others⟩

end MoulinCores.Hash
