import Refine.SeedEngine.Proof.Full.Adds
import Refine.SeedEngine.Proof.Full.Fine
import Refine.SeedEngine.Proof.Full.Sorted
import Refine.SeedEngine.Proof.Full.Least
/-! # Each call but output, check and grow leaves the program so far unchanged -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes most need wire addNode addShown bare addStep addLine told head vec_val snoc_val)
open Code
variable {c d : Program} {m n : ℕ}

theorem Adds.levels (a : Adds c d m) (ring U) (l : List ℕ) (weighed) (hm : m + l.length * 200 < 2 ^ 32) :
    Adds c (levels ring U l weighed d).2 (m + l.length * 200) := by
  have := Adds.mapM (c := c) (fun b : ℕ × ℕ => level ring U b.1 (weighed + 1 + b.2)) 200 (fun x d m a h => a.maskedIn _ _ _ _ h) l.zipIdx d m a
    (by simpa using hm)
  rwa [List.length_zipIdx] at this
theorem Adds.lastMask (a : Adds c d m) (ring U l round) (hm : m + 160 < 2 ^ 32) : Adds c (lastMask ring U l round d).2 (m + 160) := by
  unfold Full.lastMask
  split
  · exact a.mono (by omega)
  · exact (a.drawnIn _ _ _ _ _ _ (by omega)).told _ (by omega)
theorem counts_length {P : Plan} {among : List ℕ} {R} (h : singles P among R < 2 ^ 32) (after : ℕ) : (counts P among after R).length ≤ 66 := by
  unfold counts
  split
  · rw [least_length]; exact (depth_le_of h _).trans (by norm_num)
  · exact (eights_small ..).1
theorem Adds.copies (a : Adds c d m) (p : ℕ → Prop) (ring count copy) (w : Wire) (k : ℕ) (hk : k ≤ 16) (hm : m + 1280 < 2 ^ 32) :
    Adds c ((List.range' 1 k).mapM (m := Makes) (fun s => if p s then Full.apart .Blind ring count (word s) copy else pure w) d).2 (m + 1280) := by
  refine (Adds.mapM (c := c) _ 80 (fun s d m a h => ?_) (List.range' 1 k) d m a (by simp; omega)).mono (by simp; omega)
  split
  · exact a.apart _ _ _ _ _ h
  · exact a.mono (by omega)
theorem Adds.folds (a : Adds c d m) {P : Plan} {among : List ℕ} {R} (h : singles P among R < 2 ^ 32) (hs : P.terms.slots.val ≤ 16) (after : ℕ)
    (hm : m + 15000 < 2 ^ 32) : Adds c (folds P among after R d).2 (m + 15000) := by
  have := counts_length h after
  refine Adds.mono (m := m + 13200 + 160 + 80 + 1280) (Adds.copies (Adds.apart (Adds.lastMask ((a.levels _ _ (counts P among after R) _
    (by omega)).mono (by omega)) _ _ _ _ (by omega)) _ _ _ _ _ (by omega)) _ _ _ _ _ _ (by omega) (by omega)) (by omega)
theorem Firm.under [Mode] (h : Firm c n) : Under c n :=
  ⟨h.lengths.1, h.steps_le, h.lengths.2.1, h.lines_le, h.regions_le, h.lengths.2.2.2.2.2.1, h.grown.1⟩
theorem uncovered_fits (c : Program) : (uncovered c).Nodup ∧ ∀ i ∈ uncovered c, i < c.plan.lines.val.length :=
  ⟨List.nodup_range.filter _, fun _ h => List.mem_range.1 (List.mem_filter.1 h).1⟩
/-- The program on which a check makes its places. -/
def opened' (c : Program) (after : Usize) : Program := need
  { c with slot := 0#usize, growth.covered := vec (c.growth.covered.val.mapIdx fun i b => b || decide (i ∈ uncovered c)) }
  (c.plan.run ∧ uncovered c ≠ [] ∧ ¬ Judges c.plan (verdictRound c.plan (uncovered c) after.val))
theorem Adds.opened' (a : Adds c d m) (after : Usize) (hm : m < 2 ^ 32) : Adds c (opened' d after) m := by
  have u := a.under
  have e : (Full.opened' d after).growth.covered.val.length = d.growth.covered.val.length := by
    show (vec _).val.length = _
    rw [vec_val (by have := u.2.2.2.1; have := u.2.2.2.2.2.2; simp; omega)]; simp
  exact a.trans { Adds.refl u with
    under := ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1, e ▸ u.2.2.2.2.2.2⟩
    lines := ⟨e.ge, le_rfl, List.take_prefix ..⟩
    refused := fun h => ((Build.need_refused ..).1 h).1 }
/-- The folds of a check, and the program after them. -/
def allFolds (c : Program) (after : Usize) : List Folds × Program :=
  (rings.filter (linesOf c.plan (uncovered c) · ≠ [])).mapM (m := Makes) (folds c.plan (uncovered c) after.val) (opened' c after)
theorem mapM_sub {α β : Type} (f : α → Makes β) (k : ℕ) (l : List α)
    (hf : ∀ x ∈ l, ∀ d m, Adds c d m → m + k < 2 ^ 32 → Adds c (f x d).2 (m + k)) :
    ∀ d m, Adds c d m → m + l.length * k < 2 ^ 32 → Adds c (l.mapM f d).2 (m + l.length * k) := by
  induction l with
  | nil => exact fun d m a _ => a.mono (by omega)
  | cons x l ih =>
    intro d m a h
    rw [List.length_cons, Nat.succ_mul] at h ⊢
    have := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) _ _ (hf x List.mem_cons_self d m a (by omega)) (by omega)
    rw [List.mapM_cons]
    exact this.mono (by omega)
theorem few (p : Ring × Ring × ℕ → Bool) : (rings.filter p).length ≤ 3 := List.length_filter_le ..
theorem Firm.allFolds (h : Firm c n) (hn : n < 2 ^ 31) (after : Usize) : Adds c (allFolds c after).2 (n + 45000) := by
  have := few (linesOf c.plan (uncovered c) · ≠ [])
  refine (mapM_sub _ 15000 _ (fun R hR d m a hm => a.folds ?_ h.slots_le.1 _ hm) _ _ ((Adds.refl h.under).opened' after (by omega))
    (by omega)).mono (by omega)
  have := sizes_le h (uncovered_fits c) (List.mem_filter.1 hR).1
  omega
theorem runCheck_eq (c : Program) (after : Usize) : (runCheck after c).2 = (let s := settle c; let a := allFolds s after
    { a.2 with
      slot := s.slot
      plan.checks := snoc s.plan.checks ⟨s.«name».1, vec a.1, word (verdictRound s.plan (uncovered s) after.val),
        (word s.plan.regions.val.length, word a.2.plan.regions.val.length), (word s.plan.nodes.val.length, word a.2.plan.nodes.val.length),
        ruled 36⟩ }) := by
  simp only [runCheck, allFolds, opened']
theorem Adds.atSlot (a : Adds c d m) (s : Usize) : Adds c { d with slot := s } m :=
  a.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl id
theorem Adds.packed (a : Adds c d m) (on : Bool) : Adds c { d with packs := on } m :=
  a.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl id
theorem Adds.lateAt (a : Adds c d m) (e r : Usize) (on : Bool) (hm : m + 280 < 2 ^ 32) : Adds c (lateAt e r on d).2 (m + 280) := by
  have b : ∀ s v, Adds c { d with slot := s, packs := on, growth.ahead := v } m := fun _ _ =>
    a.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl id
  have k : ∀ s v p x U t z y L, Adds c (Full.addRow L { (Full.keepDot x U t (Build.need
      { d with slot := s, packs := on, growth.ahead := v } p)).2 with slot := z, packs := y }) (m + 280) :=
    fun s v p x U t z y L => (((((b s v).need p).keepDot x U t (by omega)).atSlot z).packed y).addRow L (by omega)
  exact k ..
theorem Adds.late (a : Adds c d m) (e r : Usize) (hm : m + 280 < 2 ^ 32) : Adds c (late e r d).2 (m + 280) :=
  late_at e r d ▸ a.lateAt _ _ _ hm
theorem Firm.adds [Mode] (h : Firm c n) (hn : n < 2 ^ 31) (x : Call) (hx : Fine c x) (h1 : x ≠ .grow) (h2 : ∀ w, x ≠ .first (.output w))
    (h3 : ∀ r, x ≠ .check r) (h4 : ∀ U lean, x ≠ .first (.guard U lean)) :
    Adds c (x.next c) (n + 50000) := by
  have a := Adds.refl h.under
  have sl := h.slots_le.1
  cases x
  case grow => exact absurd rfl h1
  case check r => exact absurd rfl (h3 r)
  case first x =>
    cases x <;> simp only [Call.next, Build.Call.next]
    case output w => exact absurd rfl (h2 w)
    case guard U lean => exact absurd rfl (h4 U lean)
    case «seal» on =>
      refine { (a.mono (Nat.le_add_right ..)).need _ with seals := fun f => ?_ }
      unfold ExtendsSeals Forced Build.seal at *
      cases x : c.plan.seals with
      | none => simp [x]
      | some S => simpa [x] using f S x
    case sourceUp | sourceDown | sourceSmall | keepUnder => exact hx.elim
    case turnTo | factors => exact (a.mono (Nat.le_add_right ..)).same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl id
    case tie | numbers | checkRing => exact (a.mono (Nat.le_add_right ..)).same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h =>
      ((Build.need_refused ..).1 h).1)
    case source => exact (a.drawnIn _ _ _ _ _ _ (by omega)).mono (by omega)
    case paired =>
      unfold paired; dsimp only; split
      · exact (a.apart _ _ _ _ _ (by omega)).mono (by omega)
      · exact ((a.apart _ _ _ _ _ (by omega)).apart _ _ _ _ _ (by omega)).mono (by omega)
    case given | ofSet | xor | not | and | flip | concat | sumOf | low => exact ((a.need _).addNode _ (by omega)).mono (by omega)
    case zeros => exact (a.addNode _ (by omega)).mono (by omega)
    case givenPublic => exact (a.addShown _ _ _ _ (by omega)).mono (by omega)
    case input => exact ((a.need _).maskedIn _ _ _ _ (by omega)).mono (by omega)
    case keep => exact (((a.need _).maskedIn _ _ _ _ (by omega)).addLine _ _ _ _ _ _ _ (by omega)).mono (by omega)
    case «open» => exact (a.opened _ _ _ _ (by omega)).mono (by omega)
    case loose => exact (((a.need _).drawnIn _ _ _ _ _ _ (by omega)).addStep _ (by omega)).mono (by omega)
    case sum => exact (a.told _ (by omega)).mono (by omega)
    case note => exact ((a.need _).told _ (by omega)).mono (by omega)
    case cut => exact ((((a.need _).addShown _ _ _ _ (by omega)).addShown _ _ _ _ (by omega)).addStep _ (by omega)).mono (by omega)
    case claim => exact ((a.need _).addLine _ _ _ _ _ _ _ (by omega)).mono (by omega)
    case sourceInAll k =>
      exact (Adds.mapM (c := c) _ 80 (fun s d m a h => a.apart _ _ _ _ _ h) (List.range c.plan.terms.slots.val) c n a (by simp; omega)).mono
        (by simp; omega)
  all_goals simp only [Call.next]
  case follow | pack => exact (a.mono (Nat.le_add_right ..)).same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl id
  case tieParts => exact (a.mono (Nat.le_add_right ..)).same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h =>
      ((Build.need_refused ..).1 h).1)
  case picks => exact (a.addShown _ _ _ _ (by omega)).mono (by omega)
  case pick => exact ((a.need _).addNode _ (by omega)).mono (by omega)
  case keepIn => exact (((a.need _).maskedIn _ _ _ _ (by omega)).addLine _ _ _ _ _ _ _ (by omega)).mono (by omega)
  case openParts | openDot => exact (((a.need _).told _ (by omega)).addRow _ (by omega)).mono (by omega)
  case keepDot => exact (a.keepDot _ _ _ (by omega)).mono (by omega)
  case named => exact (((a.need _).settle (by omega)).1.mono (Nat.le_add_right ..)).same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl id
  case tag => exact (a.tag _ (by omega)).mono (by omega)
  case early => exact (((a.need _).told _ (by omega)).mono (show n + 80 ≤ n + 50000 by omega)).same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl id
  case late => exact (a.late _ _ (by omega)).mono (by omega)

end Refine.SeedEngine.Batch.Full
