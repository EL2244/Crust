import Refine.SeedEngineFirm.Proof.Builder.Built
import Refine.SeedEngineFirm.Proof.Builder.Grown
import Refine.SeedEngine.Proof.Full.Ranged
/-! # The regions of a firm run lie in their ranges -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word vec Makes need vec_val)
open Full (Firm Marks Twins Kin Ranges settle place rangeOf word_len range_of range_lt of_far prefix_get sum_take sum_take_mono mapM_cons')
variable {c d : Program} {k m n : ℕ}

/-! ## A copy has the name of its original -/
theorem twins_blinds (h : Twins k c) (ring Part) : ∃ k, Twins k (blinds ring Part c).2 := by
  refine ⟨_, Twins.mapM _ (fun s d b => ?_) _ _ h.start⟩
  split
  · refine b.apart _ _ _ _ _ fun i hi => ?_
    split at hi <;> cases hi
    exact word_len _
  · exact b
theorem twins_last (h : Twins k c) (ring r s) : Twins k (last ring r s c).2 := by
  have a := h.apart .Mask ring 1#usize (word s) none nofun
  unfold last
  exact Twins.apart (by exact a.same) _ _ _ _ none nofun
theorem twins_test (h : Twins k c) (P lines after all R) : ∃ k, Twins k (test P lines after all R c).2 := by
  have a (U l w) : Twins k (Full.levels R.2.1 U l w c).2 := by
    refine Twins.mapM _ (fun _ _ a => ?_) _ _ h
    exact a.maskedIn ..
  have b (r) (l : List ℕ) (d) (x : Twins k d) : Twins k (l.mapM (m := Makes) (last R.2.1 r) d).2 :=
    Twins.mapM (last R.2.1 r) (fun _ _ a => twins_last a ..) _ _ x
  unfold test
  dsimp only
  generalize (fun s => (∃ i ∈ linesOf P lines R, PartIn P (line P i) s) ∨ s = 0 ∧ _) = p
  exact (twins_blinds (b _ _ _ (a _ _ _)) R.2.1 p).elim fun _ y => twins_blinds y _ _
theorem twins_tallied (h : Twins k c) (lines after) : ∃ k, Twins k (tallied lines after c).2 := by
  have all (P A) : ∀ (l : List (Ring × Ring × ℕ)) d k, Twins k d → ∃ k, Twins k (l.mapM (m := Makes) (test P lines after A) d).2 := by
    intro l
    induction l with
    | nil => exact fun d k a => ⟨k, a⟩
    | cons x l ih => exact fun d k a => by rw [mapM_cons']; exact (twins_test a ..).elim (ih _)
  obtain ⟨j, y⟩ := all _ _ _ (need { c with slot := 0#usize } _) k h.same
  exact ⟨j, y.same⟩
theorem twins_grow (h : Twins k c) (f : Firm c n) : ∃ k, Twins k (grow c).2 := by
  obtain ⟨⟨-, a⟩, b⟩ := turned_all f.settle f.settle.laid
  have e : (grow c).2.plan.regions = (place (settle c)).plan.regions := by rw [(grew f).same]
  refine ⟨_, (Kin.change (x := (grow c).2.«name») ⟨h.1, fun x => absurd x (lt_irrefl _)⟩ (e ▸ b) fun i hi => ?_ :)⟩
  rw [e]; exact ⟨(a i (b ▸ hi)).2.1, (a i (b ▸ hi)).2.2.1⟩
theorem twins_next (h : Twins k c) (f : Firm c n) (x : Call) (hx : x.Ok c) (hc : n + x.cost c < 2 ^ 31) : ∃ k, Twins k (x.next c) := by
  have spanned {α : Type} (s) (x : Makes α) (d) (hx : ∀ d, Twins k d → Twins k (x d).2) (y : Twins k d := by exact h.same) :
      Twins k (spanned s x d).2 := (hx { d with packs := d.packs && decide (Spans d s) } y.same).same
  cases x
  case old x =>
    cases x
    case first x =>
      cases x <;> simp only [Call.next, Full.Call.next, Build.Call.next]
      case sourceUp | sourceDown | sourceSmall | guard | «seal» => exact hx.elim
      case source => exact ⟨k, Twins.drawnIn (by exact h.same) ..⟩
      case paired =>
        unfold Full.paired; dsimp only; split
        · exact ⟨k, h.apart _ _ _ _ _ nofun⟩
        · exact ⟨_, (h.start.apart _ _ _ _ none nofun).apart _ _ _ _ _ (by rintro _ ⟨⟩; exact word_len _)⟩
      case sourceInAll =>
        refine ⟨_, Twins.mapM _ (fun s d b => b.apart _ _ _ _ _ fun i hi => ?_) _ _ h.start⟩
        split at hi <;> cases hi
        exact word_len _
      case input j r a t => exact ⟨k, (h.same (d := need c _)).maskedIn (Build.bare t (.Input j) r a (Build.one j)) _ _ _⟩
      case keep f U t => exact ⟨k, spanned _ _ _ fun _ y => y.keepIn ..⟩
      case loose => exact ⟨k, ((h.same (d := need c _)).drawnIn _ _ _ _ _ true).same⟩
      all_goals exact ⟨k, h.same⟩
    case keepIn => exact ⟨k, spanned _ _ _ fun _ y => y.keepIn ..⟩
    case keepDot => exact ⟨k, spanned _ _ c (fun _ y => y.keepDot ..) h⟩
    case named => exact ⟨_, h.start⟩
    case late e t =>
      have y (x U t d L s) (y : Twins k d) : Twins k (Full.addRow L { (keepDot x U t d).2 with slot := s }) := by
        have z : Twins k (keepDot x U t d).2 := spanned _ _ d (fun _ y => y.keepDot ..) y
        generalize (keepDot x U t d).2 = e at *
        exact z.same
      simp only [Call.next, late]
      exact ⟨k, y _ _ _ _ _ _ h⟩
    case check => exact hx.elim
    case grow => exact twins_grow h f
    all_goals exact ⟨k, h.same⟩
  case sourceIn => exact ⟨k, Twins.drawnIn (by exact h.same) ..⟩
  case tally u r => exact twins_tallied (h.same (d := taking' c u)) ..
  case copy P i t =>
    simp only [Call.cost, Call.adds] at hc
    have := f.lengths
    obtain ⟨s, K, a, -, e⟩ := import_parts (P := P) i.val c t ⟨by simp only; omega, by simp only; omega⟩
    have y : Twins k s.1 := by rw [a.same.1]; exact h.same
    refine ⟨k, ?_⟩
    simp only [Call.next, e]
    split <;> exact y.same
  all_goals exact ⟨k, h.same⟩
theorem Built.twins (h : Built c n) : ∃ k, Twins k c := by
  induction h with
  | batch t U m =>
    refine ⟨0, Twins.mapM (fun j => Build.told (Build.bare 1#usize (.Note (word j)) .Bit 512#usize (Build.one (word j))))
      (fun _ _ a => a.same) (listed U.val) (among t U false) ?_⟩
    simp [Twins, Kin, among, Build.new]
  | run t U m | audit t U m => exact ⟨0, by simp [Twins, Kin, Builder.run, Builder.audit, onFirm, among, Build.new]⟩
  | call x b a e f ih => exact ih.elim fun _ y => twins_next y b.firm.1 x a (by omega)
  | within x b a e _ _ _ ih => exact ih.elim fun _ y => twins_next y b.firm.1 x a e

/-! ## Ranges -/
theorem ranges_grow (W : Words64) (b : Built c n) (t : Ranges c) : Ranges (grow c).2 := fun ok r hr => by
  have S := b.sound.settle
  have x := grew b.firm.1
  obtain ⟨_, a⟩ := (turn_settle (z := 0) b.firm.1).marks
  obtain ⟨k, tw⟩ := b.twins
  replace tw : Twins k (settle c) := tw.same
  replace t := t.marks b.firm.1 a (x.back ok)
  generalize settle c = s at *
  generalize (grow c).2 = d at *
  have near := (S.turning (x.back ok)).near.2
  have g := (S.ruled (x.back ok)).1.regions.regions
  have y := (x.settles S ok).1
  obtain ⟨-, -, -, e0, -⟩ := x.marks.resolve_left (by simp [ok])
  have hs := S.firm
  rw [e0] at hr
  have gr := hs.grown.2.2.2.1
  have l : (s.plan.regions.val.take s.growth.regions.val).length = s.growth.regions.val := by simpa using gr
  have z := Full.ranged_fold W hs.laid hs.lens_lt (fun i hi => ⟨range_lt (of_far (near i hi).1), fun j hj =>
      range_of (tw.1 i hi j hj ((hs.regions i hi).2.2.1 j hj)) ((g i hi).2.2.1 j hj)⟩)
    (s.plan.regions.val.length - s.growth.regions.val) _ (by omega) (.take hs.laid gr)
    (fun i hi => by rw [← prefix_get (List.take_prefix ..) hi]; exact t i (l ▸ hi)) r hr
  rw [l] at z
  have v : (place s).plan.regions.val = _ := vec_val (by have := hs.regions_le; have := hs.small; rw [hs.turnedAll.2]; omega)
  rw [range_of (y.wider.parts hr).2.2.2.2.2.2.1 (y.wider.parts hr).2.2.1, region, show d.plan.regions = (place s).plan.regions by rw [x.same], v]
  exact z
theorem ranges_next (W : Words64) (b : Built c n) (x : Call) (hx : x.Ok c) (hc : n + x.cost c < 2 ^ 31) (t : Ranges c) : Ranges (x.next c) := by
  have S := b.sound
  have h := S.firm
  have le := adds_le c x
  rcases call_cases x with rfl | ⟨i, π, rfl⟩ | ⟨u, r, rfl⟩ | no
  · exact ranges_grow W b t
  · exact (t.marks h (((Marks.refl h.under).need (c.plan.run ∧ π.val < 2 ^ 16)).settle (by have := h.small; omega)) :)
  · obtain ⟨_, _, y⟩ := tally_checked S u r le_rfl hc
    obtain ⟨_, a⟩ := (turn_settle (z := 0) h).marks
    obtain ⟨_, z⟩ := y.marks
    exact t.marks h (a.trans z)
  · obtain ⟨-, a, -⟩ := made_next (z := 0) h hc S.modes.2 x hx hc (Nat.le_add_left ..) (by omega) no fun _ _ => Nat.zero_le _
    exact a.marks.elim fun _ y => t.marks h y
theorem Built.ranges (W : Words64) (h : Built c n) : Ranges c := by
  induction h with
  | batch t U m =>
    have : ∀ (l : List ℕ) (d : Program), d.growth.regions.val = 0 → (l.mapM (m := Makes) (fun j => Build.told
        (Build.bare 1#usize (.Note (word j)) .Bit 512#usize (Build.one (word j)))) d).2.growth.regions.val = 0 := fun l => by
      induction l with
      | nil => exact fun _ => id
      | cons x l ih => exact fun d e => by rw [mapM_cons']; exact ih _ e
    exact fun _ r hr => absurd (hr.trans_eq (this _ _ rfl)) (Nat.not_lt_zero _)
  | run t U m | audit t U m => exact fun _ r hr => absurd hr (Nat.not_lt_zero _)
  | call x b a e f ih => exact ranges_next W b x a (by omega) ih
  | within x b a e _ _ _ ih => exact ranges_next W b x a e ih
theorem ranged_holds : Ranged := fun W c ⟨n, b, _, hn⟩ P hP G hG => by
  have b' : Built (grow c).2 _ := b.call (.old .grow) trivial le_rfl hn
  obtain ⟨x, e, -⟩ := ready_of b.firm.1 hP
  have t := (b'.sound.turning x.run.2.1).near.2
  have y := b'.ranges W x.run.2.1
  have h := b'.firm.1
  rw [x.marks.1] at y
  subst e
  generalize (grow c).2 = d at *
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hG
  have s := sum_take_mono (l := d.plan.regions.val) (j := i + 1) hi le_rfl
  rw [List.take_length, sum_take _ _ _ hi, Finset.sum_range_succ, ← sum_take (fun H : Region => H.len.val + 1) _ i hi.le] at s
  have u := Full.blocksOf_le (h.regions i hi).1 (region d.plan i).len.val
  have v := (t i hi).2.2
  have w := h.lens_lt
  have z := y i hi
  rw [Batch.Proof.region_eq hi]
  change _ + ((region d.plan i).len.val + 1) ≤ _ at s
  exact ⟨of_far (t i hi).1, by omega, by omega⟩

end Refine.SeedEngineFirm.Builder
