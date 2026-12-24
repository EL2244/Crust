import Refine.SeedEngine.Proof.Full.Running
/-! # The regions of a run lie in their ranges -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc Makes most addStep told vec_val word_val need_refused)
open Code
variable {c d : Program} {k m n : ℕ}

/-! ## A copy has the name of its original -/
/-- Copies have the names of their originals, and region k has the name x if it is there. -/
def Kin (l : List Region) (x : Usize × Usize) (k : ℕ) : Prop :=
  (∀ r < l.length, ∀ i ∈ l[r]!.copy, i.val < r → l[i.val]!.«name» = l[r]!.«name») ∧ (k < l.length → l[k]!.«name» = x)
theorem Kin.vec {l x} (h : Kin l x k) : Kin (vec l).val x k := by
  unfold Build.vec; split
  · simpa using h
  · exact ⟨by simp, by simp⟩
theorem Kin.append {l t x} (h : Kin l x k) (ht : ∀ G ∈ t, G.«name» = x ∧ ∀ i ∈ G.copy, i.val = k ∨ l.length ≤ i.val) : Kin (l ++ t) x k := by
  have new (r) (h1 : ¬ r < l.length) (h2 : r < (l ++ t).length) : (l ++ t)[r]! ∈ t := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h1)
    rw [get_right]; exact mem_get (by simpa using h2)
  have two : k < (l ++ t).length → (l ++ t)[k]!.«name» = x := fun hk => by
    by_cases e : k < l.length
    · rw [get_left t e]; exact h.2 e
    · exact (ht _ (new k e hk)).1
  refine ⟨fun r hr i hi lt => ?_, two⟩
  by_cases e : r < l.length
  · rw [get_left t e] at hi ⊢; rw [get_left t (lt.trans e)]; exact h.1 r e i hi lt
  · obtain ⟨a, b⟩ := ht _ (new r e hr)
    rw [a]
    exact (b i hi).elim (fun y => y ▸ two (y ▸ lt.trans hr)) fun y => (ht _ (new _ (not_lt.2 y) (lt.trans hr))).1
theorem Kin.change {l l' x} (h : Kin l x k) (hl : l'.length = l.length)
    (hs : ∀ i < l.length, l'[i]!.«name» = l[i]!.«name» ∧ l'[i]!.copy = l[i]!.copy) : Kin l' x k :=
  ⟨fun r hr i hi lt => by
    rw [hl] at hr
    rw [(hs r hr).1, (hs _ (lt.trans hr)).1]; exact h.1 r hr i ((hs r hr).2 ▸ hi) lt,
   fun hk => (hs k (hl ▸ hk)).1.trans (h.2 (hl ▸ hk))⟩
theorem word_len {α : Type} (v : alloc.vec.Vec α) : (word v.val.length).val = v.val.length := by
  rw [show v.val.length = v.len.val by simp, Build.word_of_val]
def Twins (k : ℕ) (c : Program) : Prop := Kin c.plan.regions.val c.«name» k
namespace Twins
variable (h : Twins k c)
include h
theorem same (e1 : d.plan.regions = c.plan.regions := by rfl) (e2 : d.«name» = c.«name» := by rfl) : Twins k d := by
  unfold Twins; rw [e1, e2]; exact h
theorem start (e : d.plan.regions = c.plan.regions := by rfl) : Twins c.plan.regions.val.length d := by
  unfold Twins; rw [e]; exact ⟨h.1, fun x => absurd x (lt_irrefl _)⟩
theorem apart (u r a s y) (hy : ∀ i ∈ y, i.val = k) : Twins k (apart u r a s y c).2 :=
  (Kin.append h fun G hG => by rw [List.mem_singleton.1 hG]; exact ⟨rfl, fun i hi => .inl (hy i hi)⟩).vec
theorem drawnIn (u y r a z b) : Twins k (drawnIn u y r a z b c).2 := by
  have f : Kin (found c u y r z) c.«name» k := by
    unfold found; split
    · exact h
    · rename_i o
      refine Kin.append h fun G hG => (List.mem_cons.1 hG).elim (fun e => e ▸ ⟨rfl, nofun⟩) fun e => ?_
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 e
      refine ⟨rfl, ?_⟩
      rintro _ ⟨⟩
      rw [le_antisymm (spot_le ..) (not_lt.1 o), word_len]; exact .inr le_rfl
  unfold Twins
  rw [drawnIn_regions]
  exact (f.change (by simp) fun i hi => by rw [get_mapIdx _ hi]; split <;> exact ⟨rfl, rfl⟩).vec
theorem need (p) : Twins k (Build.need c p) := h
theorem addRow (L) : Twins k (addRow L c) := h
theorem addStep (s) : Twins k (addStep s c).2 := h
theorem told (s) : Twins k (told s c).2 := h
theorem maskedIn (s y a z) : Twins k (maskedIn s y a z c).2 := (h.drawnIn .Mask y s.ring s.count z false).same
theorem keepIn (f U t z) : Twins k (keepIn f U t z c).2 := by
  unfold Full.keepIn
  dsimp only
  generalize (Shaped c f ∧ _) = p
  exact ((h.need p).maskedIn (sends c .Kept f U t) .All 0#u32 z).addRow _
theorem keepDot (x U t) : Twins k (keepDot x U t c).2 := by
  unfold Full.keepDot
  dsimp only
  generalize (Dotted c x none ∧ _) = p
  exact ((h.need p).maskedIn (dotPlace c .Kept x none U t) .All 0#u32 0#u32).addRow _
theorem late (e t) : Twins k (late e t c).2 := by
  have y : ∀ s v p x U t z L, Twins k (Full.addRow L { (Full.keepDot x U t (Build.need { c with slot := s, growth.ahead := v } p)).2 with slot := z }) :=
    fun s v p x U t z L => ((h.same (d := { c with slot := s, growth.ahead := v })).need p).keepDot x U t
  exact y ..
omit h in
theorem mapM {α β : Type} (f : α → Makes β) (hf : ∀ x d, Twins k d → Twins k (f x d).2) :
    ∀ (l : List α) d, Twins k d → Twins k (l.mapM (m := Makes) f d).2
  | [], _, a => a
  | x :: l, d, a => by rw [mapM_cons']; exact mapM f hf l _ (hf x d a)
theorem folds (P among after R) : ∃ k, Twins k (folds P among after R c).2 := by
  have a (U l w r) : Twins k (lastMask R.2.1 U l r (levels R.2.1 U l w c).2).2 := by
    have : Twins k (levels R.2.1 U l w c).2 := mapM (fun b : ℕ × ℕ => level R.2.1 U b.1 (w + 1 + b.2)) (fun _ _ a => a.maskedIn _ _ _ _) _ _ h
    unfold lastMask; split
    · exact this
    · exact (this.drawnIn _ _ _ _ _ _).told _
  have b (p : ℕ → Prop) (n w l) (e : Program) (y : Twins k e) : Twins e.plan.regions.val.length (List.mapM (m := Makes) (fun s => if p s then
      Full.apart .Blind R.2.1 n (word s) (some (word e.plan.regions.val.length)) else pure w) l (Full.apart .Blind R.2.1 n 0#usize none e).2).2 := by
    refine mapM _ (fun s d b => ?_) _ _ ((y.start (d := e)).apart _ _ _ _ none nofun)
    split
    · exact b.apart _ _ _ _ _ fun i hi => Option.some.inj hi ▸ word_len _
    · exact b
  unfold Full.folds
  dsimp only
  exact ⟨_, b _ _ _ _ _ (a ..)⟩
theorem allFolds (after : Usize) : ∃ k, Twins k (allFolds c after).2 := by
  have all : ∀ (l : List (Ring × Ring × ℕ)) d k, Twins k d → ∃ k, Twins k (l.mapM (m := Makes) (Full.folds c.plan (uncovered c) after.val) d).2 := by
    intro l
    induction l with
    | nil => exact fun d k a => ⟨k, a⟩
    | cons x l ih => exact fun d k a => by rw [mapM_cons']; exact (a.folds ..).elim (ih _)
  exact all _ _ k h.same
theorem call (f : Firm c n) (x : Call) (hx : x.Ok c) : ∃ k, Twins k (x.next c) := by
  cases x
  case first x =>
    cases x <;> simp only [Call.next, Build.Call.next]
    case checkRing | sourceUp | sourceDown | sourceSmall | low | keepUnder => exact hx.elim
    case source => exact ⟨k, h.drawnIn ..⟩
    case paired =>
      unfold Full.paired; dsimp only; split
      · exact ⟨k, h.apart _ _ _ _ none nofun⟩
      · exact ⟨_, ((h.start (d := c)).apart _ _ _ _ none nofun).apart _ _ _ _ _ fun i hi => Option.some.inj hi ▸ word_len _⟩
    case sourceInAll =>
      refine ⟨_, mapM _ (fun s d b => b.apart _ _ _ _ _ fun i hi => ?_) _ _ h.start⟩
      split at hi <;> cases hi
      exact word_len _
    case input j r a t => exact ⟨k, (h.need _).maskedIn (Build.bare t (.Input j) r a (Build.one j)) _ _ _⟩
    case keep => exact ⟨k, h.keepIn ..⟩
    case loose => exact ⟨k, ((h.need _).drawnIn ..).addStep _⟩
    all_goals exact ⟨k, h.same⟩
  case keepIn => exact ⟨k, h.keepIn ..⟩
  case keepDot => exact ⟨k, h.keepDot ..⟩
  case named => exact ⟨_, h.start⟩
  case late e t => exact ⟨k, h.late ..⟩
  case check t =>
    obtain ⟨j, a⟩ := (h.same (d := settle c)).allFolds t
    refine ⟨j, ?_⟩
    show Twins j (runCheck t c).2
    rw [runCheck_new]
    generalize (Full.allFolds (settle c) t).2 = x at *
    exact a
  case grow =>
    obtain ⟨⟨-, a⟩, b⟩ := f.settle.turnedAll
    have := f.settle.regions_le; have := f.small
    have e : (Full.grow c).2.plan.regions.val = _ := (congrArg (·.val) (grow_same c).2.2.2.2.2.2.2.2.2.2.1).trans (vec_val (by rw [b]; omega))
    refine ⟨_, (Kin.change (x := (Full.grow c).2.«name») ⟨h.1, fun x => absurd x (lt_irrefl _)⟩ (e ▸ b) fun i hi => ?_ :)⟩
    rw [e]; exact ⟨(a i (b ▸ hi)).2.1, (a i (b ▸ hi)).2.2.1⟩
  all_goals exact ⟨k, h.same⟩
end Twins
theorem Built.twins (h : Built c n) : ∃ k, Twins k c := by
  induction h with
  | new t p m | run t U fixed folds m => exact ⟨0, by simp [Twins, Kin, Full.run, Build.need, Build.new]⟩
  | call x b a _ _ ih | within x b a _ _ _ _ ih => exact ih.elim fun _ y => y.call b.firm.1 x a

/-! ## Ranges -/
theorem range_of {G H : Region} (h1 : H.«name» = G.«name») (h2 : H.unit = G.unit) : rangeOf H = rangeOf G := by unfold rangeOf; rw [h1, h2]
theorem range_lt {G : Region} (h : G.«name».2.val < 2 ^ 16) : rangeOf G < 2 ^ 18 := by unfold rangeOf; split <;> omega
theorem ranged_fold [Mode] (W : Words64) {l : List Region} (hl : Laid l n) (hn : (l.map fun H => H.len.val + 1).sum < 2 ^ 32)
    (hr : ∀ r < l.length, rangeOf l[r]! < 2 ^ 18 ∧ ∀ i ∈ l[r]!.copy, rangeOf l[i.val]! = rangeOf l[r]!) :
    ∀ (k : ℕ) (done : List Region), done.length + k = l.length → Turned l n done → (∀ i < done.length, done[i]!.start.val / 2 ^ 32 = rangeOf l[i]!) →
    ∀ i < l.length, ((l.drop done.length).foldl (fun done G => done ++ [turned done G]) done)[i]!.start.val / 2 ^ 32 = rangeOf l[i]!
  | 0, done, e, _, y => by rw [List.drop_of_length_le (by omega)]; exact fun i hi => y i (by omega)
  | k + 1, done, e, h, y => by
    have hd : done.length < l.length := by omega
    have := ranged_fold W hl hn hr k (done ++ [turned done l[done.length]!]) (by simp; omega) (h.next hl hn hd) fun i hi => ?_
    · rw [List.drop_eq_getElem_cons hd, List.foldl_cons, ← getElem!_pos l _ hd]
      simpa using this
    by_cases o : i < done.length
    · rw [get_left _ o]; exact y i o
    obtain rfl : i = done.length := by simp at hi; omega
    rw [Build.getElem!_snoc]
    obtain ⟨a, b⟩ := hr _ hd
    cases hc : l[done.length]!.copy with
    | some j =>
      unfold turned
      rw [hc, ← b j hc]
      exact y _ ((hl _ hd).2.2.1 j hc)
    | none =>
      obtain ⟨x, e1, e2, e3⟩ := h.start hl hd hc
      have top := sum_take_mono hd.le le_rfl
      rw [List.take_length] at top
      rw [e1, Build.Code.word_wide W (by omega)]; omega
/-- The regions that grow has turned start in their ranges. -/
def Ranges (c : Program) : Prop := c.refused = false → ∀ r < c.growth.regions.val, (region c.plan r).start.val / 2 ^ 32 = rangeOf (region c.plan r)
theorem Ranges.marks [Mode] (t : Ranges c) (h : Firm c n) (a : Marks c d m) : Ranges d := fun ok r hr => by
  rw [a.fixed.2.1] at hr
  have o := hr.trans_le h.grown.2.2.2.1
  have x := a.regions r (o.trans_le a.wider.regions)
  rw [if_pos o] at x
  rw [x.2, range_of (a.wider.parts o).2.2.2.2.2.2.1 (a.wider.parts o).2.2.1]
  exact t (a.refused ok) r hr
theorem Ranges.grow (W : Words64) (b : Built c n) (t : Ranges c) : Ranges (grow c).2 := fun ok r hr => by
  have h := b.firm.1
  have x := ripe_of h b.both.2 b.ordered ok
  have a := (Marks.refl h.under).settle (by have := h.small; omega)
  have near := (b.both.2.marks h a x.refused).near.2
  have g := (b.ruled.settle h x.refused).1.regions.regions
  obtain ⟨k, tw⟩ := b.twins
  replace tw : Twins k (settle c) := tw.same
  replace t := t.marks h a x.refused
  have e := (grow_same c).2.2.2.2.2.2.2.2.2.2.1
  have hs := h.settle
  generalize settle c = s at *
  generalize (Full.grow c).2 = d at *
  rw [x.closed.1] at hr
  have gr := hs.grown.2.2.2.1
  have l : (s.plan.regions.val.take s.growth.regions.val).length = s.growth.regions.val := by simpa using gr
  have y := ranged_fold W hs.laid hs.lens_lt (fun i hi => ⟨range_lt (of_far (near i hi).1), fun j hj =>
      range_of (tw.1 i hi j hj ((hs.regions i hi).2.2.1 j hj)) ((g i hi).2.2.1 j hj)⟩)
    (s.plan.regions.val.length - s.growth.regions.val) _ (by omega) (.take hs.laid gr)
    (fun i hi => by rw [← prefix_get (List.take_prefix ..) hi]; exact t i (l ▸ hi)) r hr
  rw [l] at y
  have v : (place s).plan.regions.val = _ := vec_val (by have := hs.regions_le; have := hs.small; rw [hs.turnedAll.2]; omega)
  rw [range_of (x.settles.wider.parts hr).2.2.2.2.2.2.1 (x.settles.wider.parts hr).2.2.1, region, e, v]
  exact y
theorem Ranges.call (W : Words64) (b : Built c n) (x : Call) (hx : x.Ok c) (hc : n + x.cost c < 2 ^ 31) (t : Ranges c) : Ranges (x.next c) := by
  have h := b.firm.1
  by_cases h1 : x = .grow
  · subst h1; exact t.grow W b
  by_cases h2 : ∃ i π, x = .named i π
  · obtain ⟨i, π, rfl⟩ := h2
    exact (t.marks h (((Marks.refl h.under).need (c.plan.run ∧ π.val < 2 ^ 16)).settle (by have := h.small; omega)) :)
  by_cases h3 : ∃ r, x = .check r
  · obtain ⟨a, rfl⟩ := h3
    obtain ⟨m, y⟩ := check_marks h b.ruled a hc
    have y := t.marks h y
    show Ranges (runCheck a c).2
    rw [runCheck_new]
    generalize (allFolds (settle c) a).2 = x at *
    exact y
  exact t.marks h (h.marks x (h.fine hx) hc h1 (fun i π e => h2 ⟨i, π, e⟩) (not_exists.1 h3))
theorem Built.ranges (W : Words64) (h : Built c n) : Ranges c := by
  induction h with
  | new t p m | run t U fixed folds m => exact fun _ r hr => absurd hr (Nat.not_lt_zero _)
  | call x b a e f ih => exact ih.call W b x a (by omega)
  | within x b a e _ _ _ ih => exact ih.call W b x a e
theorem ranged_holds : Ranged := fun W c ⟨n, b, _, hn⟩ P hP G hG => by
  have b' : Built (grow c).2 _ := b.call .grow trivial le_rfl hn
  obtain ⟨e, ok, -⟩ := grow_plan hP
  have x := ripe_of b.firm.1 b.both.2 b.ordered ok
  have t := (b'.both.2 ok).near.2
  have y := b'.ranges W ok
  have h := b'.firm.1
  rw [x.closed.1, ← x.settles.same.2.2.2.2] at y
  subst e
  generalize (grow c).2 = d at *
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hG
  have s := sum_take_mono (l := d.plan.regions.val) (j := i + 1) hi le_rfl
  rw [List.take_length, sum_take _ _ _ hi, Finset.sum_range_succ, ← sum_take (fun H : Region => H.len.val + 1) _ i hi.le] at s
  have u := blocksOf_le (h.regions i hi).1 (region d.plan i).len.val
  have v := (t i hi).2.2
  have w := h.lens_lt
  have z := y i hi
  rw [Proof.region_eq hi]
  change _ + ((region d.plan i).len.val + 1) ≤ _ at s
  exact ⟨of_far (t i hi).1, by omega, by omega⟩

end Refine.SeedEngine.Batch.Full
