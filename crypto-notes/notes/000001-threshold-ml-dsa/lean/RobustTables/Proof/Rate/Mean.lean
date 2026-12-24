import RobustTables.Proof.Rate.MeanTools
import MoulinTables.Proof.Known

/-! # The mean of the sum of a gauge -/
noncomputable section
namespace RobustTables.Rate
namespace Mean
open Common Common.KeyOnly MoulinTables Finset Function Classical
open MoulinCores (bits)
open scoped ENNReal
variable {p : Profile} (key : Key) (D : Draws p) (G : Gauge p) (Q N : ℕ)

/-- Some kit has a large known error. -/
def Bad (s : Faces p) : Prop := ∃ κ, ∃ φ ∈ s.faces κ, ¬ φ.Small
/-- The potential. -/
def pot (u : Ghost p) (s : Faces p) (T : Tab (Cell.Val (p := p))) : ℝ≥0∞ :=
  if #u.tried ≤ Q ∧ #u.lists ≤ Q then if Bad s then 18 * Q else sums key G Q u.tried u.lists s T else 0
/-- The record allows that this cell was read. -/
def Read (u : Ghost p) : Cell p → Prop
  | .nonce a => .attempt a ∈ u.opened | .kit κ => .kit κ ∈ u.opened | .coin n => .coin n ∈ u.opened | _ => True
/-- The item has shown. -/
def Shown (s : Faces p) : Item → Prop | .attempt a => s.covers a ≠ none | .kit κ => s.faces κ ≠ none | .coin n => n ∈ s.coins
/-- The invariant, with `n` calls left. -/
structure Inv (n : ℕ) (u : Ghost p) (s : Faces p) (T : Tab (Cell.Val (p := p))) : Prop where
  size : Tab.size T + (2 * n : ℕ) ≤ N
  made : ∀ y, y ∈ u.made ↔ Shown s y
  read : ∀ z, T z ≠ none → Read u z
  tried : ∀ a ∈ u.tried, .attempt a ∈ u.made
  lists : ∀ l ∈ u.lists, l.positions.length ≤ 16 ∧ .coin l.coin ∈ u.made ∧ ∀ y ∈ l.items, y ∈ u.made
/-- The calls that make an item. -/
def Makes : Act p → Prop | .inr (.inl (.nonce ..)) | .inr (.inl (.kit ..)) | .inr (.inl (.coin _)) => True | _ => False

variable {key D G Q N} {u : Ghost p} {s : Faces p} {T : Tab (Cell.Val (p := p))} {n : ℕ}
theorem small_read {t : Cell p → Prop} {z : Look p} (h : match z with
    | .hash x => t (.hash x) | .shift κ l i => t (.shift κ l i) | .nonce a => t (.nonce a) | .kit κ => t (.kit κ) | .coin c => t (.coin c)) :
    Small t (fun _ => True) (fromCells key s z) 1 := by
  cases z with
  | hash | shift => exact ⟨h, one_pos, fun _ => trivial⟩
  | nonce a => simp only [fromCells]; cases s.covers a; exacts [trivial, ⟨h, one_pos, fun _ => trivial⟩]
  | kit κ => simp only [fromCells]; cases s.faces κ; exacts [trivial, ⟨h, one_pos, fun _ => trivial⟩]
  | coin c => simp only [fromCells]; split_ifs; exacts [⟨h, one_pos, fun _ => trivial⟩, trivial]
/-- A call that makes no item keeps what has shown, and reads at most two cells that the record allows. -/
theorem small_late (u : Ghost p) (x : Act p) (h : ¬ Makes x) : Small (Read (u.note x)) (·.2 = s) (lateBy key D x s) 2 := by
  rcases x with z | x | y
  · exact ⟨trivial, two_pos, fun _ => rfl⟩
  · cases x with
    | key => exact rfl
    | nonce | kit | coin => exact (h trivial).elim
    | commit a C v => exact Small.bind (n := 1) (m := 1) (small_read (z := .nonce a) (Set.mem_insert ..)) fun _ _ _ => rfl
    | plus => exact ⟨trivial, two_pos, fun _ => rfl⟩
    | complete l => exact Small.mono (n := 1) (Small.map (small_read (z := .coin l.coin) (Set.mem_insert ..)) fun _ _ => rfl) one_le_two
    | mask a κ c | verdict a κ c =>
      exact Small.bind (n := 1) (m := 1) (small_read (z := .nonce a) (Set.mem_insert ..)) fun _ _ =>
        Small.bind (n := 1) (m := 0) (small_read (z := .kit κ) (Set.mem_insert_of_mem _ (Set.mem_insert ..))) fun _ _ => rfl
  · cases y with
    | attempt a => exact Small.mono (n := 1) (Small.map (small_read (z := .nonce a) (Set.mem_insert ..)) fun _ _ => rfl) one_le_two
    | kit κ => exact Small.mono (n := 1) (Small.map (small_read (z := .kit κ) (Set.mem_insert ..)) fun _ _ => rfl) one_le_two
    | coin => exact rfl
theorem read_note (x : Act p) {z} (h : Read u z) : Read (u.note x) z := by
  have : u.opened ⊆ (u.note x).opened := by
    rcases x with z | x | y
    · exact fun _ e => e
    · cases x <;> first | exact fun _ e => e | exact Set.subset_insert .. | exact (Set.subset_insert ..).trans (Set.subset_insert ..)
    · exact Set.subset_insert ..
  cases z <;> first | trivial | exact this h
theorem inv_still {x : Act p} (h : ¬ Makes x) (a : u.Allows x) (i : Inv N (n + 1) u s T) :
    ∀ r ∈ (lawWith (ro Cell.law) (lateBy key D x s) T).support, r.1.2 = s ∧ Inv N n (u.note x) s r.2 := fun r hr => by
  obtain ⟨e, sz, rd⟩ := (small_late u x h).mem Cell.law T r hr
  have made : (u.note x).made = u.made := by
    rcases x with z | x | y
    · rfl
    · cases x <;> first | rfl | exact (h trivial).elim
    · rfl
  refine ⟨e, (add_le_add_left sz _).trans (le_trans (le_of_eq ?_) i.size), made ▸ i.made, fun z hz => (rd z hz).elim (fun e => read_note x (i.read z e)) id,
    fun b hb => made ▸ ?_, fun l hl => made ▸ ?_⟩
  · push_cast; ring
  · rcases x with z | x | y
    · exact i.tried b hb
    · cases x with
      | commit c => exact (mem_insert.1 hb).elim (fun e => e ▸ a.1) (i.tried b)
      | _ => exact i.tried b hb
    · exact i.tried b hb
  · rcases x with z | x | y
    · exact i.lists l hl
    · cases x with
      | complete l' =>
        refine (mem_insert.1 hl).elim (fun e => e ▸ ⟨a.2.2.2.1, a.2.1, fun y hy => ?_⟩) (i.lists l)
        obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        exacts [(a.2.2.2.2.2 x hx).1, (a.2.2.2.2.2 x hx).2.1]
      | _ => exact i.lists l hl
    · exact i.lists l hl
/-- A new attempt or list is paid from what is left under the cap. -/
theorem pot_note (ok : G.Ok key N) {x : Act p} (a : u.Allows x) (i : Inv N n u s T) : pot key G Q (u.note x) s T ≤ pot key G Q u s T := by
  have step {k : ℕ} {v w : ℝ≥0∞} (hk : k + 1 ≤ Q) (h : v ≤ w) : v + w * (Q - (k + 1) : ℕ) ≤ w * (Q - k : ℕ) := by
    rw [show Q - k = Q - (k + 1) + 1 by omega, Nat.cast_add, mul_add, Nat.cast_one, mul_one, add_comm]; gcongr
  rcases x with z | x | y
  · exact le_rfl
  swap; · exact le_rfl
  cases x with
  | commit c =>
    simp only [pot, Ghost.note, card_insert_of_notMem a.2.2]
    split_ifs with h₁ h₂ h₃ h₄ <;> try first | exact le_rfl | exact zero_le | exact (h₃ ⟨by omega, h₁.2⟩).elim | exact (h₄ ⟨by omega, h₁.2⟩).elim
    simp only [sums, sum_insert a.2.2, card_insert_of_notMem a.2.2]
    gcongr ?_ + _ + _
    rw [add_comm (expect ..), add_assoc]
    exact add_le_add_right (step h₁.1 (one_fresh ok ((i.made _).1 a.1) (by_contra fun e => a.2.1 (i.read _ e)))) _
  | complete l =>
    simp only [pot, Ghost.note, card_insert_of_notMem a.1]
    split_ifs with h₁ h₂ h₃ h₄ <;> try first | exact le_rfl | exact zero_le | exact (h₃ ⟨h₁.1, by omega⟩).elim | exact (h₄ ⟨h₁.1, by omega⟩).elim
    simp only [sums, sum_insert a.1, card_insert_of_notMem a.1]
    rw [add_comm (expect key s T (G.val l)), add_assoc (_ + _), add_assoc (_ + _) (∑ l ∈ u.lists, _), add_assoc (∑ l ∈ u.lists, _)]
    refine add_le_add_right (add_le_add_right (step h₁.2 (ok.fresh s T l (le_self_add.trans i.size)
      ⟨(i.made _).1 a.2.1, by_contra fun e => a.2.2.1 (i.read _ e), a.2.2.2.1, a.2.2.2.2.1, fun x hx => ?_⟩)) _) _
    obtain ⟨b, c, d⟩ := a.2.2.2.2.2 x hx
    obtain ⟨φ, e⟩ := Option.ne_none_iff_exists'.1 ((i.made _).1 c)
    exact ⟨(i.made _).1 b, ⟨φ, e, by_contra fun z => h₂ ⟨_, φ, e, z⟩⟩, by_contra fun e => d (i.read _ e)⟩
  | _ => exact le_rfl
theorem mean_still (t : Touch) (ok : G.Ok key N) {x : Act p} (h : ¬ Makes x) (a : u.Allows x) (i : Inv N (n + 1) u s T) :
    mean (lawWith (ro Cell.law) (lateBy key D x s) T) (fun r => pot key G Q (u.note x) r.1.2 r.2) ≤ pot key G Q u s T := by
  rw [mean_congr _ fun r hr => by rw [(inv_still h a i r hr).1]]
  refine le_trans (le_of_eq ?_) (pot_note ok a i)
  unfold pot
  split_ifs
  exacts [mean_const _ _, sums_touch key G Q t _ _ _ _ _, mean_const _ _]

/-! ## New items -/
/-- The faces `s'` show the item `y` beside those of `s`. -/
structure Adds (s s' : Faces p) (y : Item) : Prop where
  shown : ∀ z, Shown s' z ↔ z = y ∨ Shown s z
  covers : ∀ a, .attempt a ≠ y → s'.covers a = s.covers a
  faces : ∀ κ, .kit κ ≠ y → s'.faces κ = s.faces κ
theorem Adds.sums {s' y} (h : Adds s s' y) (ok : G.Ok key N) (hy : y ∉ u.made) (i : Inv N n u s T) :
    sums key G Q u.tried u.lists s' T = sums key G Q u.tried u.lists s T := by
  have ne {z} (e : z ∈ u.made) : z ≠ y := fun c => hy (c ▸ e)
  unfold Mean.sums
  congr 2
  · congr 1
    refine sum_congr rfl fun a ha => ?_
    simp only [expect, one, see, via_map, via_call, fromCells, h.covers a (ne (i.tried a ha))]
  · refine sum_congr rfl fun l hl => ?_
    obtain ⟨-, b, c⟩ := i.lists l hl
    rw [expect, expect, via_only (h' := fromCells key s) (fun z hz => ?_) (ok.only l)]
    cases z with
    | nonce a => simp only [fromCells, h.covers a (ne (c _ hz))]
    | kit κ => simp only [fromCells, h.faces κ (ne (c _ hz))]
    | coin m =>
      obtain rfl : m = l.coin := hz
      simp only [fromCells, if_pos (show l.coin ∈ s.coins from (i.made _).1 b), if_pos (show l.coin ∈ s'.coins from (h.shown (.coin _)).2 (.inr ((i.made _).1 b)))]
    | _ => rfl
theorem Adds.inv {s' y} (h : Adds s s' y) (i : Inv N (n + 1) u s T) : Inv N n { u with made := insert y u.made } s' T :=
  ⟨le_trans (by gcongr; omega) i.size, fun z => by rw [h.shown, ← i.made]; rfl, fun z e => by have := i.read z e; cases z <;> exact this,
    fun a e => .inr (i.tried a e), fun l e => ⟨(i.lists l e).1, .inr (i.lists l e).2.1, fun z hz => .inr ((i.lists l e).2.2 z hz)⟩⟩
theorem Adds.pot {s' y} (h : Adds s s' y) (ok : G.Ok key N) (hy : y ∉ u.made) (i : Inv N n u s T) :
    pot key G Q { u with made := insert y u.made } s' T ≤ pot key G Q u s T + 18 * Q * ind (∃ κ, .kit κ = y ∧ ∃ φ ∈ s'.faces κ, ¬ φ.Small) := by
  unfold Mean.pot
  split_ifs with a b c c
  · exact le_self_add
  · obtain ⟨κ, φ, e, z⟩ := b
    rw [ind_pos ⟨κ, by_contra fun w => c ⟨κ, φ, h.faces κ w ▸ e, z⟩, φ, e, z⟩, mul_one]; exact le_add_self
  · obtain ⟨κ, φ, e, z⟩ := c
    refine (b ⟨κ, φ, ?_, z⟩).elim
    rw [h.faces κ fun w => hy (w ▸ (i.made (.kit κ)).2 (Option.ne_none_iff_exists'.2 ⟨φ, e⟩))]; exact e
  · exact (h.sums ok hy i).le.trans le_self_add
  · exact zero_le
theorem adds_nonce (a r) : Adds s { s with covers := update s.covers a (some r) } (.attempt a) :=
  ⟨fun z => by cases z <;> simp only [Shown, update_apply, Item.attempt.injEq, reduceCtorEq, false_or]; split_ifs <;> simp [*],
    fun b e => update_of_ne (fun c => e (congrArg _ c)) .., fun _ _ => rfl⟩
theorem adds_kit (κ φ) : Adds s { s with faces := update s.faces κ (some φ) } (.kit κ) :=
  ⟨fun z => by cases z <;> simp only [Shown, update_apply, Item.kit.injEq, reduceCtorEq, false_or]; split_ifs <;> simp [*],
    fun _ _ => rfl, fun b e => update_of_ne (fun c => e (congrArg _ c)) ..⟩
theorem adds_coin (c) : Adds s { s with coins := insert c s.coins } (.coin c) :=
  ⟨fun z => by cases z <;> simp [Shown], fun _ _ => rfl, fun _ _ => rfl⟩

/-- One call keeps the invariant, and raises the potential by little in the mean. -/
theorem step (t : Touch) (ok : G.Ok key N) (x : Act p) (a : u.Allows x) (i : Inv N (n + 1) u s T) :
    (∀ r ∈ (lawWith (ro Cell.law) (lateBy key D x s) T).support, Inv N n (u.note x) r.1.2 r.2) ∧
    mean (lawWith (ro Cell.law) (lateBy key D x s) T) (fun r => pot key G Q (u.note x) r.1.2 r.2) ≤ pot key G Q u s T + 18 * Q * .ofReal (bits 340) := by
  by_cases h : Makes x
  swap
  · exact ⟨fun r hr => (inv_still h a i r hr).1 ▸ (inv_still h a i r hr).2, (mean_still t ok h a i).trans le_self_add⟩
  rcases x with z | x | y
  · exact h.elim
  swap; · exact h.elim
  cases x with
  | nonce c known =>
    simp only [lateBy, mean_lawWith_map, mean_lawWith_sample]
    refine ⟨fun r hr => ?_, mean_le _ fun e _ => ((adds_nonce c _).pot ok a i).trans ?_⟩
    · obtain ⟨o, ho, rfl⟩ := mem_lawWith_map.1 hr
      rw [(mem_lawWith_sample.1 ho).2]; exact (adds_nonce c _).inv i
    · rw [ind_neg (by rintro ⟨_, ⟨⟩, _⟩), mul_zero, add_zero]; exact le_self_add
  | kit κ known =>
    simp only [lateBy, mean_lawWith_map, mean_lawWith_sample]
    refine ⟨fun r hr => ?_, (mean_mono _ fun e _ => (adds_kit κ _).pot ok a i).trans ?_⟩
    · obtain ⟨o, ho, rfl⟩ := mem_lawWith_map.1 hr
      rw [(mem_lawWith_sample.1 ho).2]; exact (adds_kit κ _).inv i
    · rw [mean_add, mean_const, mean_mul, mean_unif_prod, mean_comm]
      gcongr
      refine mean_le _ fun e _ => le_trans (mean_ind_mono _ fun υ _ ⟨_, w, φ, c, z⟩ => ?_) ((mean_ind _ _).trans_le ((knownErrors p.seeds).1 known e))
      cases w
      simp only [update_self, Option.mem_def, Option.some.injEq] at c
      exact c ▸ z
  | coin c =>
    simp only [lateBy, mean_lawWith_pure]
    refine ⟨fun r hr => ?_, ((adds_coin c).pot ok a i).trans ?_⟩
    · rw [mem_lawWith_pure.1 hr]; exact (adds_coin c).inv i
    · rw [ind_neg (by rintro ⟨_, ⟨⟩, _⟩), mul_zero, add_zero]; exact le_self_add
  | _ => exact h.elim

theorem run (t : Touch) (ok : G.Ok key N) {α : Type} (S : α → Set Name) (L : α → Set (Listing p)) (c : Steps p α) :
    ∀ {u s T n}, Ruled (fun r u => ↑u.tried = S r ∧ ↑u.lists = L r) c u → Law.Calls (fun _ => true) c n → Inv N n u s T →
    mean (lawWith (ro Cell.law) (c.serve (lateBy key D) s) T) (fun r => expect key r.1.2 r.2 (G.total Q (S r.1.1) (L r.1.1))) ≤
      pot key G Q u s T + n * (18 * Q * .ofReal (bits 340)) := by
  induction c with
  | ret a =>
    intro u s T n ru _ i
    refine (mean_pure _ _).le.trans (le_add_right ?_)
    dsimp only
    rw [← ru.1, ← ru.2, expect_total key G Q t, pot]
    split_ifs with h
    exacts [sums_le ok h.1 h.2 (fun l hl => (i.lists l hl).1) s T, le_rfl, le_rfl]
  | draw μ k ih =>
    intro u s T n ru ca i
    exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b (ru b) (ca b hb) i)
  | ask x k ih =>
    intro u s T n ru ca i
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 ca.1)
    obtain ⟨a, b⟩ := step (D := D) (Q := Q) t ok x ru.1 i
    refine (mean_lawWith_seq _ _ (lateBy key D x s) (fun r => (k r.1).serve (lateBy key D) r.2) T).le.trans
      ((mean_mono _ fun r hr => ih r.1.1 (ru.2 _) (ca.2 _) (a r hr)).trans ?_)
    rw [mean_add_const, Nat.cast_succ, add_mul, one_mul, add_comm (m * _ : ℝ≥0∞), ← add_assoc]
    exact add_le_add_left b _
end Mean
open Common Mean Finset

theorem meanBound_of (t : Touch) : MeanBound := fun p key D G Q n α c S L ok ru ca => by
  rw [lazy_seq]
  refine (run (D := D) (Q := Q) t ok S L c ru ca ⟨?_, fun y => ?_, fun _ e => (e rfl).elim, nofun, nofun⟩).trans (add_le_add_left ?_ _)
  · simp [Tab.size, Tab.dom]
  · cases y <;> simp [Shown]
  · unfold pot
    rw [if_pos (by simp), if_neg (by rintro ⟨_, _, ⟨⟩, _⟩)]
    simp [sums, add_mul, mul_comm (Q : ENNReal)]

end RobustTables.Rate
