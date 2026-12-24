import Refine.SeedEngineFirm.Proof.Sweep
import Refine.SeedEngineFirm.Proof.Sweep.Pass
import Refine.SeedEngineFirm.Statement.Words
/-! # The rows of the words of each class -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.firm.words (Ask Rows)
variable {m size : ℕ} {e : small.Small} {asks : Slice Ask} {wanted : Slice Bool}

/-- The units of the asks of class c that meet a test. -/
def classUnits (m : ℕ) (asks : List Ask) (c : ℕ) (p : ℕ → Prop) : ℕ := ∑ a ∈ range asks.length with classNo asks[a]!.«class» = c ∧ p a, askUnits m asks[a]!
theorem classNo_inj {c d : firm.pads.Class} : classNo c = classNo d ↔ c = d := by cases c <;> cases d <;> simp [classNo]
theorem unitsOf_eq (l : List Ask) (i : ℕ) (p : ℕ → Prop) : unitsOf m l i p = classUnits m l (classNo l[i]!.«class») p := by
  simp only [unitsOf, classUnits, classNo_inj]
theorem classUnits_mono {l : List Ask} {c : ℕ} {p q : ℕ → Prop} (h : ∀ a < l.length, p a → q a) : classUnits m l c p ≤ classUnits m l c q :=
  sum_le_sum_of_subset fun a ha => by simp only [mem_filter, mem_range] at ha ⊢; exact ⟨ha.1, ha.2.1, h a ha.1 ha.2.2⟩
theorem classUnits_none {l : List Ask} {c : ℕ} {p : ℕ → Prop} (h : ∀ a < l.length, ¬ p a) : classUnits m l c p = 0 :=
  sum_eq_zero fun a ha => by simp only [mem_filter, mem_range] at ha; exact absurd ha.2.2 (h a ha.1)
theorem classUnits_dvd {l : List Ask} {c n : ℕ} {p : ℕ → Prop} (h : ∀ a < l.length, classNo l[a]!.«class» = c → n ∣ askUnits m l[a]!) : n ∣ classUnits m l c p :=
  dvd_sum fun a ha => h a (mem_range.1 (mem_filter.1 ha).1) (mem_filter.1 ha).2.1
theorem classUnits_ge {l : List Ask} {c a : ℕ} {p : ℕ → Prop} (h : a < l.length) (e : classNo l[a]!.«class» = c) (hp : p a) : askUnits m l[a]! ≤ classUnits m l c p :=
  single_le_sum (f := fun a => askUnits m l[a]!) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_range.2 h, e, hp⟩)
theorem classUnits_congr {l : List Ask} {c : ℕ} {p q : ℕ → Prop} (h : ∀ a < l.length, p a ↔ q a) : classUnits m l c p = classUnits m l c q :=
  le_antisymm (classUnits_mono fun a ha => (h a ha).1) (classUnits_mono fun a ha => (h a ha).2)
theorem classUnits_add {l : List Ask} {c i : ℕ} {p q : ℕ → Prop} (hi : i < l.length) (hp : ¬ p i) (h : ∀ a < l.length, a ≠ i → (q a ↔ p a)) :
    classUnits m l c q = classUnits m l c p + if classNo l[i]!.«class» = c ∧ q i then askUnits m l[i]! else 0 := by
  rw [classUnits, classUnits, sum_filter, sum_filter, ← add_sum_erase _ _ (mem_range.2 hi), ← add_sum_erase _ _ (mem_range.2 hi), if_neg (c := _ ∧ p i) (fun d => hp d.2),
    zero_add, add_comm, sum_congr rfl fun a ha => if_congr (and_congr_right fun _ => h a (mem_range.1 (mem_of_mem_erase ha)) (ne_of_mem_erase ha)) rfl rfl]
theorem askUnits_le (hm : Degree m) {a : Ask} (h : a.«class» ≠ .Large) : askUnits m a ≤ 8 * (a.count.val + 8) ∧ (0 < a.count.val → 0 < askUnits m a) ∧
    (classNo a.«class» = 2 → 3 ∣ askUnits m a) ∧ classNo a.«class» < 4 ∧ unitClass (askRing a) = classNo a.«class» := by
  obtain ⟨m2, m8, -⟩ := hm.bounds
  have := Nat.mul_le_mul_right ((a.count.val + 7) / 8) m8
  have := Nat.mul_le_mul_right ((a.count.val + 7) / 8) m2
  have := Nat.mul_le_mul_right a.count.val m8
  have := Nat.mul_le_mul_right a.count.val m2
  unfold askUnits askRing
  cases e : a.class <;> simp only [e, classNo, unitRing, rowUnits, unitClass, if_true, ne_eq, not_true_eq_false] at h ⊢ <;>
    exact ⟨by omega, by omega, by omega, by omega, trivial⟩
theorem classUnits_lt (hm : Degree m) {l : List Ask} (h : ∀ a ∈ l, a.«class» ≠ .Large) (hs : (l.map fun a => a.count.val + 8).sum < cap) (c p) :
    classUnits m l c p < 2 ^ 35 := by
  have : classUnits m l c p ≤ ∑ a ∈ range l.length, 8 * (l[a]!.count.val + 8) :=
    (sum_le_sum_of_subset (filter_subset ..)).trans (sum_le_sum fun a ha => (askUnits_le hm (get_of_all h (mem_range.1 ha))).1)
  rw [← mul_sum, ← Draw.sum_map_range l fun a => a.count.val + 8] at this
  unfold cap at hs; omega
theorem class_no (W : Words64) (c : firm.pads.Class) : lift (IScalar.hcast .Usize (read_discriminant c)) ⦃ r => r.val = classNo c ⦄ := by
  cases c <;> simp [lift, read_discriminant, firm.pads.Class.read_discriminant, classNo, show System.Platform.numBits = 64 from W]
theorem ring_at (c : Usize) (h : c.val < 4) : Array.index_usize firm.words.RINGS c ⦃ r => r = unitRing c.val ⦄ :=
  spec_mono (Residue.at_spec _ c h) fun r hr => by rw [hr]; unfold firm.words.RINGS; interval_cases c.val <;> rfl

/-- The asks that come before ask i on s slots. -/
def Before (l : List Ask) (s i a : ℕ) : Prop := askSpan l[a]! < s ∨ askSpan l[a]! = s ∧ a < i
/-- The rows after the asks in D are taken. -/
structure RowsAt (m size : ℕ) (l : List Ask) (wanted : List Bool) (D : ℕ → Prop) (r : Rows) : Prop where
  lens : r.lens.val.length = 4 ∧ ∀ c < 4, (r.lens.val[c]!).val.length = size - 1 ∧
    ∀ x < size - 1, ((r.lens.val[c]!).val[x]!).val = classUnits m l c fun a => D a ∧ askSpan l[a]! + x < size
  place : r.«at».val.length = l.length ∧ ∀ a < l.length, D a → (r.«at».val[a]!).val = classUnits m l (classNo l[a]!.«class») (Before l (askSpan l[a]!) a)
  used : ∀ c < 4, r.used.val[c]! = true ↔ ∃ a < l.length, D a ∧ classNo l[a]!.«class» = c ∧ wanted[a]! = true ∧ 0 < l[a]!.count.val
theorem RowsAt.congr {l w D D' r} (h : RowsAt m size l w D r) (e : ∀ a < l.length, D' a ↔ D a) : RowsAt m size l w D' r :=
  ⟨⟨h.lens.1, fun c hc => ⟨(h.lens.2 c hc).1, fun x hx => ((h.lens.2 c hc).2 x hx).trans (classUnits_congr fun a ha => by rw [e a ha])⟩⟩,
    ⟨h.place.1, fun a ha d => h.place.2 a ha ((e a ha).1 d)⟩, fun c hc => (h.used c hc).trans (exists_congr fun a => and_congr_right fun ha => by rw [e a ha])⟩
theorem lengthen_spec (l : Slice Usize) (n k : Usize) (h : n.val ≤ l.val.length) (hk : ∀ x < n.val, (l.val[x]!).val + k.val ≤ Usize.max) : firm.words.lengthen l n k
    ⦃ r => r.val.length = l.val.length ∧ ∀ x, (r.val[x]!).val = (l.val[x]!).val + if x < n.val then k.val else 0 ⦄ := by
  unfold firm.words.lengthen firm.words.lengthen_loop
  refine spec_mono (each_loop _ (fun j (v : Usize) => v.val = (l.val[j]!).val + k.val) n l h ?_ ?_) fun r h =>
    ⟨h.1, fun j => by split; exacts [h.2.1 j ‹_›, by rw [h.2.2 j (by omega)]; rfl]⟩
  · intro i it it' u hi nx lu g
    simp only [firm.words.lengthen_loop.body, nx, bind_tc_ok]
    refine spec_bind (at_slice u i (by omega)) fun a ha => ?_
    have := hk _ hi
    rw [← g, ← ha] at this
    step as ⟨b, hb⟩
    step as ⟨s, hs⟩
    exact ⟨_, by rw [hs], by rw [hb, ha, g]⟩
  · intro it it' y nx
    simp only [firm.words.lengthen_loop.body, nx, bind_tc_ok]; rfl
theorem take_row (W : Words64) (he : IsSmall e m) {l : List Ask} {w : List Bool} (h1 : ∀ a ∈ l, a.«class» ≠ .Large) (h2 : (l.map fun a => a.count.val + 8).sum < cap)
    (r : Rows) (i n : Usize) (hi : i.val < l.length) (hs : 1 ≤ askSpan l[i.val]! ∧ askSpan l[i.val]! < size) (hn : n.val = size - askSpan l[i.val]!)
    (h : RowsAt m size l w (Before l (askSpan l[i.val]!) i.val) r) :
    Rows.take r e i l[i.val]! w[i.val]! n ⦃ RowsAt m size l w (Before l (askSpan l[i.val]!) (i.val + 1)) ⦄ := by
  have := umax W
  obtain ⟨u1, -, -, u4, -⟩ := askUnits_le he.1 (get_of_all h1 hi)
  have cnt : l[i.val]!.count.val < cap := by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : Ask => a.count.val + 8) (getElem!_pos l i.val hi ▸ List.getElem_mem hi : l[i.val]! ∈ l))
    omega
  unfold cap at cnt
  have not : ¬ Before l (askSpan l[i.val]!) i.val i.val := by simp [Before]
  have next (a) (ha : a ≠ i.val) : Before l (askSpan l[i.val]!) (i.val + 1) a ↔ Before l (askSpan l[i.val]!) i.val a := by simp only [Before]; omega
  have now : Before l (askSpan l[i.val]!) (i.val + 1) i.val := by simp [Before]
  obtain ⟨l1, l2⟩ := h.lens
  have l3 := h.place.1
  unfold Rows.take
  refine spec_bind (class_no W _) fun c ec => ?_
  obtain ⟨g1, g2⟩ := l2 c.val (by omega)
  refine spec_bind (cell_spec r.lens c (by omega)) fun v ev => spec_bind (cell_spec v 0#usize (by rw [ev, g1]; simp; omega)) fun a ea => ?_
  step as ⟨_, b1, _, hb1⟩
  step as ⟨v1, b2, ev1, hb2⟩
  rw [← getElem!_pos r.lens.val c.val (by omega)] at ev1
  refine spec_bind (Polys.lend_vec _) fun ⟨s, b3⟩ ⟨gs, hb3⟩ => spec_bind (ring_at c (by omega)) fun rg er => spec_bind (row_spec W he rg _ true (by omega)) fun k ek => ?_
  replace ek : k.val = askUnits m l[i.val]! := by rw [ek, er, ec]; rfl
  rw [ev1] at gs
  refine spec_bind (lengthen_spec s n k (by rw [gs]; omega) fun x hx => by
    have := classUnits_lt he.1 h1 h2 c.val fun a => Before l (askSpan l[i.val]!) i.val a ∧ askSpan l[a]! + x < size
    rw [gs, g2 x (by omega)]; omega) fun s1 ⟨ls, g3⟩ => spec_bind (Pₘ := fun z : alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec Usize × Bool =>
      z.1 = b2 (b3 s1) ∧ z.2.1 = b1 a ∧ (z.2.2 = true ↔ w[i.val]! = true ∧ 0 < l[i.val]!.count.val)) (by split <;> simp [*]) ?_
  rintro ⟨_, _, b⟩ ⟨rfl, rfl, hb⟩
  dsimp only at hb
  refine spec_bind (Residue.at_spec _ c (by simp; omega)) fun o eo => ?_
  step as ⟨us, eu⟩
  refine ⟨⟨by simp [hb2, l1], fun d hd => ?_⟩, ⟨by simp [hb1, l3], fun a' ha' d => ?_⟩, fun d hd => ?_⟩ <;> dsimp only
  · rw [hb2, alloc.vec.Vec.set_val_eq, get_set _ (by omega)]
    have add (x) := classUnits_add (m := m) (c := d) (p := fun a => Before l (askSpan l[i.val]!) i.val a ∧ askSpan l[a]! + x < size)
      (q := fun a => Before l (askSpan l[i.val]!) (i.val + 1) a ∧ askSpan l[a]! + x < size) hi (fun d => not d.1) fun a _ ha => by rw [next a ha]
    split
    · subst d
      refine ⟨by rw [hb3, ls, gs, g1], fun x hx => ?_⟩
      rw [hb3, g3, gs, g2 x hx, add, ek]
      by_cases d : x < n.val
      · rw [if_pos d, if_pos ⟨ec.symm, now, by omega⟩]
      · rw [if_neg d, if_neg (by omega)]
    · exact ⟨(l2 d hd).1, fun x hx => by rw [(l2 d hd).2 x hx, add, if_neg (by omega), add_zero]⟩
  · rw [hb1, alloc.vec.Vec.set_val_eq, get_set _ (by omega)]
    split
    · subst a'
      rw [ea, ev, ← ec]
      exact (g2 0 (by omega)).trans (classUnits_congr fun a _ => and_iff_left_of_imp fun d => by unfold Before at d; omega)
    · exact h.place.2 a' ha' ((next a' ‹_›).1 d)
  · rw [eu, set_get _ _ _ _ (by simp; omega)]
    have := h.used d hd
    refine ⟨fun p => ?_, fun ⟨a, ha, p1, p2⟩ => ?_⟩
    · split at p
      · subst d
        rcases Bool.or_eq_true _ _ ▸ p with p | p
        · obtain ⟨a, ha, p1, p2⟩ := this.1 (eo ▸ p)
          exact ⟨a, ha, p1.imp_right (And.imp_right Nat.lt_succ_of_lt), p2⟩
        · exact ⟨_, hi, now, ec.symm, hb.1 p⟩
      · obtain ⟨a, ha, p1, p2⟩ := this.1 p
        exact ⟨a, ha, p1.imp_right (And.imp_right Nat.lt_succ_of_lt), p2⟩
    · by_cases f : a = i.val
      · subst f; rw [if_pos (by omega), hb.2 p2.2, Bool.or_true]
      · have := this.2 ⟨a, ha, (next a f).1 p1, p2⟩
        split
        · subst d; rw [eo, this, Bool.true_or]
        · exact this
theorem rows_new (W : Words64) (he : IsSmall e m) (f size : Usize) (h0 : 1 ≤ size.val) (hf : f.val < 32) (h1 : ∀ a ∈ asks.val, a.«class» ≠ .Large ∧ 1 ≤ askSpan a ∧
    askSpan a ≤ f.val + 1 ∧ askSpan a < size.val) (h2 : (asks.val.map fun a => a.count.val + 8).sum < cap) (hw : asks.val.length ≤ wanted.val.length) :
    Rows.new e f size asks wanted ⦃ RowsAt m size.val asks.val wanted.val fun _ => True ⦄ := by
  have := umax W
  unfold Rows.new
  step as ⟨i, ei⟩
  refine spec_bind (fromElem_spec _ _ rfl i) fun v hv => spec_bind (fromElem_spec _ _ (vecClone_eq _ (fun _ => rfl) v) _) fun v1 hv1 =>
    spec_bind (fromElem_spec _ _ rfl _) fun v2 hv2 => ?_
  step as ⟨i2, e2⟩
  unfold Rows.new_loop
  refine index_loop _ (fun s (r : Rows) => RowsAt m size.val asks.val wanted.val (Before asks.val s 0) r) _ _ _ _ (by simp; omega) ?_ ?_ ?_
  · have none (a) (ha : a < asks.val.length) : ¬ Before asks.val (1#usize).val 0 a := by
      have := (get_of_all h1 ha).2.1
      show ¬ (_ < 1 ∨ _ ∧ a < 0)
      omega
    refine ⟨⟨by simp [hv1], fun c hc => ?_⟩, ⟨by simp [hv2], fun a ha d => absurd d (none a ha)⟩, fun c hc =>
      iff_of_false (by rw [Gr.repeat_at _ _ hc]; simp) fun ⟨a, ha, d, _⟩ => none a ha d⟩
    rw [hv1, get_rep _ (by simpa using hc), hv]
    exact ⟨by simp [ei], fun x _ => (zero_rep rfl _ _).trans (sum_eq_zero fun a ha => by
      simp only [mem_filter, mem_range] at ha; exact absurd ha.2.2.1 (none a ha.1)).symm⟩
  · intro s it it' r hs nx g
    simp only [Rows.new_loop.body, nx, bind_tc_ok]
    refine spec_bind (Pₘ := RowsAt m size.val asks.val wanted.val (Before asks.val (s.val + 1) 0)) ?_ fun r' h => (spec_ok _).2 ⟨_, rfl, h⟩
    unfold Rows.span Rows.span_loop
    refine index_loop _ (fun i (r : Rows) => RowsAt m size.val asks.val wanted.val (Before asks.val s.val i) r) _ _ _ _ (by simp) g ?_ ?_
    · intro i it it' r hi nx g
      have hi : i.val < asks.val.length := hi
      simp only [Rows.span_loop.body, nx, bind_tc_ok]
      refine spec_bind (at_slice asks i hi) fun a ea => ?_
      have es : a.slots.2.val = askSpan asks.val[i.val]! := by rw [ea]; rfl
      generalize a.slots = σ at es
      obtain ⟨σ1, σ2⟩ := σ
      rw [uncurry_apply_pair]
      split <;> rename_i c
      · subst c
        have := get_of_all h1 hi
        dsimp only at es
        refine spec_bind (at_slice asks i hi) fun a1 e1 => spec_bind (at_slice wanted i (by omega)) fun b eb => ?_
        step as ⟨n, en⟩
        rw [e1, eb, es]
        exact spec_bind (take_row W he (fun a ha => (h1 a ha).1) h2 r i n hi ⟨this.2.1, this.2.2.2⟩ (es ▸ en) (es ▸ g)) fun r' h => (spec_ok _).2 ⟨_, rfl, h⟩
      · refine (spec_ok _).2 ⟨_, rfl, g.congr fun a _ => ?_⟩
        have : askSpan asks.val[i.val]! ≠ s.val := fun d => c (UScalar.eq_of_val_eq (es.trans d))
        by_cases d : a = i.val <;> simp only [Before, d] <;> omega
    · intro it it' r nx g
      simp only [Rows.span_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g.congr fun a ha => by have : asks.len.val = asks.val.length := rfl; simp only [Before]; omega⟩
  · intro it it' r nx g
    simp only [Rows.new_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g.congr fun a ha => iff_of_true trivial (.inl (by have := get_of_all h1 ha; omega))⟩
theorem trim_spec (v : alloc.vec.Vec Usize) (h : 0 < (v.val[0]!).val) : firm.words.trim v
    ⦃ r => 0 < r.val.length ∧ r.val.length ≤ v.val.length ∧ ∀ x : ℕ, (r.val[x]!).val = (v.val[x]!).val ⦄ := by
  unfold firm.words.trim firm.words.trim_loop
  refine loop.spec_decr_nat (·.val.length) (fun r => r.val.length ≤ v.val.length ∧ ∀ x : ℕ, (r.val[x]!).val = (v.val[x]!).val) _ _ _ ?_ ⟨le_rfl, fun _ => rfl⟩
  rintro r ⟨l, g⟩
  have pos : 0 < r.val.length := by by_contra c; rw [← g, getElem!_neg r.val 0 c] at h; simp at h
  unfold firm.words.trim_loop.body
  step as ⟨i, ei⟩
  have ei : i.val = r.val.length - 1 := ei
  refine spec_bind (cell_spec r i (by omega)) fun a ea => ?_
  split <;> rename_i c
  · step as ⟨o, r', _, hr⟩
    refine ⟨by simp [hr]; omega, fun x => ?_, by simp [hr]; omega⟩
    rw [← g, hr, List.dropLast_eq_take]
    by_cases d : x < r.val.length - 1
    · rw [get_take _ d]
    · rw [getElem!_neg _ x (by simp; omega)]
      by_cases d' : x = i.val
      · rw [d', ← ea, c]; rfl
      · rw [getElem!_neg _ x (by omega)]
  · exact (spec_ok _).2 ⟨pos, l, g⟩

end Refine.SeedEngineFirm.Proof.Pass
