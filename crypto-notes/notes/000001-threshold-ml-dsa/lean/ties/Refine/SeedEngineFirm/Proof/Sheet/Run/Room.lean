import Refine.SeedEngineFirm.Proof.Sheet.Run.Tests
import Refine.SeedEngineFirm.Proof.Sheet.Run.Kinds
/-! # The entries that the rows of vectors add -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open seed_engine.program.firm (Test)
open Common (Bytes)
open Prove (Rows Book)
variable {α β : Type} {c : Scene} {l : Load}

/-- The step adds n entries at most, and its result meets Q. -/
def Adds (m : Rowing α) (n : ℕ) (Q : α → Prop) : Prop := ∀ w y, m w = some y → entries y.2.book ≤ entries w.book + n ∧ ∀ a, y.1 = .ok a → Q a
namespace Adds
theorem bind {m : Rowing α} {f : α → Rowing β} {a b Q Q'} (h : Adds m a Q) (hf : ∀ x, Q x → Adds (f x) b Q') : Adds (m >>= f) (a + b) Q' := fun w y e => by
  obtain ⟨_, _, k, rfl⟩ | ⟨x, w', k, e⟩ := then_some e
  · exact ⟨(h _ _ k).1.trans (by omega), nofun⟩
  · have := hf x ((h _ _ k).2 x rfl) _ _ e
    exact ⟨this.1.trans (by have := (h _ _ k).1; dsimp only at this; omega), this.2⟩
theorem mono {m : Rowing α} {a b Q} (h : Adds m a Q) (hb : a ≤ b) : Adds m b Q := fun w y e => ⟨(h w y e).1.trans (by omega), (h w y e).2⟩
theorem pure {a : α} {Q : α → Prop} (h : Q a) : Adds (pure a) 0 Q := fun _ _ e => by cases e; exact ⟨Nat.le_add_right .., fun _ e => by cases e; exact h⟩
theorem throw (e : Abort) {Q : α → Prop} : Adds (throw e) 0 Q := fun _ _ e => by cases e; exact ⟨Nat.le_add_right .., nofun⟩
theorem modify {f : Making → Making} {n} (h : ∀ w, entries (f w).book ≤ entries w.book + n) : Adds (modify f) n fun _ => True :=
  fun w _ e => by cases e; exact ⟨h w, fun _ _ => trivial⟩
theorem except {x : Except Abort α} {Q : α → Prop} (h : ∀ a, x = .ok a → Q a) : Adds (liftM x) 0 Q := fun _ _ e => by
  cases x <;> cases e <;> exact ⟨Nat.le_add_right .., fun a e => h a e⟩
theorem map {m : Rowing α} (f : α → β) {n Q} (h : Adds m n fun a => Q (f a)) : Adds (f <$> m) n Q := by rw [map_eq_pure_bind]; exact h.bind fun _ => pure
theorem forM {l : List α} {f : α → Rowing Unit} {g : α → ℕ} (h : ∀ a ∈ l, Adds (f a) (g a) fun _ => True) : Adds (l.forM f) (l.map g).sum fun _ => True := by
  induction l with
  | nil => exact pure trivial
  | cons a l ih => exact (h a (by simp)).bind fun _ _ => ih fun b hb => h b (by simp [hb])
/-- Each step adds g a entries, counted with the size s of its result. -/
theorem mapM {l : List α} {f : α → Rowing β} {g : α → ℕ} {s : β → ℕ} (h : ∀ a ∈ l, ∃ n, n ≤ g a ∧ Adds (f a) n fun b => n + s b ≤ g a) :
    ∃ n, n ≤ (l.map g).sum ∧ Adds (l.mapM f) n fun bs => n + (bs.map s).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact ⟨0, le_rfl, pure le_rfl⟩
  | cons a l ih =>
    obtain ⟨n, h1, h2⟩ := h a (by simp)
    obtain ⟨k, h3, h4⟩ := ih fun b hb => h b (by simp [hb])
    rw [List.mapM_cons]
    exact ⟨n + (k + 0), by simp; omega, h2.bind fun _ p => h4.bind fun _ q => pure (by simp; omega)⟩
theorem ite {p : Prop} [Decidable p] {a b : Rowing α} {n Q} (h : Adds a n Q) (h' : Adds b n Q) : Adds (if p then a else b) n Q := by split <;> assumption
end Adds

theorem range_sum (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := rfl
theorem sum_swap (L : List α) (s : Finset β) (f : α → β → ℕ) : ∑ i ∈ s, (L.map (f · i)).sum = (L.map fun a => ∑ i ∈ s, f a i).sum := by
  induction L <;> simp [Finset.sum_add_distrib, *]
theorem filterMap_le {L : List α} {f : α → Option β} {g : β → ℕ} {h : α → ℕ} (e : ∀ a ∈ L, ∀ y ∈ f a, g y ≤ h a) : ((L.filterMap f).map g).sum ≤ (L.map h).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have := ih fun b hb => e b (by simp [hb])
    have := e a (by simp)
    cases k : f a <;> simp only [List.filterMap_cons, k, List.map_cons, List.sum_cons, Option.mem_def, Option.some.injEq, forall_eq'] at * <;> omega
theorem eraseDups_sub [BEq α] : ∀ L : List α, L.eraseDups.Sublist L
  | [] => by simp
  | a :: L => by
    have := List.length_filter_le (fun b => !b == a) L
    rw [List.eraseDups_cons]; exact ((eraseDups_sub _).trans List.filter_sublist).cons₂ a
  termination_by L => L.length
theorem flatMap_sum (L : List α) (f : α → List ℕ) : (L.flatMap f).sum = (L.map fun a => (f a).sum).sum := by induction L <;> simp [*]
/-- The entries of rows in one ring. -/
def rowSize {R : Type} (r : Rows R) : ℕ := r.lin.length + r.left.length + r.inputs.length
section
variable {R : Type} [CommRing R]
theorem size_row (r : Rows R) (a : R) : rowSize (r.row a) = rowSize r + 1 := by simp [rowSize, Rows.row]; omega
theorem size_product (r : Rows R) (a b : R) : rowSize (r.product a b) = rowSize r + 1 := by simp [rowSize, Rows.product]; omega
theorem size_fold {γ : Type} (L : List γ) {f : Rows R → γ → Rows R} {g : γ → ℕ} (h : ∀ r, ∀ a ∈ L, rowSize (f r a) ≤ rowSize r + g a) (r : Rows R) :
    rowSize (L.foldl f r) ≤ rowSize r + (L.map g).sum := by
  induction L generalizing r with
  | nil => simp
  | cons a L ih => have := ih (fun r b hb => h r b (by simp [hb])) (f r a); have := h r a (by simp); simp at *; omega
theorem size_append (r : Rows R) (y : List (R × R) × R) : rowSize (r.append y) ≤ rowSize r + (y.1.length + 1) := by
  have := size_fold y.1 (g := fun _ => 1) (fun r a _ => (size_product r a.1 a.2).le) r
  rw [Rows.append, size_row]; simp at this; omega
theorem size_rowsOn (r : Rows R) (L : List R) : rowSize (rowsOn r L) ≤ rowSize r + L.length := by
  simpa [rowsOn] using size_fold L (g := fun _ => 1) (fun r a _ => (size_row r a).le) r
end
theorem entries_eq (y : Book) : entries y = rowSize y.k + rowSize y.f + rowSize y.p + rowSize y.a + rowSize y.b + rowSize y.g + y.shorts + y.spent.length +
    (y.grids.map fun g => 1 + g.lin.length + g.outer * g.inner + g.left.length + g.right.length).sum +
    (y.stars.map fun s => 1 + s.lin.length + s.rights.flatten.length + (s.lefts.map (·.2.2.length)).sum).sum := by
  simp only [entries, Book.sizes, rowSize, List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, mul_one, List.flatten_cons, List.flatten_nil,
    List.sum_append, List.sum_cons, List.sum_nil]
  omega

/-- No vector has more lanes than its wire. -/
def Short (P : Plan) (x : Mem) : Prop := ∀ w < P.nodes.val.length, let v := x.points w; let n := (node P w).count.val
  v.ks.length ≤ n ∧ v.qs.length ≤ n ∧ v.ss.length ≤ n ∧ (∀ k, (v.ls k).length ≤ n) ∧ ∀ m k, (lifted m k v).length ≤ n
theorem short_of {P s x} (h : Stands P s x) : Short P x := fun w hw => by
  have := h.points.2 w (h.points.1 ▸ hw)
  generalize s.points.val[w]'(h.points.1 ▸ hw) = d, x.points w = v at this
  cases d <;> cases v <;> simp only [IsVec, Planes] at this <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;> simp_all [elsK, Vec.ks, Vec.qs, Vec.ss, Vec.ls, lifted, pointsZ_length]
  all_goals rename_i l _ e; rw [← e]; first | exact (pointsZ_length ..).le | exact ((List.length_map ..).trans l).le

theorem bitRows_size (lin : List K) (r : Rows K) (h : ∀ a ∈ l.places c.P, (step c.P a.1).ring = .Bit) :
    rowSize (c.bitRows l lin r) ≤ rowSize r + (l.count + ((l.places c.P).map fun a => placeRoom c.P (step c.P a.1)).sum) := by
  let G (a : ℕ × ℕ × ℕ) (i b : ℕ) := if a.2.2 ≤ b * l.count + i ∧ b * l.count + i - a.2.2 < (step c.P a.1).count.val then (step c.P a.1).dot.elim 0 (·.inner.val) else 0
  refine (size_fold _ (g := fun i => ((l.places c.P).map fun a => ∑ b ∈ Finset.range (deg c.P), G a i b).sum + 1) (fun r i _ => (size_append ..).trans ?_) r).trans ?_
  · simp only [List.length_flatMap, add_le_add_iff_left, add_le_add_iff_right]
    refine List.sum_le_sum fun a _ => ?_
    simp only [G]
    cases (step c.P a.1).dot with
    | none => simp
    | some d =>
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Option.elim_some, ← range_sum]
      exact List.sum_le_sum fun b _ => by split; exacts [(List.length_filterMap_le ..).trans (by simp), le_rfl]
  simp only [List.sum_map_add, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, mul_one, add_le_add_iff_left]
  rw [add_comm, add_le_add_iff_left, range_sum, sum_swap]
  refine List.sum_le_sum fun a ha => ?_
  rw [placeRoom, if_pos (h a ha), ← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  refine (Nat.mul_le_mul_right _ ?_).trans (Nat.le_add_right ..)
  rw [← Finset.card_range (step c.P a.1).count.val]
  refine Finset.card_le_card_of_injOn (fun x => x.2 * l.count + x.1 - a.2.2) (fun x hx => by simp at hx ⊢; exact hx.2.2.2) fun x hx y hy e => ?_
  simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_setOf_eq] at hx hy e
  have e' : x.2 * l.count + x.1 = y.2 * l.count + y.1 := by omega
  have := congrArg (· % l.count) e'
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx.1.1, Nat.mod_eq_of_lt hy.1.1] at this
  exact Prod.ext this (Nat.eq_of_mul_eq_mul_right (show 0 < l.count by omega) (by omega))
theorem grid_size (d : Dot) (lin a b) : let g := c.grid d lin a b
    1 + g.lin.length + g.outer * g.inner + g.left.length + g.right.length + d.outer.val * (2 * d.rows.val * d.cols.val) = lin.length + dotRoom d := by
  simp only [Scene.grid, dotRoom, Batch.laid, apply_ite List.length, List.length_map, List.length_range, List.length_replicate, ite_self]
  ring
theorem inputs_adds (d : Dot) : Adds (c.inputs d) (dotRoom d) fun _ => True := fun w y e => by
  cases e
  refine ⟨?_, fun _ _ => trivial⟩
  cases w.inner.find? (·.1 = d)
  · have := grid_size (c := c) d (.replicate (d.rows.val * d.cols.val * d.outer.val) 0) (some w.book.shorts) none
    simp only [Option.elim_none, entries_eq, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_replicate] at this ⊢
    rw [show d.outer.val * (2 * d.rows.val * d.cols.val) = 2 * (d.rows.val * d.cols.val * d.outer.val) by ring] at this
    omega
  · simp
theorem shortRows_adds (lin : List Fs) (h : ∀ a ∈ l.places c.P, (step c.P a.1).ring = .Short) :
    Adds (c.shortRows l lin) (l.count + ((l.places c.P).map fun a => placeRoom c.P (step c.P a.1)).sum) fun _ => True := by
  unfold Scene.shortRows
  obtain ⟨n, h1, h2⟩ := Adds.mapM (l := (l.places c.P).filterMap fun a => (step c.P a.1).dot.map (a, ·)) (s := fun b : List (ℕ × ℕ × ℕ × Fs) => (b.map (·.2.1)).sum)
    (g := fun a => (step c.P a.1.1).count.val + dotRoom a.2 + (step c.P a.1.1).inner.elim 0 dotRoom) (f := fun (a, d) => do
      let s := step c.P a.1; let f := (c.factor l a.2.1).s
      if c.Shared l a.1 d then return [(a.2.2, s.count.val, ← c.inputs d, f)] else
        let reads ← s.inner.mapM c.inputs
        modify fun w => { w with book.grids := w.book.grids ++ [c.grid d (((lin.drop a.2.2).take s.count.val).map (· * Ring.inverse f)) none reads] }
        return []) fun ⟨a, d⟩ _ => by
    dsimp only
    split
    · exact ⟨dotRoom d + 0, by omega, (inputs_adds d).bind fun _ _ => .pure (by simp; omega)⟩
    · refine ⟨(step c.P a.1).inner.elim 0 dotRoom + ((step c.P a.1).count.val + dotRoom d + 0), by omega, Adds.bind (Q := fun _ => True) ?_ fun x _ =>
        (Adds.modify fun w => ?_).bind fun _ _ => .pure (by simp; omega)⟩
      · cases (step c.P a.1).inner
        exacts [.pure trivial, (inputs_adds _).bind fun _ _ => .pure trivial]
      · have := grid_size (c := c) d (((lin.drop a.2.2).take (step c.P a.1).count.val).map (· * Ring.inverse (c.factor l a.2.1).s)) none x
        simp only [entries_eq, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_map, List.length_take] at this ⊢
        omega
  have le : (((l.places c.P).filterMap fun a => (step c.P a.1).dot.map (a, ·)).map fun a =>
      (step c.P a.1.1).count.val + dotRoom a.2 + (step c.P a.1.1).inner.elim 0 dotRoom).sum ≤ ((l.places c.P).map fun a => placeRoom c.P (step c.P a.1)).sum := by
    refine filterMap_le fun a ha y hy => ?_
    obtain ⟨d, e, rfl⟩ := Option.map_eq_some_iff.1 hy
    simp [placeRoom, e, h a ha]
  refine fun w y e => ?_
  obtain ⟨_, _, k, rfl⟩ | ⟨x, w', k, e⟩ := then_some e
  · exact ⟨(h2 _ _ k).1.trans (by omega), nofun⟩
  cases e
  obtain ⟨p1, p2⟩ := h2 _ _ k
  have p2 := p2 x rfl
  have e : (x.flatten.map (·.2.1)).sum = (x.map fun b => (b.map (·.2.1)).sum).sum := by rw [List.map_flatten, List.sum_flatten, List.map_map]; rfl
  refine ⟨?_, fun _ _ => trivial⟩
  generalize eF : List.filter _ (List.range l.count) = F
  have : F.length ≤ l.count := eF ▸ (List.length_filter_le ..).trans_eq List.length_range
  have := size_rowsOn w'.book.p (F.map fun i => inP (lin.getD i 0))
  rw [List.length_map] at this
  simp only [entries_eq, List.length_append, List.length_flatMap, List.length_map, List.length_range, e] at p1 ⊢
  omega
theorem star_size (hx : Short c.P c.x) (lin) (h : ∀ a ∈ l.places c.P, StepOk c.P a.1) : let s := c.star l lin
    s.lin.length + s.rights.flatten.length + (s.lefts.map (·.2.2.length)).sum ≤ l.count + ((l.places c.P).map fun a => placeRoom c.P (step c.P a.1)).sum := by
  simp only [Scene.star, List.length_map, List.length_range, List.length_flatten, List.map_map, List.map_flatMap, flatMap_sum, add_assoc, add_le_add_iff_left]
  generalize eS : ((l.places c.P).filterMap fun a => ((step c.P a.1).form.bind (·.star)).map (a, ·)) = S
  have lt : ∀ y ∈ S, y.2.2.val < c.P.nodes.val.length := fun y hy => by
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 (eS ▸ hy)
    obtain ⟨z, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨f, e2, e3⟩ := Option.bind_eq_some_iff.1 e1
    obtain ⟨_, k, -⟩ := ((h a ha).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 f e2).1.1 z e3
    exact k.1
  have le : (S.map fun y => (node c.P y.2.2.val).count.val + (node c.P y.2.1.val).count.val).sum ≤ ((l.places c.P).map fun a => placeRoom c.P (step c.P a.1)).sum := by
    refine eS ▸ filterMap_le fun a ha y hy => ?_
    obtain ⟨d, e, rfl⟩ := Option.map_eq_some_iff.1 hy
    simp only [placeRoom, e, Option.elim_some]; omega
  rw [List.sum_map_add] at le
  refine (add_le_add ?_ (List.sum_le_sum fun y _ => ?_)).trans le
  · refine (((eraseDups_sub _).map _).sum_le_sum (by simp)).trans ?_
    rw [List.map_map]
    exact List.sum_le_sum fun y hy => by simpa using (hx _ (lt y hy)).2.2.2.1 17
  · refine (List.sum_le_card_nsmul _ (node c.P y.2.2.val).count.val (by simp)).trans ?_
    simpa using Nat.div_mul_le_self ..
theorem vector_adds (h : Online c.P) (hx : Short c.P c.x) (hw : ∀ w ∈ c.word, ∀ r n, (w r n).qs.length ≤ (asks c.P r)[n]!.count.val) {r i : ℕ} (h1 : 1 ≤ r)
    (h2 : r ≤ rounds c.P) (hi : i < (loads c.P r).length) : let l := (loads c.P r)[i]!
    Adds (c.vector r i) (1 + l.count + ((l.places c.P).map fun a => placeRoom c.P (step c.P a.1)).sum) fun _ => True := by
  intro l
  have el : l = (loads c.P r)[i] := getElem!_pos (loads c.P r) i hi
  have pl := (h.kind h1 h2 (el ▸ List.getElem_mem hi : l ∈ _)).places.2
  refine (Adds.bind (a := 0) (Q := fun v : Vec => l.ring = .Residue → v.qs.length ≤ l.count) ?_ fun v hv => ?_).mono (zero_add _).le
  · unfold Scene.other
    dsimp only
    split <;> rename_i e
    · refine .pure fun ring => ?_
      cases k : l.word with
      | none => simp only [l] at ring ⊢; rw [ring]; simp [Vec.zero, Vec.qs]
      | some n =>
        have := hw _ e r n
        rw [(ask_at h.facts.1 h1 i hi (el ▸ k)).2, ← el] at this
        replace this := this.trans (Nat.mod_le ..)
        simp only [l] at ring k this
        simp only [k, ring, Option.elim_some, IsWholeRing, narrowed]
        rw [if_neg (by simp)]
        have scale (a) (v : Vec) : (v.scale a).qs.length = v.qs.length := by cases v <;> simp [Vec.scale, Vec.qs]
        split
        · rwa [scale]
        · exact this
    · refine Adds.bind (a := 0) (b := 0) (Q := fun _ => True) (.ite (.pure trivial) (.throw _)) fun b _ => .map _ (.except fun v k ring => ?_)
      simp only [l] at ring
      simp only [ring, IsWholeRing, takeBundle, decode, unpackQ, unpack] at k
      rw [if_neg (by simp)] at k
      split at k <;> simp only [Option.filter, orElse, Option.map] at k
      · split at k <;> rename_i e <;> cases k
        split at e <;> rename_i e' <;> cases e
        split at e' <;> cases e'
        simp only [residuesOf, Vec.neg, Vec.qs, split, l, List.length_map]
        simp [Function.comp_def]
      · cases k
  dsimp only
  split <;> rename_i ring
  · exact .modify fun w => by have := bitRows_size (c := c) (l := l) (v.add (c.linear l)).ks w.book.k fun a ha => (pl a ha).2.trans ring; simp only [entries_eq, l] at *; omega
  · refine .modify fun w => ?_
    have := size_rowsOn w.book.f ((v.add (c.linear l)).qs.map inF)
    have : (v.add (c.linear l)).qs.length ≤ l.count := le_trans (by cases v <;> cases c.linear l <;> simp [Vec.add, Vec.qs]) (hv ring)
    simp only [entries_eq, l, List.length_map] at *; omega
  · exact (shortRows_adds _ fun a ha => (pl a ha).2.trans ring).mono (by omega)
  · refine .modify fun w => ?_
    have := star_size (l := l) hx (v.ls 17) fun a ha => (h.place (pl a ha).1).rules
    simp only [entries_eq, l, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega
  · exact .ite (.modify fun w => by simp) ((Adds.throw _).mono (by omega))
theorem ends_adds (r : ℕ) : Adds (c.ends r) 0 fun _ => True := by
  refine .ite ?_ (.pure trivial)
  dsimp only
  split
  · exact Adds.bind (a := 0) (b := 0) (Q := fun _ => True) (.pure trivial) fun _ _ => .modify fun w => Nat.le_add_right (entries w.book) 0
  · exact Adds.bind (a := 0) (b := 0) (Q := fun _ => True) (.ite (.pure trivial) (.throw _)) fun b _ =>
      Adds.bind (a := 0) (b := 0) (Q := fun _ => True) (.map _ (.except fun _ _ => trivial)) fun _ _ => .modify fun w => Nat.le_add_right (entries w.book) 0

end Refine.SeedEngineFirm.Proof.Sheet.Run
