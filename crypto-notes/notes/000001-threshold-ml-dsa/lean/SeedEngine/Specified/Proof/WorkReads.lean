import SeedEngine.Specified.Proof.IdealSim
import SeedEngine.Specified.Proof.WorkCountsReads
/-! A step of the simulator as a program that asks for few entries of its table. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Common Finset Function Classical Setting
open SeedEngine.Keyed.Proof (entries entries_table)

section General
variable {Q L α β : Type} {R : Q → Type} {V : L → Type} [∀ l, Nonempty (V l)] {n : ℕ}

/-- A program that depends on the table through the entries of a finite set reads these entries. -/
theorem reads_local (S : Finset L) {p : ((l : L) → V l) → Prog Q R α} (h : ∀ t t', (∀ l ∈ S, t l = t' l) → p t = p t') :
    Reads #S p := by
  induction S using Finset.induction_on generalizing p with
  | empty => exact reads_congr (reads_const (p (Classical.arbitrary _))) fun t => h _ _ nofun
  | insert l S hl ih =>
    rw [card_insert_of_notMem hl, add_comm]
    refine reads_congr (reads_entry l (f := fun v t => p (update t l v)) fun v => ih fun t t' e => h _ _ fun x hx => ?_) fun t => by
      rw [update_eq_self]
    by_cases c : x = l
    · subst c; simp
    · simpa [c] using e x ((mem_insert.1 hx).resolve_left c)

/-- A first part that ignores the table, where the count is known on its possible results only. -/
theorem reads_ends {P : α → Prop} {p : Prog Q R α} (h : Common.Leaves P p) {f : α → ((l : L) → V l) → Prog Q R β}
    (k : ∀ a, P a → Reads n (f a)) : Reads n fun t => p >>= fun a => f a t :=
  reads_congr (reads_seq p (f := fun a t => if P a then f a t else f a (Classical.arbitrary _)) fun a => by
      by_cases c : P a
      · simpa only [if_pos c] using k a c
      · simpa only [if_neg c] using reads_const _)
    fun t => Keyed.Proof.Ends.congr h fun a c => (if_pos c).symm
end General

variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-- The labels under the name and the digests of a view, as a finite set. -/
def around (v : G.View) : Finset G.Use :=
  univ.image (Use.seed v.rid) ∪ univ.image (fun y : G.H × G.H => Use.join v.rid y.1 y.2) ∪
    univ.image (fun y : G.H × Sym2 G.H => Use.verdict v.now y.1 y.2) ∪
    ((range (v.len + 1) ×ˢ univ).image (fun y : ℕ × Sym2 G.H => Use.pad ((v.upto y.1).len + 1 : ℕ) (v.upto y.1).now y.2) ∪
      (range (v.len + 1) ×ˢ G.family).image fun y => Use.cover ((v.upto y.1).len + 1 : ℕ) (v.upto y.1).now y.2)

omit [G.Chosen] in
theorem upto_min (v : G.View) (m : ℕ) : v.upto (min m v.len) = v.upto m := by simp [View.upto, View.len]

omit [G.Chosen] in
theorem mem_around {v : G.View} {u : G.Use} (h : Near v u) : u ∈ around v := by
  have lt (m : ℕ) : min m v.len ∈ range (v.len + 1) := mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _))
  simp only [around, mem_union, mem_image]
  cases u with
  | seed n U => exact .inl (.inl (.inl ⟨U, mem_univ _, by rw [show n = v.rid from h]⟩))
  | join n j l => exact .inl (.inl (.inr ⟨(j, l), mem_univ _, by rw [show n = v.rid from h]⟩))
  | verdict g w a => exact .inl (.inr ⟨(w, a), mem_univ _, by rw [show g = v.now from h]⟩)
  | pad r g a =>
    obtain ⟨m, rfl, rfl⟩ := h
    exact .inr (.inl ⟨(min m v.len, a), mem_product.2 ⟨lt m, mem_univ _⟩, by rw [upto_min]⟩)
  | cover r g B =>
    obtain ⟨hB, m, rfl, rfl⟩ := h
    exact .inr (.inr ⟨(min m v.len, B), mem_product.2 ⟨lt m, hB⟩, by rw [upto_min]⟩)

omit [G.Chosen] in
theorem card_around (v : G.View) : #(around v) ≤ labels G v.len := by
  unfold around labels
  refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add ?_ ?_)) ?_))
    ((card_union_le _ _).trans ?_))
  · exact card_image_le
  · exact card_image_le.trans (by simp [sq])
  · exact card_image_le.trans (by simp)
  · rw [mul_add]
    exact add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))

omit [G.Chosen] in
theorem labels_mono {a b : ℕ} (h : a ≤ b) : labels G a ≤ labels G b := by
  unfold labels
  gcongr

/-- The tables that the entries give. -/
abbrev tabled (t : (y : G.Program × G.Use) → Use.Ans G y.2) : Option (G.Program → G.Table) :=
  some fun P => Answers.table fun u => t (P, u)

/-- A piece of code that reads the table of one program near one view. -/
theorem reads_near {β : Type} (s : G.Sim) (v : G.View) (P : G.Program) (F : G.Sim → G.Acts (β × G.Sim))
    (h : ∀ k k', Alike v ((retable s k).table P) ((retable (retable s k) k').table P) →
      (fun r => (r.1, retable r.2 k')) <$> F (retable s k) = F (retable (retable s k) k')) :
    Reads (V := fun y : G.Program × G.Use => Use.Ans G y.2) (labels G v.len) fun t =>
      (fun r => (r.1, retable r.2 none)) <$> F (retable s (tabled t)) := by
  refine reads_mono (reads_local ((around v).image (P, ·)) fun t t' e => ?_) (card_image_le.trans (card_around v))
  have := h (tabled t) (tabled t') fun u hu => by
    exact (congrFun (entries_table fun u => t (P, u)) u).trans ((e (P, u) (mem_image_of_mem _ (mem_around hu))).trans
      (congrFun (entries_table fun u => t' (P, u)) u).symm)
  rw [show F (retable s (tabled t')) = _ from this.symm, Functor.map_map]

/-- The number of replies that the run of a call has taken. -/
def takenBare (s : G.Sim) : G.Bare → ℕ
  | .join i n _ | .reply i n _ | .verdict i n _ => taken s (.verdict i n 0)
  | _ => 0

theorem simulator_reads (s : G.Sim) (c : G.Bare) (hc : ∀ k, c ≠ .fix k) :
    Reads (V := fun y : G.Program × G.Use => Use.Ans G y.2) (labels G (takenBare s c + 1)) fun t =>
      (fun r => (r.1, retable r.2 none)) <$> Setting.simulator X M c (retable s (tabled t)) := by
  cases c with
  | fix k => exact absurd rfl (hc k)
  | started i n x rid =>
    cases e : X.parse x with
    | none => exact reads_congr (reads_const (pure (0, retable s none))) fun t => by simp only [Setting.simulator, e]; rfl
    | some y =>
      refine reads_mono (reads_near s ⟨rid, []⟩ y.prog _ fun k k' h => started_congr fun y' e' => ?_) (labels_mono (Nat.zero_le _))
      obtain rfl : y = y' := Option.some.inj (e.symm.trans e')
      exact h.join
  | join i n y =>
    cases e : s.runs i n with
    | joining L =>
      refine reads_mono (reads_near s L.view L.req.prog _ fun k k' h => join_congr fun L' e' => ?_) (labels_mono ?_)
      · obtain rfl : L = L' := Mirror.joining.inj (e.symm.trans e')
        exact h
      · simp only [takenBare, taken, e, Nat.le_succ]
    | _ => exact reads_congr (reads_const (pure (Sent.stop, retable s none))) fun t => by simp only [Setting.simulator, e]; rfl
  | verdict i n y =>
    cases e : s.runs i n with
    | live L =>
      refine reads_mono (reads_near s L.view L.req.prog _ fun k k' h => verdict_congr fun L' e' => ?_) (labels_mono ?_)
      · obtain rfl : L = L' := Mirror.live.inj (e.symm.trans e')
        exact h
      · simp only [takenBare, taken, e, Nat.le_succ]
    | _ => exact reads_congr (reads_const (pure ((), retable s none))) fun t => by simp only [Setting.simulator, e]; rfl
  | aside i n p y =>
    exact reads_congr (reads_const (Setting.simulator X M (.aside i n p y) (retable s none))) fun t => aside_congr (s := retable s (tabled t))
  | reply i n x =>
    cases hL : s.runs i n with
    | live L =>
      cases hT : s.tracks L.view.rid with
      | none => exact reads_congr (reads_const (pure (Sent.stop, retable s none))) fun t => by simp only [Setting.simulator, hL, hT]; rfl
      | some T =>
        by_cases hl : L.view.len < L.req.prog.last
        · refine reads_congr (reads_ends (advance_leaves (X := X) (fun c => call (Adv.hash c)) L.req.prog i L.view L.sent x)
            (f := fun o t => (fun r => (r.1, retable r.2 none)) <$> afterView X M (retable s (tabled t)) i n L T o) fun o ho => ?_)
            fun t => by rw [reply_eq (s := retable s (tabled t)) hL hT hl, map_bind]
          cases o with
          | none => exact reads_congr (reads_const ((Sent.stop, ·) <$> fails (retable s none) i n)) fun t => rfl
          | some v =>
            refine reads_mono (reads_near s v L.req.prog (fun s => afterView X M s i n L T (some v)) fun k k' h =>
              afterView_congr fun w hw => Option.some.inj hw ▸ h) (labels_mono ?_)
            simp only [takenBare, taken, hL, (ho v rfl).2, le_refl]
        · exact reads_congr (reads_const ((Sent.stop, ·) <$> fails (retable s none) i n)) fun t => by
            simp only [Setting.simulator, hL, hT, if_neg hl]; rfl
    | _ => exact reads_congr (reads_const (pure (Sent.stop, retable s none))) fun t => by simp only [Setting.simulator, hL]; rfl

theorem tableReads : TableReads := by
  intro G _ X M c s
  have side (c : G.Bare) (hc : ∀ k, c ≠ .fix k) := reads_via (simulator_reads (X := X) (M := M) s c hc)
    fun c => call (R := Both.Ans G) (Sum.inr c)
  cases c with
  | fix k =>
    exact reads_congr (reads_const ((fun _ => ((), retable s none)) <$> call (R := Both.Ans G) (.inr (.fix fun P => (k P).src))))
      fun t => rfl
  | start i x priv =>
    refine reads_congr (reads_seq (call (R := Both.Ans G) (.inl (.start i x priv))) (f := fun a t =>
      (fun r => (r.1, retable r.2 none)) <$> match a with
        | none => pure (none, retable s (tabled t))
        | some (rid, n) => (fun o => (some (rid, o.1), o.2)) <$> acts (Setting.simulator X M (.started i n x rid) (retable s (tabled t))))
      fun a => ?_) fun t => by
        simp only [front, map_bind]
        exact bind_congr fun a => by rcases a with _ | ⟨rid, n⟩ <;> rfl
    rcases a with _ | ⟨rid, n⟩
    · exact reads_congr (reads_const (pure (none, retable s none))) fun t => rfl
    · exact reads_congr (reads_map (side (.started i n x rid) nofun) fun o => (some (rid, o.1), o.2)) fun t => by
        simp only [acts, via_map, Functor.map_map]
  | join i n y entry =>
    exact reads_congr (reads_seq (call (R := Both.Ans G) (.inl (.give i n entry))) fun _ => side (.join i n y) nofun) fun t => by
      simp only [front, map_bind, acts, via_map]
  | reply i n y entry =>
    exact reads_congr (reads_seq (call (R := Both.Ans G) (.inl (.give i n fun _ => entry))) fun _ => side (.reply i n y) nofun) fun t => by
      simp only [front, map_bind, acts, via_map]
  | verdict i n y => exact reads_congr (side (.verdict i n y) nofun) fun t => by simp only [front, acts, via_map]
  | aside i n p y => exact reads_congr (side (.aside i n p y) nofun) fun t => by simp only [front, acts, via_map]
  | hash z => exact reads_congr (reads_const (front X M (.hash z) (retable s none))) fun t => rfl
  | store k l v y => exact reads_congr (reads_const (front X M (.store k l v y) (retable s none))) fun t => rfl
  | draw i => exact reads_congr (reads_const (front X M (.draw i) (retable s none))) fun t => rfl
  | result i n => exact reads_congr (reads_const (front X M (.result i n) (retable s none))) fun t => rfl
  | peek i n late => exact reads_congr (reads_const (front X M (.peek i n late) (retable s none))) fun t => rfl

end SeedEngine.Specified.Proof
