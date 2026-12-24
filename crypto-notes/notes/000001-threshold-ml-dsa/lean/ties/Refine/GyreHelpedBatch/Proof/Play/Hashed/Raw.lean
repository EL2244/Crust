import Refine.GyreHelpedBatch.Proof.Play.Hashed.RawBlock
import Refine.GyreHelpedBatch.Proof.Play.Hashed.RawKinds
import Refine.GyreHelpedBatch.Main.Standard
import Common.OracleGames.Proof.Move
import Common.OracleGames.Proof.RelayComp
/-! # The game on bytes: the proof -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed.Raw
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Guess MeasureTheory
open scoped ENNReal
variable {c : Scene} {α : Type}
attribute [local irreducible] kind put Mldsa.accepted Cell.law
attribute [local instance 10000] Classical.propDecidable
instance (z : Seat c) : Countable z.V := by cases z <;> infer_instance
instance (z : Seat c) : DiscreteMeasurableSpace z.V := ⟨fun _ => trivial⟩

/-! ## A second family of calls -/
section Second
variable {Q Q' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
def left (x : Q) : Prog (Q ⊕ Z) (Common.Two R V) (R x) := call (R := Common.Two R V) (.inl x)
def ext (g : (x : Q) → Prog Q' R' (R x)) : (x : Q ⊕ Z) → Prog (Q' ⊕ Z) (Common.Two R' V) (Common.Two R V x)
  | .inl x => (g x).via left
  | .inr z => call (R := Common.Two R' V) (.inr z)
theorem serve_left (ν : (z : Z) → PMF (V z)) (p : Prog Q R α) (T) : (p.via left).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem via_left {h : (x : Q ⊕ Z) → Prog Q' R' (Common.Two R V x)} {g : (x : Q) → Prog Q' R' (R x)} (e : ∀ x, h (.inl x) = g x) (p : Prog Q R α) :
    (p.via left).via h = p.via g := by
  rw [via_via]; exact congrArg (p.via ·) (funext fun x => (via_call ..).trans (e x))
theorem via_self (p : Prog Q R α) : p.via call = p := by
  induction p with
  | ret => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem aside_via (ν : (z : Z) → PMF (V z)) (g : (x : Q) → Prog Q' R' (R x)) (p : Prog (Q ⊕ Z) (Common.Two R V) α) (T) :
    (Prod.fst <$> p.serve (keeps ν) T).via g = Prod.fst <$> (p.via (ext g)).serve (keeps ν) T := by
  induction p generalizing T with
  | ret => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b T)
  | ask x k ih =>
    rcases x with x | z
    · show (g x).bind _ = Prod.fst <$> Prog.serve (keeps ν) ((g x).via left >>= _) T
      rw [serve_seq, serve_left, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun v => ih v T)
    · show (Prod.fst <$> (keeps ν (.inr z) T >>= _)).via g = Prod.fst <$> (keeps ν (.inr z) T >>= _)
      simp only [keeps]
      split
      · exact ih _ T
      · exact congrArg _ (funext fun v => ih v _)
/-- A value may be drawn before it is read. -/
theorem ahead (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (φ : α → ℝ≥0∞) {T : Common.Tab V} {z} (h : T z = none) :
    mean (lazy ν p T) φ = mean (ν z) fun v => mean (lazy ν p (update T z (some v))) φ := by
  induction p generalizing T with
  | ret a => simp only [lazy, mean_const]
  | draw l k ih => simp only [Guess.lazy_draw, fun b => ih b h]; exact mean_comm ..
  | ask y k ih =>
    by_cases e : y = z
    · subst e
      rw [Guess.lazy_none ν h]
      exact congrArg _ (funext fun v => by rw [Guess.lazy_some ν (update_self ..)])
    · rcases f : T y with _ | w
      · rw [Guess.lazy_none ν f]
        simp only [fun v => Guess.lazy_none ν (k := k) (show update T z (some v) y = none by rw [update_of_ne e, f]) φ]
        rw [mean_comm]
        refine congrArg _ (funext fun w => (ih w (by rw [update_of_ne (Ne.symm e), h])).trans (congrArg _ (funext fun v => ?_)))
        rw [update_comm e]
      · rw [Guess.lazy_some ν f, ih w h]
        exact congrArg _ (funext fun v => by rw [Guess.lazy_some ν (show update T z (some v) y = some w by rw [update_of_ne e, f])])

/-- A value to put into the block at an input. -/
abbrev Patch := Σ z : Inp, ((kind z.1).at z).V
abbrev Whole (_ : Patch) := Block (2 ^ 31)
abbrev Cells (z : Inp) := Cell (kind z.1)
def byBlocks (r : Inp → Block (2 ^ 31)) : (x : Q ⊕ Patch) → Prog Q R (Common.Two R Whole x)
  | .inl x => call x
  | .inr x => pure (mend _ x.2 (r x.1))
def byCells : (x : Q ⊕ Patch) → Prog (Q ⊕ Inp) (Common.Two R Cells) (Common.Two R Whole x)
  | .inl x => left x
  | .inr x => (mend _ x.2 ·.1) <$> call (R := Common.Two R Cells) (.inr x.1)
theorem cells_ext (g : (x : Q) → Prog Q' R' (R x)) (p : Prog (Q ⊕ Patch) (Common.Two R Whole) α) :
    (p.via byCells).via (ext g) = (p.via (ext g)).via byCells := by
  rw [via_via, via_via]
  refine congrArg (p.via ·) (funext fun x => ?_)
  rcases x with x | x
  · exact (via_call ..).trans (via_left (h := byCells) (fun _ => rfl) _).symm
  · rfl
end Second

/-! ## The game between, with patches passed on -/
def unpack : (x : Query c) → Prog (Hashed.Query c ⊕ Patch) (Common.Two Hashed.Query.Reply Whole) x.Reply
  | .inl a => call (R := Common.Two Hashed.Query.Reply Whole) (.inl (.inl a))
  | .inr z => .ask (.inl (.inr ((kind z.1).at z))) fun v => call (R := Common.Two Hashed.Query.Reply Whole) (.inr ⟨z, v⟩)
theorem relay_eq (B : Forger c) : B.via relay = (B.via unpack).via byCells := by
  rw [via_via]
  exact congrArg (B.via ·) (funext fun x => by cases x <;> rfl)
section Open
variable (ω : Table c.p lock) (key : Keys c)
def serveO : Prog (Hashed.Query c ⊕ Patch) (Common.Two Hashed.Query.Reply Whole) α → Notes c × Back c → Trace c →
    Prog (Use c ⊕ Patch) (Common.Two Use.V Whole) ((α × Notes c × Back c) × Trace c)
  | .ret a, s, t => pure ((a, s), t)
  | .draw l k, s, t => .draw l fun b => serveO (k b) s t
  | .ask (.inl x) k, s, t => (step ω key x s t).via left >>= fun r => serveO (k r.1.1) r.1.2 r.2
  | .ask (.inr x) k, s, t => .ask (.inr x) fun v => serveO (k v) s t
theorem serveO_blocks (r) (C : Prog (Hashed.Query c ⊕ Patch) (Common.Two Hashed.Query.Reply Whole) α) (s t) :
    (serveO ω key C s t).via (byBlocks r) = serveT (step ω key) (C.via (byBlocks r)) s t := by
  induction C generalizing s t with
  | ret => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b s t)
  | ask x k ih =>
    rcases x with x | x
    · rw [serveO, via_bind, via_left (h := byBlocks r) (g := call) (fun _ => rfl), via_self]
      exact congrArg _ (funext fun y => ih ..)
    · exact ih _ s t
theorem serveO_cells (ν) (C : Prog (Hashed.Query c ⊕ Patch) (Common.Two Hashed.Query.Reply Whole) α) (s t T) :
    Prod.fst <$> ((serveO ω key C s t).via byCells).serve (keeps ν) T =
      serveT (step ω key) (Prod.fst <$> (C.via byCells).serve (keeps ν) T) s t := by
  induction C generalizing s t T with
  | ret => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b s t T)
  | ask x k ih =>
    rcases x with x | x
    · rw [serveO, via_bind, via_left (h := byCells) (g := left) (fun _ => rfl), serve_seq, serve_left, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun y => ih ..)
    · show Prod.fst <$> (keeps ν (.inr x.1) T >>= _) = serveT _ (Prod.fst <$> (keeps ν (.inr x.1) T >>= _)) s t
      simp only [keeps]
      split
      · exact ih _ s t T
      · exact congrArg _ (funext fun v => ih _ s t _)
def offUse : Use c ⊕ Patch → Bool | .inl x => decide (¬ Right x.1) | .inr _ => false
theorem serveO_right {C : Prog (Hashed.Query c ⊕ Patch) (Common.Two Hashed.Query.Reply Whole) α} (h : C.Calls (Sum.elim off fun _ => false) 0) (s t) :
    (serveO ω key C s t).Calls offUse 0 := by
  induction C generalizing s t with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (h b) s t
  | ask x k ih =>
    rcases x with x | x
    · have e : off x = false := by simpa using h.1
      exact Prog.Calls.bind (Prog.Calls.via (k := 1) (fun y => by rw [one_mul]; exact ⟨by simp [offUse], fun _ => trivial⟩) (tame_calls (kept_step key ω x s e) t))
        fun y => ih _ ((h.2 _).mono (Nat.sub_le ..)) ..
    · exact ⟨le_rfl, fun v => ih v (h.2 v) s t⟩
end Open
def midO (named : Keys c) (count n : ℕ) (B : Forger c) : Prog (Use c ⊕ Patch) (Common.Two Use.V Whole) (Prop × Trace c) := do
  let ω ← sample (tables c.p lock)
  let y ← serveO ω (keysOf named 0) (B.via unpack) (.empty, .empty) .empty
  pure (Wins ω count n y.1.1 y.1.2.2.s, y.2)
variable (named : Keys c) (count n : ℕ) (B : Forger c)
theorem midO_blocks (r) : (midO named count n B).via (byBlocks r) = mid named count n ((B.via unpack).via (byBlocks r)) := by
  simp only [midO, mid, via_bind, via_sample, via_pure, serveO_blocks]
theorem midO_cells : aside (fun _ => Cell.law _) ((midO named count n B).via byCells) = mid named count n (plain B) := by
  simp only [midO, mid, plain, relay_eq, aside, via_bind, via_sample, via_pure, serve_seq, serve_sample, serve_pure, ← serveO_cells,
    _root_.map_bind, bind_map_left, map_pure]
theorem at_right (z : Inp) : Point.Right ((kind z.1).at z) := by
  generalize e : kind z.1 = k; cases k <;> exact e
theorem right_at {x : Point} (h : Point.Right x) : ∃ z, x = (kind z.1).at z := by
  rcases x with z | z | z <;> exact ⟨z, by rw [show kind z.1 = _ from h]⟩
theorem midO_right : (midO named count n B).Calls offUse 0 := by
  have e (x : Query c) : (unpack x).Calls (Sum.elim off fun _ => false) (1 * false.toNat) := by
    rcases x with a | z
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨by simp [off, at_right], fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
  intro ω
  show Prog.Calls _ (serveO ω _ _ _ _ >>= _) _
  exact Prog.Calls.bind_le (b := 0) (serveO_right ω _ (Prog.Calls.via (o := fun _ => false) e (.none B 0)) _ _)
    (fun _ => True.intro) le_rfl

/-! ## One table of blocks, or values and private blocks -/
def seatRead (x : Use c) : Prog (Hashed.Seat c) Hashed.Seat.V x.V := (first x).via toSeat
theorem fixed_seat (γ : (z : Hashed.Seat c) → z.V) (x : Use c) : Common.fixed γ (seatRead x) = .pure (valueOf γ x.1) := by
  rcases x with ⟨_ | _ | _ | _ | ⟨r, z | z | z⟩, _⟩
  any_goals rfl
  all_goals
    have t : γ (.inr (seatOf r z)) = γ (.inr ((Guess.slotOf r z).1, (Guess.slotOf r z).2.1.val, (Guess.slotOf r z).2.2.val)) := by
      generalize seatOf_eq r z = e; revert e; generalize seatOf r z = s; rintro rfl; rfl
    simp only [valueOf]
    rw [t]; rfl
def offSeat : Hashed.Seat c ⊕ Patch → Bool | .inl (.inl z) => decide (¬ Point.Right z) | _ => false
theorem seat_right {p : Prog (Use c ⊕ Patch) (Common.Two Use.V Whole) α} (h : p.Calls offUse 0) : (p.via (ext seatRead)).Calls offSeat 0 := by
  refine Prog.Calls.via (k := 1) (fun x => ?_) h
  rw [one_mul]
  rcases x with ⟨_ | _ | _ | _ | ⟨r, z | z | z⟩, _⟩ | x
  iterate 4 exact ⟨le_rfl, fun _ => trivial⟩
  iterate 3 exact ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  exact .call_zero rfl 0
def readCell (x : Point) : Prog (Seat c) Seat.V x.V := (readAt x ·.1) <$> call (R := Seat.V) (.inl x.inp)
theorem readCell_at (z : Inp) (k : Kind) : readCell (c := c) (k.at z) = .ask (.inl z) fun f => .ret (readAt (k.at z) f.1) := by
  cases k <;> rfl
def toRaw : (x : Hashed.Seat c ⊕ Patch) → Prog (Seat c) Seat.V (Common.Two Hashed.Seat.V Whole x)
  | .inl (.inl x) => readCell x
  | .inl (.inr x) => call (R := Seat.V) (.inr x)
  | .inr x => (mend _ x.2 ·.1) <$> call (R := Seat.V) (.inl x.1)
/-- Each block that was read is the private block with the value inside. -/
def Agree (T : Common.Tab (Seat.V (c := c))) (U : Common.Tab (Common.Two (Hashed.Seat.V (c := c)) Cells)) : Prop :=
  (∀ x, T (.inr x) = U (.inl (.inr x))) ∧ ∀ z, (T (.inl z) = none ∧ U (.inl (.inl ((kind z.1).at z))) = none ∧ U (.inr z) = none) ∨
    ∃ v t, U (.inl (.inl ((kind z.1).at z))) = some v ∧ U (.inr z) = some t ∧ T (.inl z) = some (mendIn _ v t)
theorem at_inj {z z' : Inp} (h : (kind z.1).at z = (kind z'.1).at z') : z = z' := by
  have e (k : Kind) (y) : (k.at y).inp = y := by cases k <;> rfl
  rw [← e (kind z.1) z, h, e]
abbrev split : (x : Hashed.Seat c ⊕ Inp) → PMF (Common.Two Hashed.Seat.V Cells x) := laws Hashed.Seat.law fun _ => Cell.law _
theorem both_read {p : Prog (Seat c) Seat.V α} {p' : Prog (Hashed.Seat c ⊕ Inp) (Common.Two Hashed.Seat.V Cells) α} {φ : α → ℝ≥0∞} (z : Inp) {T U}
    (a : Agree T U) (h : ∀ T U v t, Agree T U → U (.inl (.inl ((kind z.1).at z))) = some v → U (.inr z) = some t →
      T (.inl z) = some (mendIn _ v t) → mean (lazy Seat.law p T) φ = mean (lazy split p' U) φ) :
    mean (lazy Seat.law p T) φ = mean (lazy split p' U) φ := by
  rcases a.2 z with ⟨h1, h2, h3⟩ | ⟨v, t, h1, h2, h3⟩
  swap
  · exact h T U v t a h1 h2 h3
  rw [ahead _ p φ h1, ahead _ p' φ h2, show Seat.law (.inl z) = Cell.law (kind z.1) from rfl, ← fills (c := c) (z := z), mean_bind]
  refine congrArg _ (funext fun v => ?_)
  rw [ahead _ p' φ (z := .inr z) (by simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne, update_self, Sum.inl.injEq, Sum.inr.injEq, h3]), mean_map]
  refine congrArg _ (funext fun t => h _ _ v t ⟨fun x => ?_, fun y => ?_⟩ ?_ (update_self ..) (update_self ..))
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne, update_self, Sum.inl.injEq, Sum.inr.injEq, a.1]
  · by_cases e : y = z
    · subst e
      exact .inr ⟨v, t, by simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne, update_self, Sum.inl.injEq, Sum.inr.injEq],
        update_self .., update_self ..⟩
    · have e' : ¬ (kind y.1).at y = (kind z.1).at z := fun f => e (at_inj f)
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne, update_self, Sum.inl.injEq, Sum.inr.injEq, e, e']
      exact a.2 y
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne, update_self, Sum.inl.injEq, Sum.inr.injEq]
theorem raw_split {K : Prog (Hashed.Seat c ⊕ Patch) (Common.Two Hashed.Seat.V Whole) α} (h : K.Calls offSeat 0) (φ : α → ℝ≥0∞) {T U}
    (a : Agree T U) : mean (lazy Seat.law (K.via toRaw) T) φ = mean (lazy split (K.via byCells) U) φ := by
  induction K generalizing T U with
  | ret => rfl
  | draw l k ih => exact (Guess.lazy_draw ..).trans ((congrArg _ (funext fun b => ih b (h b) a)).trans (Guess.lazy_draw ..).symm)
  | ask x k ih =>
    replace ih v T U := @ih v ((h.2 v).mono (Nat.sub_le ..)) T U
    rcases x with (x | x) | ⟨z, w⟩
    · obtain ⟨z, rfl⟩ := right_at (x := x) (by simpa [offSeat] using h.1)
      refine both_read z a fun T U v t a h1 h2 h3 => ?_
      show mean (lazy _ ((readCell _).bind _) T) φ = mean (lazy _ (.ask (.inl (.inl _)) _) U) φ
      rw [readCell_at, Guess.lazy_some _ h1]
      refine (congrArg (mean · φ) (Guess.lazy_some _ h3)).trans ?_
      exact (congrArg (fun y => mean (lazy _ ((k y).via toRaw) T) φ) (read_mend _ v t)).trans (ih v T U a)
    · show mean (lazy _ (.ask (.inr x) _) T) φ = mean (lazy _ (.ask (.inl (.inr x)) _) U) φ
      rcases e : T (.inr x) with _ | v
      · rw [Guess.lazy_none _ e, Guess.lazy_none _ ((a.1 x).symm.trans e)]
        refine congrArg _ (funext fun v => ih v _ _ ⟨fun y => ?_, fun y => ?_⟩)
        · by_cases f : y = x
          · subst f; rw [update_self, update_self]
          · rw [update_of_ne fun g => f (Sum.inr.inj g), update_of_ne fun g => f (Sum.inr.inj (Sum.inl.inj g)), a.1]
        · simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne, Sum.inl.injEq]; exact a.2 y
      · rw [Guess.lazy_some _ e, Guess.lazy_some _ ((a.1 x).symm.trans e)]; exact ih v T U a
    · refine both_read z a fun T U v t a h1 h2 h3 => ?_
      show mean (lazy _ (.ask (.inl z) _) T) φ = mean (lazy _ (.ask (.inr z) _) U) φ
      rw [Guess.lazy_some _ h3, Guess.lazy_some _ h2]
      exact (congrArg (fun y => mean (lazy _ ((k y).via toRaw) T) φ) (mend_over _ v w t.1)).trans (ih _ T U a)

/-! ## Under one draw -/
/-- The draw of `Hashed.game` that the blocks give. -/
def readAll (ρ : (z : Seat c) → z.V) : (z : Hashed.Seat c) → z.V
  | .inl z => read (fun z => (ρ (.inl z)).1) z
  | .inr x => ρ (.inr x)
theorem read_at (r : Inp → Block (2 ^ 31)) (z : Inp) (k : Kind) : read r (k.at z) = readAt (k.at z) (r z) := by cases k <;> rfl
theorem game_eq (ρ) : game named count n B ρ =
    Hashed.game named count n ((B.via unpack).via (byBlocks fun z => (ρ (.inl z)).1)) (readAll ρ) := by
  have e (key : Keys c) (ω) : host key (fun z => (ρ (.inl z)).1) ω = fun x s =>
      ((unpack x).via (byBlocks fun z => (ρ (.inl z)).1)).serve (Hashed.host key (read fun z => (ρ (.inl z)).1) ω) s := by
    funext x s
    rcases x with a | z
    · exact (serve_call ..).symm
    · show pure _ = pure (mend _ (read _ _) _, s)
      rw [read_at, mend_read]
  simp only [game, Hashed.game, via_via, serve_via, e]
  rfl
theorem top [Wide] : ENNReal.ofReal (chance (game named count n B)) ≤
    mean (lazy Hashed.Seat.law ((mid named count n (plain B)).via seatRead) fun _ => none) fun y => ind (Flagged y) := by
  let φ (y : Prop × Trace c) := ind (Flagged y)
  let K := (midO named count n B).via (ext seatRead)
  refine ENNReal.ofReal_toReal_le.trans (iInf_le_of_le (fun ρ => mean (Common.fixed ρ (K.via toRaw)) φ) (iInf_le_of_le
    (measurable_fixed _ φ) (iInf_le_of_le (fun ρ => ?_) ((drawn _ _ _ Seat.law (K.via toRaw) φ).ge.trans (le_of_eq ?_)))))
  · have := codeMid c named count n ((B.via unpack).via (byBlocks fun z => (ρ (.inl z)).1)) (readAll ρ) ind φ ind_le_one fun a b i => ind_mono i
    rw [one_mul, add_zero, mean_ind_true, ← game_eq, ← midO_blocks] at this
    refine this.trans (le_of_eq (congrArg (mean · φ) ((lawOf_via _ _).trans ?_)))
    let w : (x : Use c ⊕ Patch) → Common.Two Use.V Whole x := fun | .inl x => valueOf (readAll ρ) x.1 | .inr x => mend _ x.2 (ρ (.inl x.1)).1
    let w' : (x : Hashed.Seat c ⊕ Patch) → Common.Two Hashed.Seat.V Whole x := fun | .inl x => readAll ρ x | .inr x => mend _ x.2 (ρ (.inl x.1)).1
    rw [fixed_via _ (w := w) (by rintro (x | x) <;> rfl), fixed_via ρ (w := w') (by rintro (((_ | _ | _) | x) | x) <;> rfl),
      fixed_via w' (w := w)]
    rintro (x | x)
    · exact (fixed_via w' (w := readAll ρ) (fun _ => rfl) _).trans (fixed_seat ..)
    · rfl
  · show mean (lazy _ _ _) φ = _
    rw [raw_split (seat_right (midO_right named count n B)) φ (U := fun _ => none) ⟨fun _ => rfl, fun _ => .inl ⟨rfl, rfl, rfl⟩⟩,
      ← cells_ext, ← midO_cells, aside, aside_via]
    refine congrArg (mean · φ) (Eq.symm ((moved _ _ _ _ _ _ _ _ _ _).trans ?_))
    congr 1 <;> funext x <;> cases x <;> rfl

/-- The second half of `keysApart_of`. -/
theorem lazy_le (B : Hashed.Forger c) {Q Qc Qb Rk E a} (hB : Hashed.Bounds B Q Qc Qb Rk E a) :
    mean (lazy Hashed.Seat.law ((mid named count n B).via seatRead) fun _ => none) (fun y => ind (Flagged y)) ≤
      odds (lazyOne (mid named count n B)) Flagged + Q * c.runs * (2 ^ 256)⁻¹ := by
  set p := mid named count n B with hp
  let φ (y : Prop × Trace c) := ind (Flagged y)
  have blind : Blind p := fun ω => (run_blind ω _ B _ _).bind fun _ => trivial
  have path : Guess.Path p [] fun y L => (Stray (· ∈ L) → y.2.twice) ∧ (opened (· ∈ L)).encard ≤ Q := fun ω =>
    (run_path ω _ B hB.hash _ (t := .empty) (L := []) ⟨fun _ => by simp [Trace.empty], fun ⟨_, _, h, _⟩ => by cases h⟩).bind
      fun _ L ⟨h1, h2⟩ => ⟨h1.2, h2.trans (by simp [opened])⟩
  rw [show p.via seatRead = (p.via first).via toSeat from (via_via ..).symm]
  rw [keys_first]
  have each (κ : Slot c → Key32) : mean (lazy Point.law ((p.via first).via (withKeys (Guess.fill (fun _ => none) κ))) fun _ => none) φ ≤
      mean (lawWith (ro Spot.law) (Guess.plainly p) fun _ => none) fun r => φ r.1 + ind (Hit κ (r.2 · ≠ none)) := by
    rw [show Guess.fill (c := c) (fun _ => none) κ = κ from rfl, split_law (c := c) _ (U := fun _ => none) φ fun _ => ⟨rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩,
      parts_same blind]
    refine (renamed_le Spot.law (imageV κ) Placed (fun s => ?_) (fun s hs => ?_) (fun _ => ind_le_one _) _ (T := fun _ => none)
      (fun _ _ h => by cases h) fun _ h => absurd rfl h).trans (mean_mono _ fun r hr => ?_)
    · rcases s with _ | _ | _ | _ | ⟨_, _ | _ | _⟩ <;> exact PMF.map_id _
    · rcases s with _ | _ | _ | _ | ⟨r, _ | _ | z⟩
      any_goals rfl
      rw [last, if_pos (cut_shaped (z := z) hs.1)]; rfl
    · split_ifs with m
      · obtain ⟨L, ⟨tw, -⟩, d⟩ := path.support (fun _ h => absurd rfl h) r hr
        rcases meets_cases m with ⟨s, z, t, w⟩ | h
        · rw [show φ r.1 = 1 from ind_pos (.inr (.inr (tw ⟨s, z, d _ t, w.imp_right fun ⟨r', ne, t'⟩ => ⟨r', ne, d _ t'⟩⟩)))]
          exact le_self_add
        · rw [ind_pos h]; exact le_add_self
      · exact le_self_add
  refine (mean_mono _ fun κ _ => each κ).trans ?_
  rw [mean_comm]
  have e : odds (lazyOne p) Flagged = mean (lawWith (ro Spot.law) (Guess.plainly p) fun _ => none) fun r => φ r.1 := by
    rw [odds, lazyOne, lawOf, Env.law_map, mean_map, ← lawOf_serve_peek, Guess.plainly, serve_via]
    simp only [serve_call]
    rfl
  rw [e, ← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  obtain ⟨L, ⟨-, sz⟩, d⟩ := path.support (fun _ h => absurd rfl h) r hr
  rw [mean_add, mean_const]
  refine add_le_add le_rfl ?_
  exact @hit_chance c (_) (_) _ _ ((Set.encard_le_encard (s := opened (r.2 · ≠ none)) (t := opened (· ∈ L))
    fun z h => ⟨h.1, h.2.imp (d _) (Or.imp (d _) (d _))⟩).trans sz)
theorem plain_calls {o : Hashed.Query c → Bool} {o' : Query c → Bool} {m} (h : B.Calls o' m) (e : ∀ a, o (.inl a) = o' (.inl a))
    (e' : ∀ x z, o (.inr x) = o' (.inr z)) : (plain B).Calls o m := by
  refine Prog.Calls.map ?_
  rw [← one_mul m, ← one_mul m]
  refine Prog.Calls.serve (o := Sum.elim o fun _ => false) (fun x T => ?_) (Prog.Calls.via (fun x => ?_) h) _
  · rcases x with x | z
    · rw [one_mul]; exact (Prog.Calls.call x).map
    · simp only [keeps]
      split
      · trivial
      · exact (Prog.Calls.sample _ _).map
  · rw [one_mul]
    rcases x with a | z
    · exact (Prog.Calls.call _).mono (by rw [← e]; exact le_rfl)
    · exact ⟨by rw [← e' _ z]; exact le_rfl, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
theorem plain_bounds {Q Qc Qb Rk E a} (h : Bounds B Q Qc Qb Rk E a) : Hashed.Bounds (plain B) Q Qc Qb Rk E a := by
  refine ⟨plain_calls B h.hash ?_ ?_, plain_calls B h.coin ?_ ?_, plain_calls B h.start ?_ ?_, plain_calls B h.keygen ?_ ?_,
    plain_calls B h.enrol ?_ ?_, plain_calls B h.code ?_ ?_⟩
  all_goals first
    | exact fun _ _ => rfl
    | (rintro ⟨⟨mv, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
       · cases mv <;> first | rfl | (rename_i x _ _ _; cases x <;> rfl)
       all_goals rfl)
/-- As `lifts_of`. -/
theorem lifts_holds : Lifts := by
  intro _ c named B count n Q Qc Qb Rk E a h
  have h' := plain_bounds B h
  refine ⟨?_, bounded_lift named h'⟩
  have top := (top named count n B).trans (lazy_le named count n _ h')
  have all := (top).trans (add_le_add_left ((relabels c named count n (plain B)).trans
    ((two_split onlyOnce named count n (plain B)).trans (add_le_add (midModel c named count n (plain B)) (rare c named count n (plain B) Q Qc Qb Rk E a h')))) _)
  have hq : (q : ℝ≥0∞) ^ 11 ≠ 0 := by simp [q]
  have pr : odds (Engine.game H GyreHelped.expand slots count n (toModel named (plain B))) id =
      ENNReal.ofReal (W.Pr (Engine.game H GyreHelped.expand slots count n (toModel named (plain B)))) := by
    exact (mean_ind_true _).trans (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
  rw [pr] at all
  have pos : 0 ≤ W.Pr (Engine.game H GyreHelped.expand slots count n (toModel named (plain B))) := ENNReal.toReal_nonneg
  have cost : (a : ℝ≥0∞) * (2 ^ 256)⁻¹ + (Q + 3 * a : ℕ) * (2 ^ 11 * (Q + a) : ℕ) * (2 ^ 512)⁻¹ + Q * ((q : ℝ≥0∞) ^ 11)⁻¹ +
      Q * c.runs * (2 ^ 256)⁻¹ = ENNReal.ofReal (liftCost c.runs Q a) := by
    rw [← ENNReal.ofReal_toReal (a := _ + _ + _ + _) (by finiteness)]
    congr 1
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [liftCost, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    push_cast
    ring
  have lc : 0 ≤ liftCost c.runs Q a := by unfold liftCost; positivity
  rw [add_assoc, cost, ← ENNReal.ofReal_add pos lc, ENNReal.ofReal_le_ofReal_iff (add_nonneg pos lc)] at all
  exact all

theorem toStandard_of (lifts : Lifts) : ToStandard := fun w c named B count n Q Qc Qb Rk E a k pre S h => by
  have b := (lifts w c named B count n Q Qc Qb Rk E a h).2
  have st (g : ℕ) := standard pre S k n _ (@cellsAsks' c.p lock slots H GyreHelped.expand (toModel named (plain B)) n _ _ _ _ 1000 g c.ok le_rfl b)
  have u := cellsUnforgeable65' c.p lock slots H GyreHelped.expand (toModel named (plain B)) count n _ _ _ _ 1000 c.ok le_rfl b (Nat.le_add_left 6 994)
  have e : ((@Fintype.card lock.F lock.fin : ℕ) : ℝ) = (q : ℝ) ^ 11 := (congrArg Nat.cast card_F11).trans (Nat.cast_pow _ _)
  rw [e] at u
  dsimp only at u ⊢
  refine ⟨(lifts w c named B count n Q Qc Qb Rk E a h).1.trans (add_le_add (u.trans (add_le_add (sum_le_sum fun g _ => ?_) le_rfl)) le_rfl),
    fun g => (st g).2⟩
  exact add_le_add (add_le_add (add_le_add (add_le_add (st g).1 le_rfl) le_rfl) le_rfl) le_rfl
end Refine.GyreHelpedBatch.Play.Hashed.Raw
