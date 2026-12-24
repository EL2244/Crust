import Common.Hops.Proof.Table
import Graupel.Proof.Tamper.Late
import Graupel.Turns.Crew.Proof.BoxTop
import Graupel.Turns.Crew.Proof.MasksBase
import Graupel.Turns.Keys.Proof.BoxPlan
/-! # The box with a setting that is named late: each early ask is tested once the setting is known -/
noncomputable section
namespace Graupel.Turns.Keys.Box
open Classical Function Common Common.Hop
open Graupel.Turns.Crew.Sealed (Shown)
open Graupel.Tamper (Named erase)
open scoped ENNReal
variable {S : Setting} {μ : ℝ} {α : Type}

/-- A bound at each table that holds the drawn values holds for the runs from these values. -/
theorem lazy_cover {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool} {T T' : Tab V}
    (h : ∀ g, fixed (cover T g) p true ≤ fixed (cover T' g) p' true) : lazy ν p T true ≤ lazy ν p' T' true := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  simp only [← avg_true, lazy_eq_integral] at h ⊢
  exact MeasureTheory.lintegral_mono h

/-! ## The box at a fixed table -/
section
variable (late : Bool) (ω : S.Ω) (g : (c : Cell S) → c.Ans S)
def keyOf (x : S.X) : Option S.K := S.key ω x fun c => g (.piece c)
def answer : (c : Call S) → List S.C → c.Reply S × List S.C
  | .other z, s => (g (.other z), s)
  | .piece c, s => (g (.piece c), c :: s)
  | .eval x, s => (if late then g (.own x) else (keyOf ω g x).elim (g (.own x)) fun k => g (.base k x), s)
  | .ask k x, s => (if late ∧ Shown S ω s x ∧ keyOf ω g x = some k then g (.own x) else g (.base k x), s)
  | .test k x, s => (decide ((late → Shown S ω s x) ∧ keyOf ω g x = some k), s)
theorem fixed_host (fit : S.Fits μ) (c s) : fixed g (Crew.Sealed.host S late late ω c s) = .pure (answer late ω g c s) := by
  rcases c with z | c | x | ⟨k, x⟩ | ⟨k, x⟩
  iterate 2 rfl
  all_goals rw [Crew.Sealed.host, fixed_map, answer, keyOf]
  · split_ifs
    · exact PMF.pure_map ..
    · rw [Crew.Sealed.fixed_look fit]
      cases S.key ω x fun c => g (.piece c) <;> exact PMF.pure_map ..
  · by_cases a : late ∧ Shown S ω s x
    · rw [if_pos a, Crew.Sealed.fixed_look fit]
      simp only [a, true_and]
      split_ifs <;> exact PMF.pure_map ..
    · rw [if_neg a, if_neg fun u => a ⟨u.1, u.2.1⟩]; exact PMF.pure_map ..
  · by_cases a : late ∧ ¬ Shown S ω s x
    · rw [if_pos a, decide_eq_false fun u => a.2 (u.1 a.1)]; exact PMF.pure_map ..
    · rw [if_neg a]
      erw [Crew.Sealed.fixed_tested fit]
      rw [PMF.pure_map]
      exact congrArg (fun b => PMF.pure (b, s)) (decide_eq_decide.2 (and_iff_right fun u => not_not.1 fun v => a ⟨u, v⟩).symm)
/-- The table as it is read through the listed points. -/
def through (l : List (S.K × S.X)) : (c : Cell S) → c.Ans S
  | .own x => (l.find? (·.2 = x)).elim (g (.own x)) fun p => g (.base p.1 x)
  | c => g c
theorem fixed_routed (l) (p : Code S α) : fixed g (p.via (routed S l)) = fixed (through g l) p :=
  Crew.Masks.fixed_via g (fun c => by
    rcases c with _ | _ | x | _ <;> try rfl
    rw [routed, through]; cases l.find? (·.2 = x) <;> rfl) p
/-- The chance of the verdict true. -/
def worth : Prog (Call S) (Call.Reply S) Bool → List S.C → ℝ≥0∞ :=
  val (fun c s => .pure (answer late ω g c s)) fun b _ => PMF.pure b true
theorem worth_ask (c f s) : worth late ω g (.ask c f) s = worth late ω g (f (answer late ω g c s).1) (answer late ω g c s).2 :=
  (val_ask ..).trans (avg_pure ..)
theorem worth_eq (fit : S.Fits μ) (p s) :
    fixed g (p.serve (Crew.Sealed.host S late late ω) s >>= fun r => pure r.1) true = worth late ω g p s :=
  (fixed_run g _ (fun b _ => pure b) p s).trans (congrArg (val · _ p s) (funext₂ (fixed_host late ω g fit)))
end

/-! ## The box of Crew.Sealed at a setting that is known -/
abbrev At (S : Setting) (ω : S.Ω) : Setting := { S with start := pure ω }
variable {ω : S.Ω}
def place : Cell (At S ω) → Cell S | .other z => .other z | .piece c => .piece c | .own x => .own x | .base k x => .base k x
def back : (c : Cell (At S ω)) → (place c).Ans S → c.Ans _ | .other _ | .piece _ | .own _ | .base .. => id
theorem chance_at (late : Bool) (D : Prog (Call (At S ω)) (Call.Reply _) Bool) :
    (Crew.Sealed.game (At S ω) late late).chance (fun _ => D) = (lazy (Cell.dist S) ((D.serve (Crew.Sealed.host (At S ω) late late ω) [] >>=
      fun r => pure r.1).via fun c => back c <$> call (place c)) (fun _ => none) true).toReal := by
  rw [Moment.tables.1 _ _ _ _ _ (Cell.dist (At S ω)) (Cell.dist S) place back _ (by rintro (_ | _ | _ | _) (_ | _ | _ | _) e <;> cases e <;> rfl)
    (by rintro (_ | _ | _ | _) <;> exact PMF.map_id _), Crew.Sealed.game, chance_on]
  refine congrArg (fun p => (lazy _ p _ true).toReal) ?_
  exact (congrArg (· >>= _) (Proof.Text.serve_const (Crew.Sealed.host (At S ω) late late) ω D [])).trans (Tamper.bm ..)
/-- The table holds other cells and the cells of the listed points. -/
structure Early (l : List (S.K × S.X)) (T : Crew.Sealed.Table S) : Prop where
  (piece : ∀ c, T (.piece c) = none) (own : ∀ x, T (.own x) = none) (base : ∀ k x, T (.base k x) ≠ none ↔ (k, x) ∈ l)
variable (ω) (l : List (S.K × S.X)) (T : Crew.Sealed.Table S)
abbrev hits := l.filter fun p => decide (Hit S ω p)
/-- Values of the table are answered at once. An ask at such a value is tested first if its rest needs a piece. -/
def known : (c : Call S) → Prog (Call (At S ω)) (Call.Reply _) (c.Reply S)
  | .other z => (T (.other z)).elim (call (R := Call.Reply (At S ω)) (.other z)) pure
  | .piece c => call (R := Call.Reply (At S ω)) (.piece c)
  | .eval x => ((hits ω l).find? (·.2 = x)).elim (call (R := Call.Reply (At S ω)) (.eval x)) fun p =>
      pure ((T (.base p.1 x)).getD (Classical.arbitrary S.Y))
  | .ask k x => (T (.base k x)).elim (call (R := Call.Reply (At S ω)) (.ask k x)) fun y => if S.needs ω x = [] then pure y else
      .ask (.test k x) fun b => if b then call (R := Call.Reply (At S ω)) (.eval x) else pure y
  | .test k x => call (R := Call.Reply (At S ω)) (.test k x)
/-- Tests the listed points whose rests need a piece, and returns true if a test passes. -/
def tests (q : Prog (Call (At S ω)) (Call.Reply _) Bool) : List (S.K × S.X) → Prog (Call (At S ω)) (Call.Reply _) Bool
  | [] => q
  | p :: l => if S.needs ω p.2 = [] then tests q l else .ask (.test p.1 p.2) fun b => if b then pure true else tests q l
variable {ω l T}
theorem calls_tests {q n} (h : Law.Calls Call.counts q n) (l) : Law.Calls Call.counts (tests ω q l) (n + l.length) := by
  induction l with
  | nil => exact h
  | cons p l ih =>
    refine calls_ite (Law.calls_mono ih (by simp)) ⟨Nat.le_add_left .., fun b => calls_ite trivial ih⟩
theorem calls_known (c : Call S) : Law.Calls Call.counts (known ω l T c) (1 * (Call.counts c).toNat) := by
  rcases c with z | c | x | ⟨k, x⟩ | ⟨k, x⟩ <;> rw [known]
  · cases T (.other z); exacts [calls_call _ le_rfl, trivial]
  · exact calls_call _ le_rfl
  · cases (hits ω l).find? (·.2 = x); exacts [calls_call _ le_rfl, trivial]
  · cases T (.base k x)
    exacts [calls_call _ le_rfl, calls_ite trivial ⟨le_rfl, fun _ => calls_ite (calls_call _ le_rfl) trivial⟩]
  · exact calls_call _ le_rfl
variable (g : (c : Cell S) → c.Ans S)
def boxed (ω : S.Ω) (c : Cell (At S ω)) : c.Ans _ := back c (g (place c))
/-- No listed point whose rest needs a piece holds the key. -/
def Missed (ω : S.Ω) (l : List (S.K × S.X)) : Prop := ∀ p ∈ l, S.needs ω p.2 ≠ [] → keyOf ω g p.2 ≠ some p.1
theorem worth_tests (late : Bool) (q) (l) (h : late ∨ Missed g ω l) :
    worth (S := At S ω) late ω (boxed g ω) (tests ω q l) [] = worth (S := At S ω) late ω (boxed g ω) q [] := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have ih := ih (h.imp_right fun u p m => u p (List.mem_cons_of_mem _ m))
    rw [tests]
    split_ifs with a
    · exact ih
    rw [worth_ask, answer, decide_eq_false fun u => h.elim
      (fun v => a (List.eq_nil_iff_forall_not_mem.2 fun c m => nomatch u.1 v c m)) fun v => v p List.mem_cons_self a u.2]
    exact ih
theorem worth_hit (q) (l) (h : ¬ Missed g ω l) : worth (S := At S ω) false ω (boxed g ω) (tests ω q l) [] = 1 := by
  induction l with
  | nil => exact (h nofun).elim
  | cons p l ih =>
    rw [tests]
    have next (u : S.needs ω p.2 ≠ [] → keyOf ω g p.2 ≠ some p.1) := ih fun v => h (List.forall_mem_cons.2 ⟨u, v⟩)
    split_ifs with a
    · exact next fun u => (u a).elim
    rw [worth_ask, answer]
    by_cases e : keyOf ω g p.2 = some p.1
    · rw [decide_eq_true ⟨nofun, e⟩]; exact (val_ret ..).trans (PMF.pure_apply_self _)
    · rw [decide_eq_false fun u => e u.2]; exact next fun _ => e
theorem worth_known (fit : S.Fits μ) (early : Early l T) (late : Bool) (h : late ∨ Missed g ω l) (p s) :
    worth (S := At S ω) late ω (boxed g ω) (p.via (known ω l T)) s =
      worth late ω (through (cover T g) (if late then hits ω l else [])) p s := by
  induction p generalizing s with
  | ret b => rfl
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b s)).trans (val_draw ..).symm)
  | ask c k ih =>
    rw [worth_ask, ← ih]
    have key (x) : keyOf ω (through (cover T g) (if late then hits ω l else [])) x = keyOf ω g x := by
      simp only [keyOf, through, cover, early.piece, Option.getD_none]
    have hit {k x} (m : (k, x) ∈ l) (e : S.needs ω x = []) : Hit S ω (k, x) ↔ keyOf ω g x = some k := by
      rw [Hit, and_iff_right e, keyOf, fit.reads ω x _ (fun c => g (.piece c)) (by simp [e])]
    have found {p x} (e : (hits ω l).find? (·.2 = x) = some p) : (p.1, x) ∈ l ∧ S.needs ω x = [] ∧ keyOf ω g x = some p.1 := by
      obtain rfl : p.2 = x := by simpa using List.find?_some e
      obtain ⟨m, u⟩ := List.mem_filter.1 (List.mem_of_find?_eq_some e)
      exact ⟨m, (of_decide_eq_true u).1, (hit m (of_decide_eq_true u).1).1 (of_decide_eq_true u)⟩
    have lost {k x} (e : (hits ω l).find? (·.2 = x) = none) (m : (k, x) ∈ l) (u : S.needs ω x = []) : keyOf ω g x ≠ some k := fun v =>
      List.find?_eq_none.1 e (k, x) (List.mem_filter.2 ⟨m, decide_eq_true ((hit m u).2 v)⟩) (decide_eq_true rfl)
    show worth (S := At S ω) late ω _ (known ω l T c >>= fun r => (k r).via (known ω l T)) s = _
    rcases c with z | c | x | ⟨k', x⟩ | ⟨k', x⟩ <;> simp only [known, answer, key, through, cover, early.piece, early.own, Option.getD_none]
    · cases T (.other z); exacts [worth_ask .., rfl]
    · exact worth_ask ..
    · cases e : (hits ω l).find? (·.2 = x) with
      | some p =>
        obtain ⟨m, -, u⟩ := found e
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ((early.base ..).2 m)
        refine congrArg (fun y => worth (S := At S ω) late ω _ ((k y).via _) s) ?_
        cases late <;> simp [e, u, hy]
      | none =>
        refine (worth_ask ..).trans (congrArg (fun y => worth (S := At S ω) late ω _ ((k y).via _) s) ?_)
        show (if late then g (.own x) else (keyOf ω g x).elim (g (.own x)) fun k => g (.base k x)) = _
        cases late
        swap; · simp [e]
        cases u : keyOf ω g x with
        | none => rfl
        | some k =>
          have : T (.base k x) = none := not_not.1 fun v => have m := (early.base ..).1 v
            (h.resolve_left nofun) _ m (fun n => lost e m n u) u
          simp [this]
    · cases e' : T (.base k' x) with
      | none =>
        refine (worth_ask ..).trans (congrArg (fun y => worth (S := At S ω) late ω _ ((k y).via _) s) ?_)
        refine ite_congr rfl (fun a => ?_) fun _ => rfl
        rw [if_pos a.1]
        cases e : (hits ω l).find? (·.2 = x) with
        | none => rfl
        | some p =>
          obtain ⟨m, -, u⟩ := found e
          cases Option.some.inj (u.symm.trans a.2.2)
          exact ((early.base ..).2 m e').elim
      | some y =>
        have m := (early.base k' x).1 (by rw [e']; nofun)
        by_cases n : S.needs ω x = []
        · simp only [Option.elim_some, if_pos n]
          refine congrArg (fun y => worth (S := At S ω) late ω _ ((k y).via _) s) ?_
          split_ifs with a b
          · cases e : (hits ω l).find? (·.2 = x) with
            | none => exact (lost e m n a.2.2).elim
            | some p =>
              cases Option.some.inj ((found e).2.2.symm.trans a.2.2)
              simp [e']
          · exact (b a.1).elim
          · rfl
        simp only [Option.elim_some, if_neg n]
        refine (worth_ask ..).trans ?_
        by_cases a : late ∧ Shown S ω s x ∧ keyOf ω g x = some k'
        · rw [answer, decide_eq_true ⟨fun _ => a.2.1, a.2.2⟩, if_pos a, if_pos a.1]
          refine (worth_ask ..).trans (congrArg (fun y => worth (S := At S ω) late ω _ ((k y).via _) s) ((if_pos a.1).trans ?_))
          cases e : (hits ω l).find? (·.2 = x)
          exacts [rfl, (n (found e).2.1).elim]
        · rw [answer, decide_eq_false fun u => h.elim (fun v => a ⟨v, u.1 v, u.2⟩) fun v => v _ m n u.2, if_neg a]; rfl
    · exact worth_ask ..
theorem fixed_at (fit : S.Fits μ) (late : Bool) (D : Prog (Call (At S ω)) (Call.Reply _) Bool) :
    fixed (cover (fun _ => none) g) ((D.serve (Crew.Sealed.host (At S ω) late late ω) [] >>= fun r => pure r.1).via
      fun c => back c <$> call (place c)) true = worth (S := At S ω) late ω (boxed g ω) D [] :=
  (congrArg (· true) (Crew.Masks.fixed_via g (a := boxed g ω) (fun _ => rfl) _)).trans
    (worth_eq (S := At S ω) late ω _ ⟨fit.countable, fit.reads, fit.spread⟩ D [])
/-- The run after the naming. -/
def after (late : Bool) (ω : S.Ω) (l : List (S.K × S.X)) (p : Prog (Call S) (Call.Reply S) Bool) : Code S Bool :=
  (p.serve (Crew.Sealed.host S late late ω) [] >>= fun r => pure r.1).via (routed S (if late then l else []))
theorem after_le (pos : 0 ≤ μ) (fit : S.Fits μ) (early : Early l T) {p n} (calls : Law.Calls Call.counts p n) :
    lazy (Cell.dist S) (after false ω (hits ω l) p) T true ≤
      lazy (Cell.dist S) (after true ω (hits ω l) p) T true + .ofReal ((n + l.length : ℕ) * μ) := by
  have := Crew.Sealed.countable fit
  have near := (Crew.Sealed.near (At S ω) μ (fun _ => tests ω (p.via (known ω l T)) l) _ pos ⟨fit.countable, fit.reads, fit.spread⟩
    fun _ => calls_tests (calls_via (k := 1) calls calls_known) l).1
  rw [chance_at, chance_at, one_mul] at near
  have top (q : Code S Bool) := PMF.apply_ne_top (lazy (Cell.dist S) q fun _ => none) true
  refine (lazy_cover _ fun g => ?_).trans (((ENNReal.ofReal_toReal (top _)).symm.trans_le (ENNReal.ofReal_le_ofReal near)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add_left ((ENNReal.ofReal_toReal (top _)).trans_le (lazy_cover _ fun g => ?_)) _)))
  · rw [fixed_at g fit, after, fixed_routed, worth_eq _ _ _ fit]
    by_cases h : Missed g ω l
    · rw [worth_tests g _ _ _ (.inr h), worth_known g fit early _ (.inr h)]
    · rw [worth_hit g _ _ h, ← worth_eq _ _ _ fit]; exact PMF.coe_le_one ..
  · rw [fixed_at g fit, after, fixed_routed, worth_eq _ _ _ fit, worth_tests g _ _ _ (.inl rfl), worth_known g fit early _ (.inl rfl)]

/-! ## The calls before the naming -/
variable (no : (x : Call S) → x.Reply S)
theorem serve_named (late : Bool) (p : Prog (Call S ⊕ S.Ω) (Named (Call.Reply S) S.Ω) α) (s) :
    p.serve (host S no late) (some ω, l, s) = (fun r => (r.1, some ω, l, r.2)) <$>
      (erase p).serve (fun x s => (Crew.Sealed.host S late late ω x s).via (routed S (if late then l else []))) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask y k ih =>
    rcases y with x | d
    swap; · exact ih () s
    have e : host S no late (.inl x) (some ω, l, s) = (fun r => (r.1, some ω, l, r.2)) <$>
      (Crew.Sealed.host S late late ω x s).via (routed S (if late then l else [])) := by cases x <;> rfl
    refine (congrArg (· >>= _) e).trans ((Tamper.bm ..).trans (Eq.trans ?_ (Tamper.mb ..).symm))
    exact bind_congr fun r => ih r.1 r.2
theorem calls_erase {Q D : Type} {R : Q → Type} {c : Q → Bool} {p : Prog (Q ⊕ D) (Named R D) α} {n}
    (u : Law.Calls (onBelow c) p n) : Law.Calls c (erase p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (u b hb)
  | ask y k ih => rcases y with x | d; exacts [⟨u.1, fun r => ih r (u.2 r)⟩, ih () (u.2 ())]
theorem early_le (pos : 0 ≤ μ) (fit : S.Fits μ) (p : Prog (Call S ⊕ S.Ω) (Named (Call.Reply S) S.Ω) Bool) :
    ∀ n l T, Early l T → Law.Calls (onBelow Call.counts) p n →
      lazy (Cell.dist S) (p.serve (host S no false) (none, l, []) >>= fun r => pure r.1) T true ≤
        lazy (Cell.dist S) (p.serve (host S no true) (none, l, []) >>= fun r => pure r.1) T true + .ofReal ((n + l.length : ℕ) * μ) := by
  have mean {β : Type} (q : PMF β) {f f' : β → PMF Bool} {e : ℝ≥0∞} (h : ∀ b ∈ q.support, f b true ≤ f' b true + e) :
      q.bind f true ≤ q.bind f' true + e := by
    rw [bind_true, bind_true, ← avg_const q e, ← Key.avg_add]; exact avg_le_avg h
  have cell (c : Cell S) {k k' : c.Ans S → Code S Bool} {T : Crew.Sealed.Table S} {e : ℝ≥0∞} (h : ∀ v, lazy (Cell.dist S) (k v)
      (update T c (some v)) true ≤ lazy (Cell.dist S) (k' v) (update T c (some v)) true + e) :
      lazy (Cell.dist S) (.ask c k) T true ≤ lazy (Cell.dist S) (.ask c k') T true + e := by
    cases u : T c with
    | some v => rw [lazy_ask_some _ u, lazy_ask_some _ u]; simpa only [← u, update_eq_self] using h v
    | none => rw [lazy_ask_none _ u, lazy_ask_none _ u]; exact mean _ fun v _ => h v
  induction p with
  | ret a => exact fun _ _ _ _ _ => le_self_add
  | draw q k ih => exact fun n l T e u => mean q fun b m => ih b n l T e (u b m)
  | ask y k ih =>
    intro n l T e u
    have less (r) (m : ℕ) := (ih r (n - m) l T e · |>.trans (add_le_add_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.add_le_add_right (Nat.sub_le n m) l.length)) pos)) _))
    rcases y with (z | c | x | ⟨k', x⟩ | ⟨k', x⟩) | ω
    · refine cell (.other z) fun v => ih v n l _ ⟨fun c => ?_, fun x => ?_, fun k x => ?_⟩ (u.2 v) <;> rw [update_of_ne (by nofun)]
      exacts [e.piece c, e.own x, e.base k x]
    · exact less _ _ (u.2 _)
    · exact less _ _ (u.2 _)
    · refine cell (.base k' x) fun v => (ih v (n - 1) ((k', x) :: l) _ ⟨fun c => ?_, fun y => ?_, fun k y => ?_⟩ (u.2 v)).trans_eq ?_
      · rw [update_of_ne (by nofun), e.piece]
      · rw [update_of_ne (by nofun), e.own]
      · by_cases a : (k, y) = (k', x)
        · cases a; simp
        · rw [update_of_ne fun b => a (by cases b; rfl), e.base, List.mem_cons, or_iff_right a]
      · rw [List.length_cons, show n - 1 + (l.length + 1) = n + l.length from have : 1 ≤ n := u.1; by omega]; rfl
    · exact less _ _ (u.2 _)
    · have named (late : Bool) : (Prog.ask (.inr ω) k).serve (host S no late) (none, l, []) >>= (fun r => pure r.1) =
          after late ω (hits ω l) (erase (k ())) := by
        refine (congrArg (· >>= _) (serve_named no late (k ()) [])).trans ((Tamper.bm ..).trans ?_)
        rw [after, Hop.via_bind, Hop.via_serve]; rfl
      rw [named, named]
      exact after_le pos fit e (calls_erase (u.2 ()))
theorem near : Near := fun S μ no D n pos fit calls => by
  have := early_le no pos fit (D ()) n [] (fun _ => none) ⟨fun _ => rfl, fun _ => rfl, fun _ _ => by simp⟩ calls
  rw [game, game, chance_on, chance_on, ← ENNReal.toReal_ofReal (mul_nonneg n.cast_nonneg pos),
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) this
end Graupel.Turns.Keys.Box
