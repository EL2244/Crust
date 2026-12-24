import MoulinHelped.Sealed.Keys.Proof.FlowingBase
/-! # The shape of the skeleton's steps, and a rule for simulations -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf

abbrev Pr (G : Setup) := Party G × Party G
/-- The part of the state that decides the special reads. -/
structure Book (G : Setup) where
  (kinds : List (Dig × Bool)) (names truth : List ((Dig × Pr G) × Option (Handle G))) (offs : List (Dig × Pr G × Option (Handle G)))
  (lanes : List ((Dig × Pr G) × Option (Handle G)))
def book (s : Mid G) : Book G := ⟨s.kinds, s.names, s.truth, s.offs, s.lanes⟩
def Book.note (b : Book G) (x : Dig) (k : Bool) : Book G := { b with kinds := (x, k) :: b.kinds }
def Book.name (b : Book G) (rid : Dig) (p : Pr G) (h : Option (Handle G)) : Book G := { b.note rid false with names := b.names ++ [((rid, p), h)] }
/-- The cells that special reads use. -/
def Special : At G → Prop
  | .inl (.inl (.key ..)) | .inl (.inl (.seeds ..)) | .inl (.inr (.run ..)) | .inl (.inr (.flow ..)) | .inl (.inr (.off ..)) | .inl (.inr (.wide ..))
  | .inl (.inl (.pad ..)) | .inl (.inr (.pad ..)) | .inl (.inr (.slip ..)) => True
  | _ => False
/-- The points under a run key or under the seed of wide integers. -/
def under' : At G → Bool | .inl (.inl (.base (.streams ..))) | .inl (.inr (.base (.wide _))) => true | _ => false
/-- The program reads cells that ok allows, and its results meet P. -/
def Tidy (ok : At G → Prop) (P : α → Prop) : Low G α → Prop
  | .ret a => P a | .draw _ k => ∀ b, Tidy ok P (k b) | .ask z k => ok z ∧ ∀ v, Tidy ok P (k v)
section
variable {ok ok' : At G → Prop} {P : α → Prop} {P' : β → Prop}
theorem Tidy.bind {p : Low G α} {f : α → Low G β} (h : Tidy ok P p) (u : ∀ a, P a → Tidy ok P' (f a)) : Tidy ok P' (p >>= f) := by
  show Tidy ok P' (p.bind f)
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem Tidy.map {p : Low G α} (f : α → β) (h : Tidy ok (fun _ => True) p) (u : ∀ a, P' (f a)) : Tidy ok P' (f <$> p) := h.bind fun a _ => u a
theorem Tidy.ite {c : Prop} {_ : Decidable c} {p q : Low G α} (h : Tidy ok P p) (u : Tidy ok P q) : Tidy ok P (if c then p else q) := by
  split_ifs; exacts [h, u]
theorem Tidy.mapM {A : Type} {f : A → Low G α} (h : ∀ x, Tidy ok (fun _ => True) (f x)) (l : List A) : Tidy ok (fun _ => True) (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact (h x).bind fun _ _ => ih.bind fun _ _ => trivial
theorem Tidy.mono {p : Low G α} (h : Tidy ok P p) (u : ∀ z, ok z → ok' z) : Tidy ok' P p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨u z h.1, fun v => ih v (h.2 v)⟩
end
def Still (z : At G) : Prop := ¬ Special z ∧ under' z = false
theorem Tidy.upto {P : α → Prop} {p : Low G α} (h : Tidy Still P p) : Upto under' p 0 := by
  refine ⟨?_⟩
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask z k ih => exact ⟨by rw [h.1.2]; rfl, fun v => Law.calls_mono (ih v (h.2 v)) (Nat.zero_le _)⟩
theorem one (z : At G) (h : Still z) : Tidy Still (fun _ => True) (.ask z .ret) := ⟨h, fun _ => trivial⟩
variable (s : Mid G)
theorem tidy_key (i j h) : Tidy Still (fun _ => True) (s.key i j h) := by
  cases h
  exacts [trivial, (one _ ⟨id, rfl⟩).bind fun _ _ => (one _ ⟨id, rfl⟩).bind fun _ _ => trivial]
theorem tidy_mark (i κ l j out v) : Tidy Still (fun _ => True) (s.mark i κ l j out v) :=
  .ite ((tidy_key ..).bind fun _ _ => one _ ⟨id, rfl⟩) (one _ ⟨id, rfl⟩)
theorem tidy_echo (i κ j out v e) : Tidy Still (fun _ => True) (s.echo i κ j out v e) :=
  .ite ((tidy_key ..).bind fun _ _ => one _ ⟨id, rfl⟩) (one _ ⟨id, rfl⟩)
theorem tidy_run {i j h rid} (c : j ∈ G.corrupt) : Tidy Still (fun _ => True) (s.runKey i j h rid) := by
  rw [Mid.runKey, if_pos c]; exact (tidy_key ..).bind fun _ _ => one _ ⟨id, rfl⟩
theorem tidy_close (i κ l v S last m) : Tidy Still (fun y => book y.2 = book s) (s.close false i κ l v S last m) := by
  refine (Tidy.mapM (fun j => tidy_mark ..) _).bind fun give _ => (Tidy.mapM (fun j => tidy_mark ..) _).bind fun due _ => ?_
  have pad (t : Mid G) : Tidy Still (fun _ => True) ((t.held.lookup (l, v, i)).elim (look (.base (.cover l (total due) v i))) (pure ·.2)) := by
    cases t.held.lookup (l, v, i); exacts [one _ ⟨id, rfl⟩, trivial]
  have hs : Tidy Still (fun _ => True) (((others S i).zip due).mapM fun y => look (.base (.markHash v y.1 i y.2))) :=
    Tidy.mapM (fun y : Party G × Mark => one (.inl (.inl (.base (.markHash v y.1 i y.2)))) ⟨id, rfl⟩) _
  by_cases g : s.Gave l v i <;> cases last <;> simp only [g, Bool.false_eq_true, false_and, if_false, if_true, pure_bind]
  · exact (pad s).bind fun _ _ => by exact rfl
  · exact hs.bind fun _ _ => (pad s).bind fun _ _ => by exact rfl
  · exact (pad { s with held := [] ++ s.held }).bind fun _ _ => by exact rfl
  · exact hs.bind fun _ _ => (pad { s with held := [] ++ s.held }).bind fun _ _ => by exact rfl
theorem ask_base (x : Point G) : s.ask false x = look (.base x) := by
  cases x with
  | cover l y v i => simp only [Mid.ask]; split <;> simp
  | markHash v j i y => simp only [Mid.ask]; split <;> simp
  | _ => rfl
theorem more_one (x : More G) : ∃ c, ∃ f : Extra.Ans c → x.Ans, s.more x = .ask (.inl (.inr c)) (fun y => .ret (f y)) ∧ ¬ Special (.inl (.inr c)) := by
  cases x with
  | half k i j h => simp only [Mid.more]; split_ifs; exacts [⟨.half i j h, id, rfl, id⟩, ⟨.base (.half k i j h), id, rfl, id⟩]
  | cts c => exact ⟨.base (.cts c), id, rfl, id⟩
  | coins sv t i j => exact ⟨.base (.coins sv t i j), id, rfl, id⟩
  | wide y => exact ⟨.base (.wide y), id, rfl, id⟩

/-- The book changes with no special read. -/
inductive Moves (b : Book G) : Book G → Prop
  | same : Moves b b
  | name rid p h : (rid, true) ∉ b.kinds → Moves b (b.name rid p h)
  | note rid : (rid, false) ∉ b.kinds → Moves b (b.note rid true)
  | lay l : Moves b { b with lanes := b.lanes ++ l }
/-- The book changes with a special read. -/
inductive Fires (b : Book G) : Read G → Book G → Prop
  | seeds i u th : (th, true) ∉ b.kinds → Fires b (.seeds i u th) (b.note th false)
  | run h rid p : (rid, true) ∉ b.kinds → Fires b (.run h rid p ((b.name rid p h).names.lookup (rid, p) = some h)) (b.name rid p h)
  | sure h rid x y : (rid, false) ∉ b.kinds →
      b.truth.lookup (rid, pairOf x y) = some h ∨ b.truth.lookup (rid, pairOf x y) = none ∧ (rid, pairOf x y, h) ∉ b.offs →
      Fires b (.flow h rid x y true) { b.note rid true with truth := b.truth ++ [((rid, pairOf x y), h)] }
  | off h rid x y : (rid, false) ∉ b.kinds → b.truth.lookup (rid, pairOf x y) ≠ some h →
      Fires b (.flow h rid x y false) { b.note rid true with offs := (rid, pairOf x y, h) :: b.offs }
  | wide i u th : (th, false) ∉ b.kinds → Fires b (.wide i u th) (b.note th true)
/-- The program reads still cells and pads whose context has a first name, and its results meet P. -/
def Padded (b : Book G) (P : α → Prop) : Reads G α → Prop
  | .ret a => P a | .draw _ k => ∀ y, Padded b P (k y)
  | .ask z k => ((∃ c, z = .cell c ∧ Still c) ∨ ∃ h v p, z = .pad h v p (b.lanes.lookup (v, p) = some h) ∧ b.lanes.lookup (v, p) ≠ none) ∧ ∀ y, Padded b P (k y)
theorem Padded.bind {b : Book G} {P : α → Prop} {P' : β → Prop} {p : Reads G α} {f : α → Reads G β} (h : Padded b P p) (u : ∀ a, P a → Padded b P' (f a)) :
    Padded b P' (p >>= f) := by
  show Padded b P' (p.bind f)
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun y => ih y (h y)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem Padded.plain {b : Book G} {P : α → Prop} {p : Low G α} (h : Tidy Still P p) : Padded b P (plainly p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun y => ih y (h y)
  | ask z k ih => exact ⟨.inl ⟨z, rfl, h.1⟩, fun v => ih v (h.2 v)⟩
theorem Padded.mapM {b : Book G} {A : Type} {f : A → Reads G α} (l : List A) (h : ∀ x ∈ l, Padded b (fun _ => True) (f x)) : Padded b (fun _ => True) (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact (h x (.head _)).bind fun _ _ => (ih fun y m => h y (.tail _ m)).bind fun _ _ => trivial
theorem lookup_lay (i κ v S) {j} (m : j ∈ others S i) : (s.lay i κ v S).lanes.lookup (v, pairOf i j) ≠ none := fun e => by
  have := List.lookup_eq_none_iff.1 e _ (List.mem_append_right _ (List.mem_map_of_mem m))
  simp at this
theorem padded_pad (i κ v S) : Padded (book (s.lay i κ v S)) (fun _ => True) (padOf i S (lane (s.lay i κ v S) i κ v)) := by
  refine Padded.bind (Padded.mapM _ fun j m => Padded.bind (P := fun _ => True) (p := lane (s.lay i κ v S) i κ v j) ?_ fun _ _ => by exact trivial)
    fun _ _ => by exact trivial
  rw [lane]; split_ifs
  exacts [.plain ((tidy_key ..).bind fun _ _ => one _ ⟨id, rfl⟩), ⟨.inr ⟨_, _, _, rfl, lookup_lay s i κ v S m⟩, fun _ => trivial⟩]
def cost : Svc G → ℕ | .wish _ (.old _ (.ora _)) => 0 | .wish .. | .ask _ | .more _ => 1 | _ => 0
/-- A step is a program on plain cells, one special read, or a program that reads pads. -/
inductive Shape (b : Book G) (n : ℕ) : Reads G (α × Mid G) → Prop
  | plain p b' : Tidy (¬ Special ·) (fun y => book y.2 = b') p → Upto under' p n → Moves b b' → Shape b n (plainly p)
  | fire a (f : a.Ans → α × Mid G) b' : Fires b a b' → (∀ y, book (f y).2 = b') → 1 ≤ n → Shape b n (f <$> get a)
  | pads p b' : Padded b' (fun y => book y.2 = b') p → Moves b b' → Shape b n p
theorem Shape.still {b b' n} {p : Low G (α × Mid G)} (h : Tidy Still (fun y => book y.2 = b') p) (m : Moves b b') : Shape b n (plainly p) :=
  .plain p b' (h.mono fun _ u => u.1) (h.upto.mono (Nat.zero_le _)) m
theorem Shape.same {n} {p : Low G (α × Mid G)} (h : Tidy Still (fun y => book y.2 = book s) p) : Shape (book s) n (plainly p) := .still h .same
theorem plainly_map (f : α → β) (p : Low G α) : f <$> plainly p = plainly (f <$> p) := (Hop.via_map ..).symm
theorem shape_laid {n} (i κ v S stop) (a : β) {fin : Vals → β × Mid G} (h : ∀ w, book (fin w).2 = book (s.lay i κ v S)) :
    Shape (book s) n (laid s i κ v S stop a fin) := by
  rw [laid]; split_ifs
  exacts [.still (p := pure (a, s)) rfl .same, .pads _ _ ((padded_pad s i κ v S).bind fun w _ => h w) (.lay _)]
theorem shape (x : Svc G) : Shape (book s) (cost x) (skeleton x s) := by
  have none {β} (a : β) {n} : Shape (book s) n (pure (a, s)) := .still (p := pure (a, s)) rfl .same
  have base {β} (z : At G) (f : Below G z → β × Mid G) (u : ¬ Special z) (e : ∀ y, book (f y).2 = book s) :
      Shape (book s) 1 (plainly (.ask z fun y => .ret (f y))) := .plain _ _ ⟨u, e⟩ (.ask z f (Bool.toNat_le _)) .same
  rcases x with z | x | x | z | _ | _ | ⟨c, x⟩ | ⟨i, ⟨κ, x⟩ | c | _ | ⟨j, h, rid, out⟩ | ⟨u, th⟩⟩
  · exact .same s ⟨⟨id, rfl⟩, fun _ => (rfl : book s = book s)⟩
  · show Shape _ _ (plainly (_ <$> s.ask false x)); rw [ask_base]; exact base _ _ id fun _ => rfl
  · obtain ⟨c, f, e, u⟩ := more_one s x
    show Shape _ _ (plainly (_ <$> s.more x)); rw [e]; exact base _ (fun y => (f y, s)) u fun _ => rfl
  · exact .same s ⟨⟨id, rfl⟩, fun _ => (rfl : book s = book s)⟩
  · exact none _
  · exact none _
  · cases x
    exacts [.same s ⟨⟨id, rfl⟩, fun _ => (rfl : book s = book s)⟩, .same s (.ite ⟨⟨id, rfl⟩, fun _ => (rfl : book s = book s)⟩ (rfl : book s = book s))]
  · cases x with
    | ora z => exact .same s ⟨⟨id, rfl⟩, fun _ => (rfl : book s = book s)⟩
    | hash | nonce => exact .same s ⟨⟨id, rfl⟩, fun _ => (rfl : book s = book s)⟩
    | pub x => show Shape _ _ (plainly (_ <$> s.ask false x)); rw [ask_base]; exact base _ _ id fun _ => rfl
    | seeds u th =>
      simp only [skeleton]; split_ifs with c
      exacts [none _, .fire _ _ _ (.seeds i u th c) (fun _ => rfl) le_rfl]
    | runKey j rid =>
      simp only [skeleton]; split_ifs with c k
      · exact none _
      · rw [plainly_map]; exact .still ((tidy_run s k).map _ fun _ => rfl) (.name rid _ _ c)
      · exact .fire _ _ _ (.run (κ j) rid _ c) (fun _ => rfl) le_rfl
    | tag => exact .same s ((tidy_echo ..).map _ fun _ => (rfl : book s = book s))
    | check => exact .same s (.ite ((tidy_echo ..).map _ fun _ => (rfl : book s = book s)) (rfl : book s = book s))
    | close => exact .same s (.ite (rfl : book s = book s) (tidy_close ..))
    | due => exact .same s (.ite (rfl : book s = book s) ((Tidy.mapM (fun _ => tidy_mark ..) _).map _ fun _ => (rfl : book s = book s)))
    | expects => exact .same s (.ite (rfl : book s = book s) ((tidy_mark ..).map _ fun _ => (rfl : book s = book s)))
    | deposit | padded | verdict => exact shape_laid s _ _ _ _ _ _ fun _ => rfl
  · exact .same s ⟨⟨id, rfl⟩, fun _ => (rfl : book s = book s)⟩
  · exact .same s ⟨⟨id, rfl⟩, fun _ => (rfl : book s = book s)⟩
  · simp only [skeleton]
    by_cases c : s.Crossed rid true
    · rw [if_pos c]; exact none _
    rw [if_neg c]
    by_cases k : j ∈ G.corrupt
    · rw [if_pos k, plainly_map]
      have t := tidy_run (s.note rid true) (i := i) (h := h) (rid := rid) k
      exact .plain _ _ (Tidy.map _ ((t.mono fun _ u => u.1).bind fun _ _ => by exact ⟨id, fun _ => trivial⟩) fun _ => rfl)
        (.map _ (t.upto.then fun _ => .ask _ id le_rfl)) (.note rid c)
    rw [if_neg k, ← pair_out i j out]
    by_cases e : (s.note rid true).truth.lookup (rid, pairOf (if out then (i, j) else (j, i)).1 (if out then (i, j) else (j, i)).2) = some h ∨
        (s.note rid true).truth.lookup (rid, pairOf (if out then (i, j) else (j, i)).1 (if out then (i, j) else (j, i)).2) = .none ∧
        (rid, pairOf (if out then (i, j) else (j, i)).1 (if out then (i, j) else (j, i)).2, h) ∉ (s.note rid true).offs ∧ (s.note rid true).Hint i j h rid
    · rw [if_pos e]; exact .fire _ _ _ (.sure h rid _ _ c (e.imp_right fun u => ⟨u.1, u.2.1⟩)) (fun _ => rfl) le_rfl
    · rw [if_neg e]; exact .fire _ _ _ (.off h rid _ _ c fun u => e (.inl u)) (fun _ => rfl) le_rfl
  · simp only [skeleton]; split_ifs with c
    exacts [none _, .fire _ _ _ (.wide i u th c) (fun _ => rfl) le_rfl]

/-! ## Simulations -/
section
variable {Z Z' : Type} {W : Z → Type} {W' : Z' → Type} {ν : (z : Z) → PMF (W z)} {ν' : (z : Z') → PMF (W' z)}
  {g : (a : Read G) → Prog Z W a.Ans} {g' : (a : Read G) → Prog Z' W' a.Ans} {I : Book G → Tab W → Tab W' → Prop}
/-- The read a takes the tables from the book b to the book b', with one answer on both sides. -/
def Takes (ν : (z : Z) → PMF (W z)) (ν' : (z : Z') → PMF (W' z)) (g : (a : Read G) → Prog Z W a.Ans) (g' : (a : Read G) → Prog Z' W' a.Ans)
    (I : Book G → Tab W → Tab W' → Prop) (b : Book G) (a : Read G) (b' : Book G) : Prop :=
  ∀ T T' (K : a.Ans → Prog Z W Bool) (K' : a.Ans → Prog Z' W' Bool) (d : ℝ≥0∞), I b T T' →
    (∀ v T T', I b' T T' → lazy ν (K v) T true ≤ lazy ν' (K' v) T' true + d) → lazy ν (g a >>= K) T true ≤ lazy ν' (g' a >>= K') T' true + d
/-- The game of the skeleton under the reads g. -/
def skeletal (ν : (z : Z) → PMF (W z)) (g : (a : Read G) → Prog Z W a.Ans) : Game Unit (Svc.Ans (G := G)) Bool :=
  .on ν (.draw (unif (Keys G)) fun K => .ret ((), ({ keys := K } : Mid G))) (fun x s => (skeleton x s).via g) fun b s => pure (b && decide s.Apart)
theorem simulated (cells : ∀ b z, ¬ Special z → Takes ν ν' g g' I b (.cell z) b) (moves : ∀ b b' T T', Moves b b' → I b T T' → I b' T T')
    (fires : ∀ b a b', Fires b a b' → Takes ν ν' g g' I b a b')
    (pads : ∀ b h v p, b.lanes.lookup (v, p) ≠ none → Takes ν ν' g g' I b (.pad h v p (b.lanes.lookup (v, p) = some h)) b) (start : I ⟨[], [], [], [], []⟩ (fun _ => none) fun _ => none) (B) :
    (skeletal ν g).chance B ≤ (skeletal ν' g').chance B := by
  have plain {β} (b) (P : β → Prop) (p : Low G β) (K K') (d : ℝ≥0∞) (t : Tidy (¬ Special ·) P p)
      (h : ∀ r T T', P r → I b T T' → lazy ν (K r) T true ≤ lazy ν' (K' r) T' true + d) :
      ∀ T T', I b T T' → lazy ν ((plainly p).via g >>= K) T true ≤ lazy ν' ((plainly p).via g' >>= K') T' true + d := by
    induction p with
    | ret a => exact fun T T' => h a T T' t
    | draw q k ih =>
      intro T T' i
      refine (lazy_drawn q _ T).trans_le (le_trans ?_ (add_le_add (lazy_drawn q _ T').ge le_rfl))
      rw [← avg_plus]; exact avg_le_avg fun c _ => ih c (t c) T T' i
    | ask z k ih =>
      intro T T' i
      show lazy ν ((g (.cell z) >>= _) >>= K) T true ≤ lazy ν' ((g' (.cell z) >>= _) >>= K') T' true + d
      rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
      exact cells b z t.1 T T' _ _ d i fun v T T' i => ih v (t.2 v) T T' i
  have padding {β} (b) (P : β → Prop) (p : Reads G β) (K K') (d : ℝ≥0∞) (t : Padded b P p)
      (h : ∀ r T T', P r → I b T T' → lazy ν (K r) T true ≤ lazy ν' (K' r) T' true + d) :
      ∀ T T', I b T T' → lazy ν (p.via g >>= K) T true ≤ lazy ν' (p.via g' >>= K') T' true + d := by
    induction p with
    | ret a => exact fun T T' => h a T T' t
    | draw q k ih =>
      intro T T' i
      refine (lazy_drawn q _ T).trans_le (le_trans ?_ (add_le_add (lazy_drawn q _ T').ge le_rfl))
      rw [← avg_plus]; exact avg_le_avg fun c _ => ih c (t c) T T' i
    | ask z k ih =>
      intro T T' i
      show lazy ν ((g z >>= _) >>= K) T true ≤ lazy ν' ((g' z >>= _) >>= K') T' true + d
      rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
      obtain ⟨⟨c, rfl, u⟩ | ⟨h', v, p, rfl, u⟩, t⟩ := t
      exacts [cells b c u.1 T T' _ _ d i fun v T T' i => ih v (t v) T T' i, pads b h' v p u T T' _ _ d i fun v T T' i => ih v (t v) T T' i]
  have := counted_chance (ν := ν) (ν' := ν') (o := fun _ => false) (Rel := fun s T t T' => t = s ∧ I (book s) T T') (ε := 0) le_rfl
    (h := fun x s => (skeleton x s).via g) (h' := fun x s => (skeleton x s).via g') (l := fun b s => b && decide s.Apart) (l' := fun b s => b && decide s.Apart)
    ?_ (fun _ _ _ _ _ u => by rw [u.1]) (unif (Keys G)) (fun _ => ()) (fun K => { keys := K }) (fun K => { keys := K }) (fun _ => ⟨rfl, start⟩) B 0
    fun _ => Sessions.calls_none _
  · rw [Nat.cast_zero, zero_mul, add_zero] at this; exact this
  rintro x s T t T' K K' d ⟨rfl, i⟩ h
  refine le_trans ?_ (add_le_add le_rfl (le_self_add (a := d)))
  have sh := shape t x
  beta_reduce
  generalize skeleton x t = p at sh
  cases sh with
  | plain p b' u _ m => exact plain b' _ p K K' d u (fun r T T' e i => h r.1 r.2 T r.2 T' ⟨rfl, e ▸ i⟩) T T' (moves _ _ _ _ m i)
  | pads p b' u m => exact padding b' _ p K K' d u (fun r T T' e i => h r.1 r.2 T r.2 T' ⟨rfl, e ▸ i⟩) T T' (moves _ _ _ _ m i)
  | fire a f b' u e _ =>
    rw [Hop.via_map, Hop.via_map, via_get, via_get, bind_map_left, bind_map_left]
    exact fires _ a b' u T T' _ _ d i fun v T T' i => h _ _ T _ T' ⟨rfl, (e v).symm ▸ i⟩
/-- Pairs of cells that hold one value. -/
structure Links (ν : (z : Z) → PMF (W z)) (ν' : (z : Z') → PMF (W' z)) where
  (ι : Type) (e : ι → Z) (e' : ι → Z') (c : (i : ι) → W (e i) → W' (e' i)) (law : ∀ i, (ν (e i)).map (c i) = ν' (e' i))
  (S : Book G → ι → Prop) (U : Book G → Z → Prop) (U' : Book G → Z' → Prop)
  inj : ∀ b i j, S b i → S b j → e i = e j ∨ e' i = e' j → i = j
variable (L : Links (G := G) ν ν')
def Links.Holds (b : Book G) (T : Tab W) (T' : Tab W') : Prop :=
  (∀ i, L.S b i → (T (L.e i)).map (L.c i) = T' (L.e' i)) ∧ (∀ z, L.U b z → T z = none) ∧ ∀ z, L.U' b z → T' z = none
def Links.Grows (b b' : Book G) : Prop :=
  (∀ i, L.S b' i → L.S b i ∨ L.U b (L.e i) ∧ L.U' b (L.e' i)) ∧ (∀ z, L.U b' z → L.U b z) ∧ ∀ z, L.U' b' z → L.U' b z
variable {L}
theorem Links.start (b) : L.Holds b (fun _ => none) fun _ => none := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Links.Holds.grow {b b' T T'} (h : L.Holds b T T') (u : L.Grows b b') : L.Holds b' T T' :=
  ⟨fun i m => (u.1 i m).elim (h.1 i) fun w => by rw [h.2.1 _ w.1, h.2.2 _ w.2]; rfl, fun z m => h.2.1 z (u.2.1 z m), fun z m => h.2.2 z (u.2.2 z m)⟩
theorem Links.Holds.read {b T T'} (h : L.Holds b T T') (j : L.ι) (m : L.S b j) (u : ¬ L.U b (L.e j)) (u' : ¬ L.U' b (L.e' j))
    {k : W (L.e j) → Prog Z W Bool} {k' : W' (L.e' j) → Prog Z' W' Bool} {d : ℝ≥0∞}
    (next : ∀ v T T', L.Holds b T T' → lazy ν (k v) T true ≤ lazy ν' (k' (L.c j v)) T' true + d) :
    lazy ν (.ask (L.e j) k) T true ≤ lazy ν' (.ask (L.e' j) k') T' true + d := by
  refine both_ask (L.c j) (L.law j) (h.1 j m) fun v => next v _ _ ⟨fun i n => ?_, fun z n => ?_, fun z n => ?_⟩
  · by_cases c : i = j
    · subst c; rw [put_self, put_self]; rfl
    · rw [put_ne _ _ fun w => c (L.inj b i j n m (.inl w)), put_ne _ _ fun w => c (L.inj b i j n m (.inr w))]; exact h.1 i n
  · rw [put_ne _ _ fun w : z = L.e j => u (w ▸ n)]; exact h.2.1 z n
  · rw [put_ne _ _ fun w : z = L.e' j => u' (w ▸ n)]; exact h.2.2 z n
end
end MoulinHelped.Sealed.Keys.Flow
