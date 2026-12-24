import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.FlowingBase
/-! # The shape of the skeleton's steps, and a rule for simulations -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf

abbrev Pr (G : Setup) := Party G × Party G
/-- The part of the state that decides the special reads. -/
structure Book (G : Setup) where
  (kinds : List (Dig × Bool)) (names truth : List ((Dig × Pr G) × Option (Handle G))) (offs : List (Dig × Pr G × Option (Handle G)))
  (roles : List (Dig × Finset (Party G)))
def book (s : Mid G) : Book G := ⟨s.kinds, s.names, s.truth, s.offs, s.roles⟩
def Book.note (b : Book G) (x : Dig) (k : Bool) : Book G := { b with kinds := (x, k) :: b.kinds }
def Book.name (b : Book G) (rid : Dig) (p : Pr G) (h : Option (Handle G)) : Book G := { b.note rid false with names := b.names ++ [((rid, p), h)] }
/-- The identifier serves a key run with the new parties R. -/
def Book.cast (b : Book G) (rid : Dig) (R : Finset (Party G)) : Book G := { b.note rid true with roles := (rid, R) :: b.roles }
def Book.Fits (b : Book G) (rid : Dig) (R : Finset (Party G)) : Prop := (rid, false) ∉ b.kinds ∧ ∀ y ∈ b.roles, y.1 = rid → y.2 = R
/-- The cells that special reads use. -/
def Special : At G → Prop
  | .inl (.inl (.key ..)) | .inl (.inl (.seeds ..)) | .inl (.inr (.run ..)) | .inl (.inr (.flow ..)) | .inl (.inr (.off ..)) | .inl (.inr (.wide ..))
  | .inl (.inr (.pad ..)) | .inl (.inr (.source ..)) => True
  | _ => False
/-- The points under a run key, under the seed of wide integers, or under their key. -/
def under' : At G → Bool | .inl (.inl (.base (.streams ..))) | .inl (.inr (.base (.source _))) | .inl (.inr (.base (.wide _))) => true | _ => false
/-- Those of the first search. -/
def boxed : At G → Bool | .inl (.inl (.base (.streams ..))) | .inl (.inr (.base (.source _))) => true | _ => false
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
theorem tidy_run {i j h rid R} (c : j ∈ G.corrupt) : Tidy Still (fun _ => True) (s.runKey i j h rid R) := by
  rw [Mid.runKey, if_pos c]; exact (tidy_key ..).bind fun _ _ => one _ ⟨id, rfl⟩
theorem tidy_pad {i j h rid x R} (c : j ∈ G.corrupt) : Tidy Still (fun _ => True) (s.pad i j h rid x R) := by
  rw [Mid.pad, if_pos c]; exact (tidy_key ..).bind fun _ _ => one _ ⟨id, rfl⟩
theorem tidy_close (i κ l v S last m) : Tidy Still (fun y => book y.2 = book s) (s.close false i κ l v S last m) := by
  refine (Tidy.mapM (fun j => tidy_mark ..) _).bind fun give _ => (Tidy.mapM (fun j => tidy_mark ..) _).bind fun due _ => ?_
  have pad (t : Mid G) : Tidy Still (fun _ => True) ((t.held.lookup (l, v, i)).elim (look (G := G) (.base (.cover l (total due) v (number κ.new i)))) (pure ·.2)) := by
    cases t.held.lookup (l, v, i); exacts [one _ ⟨id, rfl⟩, trivial]
  have hs : Tidy Still (fun _ => True) (((others S i).zip due).mapM fun y => look (G := G) (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2))) :=
    Tidy.mapM (fun y : Party G × Mark => one (.inl (.inl (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2)))) ⟨id, rfl⟩) _
  by_cases g : s.Gave l v i <;> cases last <;> simp only [g, Bool.false_eq_true, false_and, if_false, if_true, pure_bind]
  · exact (pad s).bind fun _ _ => by exact rfl
  · exact hs.bind fun _ _ => (pad s).bind fun _ _ => by exact rfl
  · exact (pad { s with held := [] ++ s.held }).bind fun _ _ => by exact rfl
  · exact hs.bind fun _ _ => (pad { s with held := [] ++ s.held }).bind fun _ _ => by exact rfl
theorem ask_base (x : Spot G) : s.ask false x = look (.base x) := by
  cases x with
  | cover l y v i => simp only [Mid.ask]; split <;> simp
  | markHash v j i y => simp only [Mid.ask]; split <;> simp
  | _ => rfl
theorem more_one (x : More G) : ∃ c, ∃ f : Extra.Ans c → x.Ans, s.more x = .ask (.inl (.inr c)) (fun y => .ret (f y)) ∧ ¬ Special (.inl (.inr c)) := by
  cases x with
  | half k i j h => simp only [Mid.more]; split_ifs; exacts [⟨.half i j h, id, rfl, id⟩, ⟨.base (.half k i j h), id, rfl, id⟩]
  | source y => exact ⟨.base (.source y), id, rfl, id⟩
  | pad k rid n => exact ⟨.base (.pad k rid n), id, rfl, id⟩
  | context y a b => exact ⟨.base (.context y a b), id, rfl, id⟩
  | coins sv t i j => exact ⟨.base (.coins sv t i j), id, rfl, id⟩
  | wide y => exact ⟨.base (.wide y), id, rfl, id⟩
  | cohort y a => exact ⟨.base (.cohort y a), id, rfl, id⟩

/-- The book changes with no special read. -/
inductive Drifts (b : Book G) : Book G → Prop
  | same : Drifts b b
  | name rid p h : (rid, true) ∉ b.kinds → Drifts b (b.name rid p h)
  | note rid R : b.Fits rid R → Drifts b (b.cast rid R)
/-- The book changes with a special read. -/
inductive Fires (b : Book G) : Read G → Book G → Prop
  | seeds i u th : (th, true) ∉ b.kinds → Fires b (.seeds i u th) (b.note th false)
  | run h rid p : (rid, true) ∉ b.kinds → Fires b (.run h rid p ((b.name rid p h).names.lookup (rid, p) = some h)) (b.name rid p h)
  | sure h rid x y R : b.Fits rid R →
      b.truth.lookup (rid, pairOf x y) = some h ∨ b.truth.lookup (rid, pairOf x y) = none ∧ (rid, pairOf x y, h) ∉ b.offs →
      Fires b (.flow h rid x y R true) { b.cast rid R with truth := b.truth ++ [((rid, pairOf x y), h)] }
  | off h rid x y R : b.Fits rid R → b.truth.lookup (rid, pairOf x y) ≠ some h →
      Fires b (.flow h rid x y R false) { b.cast rid R with offs := (rid, pairOf x y, h) :: b.offs }
  | wide i u th : (th, false) ∉ b.kinds → Fires b (.wide i u th) (b.note th true)
def cost : Svc G → ℕ | .wish _ (.old _ (.ora _)) => 0 | .wish .. | .ask _ | .more _ => 1 | _ => 0
/-- A step is a program on plain cells, or one special read. -/
inductive Shape (b : Book G) (n : ℕ) : Reads G (α × Mid G) → Prop
  | plain p b' : Tidy (¬ Special ·) (fun y => book y.2 = b') p → Upto under' p n → Drifts b b' → Shape b n (plainly p)
  | fire a (f : a.Ans → α × Mid G) b' : Fires b a b' → (∀ y, book (f y).2 = b') → 1 ≤ n → Shape b n (f <$> get a)
theorem Shape.still {b b' n} {p : Low G (α × Mid G)} (h : Tidy Still (fun y => book y.2 = b') p) (m : Drifts b b') : Shape b n (plainly p) :=
  .plain p b' (h.mono fun _ u => u.1) (h.upto.mono (Nat.zero_le _)) m
theorem Shape.same {n} {p : Low G (α × Mid G)} (h : Tidy Still (fun y => book y.2 = book s) p) : Shape (book s) n (plainly p) := .still h .same
theorem plainly_map (f : α → β) (p : Low G α) : f <$> plainly p = plainly (f <$> p) := (Hop.via_map ..).symm
theorem shape (x : Svc G) : Shape (book s) (cost x) (skeleton x s) := by
  have none {β} (a : β) {n} : Shape (book s) n (pure (a, s)) := .still (p := pure (a, s)) rfl .same
  have base {β} (z : At G) (f : Below G z → β × Mid G) (u : ¬ Special z) (e : ∀ y, book (f y).2 = book s) :
      Shape (book s) 1 (plainly (.ask z fun y => .ret (f y))) := .plain _ _ ⟨u, e⟩ (.ask z f (Bool.toNat_le _)) .same
  rcases x with z | x | x | z | _ | _ | ⟨c, x⟩ | ⟨i, ⟨κ, x⟩ | c | _ | ⟨j, h, rid, out, R⟩ | ⟨u, th⟩ | _ | _⟩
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
    | pub x => show Shape _ _ (plainly (_ <$> s.ask false (spot i κ x))); rw [ask_base]; exact base _ _ id fun _ => rfl
    | seeds u th =>
      simp only [skeleton]; split_ifs with c
      exacts [none _, .fire _ _ _ (.seeds i u th c) (fun _ => rfl) le_rfl]
    | runKey j rid =>
      simp only [skeleton]; split_ifs with c k
      · exact none _
      · rw [plainly_map]; exact .still ((tidy_run s k).map _ fun _ => rfl) (.name rid _ _ fun u => c (.inl u))
      · exact .fire _ _ _ (.run (κ j) rid _ fun u => c (.inl u)) (fun _ => rfl) le_rfl
    | tag => exact .same s ((tidy_echo ..).map _ fun _ => (rfl : book s = book s))
    | check => exact .same s (.ite ((tidy_echo ..).map _ fun _ => (rfl : book s = book s)) (rfl : book s = book s))
    | close => exact .same s (.ite (rfl : book s = book s) (tidy_close ..))
    | due => exact .same s (.ite (rfl : book s = book s) ((Tidy.mapM (fun _ => tidy_mark ..) _).map _ fun _ => (rfl : book s = book s)))
    | expects => exact .same s (.ite (rfl : book s = book s) ((tidy_mark ..).map _ fun _ => (rfl : book s = book s)))
  · exact .same s ⟨⟨id, rfl⟩, fun _ => (rfl : book s = book s)⟩
  · exact .same s ⟨⟨id, rfl⟩, fun _ => (rfl : book s = book s)⟩
  · simp only [skeleton]
    by_cases c : s.Crossed rid true ∨ ∃ y ∈ s.roles, y.1 = rid ∧ y.2 ≠ R
    · rw [if_pos c]; exact none _
    rw [if_neg c]
    replace c : (book s).Fits rid R := ⟨fun u => c (.inl u), fun y m e => by_contra fun u => c (.inr ⟨y, m, e, u⟩)⟩
    by_cases k : j ∈ G.corrupt
    · rw [if_pos k, plainly_map]
      have t := tidy_run { s.note rid true with roles := (rid, R) :: s.roles } (i := i) (h := h) (rid := rid) (R := R) k
      have t' := tidy_pad { s.note rid true with roles := (rid, R) :: s.roles } (i := i) (h := h) (rid := rid) (x := if out then (i, j) else (j, i)) (R := R) k
      exact .plain _ _ (Tidy.map _ ((t.mono fun _ u => u.1).bind fun _ _ => by exact ⟨id, fun _ => (t'.mono fun _ u => u.1).bind fun _ _ => trivial⟩) fun _ => rfl)
        (.map _ (t.upto.then fun _ => ⟨le_rfl, fun _ => (t'.map (P' := fun _ => True) _ fun _ => trivial).upto.1⟩)) (.note rid R c)
    rw [if_neg k, ← pair_out i j out]
    by_cases e : (s.note rid true).truth.lookup (rid, pairOf (if out then (i, j) else (j, i)).1 (if out then (i, j) else (j, i)).2) = some h ∨
        (s.note rid true).truth.lookup (rid, pairOf (if out then (i, j) else (j, i)).1 (if out then (i, j) else (j, i)).2) = .none ∧
        (rid, pairOf (if out then (i, j) else (j, i)).1 (if out then (i, j) else (j, i)).2, h) ∉ (s.note rid true).offs ∧
          Mid.Hint { s.note rid true with roles := (rid, R) :: s.roles } i j h rid
    · rw [if_pos e]; exact .fire _ _ _ (.sure h rid _ _ R c (e.imp_right fun u => ⟨u.1, u.2.1⟩)) (fun _ => rfl) le_rfl
    · rw [if_neg e]; exact .fire _ _ _ (.off h rid _ _ R c fun u => e (.inl u)) (fun _ => rfl) le_rfl
  · simp only [skeleton]; split_ifs with c
    exacts [none _, .fire _ _ _ (.wide i u th c) (fun _ => rfl) le_rfl]
  all_goals exact .same s ⟨⟨id, rfl⟩, fun _ => (rfl : book s = book s)⟩

/-! ## Simulations -/
section
variable {Z Z' : Type} {W : Z → Type} {W' : Z' → Type} {ν : (z : Z) → PMF (W z)} {ν' : (z : Z') → PMF (W' z)}
  {g : (a : Read G) → Prog Z W a.Ans} {g' : (a : Read G) → Prog Z' W' a.Ans} {I : Book G → Tab W → Tab W' → Prop}
/-- The read a takes the tables from the book b to the book b', with one answer on both sides. -/
def Takes (ν : (z : Z) → PMF (W z)) (ν' : (z : Z') → PMF (W' z)) (g : (a : Read G) → Prog Z W a.Ans) (g' : (a : Read G) → Prog Z' W' a.Ans)
    (I : Book G → Tab W → Tab W' → Prop) (b : Book G) (a : Read G) (b' : Book G) : Prop :=
  ∀ T T' (K : a.Ans → Prog Z W Bool) (K' : a.Ans → Prog Z' W' Bool) (d : ℝ≥0∞), I b T T' →
    (∀ v T T', I b' T T' → lazy ν (K v) T true ≤ lazy ν' (K' v) T' true + d) → lazy ν (g a >>= K) T true ≤ lazy ν' (g' a >>= K') T' true + d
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
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Flow
