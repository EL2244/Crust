import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.FlowingBase
/-! # The shape of the skeleton's steps, and a rule for simulations -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Flow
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
  (roles : List (Dig × Finset (Party G))) (lanes : List ((Dig × Pr G) × Option (Handle G))) (laid spoke : List Dig)
def book (s : Mid G) : Book G := ⟨s.kinds, s.names, s.truth, s.offs, s.roles, s.lanes, s.uses.map (·.1), s.spoke.map (·.1.1)⟩
def Book.note (b : Book G) (x : Dig) (k : Bool) : Book G := { b with kinds := (x, k) :: b.kinds }
def Book.name (b : Book G) (rid : Dig) (p : Pr G) (h : Option (Handle G)) : Book G := { b.note rid false with names := b.names ++ [((rid, p), h)] }
/-- The identifier serves a key run with the new parties R. -/
def Book.cast (b : Book G) (rid : Dig) (R : Finset (Party G)) : Book G := { b.note rid true with roles := (rid, R) :: b.roles }
def Book.Fits (b : Book G) (rid : Dig) (R : Finset (Party G)) : Prop := (rid, false) ∉ b.kinds ∧ ∀ y ∈ b.roles, y.1 = rid → y.2 = R
/-- The cells that special reads use. -/
def Special : At G → Prop
  | .inl (.inl (.key ..)) | .inl (.inl (.seeds ..)) | .inl (.inr (.run ..)) | .inl (.inr (.flow ..)) | .inl (.inr (.off ..)) | .inl (.inr (.wide ..))
  | .inl (.inl (.pad ..)) | .inl (.inr (.pad ..)) | .inl (.inr (.slip ..)) | .inl (.inr (.source ..)) => True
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
  | context y a b => exact ⟨.base (.context y a b), id, rfl, id⟩
  | coins sv t i j => exact ⟨.base (.coins sv t i j), id, rfl, id⟩
  | wide y => exact ⟨.base (.wide y), id, rfl, id⟩
  | cohort y a => exact ⟨.base (.cohort y a), id, rfl, id⟩

/-- The book changes with no special read. -/
inductive Drifts (b : Book G) : Book G → Prop
  | same : Drifts b b
  | name rid p h : (rid, true) ∉ b.kinds → Drifts b (b.name rid p h)
  | note rid R : b.Fits rid R → Drifts b (b.cast rid R)
  | lay l m k : (∀ v ∈ k, v ∈ m ++ b.laid) → Drifts b { b with lanes := b.lanes ++ l, laid := m ++ b.laid, spoke := k ++ b.spoke }
/-- The book changes with a special read. -/
inductive Fires (b : Book G) : Read G → Book G → Prop
  | seeds i u th : (th, true) ∉ b.kinds → Fires b (.seeds i u th) (b.note th false)
  | run h rid p : (rid, true) ∉ b.kinds → Fires b (.run h rid p ((b.name rid p h).names.lookup (rid, p) = some h)) (b.name rid p h)
  | sure h rid x y R : b.Fits rid R → rid ∉ b.laid →
      b.truth.lookup (rid, pairOf x y) = some h ∨ b.truth.lookup (rid, pairOf x y) = none ∧ (rid, pairOf x y, h) ∉ b.offs →
      Fires b (.flow h rid x y R true) { b.cast rid R with truth := b.truth ++ [((rid, pairOf x y), h)] }
  | off h rid x y R : b.Fits rid R → rid ∉ b.laid → b.truth.lookup (rid, pairOf x y) ≠ some h →
      Fires b (.flow h rid x y R false) { b.cast rid R with offs := (rid, pairOf x y, h) :: b.offs }
  | wide i u th : (th, false) ∉ b.kinds → Fires b (.wide i u th) (b.note th true)
/-- The program reads still cells and pads whose context has a first name, and its results meet P. -/
def Padded (b : Book G) (P : α → Prop) : Reads G α → Prop
  | .ret a => P a | .draw _ k => ∀ y, Padded b P (k y)
  | .ask z k => ((∃ c, z = .cell c ∧ Still c) ∨ ∃ h v p, z = .pad h v p (b.lanes.lookup (v, p) = some h) ∧ b.lanes.lookup (v, p) ≠ none ∧
      (v, true) ∉ b.kinds ∧ v ∈ b.laid) ∧ ∀ y, Padded b P (k y)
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
theorem padded_pad (i κ v S L Sp) (hk : (v, true) ∉ s.kinds) (hv : v ∈ L) :
    Padded { book (s.lay i κ v S) with laid := L, spoke := Sp } (fun _ => True) (padOf i S (lane (s.lay i κ v S) i κ v)) := by
  refine Padded.bind (Padded.mapM _ fun j m => Padded.bind (P := fun _ => True) (p := lane (s.lay i κ v S) i κ v j) ?_ fun _ _ => by exact trivial)
    fun _ _ => by exact trivial
  rw [lane]; split_ifs
  exacts [.plain ((tidy_key ..).bind fun _ _ => one _ ⟨id, rfl⟩), ⟨.inr ⟨_, _, _, rfl, lookup_lay s i κ v S m, hk, hv⟩, fun _ => trivial⟩]
def cost : Svc G → ℕ | .wish _ (.old _ (.ora _)) => 0 | .wish .. | .ask _ | .more _ => 1 | _ => 0
/-- A step is a program on plain cells, one special read, or a program that reads pads. -/
inductive Shape (b : Book G) (n : ℕ) : Reads G (α × Mid G) → Prop
  | plain p b' : Tidy (¬ Special ·) (fun y => book y.2 = b') p → Upto under' p n → Drifts b b' → Shape b n (plainly p)
  | fire a (f : a.Ans → α × Mid G) b' : Fires b a b' → (∀ y, book (f y).2 = b') → 1 ≤ n → Shape b n (f <$> get a)
  | pads p b' : Padded b' (fun y => book y.2 = b') p → Drifts b b' → Shape b n p
theorem Shape.still {b b' n} {p : Low G (α × Mid G)} (h : Tidy Still (fun y => book y.2 = b') p) (m : Drifts b b') : Shape b n (plainly p) :=
  .plain p b' (h.mono fun _ u => u.1) (h.upto.mono (Nat.zero_le _)) m
theorem Shape.same {n} {p : Low G (α × Mid G)} (h : Tidy Still (fun y => book y.2 = book s) p) : Shape (book s) n (plainly p) := .still h .same
theorem plainly_map (f : α → β) (p : Low G α) : f <$> plainly p = plainly (f <$> p) := (Hop.via_map ..).symm
theorem spoken_book (i v S n own) : ∃ k, (∀ u ∈ k, u = v) ∧
    ∀ y, book (spoken' s i v S n own y).2 = { book s with laid := [v] ++ (book s).laid, spoke := k ++ (book s).spoke } := by
  by_cases c : (s.spoke.lookup (v, i)).isSome
  exacts [⟨[], nofun, fun y => by rw [spoken', if_pos c]; rfl⟩, ⟨[v], by simp, fun y => by rw [spoken', if_neg c]; rfl⟩]
theorem shape_laid {n} (i κ v S stop) (a : β) {fin : Vals → β × Mid G} (m k)
    (h : ∀ w, book (fin w).2 = { book (s.lay i κ v S) with laid := m ++ (book s).laid, spoke := k ++ (book s).spoke })
    (ok : ¬ stop → (v, true) ∉ s.kinds ∧ v ∈ m ++ (book s).laid) (hk : ∀ u ∈ k, u ∈ m ++ (book s).laid) :
    Shape (book s) n (laid s i κ v S stop a fin) := by
  rw [laid]; split_ifs with c
  exacts [.still (p := pure (a, s)) rfl .same, .pads _ _ ((padded_pad s i κ v S _ _ (ok c).1 (ok c).2).bind fun w _ => h w) (.lay _ m k hk)]
theorem shape_bare (x : Svc G) (free : killed x s = none) : Shape (book s) (cost x) (bare x s) := by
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
      simp only [bare]; split_ifs with c
      exacts [none _, .fire _ _ _ (.seeds i u th c) (fun _ => rfl) le_rfl]
    | runKey j rid =>
      simp only [bare]; split_ifs with c k
      · exact none _
      · rw [plainly_map]; exact .still ((tidy_run s k).map _ fun _ => rfl) (.name rid _ _ fun u => c (.inl u))
      · exact .fire _ _ _ (.run (κ j) rid _ fun u => c (.inl u)) (fun _ => rfl) le_rfl
    | tag => exact .same s ((tidy_echo ..).map _ fun _ => (rfl : book s = book s))
    | check => exact .same s (.ite ((tidy_echo ..).map _ fun _ => (rfl : book s = book s)) (rfl : book s = book s))
    | close => exact .same s (.ite (rfl : book s = book s) (tidy_close ..))
    | due => exact .same s (.ite (rfl : book s = book s) ((Tidy.mapM (fun _ => tidy_mark ..) _).map _ fun _ => (rfl : book s = book s)))
    | expects => exact .same s (.ite (rfl : book s = book s) ((tidy_mark ..).map _ fun _ => (rfl : book s = book s)))
    | deposit rid v S =>
      exact shape_laid s _ _ _ _ _ _ [v] [] (fun _ => rfl) (fun c => ⟨fun u => (by rw [killed, if_pos ⟨c, u⟩] at free; cases free), .head _⟩) nofun
    | padded v S n own m =>
      obtain ⟨k, hk, e⟩ := spoken_book (s.lay i κ v S) i v S n own
      exact shape_laid s _ _ _ _ _ _ [v] k (fun _ => e _)
        (fun c => ⟨fun u => (by rw [killed, if_pos ⟨c, u⟩] at free; cases free), .head _⟩) fun u m => hk u m ▸ .head _
    | verdict v S n m y =>
      refine shape_laid s _ _ _ _ _ _ [] [] (fun _ => rfl) (fun c => ?_) nofun
      exact ⟨fun u => (by rw [killed, if_pos ⟨c, .inl u⟩] at free; cases free), by_contra fun u => by rw [killed, if_pos ⟨c, .inr u⟩] at free; cases free⟩
  · exact .same s ⟨⟨id, rfl⟩, fun _ => (rfl : book s = book s)⟩
  · exact .same s ⟨⟨id, rfl⟩, fun _ => (rfl : book s = book s)⟩
  · simp only [bare]
    by_cases c : s.Crossed rid true ∨ ∃ y ∈ s.roles, y.1 = rid ∧ y.2 ≠ R
    · rw [if_pos c]; exact none _
    rw [if_neg c]
    have ld : rid ∉ (book s).laid := fun u => by rw [killed, if_pos ⟨c, u⟩] at free; cases free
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
    · rw [if_pos e]; exact .fire _ _ _ (.sure h rid _ _ R c ld (e.imp_right fun u => ⟨u.1, u.2.1⟩)) (fun _ => rfl) le_rfl
    · rw [if_neg e]; exact .fire _ _ _ (.off h rid _ _ R c ld fun u => e (.inl u)) (fun _ => rfl) le_rfl
  · simp only [bare]; split_ifs with c
    exacts [none _, .fire _ _ _ (.wide i u th c) (fun _ => rfl) le_rfl]
  all_goals exact .same s ⟨⟨id, rfl⟩, fun _ => (rfl : book s = book s)⟩
theorem killed_moves {x : Svc G} {y} (e : killed x s = some y) : Drifts (book s) (book y.2) := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨i, ⟨κ, x⟩ | _ | _ | ⟨j, h, rid, out, R⟩ | _ | _ | _⟩
  any_goals cases e
  · cases x with
    | deposit rid v S => simp only [killed] at e; split_ifs at e; cases e; simpa [book] using Drifts.lay (b := book s) [] [v] [] nofun
    | padded v S n own m => simp only [killed] at e; split_ifs at e; cases e; simpa [book] using Drifts.lay (b := book s) [] [v] [] nofun
    | verdict v S n m y => simp only [killed] at e; split_ifs at e; cases e; exact .same
    | _ => cases e
  · simp only [killed] at e; split_ifs at e with c; cases e; exact .note rid R ⟨fun u => c.1 (.inl u), fun y m e => by_contra fun u => c.1 (.inr ⟨y, m, e, u⟩)⟩
theorem shape (x : Svc G) : Shape (book s) (cost x) (skeleton x s) := by
  unfold skeleton; split
  · rename_i y e; exact .still (p := pure y) rfl (killed_moves s e)
  · rename_i e; exact shape_bare s x e

/-! ## Clashes -/
/-- Each result of the program meets P. -/
def Ends {Q : Type} {R : Q → Type} (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a | .draw _ k => ∀ b, Ends P (k b) | .ask _ k => ∀ v, Ends P (k v)
section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {P' : β → Prop}
theorem Ends.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Ends P p) (u : ∀ a, P a → Ends P' (f a)) : Ends P' (p >>= f) := by
  show Ends P' (p.bind f)
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => ih v (h v)
theorem Ends.all (p : Prog Q R α) : Ends (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact ih
theorem Ends.map (p : Prog Q R α) {f : α → β} (u : ∀ a, P' (f a)) : Ends P' (f <$> p) := (Ends.all p).bind fun a _ => u a
theorem Ends.mono {P₂ : α → Prop} {p : Prog Q R α} (h : Ends P p) (u : ∀ a, P a → P₂ a) : Ends P₂ p := by
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => ih v (h v)
theorem Ends.via {p : Prog Q R α} (g : (a : Q) → Prog Q' R' (R a)) (h : Ends P p) : Ends P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact (Ends.all (g z)).bind fun v _ => ih v (h v)
end
theorem Tidy.ends {ok : At G → Prop} {P : α → Prop} {p : Low G α} (h : Tidy ok P p) : Ends P p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => ih v (h.2 v)
theorem Padded.ends {b : Book G} {P : α → Prop} {p : Reads G α} (h : Padded b P p) : Ends P p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => ih v (h.2 v)
def Book.Clash (b : Book G) : Prop := ∃ v ∈ b.laid, (v, true) ∈ b.kinds
def Book.Sound (b : Book G) : Prop := b.spoke ⊆ b.laid
def Later (b b' : Book G) : Prop := b.kinds ⊆ b'.kinds ∧ b.laid ⊆ b'.laid ∧ (b.Sound → b'.Sound)
theorem Later.clash {b b' : Book G} (h : Later b b') : b.Clash → b'.Clash := fun ⟨v, m, u⟩ => ⟨v, h.2.1 m, h.1 u⟩
theorem clash_iff : (book s).Clash ↔ s.Clash := ⟨fun ⟨_, m, u⟩ => let ⟨y, w, e⟩ := List.mem_map.1 m; ⟨y, w, e ▸ u⟩, fun ⟨y, m, u⟩ => ⟨y.1, List.mem_map_of_mem m, u⟩⟩
theorem Drifts.later {b b' : Book G} (h : Drifts b b') : Later b b' := by
  cases h with
  | same => exact ⟨fun _ => id, fun _ => id, id⟩
  | name | note => exact ⟨fun _ => .tail _, fun _ => id, id⟩
  | lay l m k c => exact ⟨fun _ => id, fun _ => List.mem_append_right _, fun u v w => (List.mem_append.1 w).elim (c v) fun w => List.mem_append_right _ (u w)⟩
theorem Fires.later {b b' : Book G} {a} (h : Fires b a b') : Later b b' := by cases h <;> exact ⟨fun _ => .tail _, fun _ => id, id⟩
theorem Shape.later {b n} {p : Reads G (α × Mid G)} (h : Shape b n p) : Ends (fun y => Later b (book y.2)) p := by
  cases h with
  | plain p b' u _ m => exact (u.ends.via _).mono fun y e => e ▸ m.later
  | fire a f b' u e _ => exact .map _ fun y => e y ▸ u.later
  | pads p b' u m => exact u.ends.mono fun y e => e ▸ m.later
theorem killed_clash {x : Svc G} {y} (e : killed x s = some y) : ((book s).Sound → (book y.2).Clash) ∧
    Ends (fun y => Later (book s) (book y.2) ∧ ((book s).Sound → (book y.2).Clash)) (bare x s) := by
  have lay (l m k c) := (Drifts.lay (b := book s) l m k c).later
  rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨i, ⟨κ, x⟩ | _ | _ | ⟨j, h, rid, out, R⟩ | _ | _ | _⟩
  any_goals cases e
  · cases x with
    | deposit rid v S =>
      simp only [killed] at e; split_ifs at e with c; cases e
      simp only [bare, laid, if_neg c.1]
      exact ⟨fun _ => ⟨v, .head _, c.2⟩, .map _ fun _ => ⟨lay _ [v] [] nofun, fun _ => ⟨v, .head _, c.2⟩⟩⟩
    | padded v S n own m =>
      simp only [killed] at e; split_ifs at e with c; cases e
      simp only [bare, laid, if_neg c.1]
      obtain ⟨k, hk, e⟩ := spoken_book (s.lay i κ v S) i v S n own
      exact ⟨fun _ => ⟨v, .head _, c.2⟩, .map _ fun _ => ⟨e _ ▸ lay _ [v] k fun u m => hk u m ▸ .head _, fun _ => ⟨v, .head _, c.2⟩⟩⟩
    | verdict v S n m y =>
      simp only [killed] at e; split_ifs at e with c; cases e
      simp only [bare, laid, if_neg c.1]
      have cl (u : (book s).Sound) : (book s).Clash := by
        obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (not_not.1 (not_or.1 c.1).1).2
        have m : v ∈ (book s).laid := u (List.mem_map.2 ⟨((v, i), z), by obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 e; rw [e]; simp, rfl⟩)
        exact ⟨v, m, c.2.resolve_right (not_not.2 m)⟩
      exact ⟨cl, .map _ fun _ => ⟨lay _ [] [] nofun, cl⟩⟩
    | _ => cases e
  · simp only [killed] at e; split_ifs at e with c; cases e
    have cl {b : Book G} (e : b.laid = (book s).laid) (m : (rid, true) ∈ b.kinds) : (book s).Sound → b.Clash := fun _ => ⟨rid, e ▸ c.2, m⟩
    refine ⟨cl rfl (.head _), ?_⟩
    simp only [bare, if_neg c.1]
    split_ifs <;> exact .map _ fun _ => ⟨⟨fun _ => .tail _, fun _ => id, id⟩, cl rfl (.head _)⟩
theorem bare_later (x : Svc G) : Ends (fun y => Later (book s) (book y.2)) (bare x s) := by
  rcases e : killed x s with _ | y
  exacts [(shape_bare s x e).later, (killed_clash s e).2.mono fun _ u => u.1]

/-! ## Simulations -/
section
variable {Z Z' : Type} {W : Z → Type} {W' : Z' → Type} {ν : (z : Z) → PMF (W z)} {ν' : (z : Z') → PMF (W' z)}
  {g : (a : Read G) → Prog Z W a.Ans} {g' : (a : Read G) → Prog Z' W' a.Ans} {I : Book G → Tab W → Tab W' → Prop}
/-- The read a takes the tables from the book b to the book b', with one answer on both sides. -/
def Takes (ν : (z : Z) → PMF (W z)) (ν' : (z : Z') → PMF (W' z)) (g : (a : Read G) → Prog Z W a.Ans) (g' : (a : Read G) → Prog Z' W' a.Ans)
    (I : Book G → Tab W → Tab W' → Prop) (b : Book G) (a : Read G) (b' : Book G) : Prop :=
  ∀ T T' (K : a.Ans → Prog Z W Bool) (K' : a.Ans → Prog Z' W' Bool) (d : ℝ≥0∞), I b T T' →
    (∀ v T T', I b' T T' → lazy ν (K v) T true ≤ lazy ν' (K' v) T' true + d) → lazy ν (g a >>= K) T true ≤ lazy ν' (g' a >>= K') T' true + d
theorem lazy_ends {A : Type} {P : A → Prop} {p : Prog Z W A} (h : Ends P p) {k k' : A → Prog Z W Bool}
    (u : ∀ a T, P a → lazy ν (k a) T true ≤ lazy ν (k' a) T true) : ∀ T, lazy ν (p >>= k) T true ≤ lazy ν (p >>= k') T true := by
  induction p with
  | ret a => exact fun T => u a T h
  | draw q f ih => exact fun T => (lazy_drawn q _ T).trans_le ((avg_le_avg fun c _ => ih c (h c) T).trans (lazy_drawn q _ T).ge)
  | ask z f ih =>
    intro T
    show lazy ν (.ask z fun v => f v >>= k) T true ≤ lazy ν (.ask z fun v => f v >>= k') T true
    rcases e : T z with _ | v
    exacts [by rw [lazy_new _ e, lazy_new _ e]; exact avg_le_avg fun v _ => ih v (h v) _, by rw [lazy_ask_some _ e, lazy_ask_some _ e]; exact ih v (h v) T]
theorem lazy_false {A : Type} (p : Prog Z W A) : ∀ T, lazy ν (p >>= fun _ => pure false) T true = 0 := by
  induction p with
  | ret a => exact fun T => by show lazy ν (.ret false) T true = 0; rw [lazy]; simp
  | draw q f ih => exact fun T => (lazy_drawn q _ T).trans ((congrArg (avg q) (funext fun c => ih c T)).trans (avg_const ..))
  | ask z f ih =>
    intro T
    show lazy ν (.ask z fun v => f v >>= fun _ => pure false) T true = 0
    rcases e : T z with _ | v
    exacts [by rw [lazy_new _ e]; exact (congrArg (avg _) (funext fun v => ih v _)).trans (avg_const ..), by rw [lazy_ask_some _ e]; exact ih v T]
/-- Two hosts give the same steps until the first has clashed, and then the first has lost. -/
theorem until_clash (g : (a : Read G) → Prog Z W a.Ans) {h h' : (x : Svc G) → Mid G → Reads G (x.Ans × Mid G)}
    (keep : ∀ x s, Ends (fun y => Later (book s) (book y.2)) (h x s))
    (step : ∀ x s, (book s).Sound → h x s = h' x s ∨ Ends (fun y => (book y.2).Clash) (h x s)) (p : Served G Bool) :
    ∀ s T, (book s).Sound → let l (r : Bool × Mid G) : Prog Z W Bool := pure (r.1 && decide (r.2.Apart ∧ ¬ r.2.Clash))
      lazy ν (p.serve (fun x s => (h x s).via g) s >>= l) T true ≤ lazy ν (p.serve (fun x s => (h' x s).via g) s >>= l) T true := by
  have dead (p : Served G Bool) : ∀ s T, (book s).Clash →
      lazy ν (p.serve (fun x s => (h x s).via g) s >>= fun r => pure (r.1 && decide (r.2.Apart ∧ ¬ r.2.Clash))) T true = 0 := by
    induction p with
    | ret a =>
      intro s T c
      show lazy ν (pure (a && decide (s.Apart ∧ ¬ s.Clash))) T true = 0
      rw [decide_eq_false fun u : s.Apart ∧ ¬ s.Clash => u.2 ((clash_iff s).1 c), Bool.and_false]; exact lazy_false (.ret ()) T
    | draw q f ih => exact fun s T c => (lazy_drawn q _ T).trans ((congrArg (avg q) (funext fun b => ih b s T c)).trans (avg_const ..))
    | ask x f ih =>
      intro s T c
      show lazy ν (((h x s).via g >>= _) >>= _) T true = 0
      rw [LawfulMonad.bind_assoc]
      exact le_antisymm ((lazy_ends ((keep x s).via g) (k' := fun _ => pure false) (fun y T u => (ih _ _ T (u.clash c)).trans_le zero_le) T).trans_eq
        (lazy_false ..)) zero_le
  induction p with
  | ret a => exact fun _ _ _ => le_rfl
  | draw q f ih => exact fun s T c => (lazy_drawn q _ T).trans_le ((avg_le_avg fun b _ => ih b s T c).trans (lazy_drawn q _ T).ge)
  | ask x f ih =>
    intro s T c
    show lazy ν (((h x s).via g >>= _) >>= _) T true ≤ lazy ν (((h' x s).via g >>= _) >>= _) T true
    rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    rcases step x s c with e | e
    · rw [← e]; exact lazy_ends ((keep x s).via g) (fun y T u => ih _ _ T (u.2.2 c)) T
    · exact ((lazy_ends (e.via g) (k' := fun _ => pure false) (fun y T u => (dead _ _ T u).trans_le zero_le) T).trans_eq (lazy_false ..)).trans zero_le
theorem bare_le (g : (a : Read G) → Prog Z W a.Ans) (p : Served G Bool) (s T) (c : (book s).Sound) :
    let l (r : Bool × Mid G) : Prog Z W Bool := pure (r.1 && decide (r.2.Apart ∧ ¬ r.2.Clash))
    lazy ν (p.serve (fun x s => (bare x s).via g) s >>= l) T true ≤ lazy ν (p.serve (fun x s => (skeleton x s).via g) s >>= l) T true :=
  until_clash g (fun x s => bare_later s x) (fun x s c => by
    unfold skeleton; split
    · rename_i y e; exact .inr ((killed_clash s e).2.mono fun _ u => u.2 c)
    · exact .inl rfl) p s T c
theorem le_bare (g : (a : Read G) → Prog Z W a.Ans) (p : Served G Bool) (s T) (c : (book s).Sound) :
    let l (r : Bool × Mid G) : Prog Z W Bool := pure (r.1 && decide (r.2.Apart ∧ ¬ r.2.Clash))
    lazy ν (p.serve (fun x s => (skeleton x s).via g) s >>= l) T true ≤ lazy ν (p.serve (fun x s => (bare x s).via g) s >>= l) T true :=
  until_clash g (fun x s => (shape s x).later) (fun x s c => by
    unfold skeleton; split
    · rename_i y e; exact .inr ((killed_clash s e).1 c)
    · exact .inl rfl) p s T c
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
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Flow
