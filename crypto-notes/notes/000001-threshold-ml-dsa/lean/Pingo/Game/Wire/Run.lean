import Pingo.Game.Wire.Tables.Clash
import Pingo.Game.Wire.Tapes

/-! # Pingo: how pieces of the mirror run on a table, and what each piece keeps -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {α β γ : Type}

section Fixed
variable {Z Q σ : Type} {V : Z → Type} {R : Q → Type} (g : (z : Z) → V z)
theorem fixed_pure (a : α) : fixed g (pure a : Common.Prog Z V α) = .pure a := rfl
theorem fixed_seq (p : Common.Prog Z V α) (f : α → Common.Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
theorem fixed_map (f : α → β) (p : Common.Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := fixed_seq g p _
theorem fixed_sample (l : PMF α) : fixed g (sample l : Common.Prog Z V α) = l := PMF.bind_pure l
theorem fixed_call (z : Z) : fixed g (call z : Common.Prog Z V _) = .pure (g z) := rfl
theorem fixed_serve (h : (x : Q) → σ → Common.Prog Z V (R x × σ)) (p : Common.Prog Q R α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih => exact (fixed_seq g (h x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
end Fixed

/-- A program on FIPS 204's hash, run on the table with its calls recorded. -/
def hashed (g : Table Γ) (q : Common.P α) (L : Rec Γ) : PMF (α × Rec Γ) :=
  fixed g ((q.via fun y => call (Cal.fips y)).serve logged L)
section Hashed
variable (g : Table Γ) (L : Rec Γ)
theorem hashed_pure (a : α) : hashed g (pure a) L = .pure (a, L) := rfl
theorem hashed_seq (q : Common.P α) (f : α → Common.P β) :
    hashed g (q >>= f) L = (hashed g q L).bind fun r => hashed g (f r.1) r.2 := by
  simp only [hashed, via_bind, serve_seq, fixed_seq]
theorem hashed_map (f : α → β) (q : Common.P α) : hashed g (f <$> q) L = (hashed g q L).map fun r => (f r.1, r.2) := by
  simp only [hashed, via_map, serve_map, fixed_map]
theorem hashed_sample (l : PMF α) : hashed g (sample l) L = l.map (·, L) := rfl
theorem hashed_call (y : Bytes) : hashed g (call y) L = .pure (hashOn g y, ⟨.fips y, hashOn g y⟩ :: L) := rfl
end Hashed

/-- The calls that the mirror answers as the true game does. -/
def Straight : Inner Γ → Prop | .toss .. | .cells .. | .gate .. | .reply .. | .respond .. => False | _ => True

namespace M
variable (g : Table Γ) (s : Mir Γ) (L : Rec Γ)
theorem run_pure (a : α) : run g (pure a) s L = .pure ((a, s), L) := rfl
theorem run_bind (x : M Γ α) (f : α → M Γ β) :
    run g (x >>= f) s L = (run g x s L).bind fun r => run g (f r.1.1) r.1.2 r.2 :=
  (congrArg (fixed g) (serve_seq logged (x s) _ L)).trans (fixed_seq ..)
theorem run_map (f : α → β) (x : M Γ α) : run g (f <$> x) s L = (run g x s L).map fun r => ((f r.1.1, r.1.2), r.2) := by
  rw [← bind_pure_comp, run_bind]; rfl
theorem run_get : run g get s L = .pure ((s, s), L) := rfl
theorem run_modify (f : Mir Γ → Mir Γ) : run g (modify f) s L = .pure ((⟨⟩, f s), L) := rfl
theorem run_book : run g book s L = .pure ((s.book, s), L) := rfl
theorem run_change (f : Book Γ → Book Γ) : run g (change f) s L = .pure (((), { s with book := f s.book }), L) := rfl
theorem run_alter (f : Truth Γ → Truth Γ) : run g (alter f) s L = .pure (((), { s with truth := f s.truth }), L) := rfl
theorem run_program (z : Other Γ) (a : z.Ans) : run g (program z a) s L =
    .pure (((), { s with book := { s.book with table := update s.book.table (.other z) (some a) } }), L) := rfl
theorem run_draw (p : PMF α) : run g (draw p) s L = p.map fun a => ((a, s), L) := rfl
theorem run_fips (y : Bytes) : run g (cal (.fips y)) s L = .pure ((hashOn g y, s), ⟨.fips y, hashOn g y⟩ :: L) := rfl
theorem run_bytes : run g (cal .bytes) s L = (Common.unif Salt).map fun a => ((a, s), ⟨.bytes, a⟩ :: L) := rfl
theorem run_note (d : List Dig) : run g (cal (.note d)) s L = .pure (((), s), ⟨.note d, ()⟩ :: L) := rfl
variable {s}
theorem run_mint (h : ¬ s.truth.bad) (z : Ora Γ) : run g (mint z) s L = .pure ((g z, s), ⟨.mint z, g z⟩ :: L) := by
  rw [mint, run_bind, run_get, PMF.pure_bind, if_neg h]; rfl
theorem run_mint_bad (h : s.truth.bad) (z : Ora Γ) : run g (mint z) s L = (lawOf z).map fun a => ((a, s), L) := by
  rw [mint, run_bind, run_get, PMF.pure_bind, if_pos h]; rfl
variable {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Party Γ → Finset (Party Γ) → Part}
theorem run_inner {x : Inner Γ} (h : s.ledger.Allows C s.truth.tapes s.truth.pick x) : run g (inner C key part x) s L =
    (run g (truth C key part s.ledger x) s L).map fun r => ((r.1.1, { r.1.2 with ledger := ⟨x, r.1.1⟩ :: r.1.2.ledger }), r.2) := by
  rw [inner, run_bind, run_get, PMF.pure_bind, if_pos h, run_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [run_bind, run_modify, PMF.pure_bind]; rfl
theorem run_foul {x : Inner Γ} (h : ¬ s.ledger.Allows C s.truth.tapes s.truth.pick x) : run g (inner C key part x) s L =
    .pure ((Classical.arbitrary _, { s with foul := True }), L) := by
  rw [inner, run_bind, run_get, PMF.pure_bind, if_neg h, run_bind, run_modify, PMF.pure_bind]; rfl
theorem run_truth (l : Ledger Γ) {x : Inner Γ} (h : Straight x) : run g (truth C key part l x) s L =
    (hashed g (Game.truth C key part l x s.truth) L).map fun r => ((r.1.1, { s with truth := r.1.2 }), r.2) := by
  cases x
  all_goals first | exact h.elim | exact (congrArg (fixed g) (serve_map ..)).trans (fixed_map ..)
/-- An allowed call that the true game answers. -/
theorem run_straight {x : Inner Γ} (h : s.ledger.Allows C s.truth.tapes s.truth.pick x) (h' : Straight x) :
    run g (inner C key part x) s L = (hashed g (Game.truth C key part s.ledger x s.truth) L).map fun r =>
      ((r.1.1, { s with truth := r.1.2, ledger := ⟨x, r.1.1⟩ :: s.ledger }), r.2) := by
  rw [run_inner g L h, run_truth g L _ h', PMF.map_comp]; rfl
/-- An allowed call with a certain answer. -/
theorem run_sure {x : Inner Γ} (h : s.ledger.Allows C s.truth.tapes s.truth.pick x) (h' : Straight x) {a t}
    (e : Game.truth C key part s.ledger x s.truth = pure (a, t)) :
    run g (inner C key part x) s L = .pure ((a, { s with truth := t, ledger := ⟨x, a⟩ :: s.ledger }), L) := by
  rw [run_straight g L h h', e, hashed_pure, PMF.pure_map]
end M

/-- What each piece of the mirror keeps. -/
structure Grows (s : Mir Γ) (L : Rec Γ) (s' : Mir Γ) (L' : Rec Γ) : Prop where
  record : L <:+ L'
  ledger : s.ledger <:+ s'.ledger
  tapes : s'.truth.tapes = s.truth.tapes
  fair : s'.truth.fair = s.truth.fair
  bad : s.truth.bad → s'.truth.bad ∧ (L.Once → L'.Once)
theorem Grows.refl (s : Mir Γ) (L : Rec Γ) : Grows s L s L := ⟨List.suffix_rfl, List.suffix_rfl, rfl, rfl, fun h => ⟨h, id⟩⟩
theorem Grows.trans {s s' s'' : Mir Γ} {L L' L'' : Rec Γ} (a : Grows s L s' L') (b : Grows s' L' s'' L'') : Grows s L s'' L'' :=
  ⟨a.record.trans b.record, a.ledger.trans b.ledger, b.tapes.trans a.tapes, b.fair.trans a.fair,
    fun h => ⟨(b.bad (a.bad h).1).1, (b.bad (a.bad h).1).2 ∘ (a.bad h).2⟩⟩
theorem Broken.grows {C : Finset (Party Γ)} {s s' : Mir Γ} {L L' : Rec Γ} (h : Broken C s L) (a : Grows s L s' L') :
    Broken C s' L' :=
  h.imp (fun h => a.tapes ▸ h.mono a.record) fun h => ⟨(a.bad h.2).2 h.1, (a.bad h.2).1⟩

/-- Each run of the piece grows. -/
class Steady (m : M Γ α) : Prop where
  grows : ∀ g s L, ∀ r ∈ (M.run g m s L).support, Grows s L r.1.2 r.2
namespace Steady
theorem sure {m : M Γ α} (h : ∀ g s L, ∃ r, M.run g m s L = .pure r ∧ Grows s L r.1.2 r.2) : Steady m :=
  ⟨fun g s L r hr => by
    obtain ⟨u, e, k⟩ := h g s L
    rw [e, PMF.mem_support_pure_iff] at hr; exact hr ▸ k⟩
instance pure (a : α) : Steady (pure a : M Γ α) := sure fun _ s L => ⟨_, rfl, .refl s L⟩
theorem seq {m : M Γ α} {f : α → M Γ β} (a : Steady m) (b : ∀ x, Steady (f x)) : Steady (m >>= f) :=
  ⟨fun g s L r hr => by
    rw [M.run_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨u, hu, hr⟩ := hr
    exact (a.grows g s L u hu).trans ((b _).grows g _ _ r hr)⟩
instance bind {m : M Γ α} {f : α → M Γ β} [a : Steady m] [b : ∀ x, Steady (f x)] : Steady (m >>= f) := seq a b
theorem fmap {m : M Γ α} {f : α → β} (a : Steady m) : Steady (f <$> m) := by
  rw [← bind_pure_comp]; exact seq a fun _ => pure _
instance map {m : M Γ α} {f : α → β} [a : Steady m] : Steady (f <$> m) := fmap a
theorem cond {c : Prop} [Decidable c] {m m' : M Γ α} (a : Steady m) (b : Steady m') : Steady (if c then m else m') := by
  split <;> assumption
instance ite {c : Prop} [Decidable c] {m m' : M Γ α} [a : Steady m] [b : Steady m'] : Steady (if c then m else m') := cond a b
instance dite {c : Prop} [Decidable c] {m : c → M Γ α} {m' : ¬ c → M Γ α} [a : ∀ h, Steady (m h)] [b : ∀ h, Steady (m' h)] :
    Steady (if h : c then m h else m' h) := by
  split; exacts [a _, b _]
theorem option {o : Option β} {m : M Γ α} {f : β → M Γ α} (a : Steady m) (b : ∀ x, Steady (f x)) : Steady (o.elim m f) := by
  cases o; exacts [a, b _]
instance elim {o : Option β} {m : M Γ α} {f : β → M Γ α} [a : Steady m] [b : ∀ x, Steady (f x)] : Steady (o.elim m f) := option a b
theorem folds {f : β → α → M Γ β} (a : ∀ r x, Steady (f r x)) (l : List α) (r : β) : Steady (l.foldlM f r) := by
  induction l generalizing r with
  | nil => exact pure _
  | cons x l ih => rw [List.foldlM_cons]; exact seq (a _ _) ih
instance foldlM {f : β → α → M Γ β} [a : ∀ r x, Steady (f r x)] (l : List α) (r : β) : Steady (l.foldlM f r) := folds a l r
theorem fors {f : α → M Γ PUnit} (a : ∀ x, Steady (f x)) (l : List α) : Steady (l.forM f) := by
  induction l with
  | nil => exact pure _
  | cons x l ih => exact seq (a _) fun _ => ih
instance forM {f : α → M Γ PUnit} [a : ∀ x, Steady (f x)] (l : List α) : Steady (l.forM f) := fors a l
theorem maps {f : α → M Γ β} (a : ∀ x, Steady (f x)) (l : List α) : Steady (l.mapM f) := by
  induction l with
  | nil => exact pure _
  | cons x l ih => rw [List.mapM_cons]; exact seq (a _) fun _ => seq ih fun _ => pure _
instance mapM {f : α → M Γ β} [a : ∀ x, Steady (f x)] (l : List α) : Steady (l.mapM f) := maps a l
instance get : Steady (get : M Γ _) := sure fun _ s L => ⟨_, rfl, .refl s L⟩
instance book : Steady (M.book : M Γ _) := sure fun _ s L => ⟨_, rfl, .refl s L⟩
instance change (f : Book Γ → Book Γ) : Steady (M.change f) :=
  sure fun _ _ _ => ⟨_, rfl, List.suffix_rfl, List.suffix_rfl, rfl, rfl, fun h => ⟨h, id⟩⟩
theorem alter {f : Truth Γ → Truth Γ} (h : ∀ t, (f t).tapes = t.tapes ∧ (f t).fair = t.fair ∧ (t.bad → (f t).bad)) :
    Steady (M.alter f) :=
  sure fun _ _ _ => ⟨_, rfl, List.suffix_rfl, List.suffix_rfl, (h _).1, (h _).2.1, fun b => ⟨(h _).2.2 b, id⟩⟩
instance program (z : Other Γ) (a : z.Ans) : Steady (M.program z a) := change _
instance draw (p : PMF α) : Steady (M.draw p : M Γ α) := ⟨fun g s L r hr => by
  rw [M.run_draw, PMF.mem_support_map_iff] at hr
  obtain ⟨a, -, rfl⟩ := hr; exact .refl s L⟩
instance fips (y : Bytes) : Steady (M.cal (.fips y) : M Γ _) :=
  sure fun _ _ _ => ⟨_, rfl, List.suffix_cons _ _, List.suffix_rfl, rfl, rfl, fun h => ⟨h, id⟩⟩
instance note (d : List Dig) : Steady (M.cal (.note d) : M Γ _) :=
  sure fun _ _ _ => ⟨_, rfl, List.suffix_cons _ _, List.suffix_rfl, rfl, rfl, fun h => ⟨h, id⟩⟩
instance bytes : Steady (M.cal .bytes : M Γ _) := ⟨fun g s L r hr => by
  rw [M.run_bytes, PMF.mem_support_map_iff] at hr
  obtain ⟨a, -, rfl⟩ := hr; exact ⟨List.suffix_cons _ _, List.suffix_rfl, rfl, rfl, fun h => ⟨h, id⟩⟩⟩
instance mint (z : Ora Γ) : Steady (M.mint z) := ⟨fun g s L r hr => by
  by_cases b : s.truth.bad
  · rw [M.run_mint_bad g L b, PMF.mem_support_map_iff] at hr
    obtain ⟨a, -, rfl⟩ := hr; exact .refl s L
  · rw [M.run_mint g L b, PMF.mem_support_pure_iff] at hr
    subst hr; exact ⟨List.suffix_cons _ _, List.suffix_rfl, rfl, rfl, fun h => (b h).elim⟩⟩
theorem serve {Q : Type} {R : Q → Type} {h : (x : Q) → M Γ (R x)} (a : ∀ x, Steady (h x)) (p : Common.Prog Q R α) :
    Steady (fun s => p.serve h s : M Γ α) := by
  induction p with
  | ret a => exact ⟨(pure a).grows⟩
  | draw l k ih =>
    refine ⟨fun g s L r hr => ?_⟩
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (ih b).grows g s L r hr
  | ask x k ih => exact ⟨(seq (a x) ih).grows⟩
theorem hashed_grows {P : α → Prop} {q : Common.P α} (h : Common.Leaves P q) (g : Table Γ) (L : Rec Γ) :
    ∀ r ∈ (hashed g q L).support, P r.1 ∧ L <:+ r.2 ∧ (L.Once → r.2.Once) := by
  induction q generalizing L with
  | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨h, List.suffix_rfl, id⟩
  | draw l k ih =>
    intro r hr
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (h b) L r hr
  | ask y k ih =>
    intro r hr
    obtain ⟨a, b, c⟩ := ih _ (h _) (⟨.fips y, hashOn g y⟩ :: L) r hr
    exact ⟨a, (List.suffix_cons _ _).trans b, c⟩
variable (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Party Γ → Finset (Party Γ) → Part) (Y : Layout Γ) (j : Place Γ)
theorem truth_keeps (l : Ledger Γ) {x : Inner Γ} (h : Straight x) (s : Truth Γ) :
    Common.Leaves (fun r => r.2.tapes = s.tapes ∧ r.2.fair = s.fair ∧ (s.bad → r.2.bad)) (Game.truth C key part l x s) := by
  have elim : ∀ {γ δ : Type} {P : δ → Prop} (o : Option γ) {p : Common.P δ} {f : γ → Common.P δ},
      Common.Leaves P p → (∀ a, Common.Leaves P (f a)) → Common.Leaves P (o.elim p f) := fun o _ _ h h' => by cases o; exacts [h, h' _]
  have elim' : ∀ {γ δ : Type} {P : δ → Prop} (o : Option γ) {p : δ} {f : γ → δ}, P p → (∀ a, P (f a)) → Common.Leaves P (Pure.pure (o.elim p f) : Common.P δ) :=
    fun o _ _ h h' => by cases o; exacts [h, h' _]
  cases x with
  | toss | cells | gate | reply | respond => exact h.elim
  | leaf => exact leaves_seq fun _ => leaves_seq fun _ => ⟨rfl, rfl, id⟩
  | commit => exact leaves_fmap fun _ => ⟨rfl, rfl, id⟩
  | opens => exact elim _ ⟨rfl, rfl, id⟩ fun _ => elim _ ⟨rfl, rfl, id⟩ fun _ => leaves_seq fun _ => ⟨rfl, rfl, id⟩
  | score => exact elim _ ⟨rfl, rfl, id⟩ fun _ => leaves_seq fun _ => ⟨rfl, rfl, id⟩
  | prove =>
    exact elim _ ⟨rfl, rfl, id⟩ fun _ => leaves_seq fun _ => elim' _ ⟨rfl, rfl, id⟩ fun _ => by
      dsimp only; split <;> exact ⟨rfl, rfl, id⟩
  | weights | coin => exact elim' _ ⟨rfl, rfl, id⟩ fun _ => ⟨rfl, rfl, id⟩
  | tryKey =>
    refine elim' _ ⟨rfl, rfl, id⟩ fun _ => ?_
    dsimp only; split
    · split; exacts [⟨rfl, rfl, id⟩, ⟨rfl, rfl, .inl⟩]
    · exact ⟨rfl, rfl, id⟩
  | tryLeaf | tryTurn | trySd | tryGate => exact ⟨rfl, rfl, .inl⟩
  | _ => exact ⟨rfl, rfl, id⟩
attribute [local irreducible] StateT.bind StateT.pure StateT.map StateT.get StateT.modifyGet List.mapM List.forM List.foldlM
  Option.elim M.cal M.draw M.book M.change M.alter M.mint M.program
instance covering (ct : Dig) (j i : Place Γ) : Steady (M.covering Y ct j i) := by
  unfold M.covering
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply mint
    | exact alter fun _ => ⟨rfl, rfl, id⟩ | intro _ | split | dsimp only
attribute [local irreducible] M.covering
instance truth (l : Ledger Γ) (x : Inner Γ) : Steady (M.truth C key part l x) := by
  by_cases h : Straight x
  · refine ⟨fun g s L r hr => ?_⟩
    rw [M.run_truth g L l h, PMF.mem_support_map_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    obtain ⟨⟨a, b, c⟩, d, e⟩ := hashed_grows (truth_keeps C key part l h s.truth) g L u hu
    exact ⟨d, List.suffix_rfl, a, b, fun k => ⟨c k, e⟩⟩
  cases x
  case toss | cells | gate | reply | respond =>
    unfold M.truth
    repeat' first
      | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
      | apply mint | apply draw | apply covering
      | exact alter fun _ => ⟨rfl, rfl, id⟩ | intro _ | split | dsimp only
  all_goals exact (h trivial).elim
attribute [local irreducible] M.truth
instance inner (x : Inner Γ) : Steady (M.inner C key part x) := ⟨fun g s L r hr => by
  by_cases h : s.ledger.Allows C s.truth.tapes s.truth.pick x
  · rw [M.run_inner g L h, PMF.mem_support_map_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    have a := (truth C key part s.ledger x).grows g s L u hu
    exact ⟨a.record, a.ledger.trans (List.suffix_cons _ _), a.tapes, a.fair, a.bad⟩
  · rw [M.run_foul g L h, PMF.mem_support_pure_iff] at hr
    subst hr; exact ⟨List.suffix_rfl, List.suffix_rfl, rfl, rfl, fun h => ⟨h, id⟩⟩⟩
attribute [local irreducible] M.inner
instance guess (z : Other Γ) : Steady (M.guess C key part z) := by
  unfold M.guess
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply inner
    | exact alter fun _ => ⟨rfl, rfl, id⟩ | intro _ | split | dsimp only
attribute [local irreducible] M.guess
instance again (P : Other Γ → Prop) : Steady (M.again C key part P) := by
  unfold M.again
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply guess
    | exact alter fun _ => ⟨rfl, rfl, id⟩ | intro _ | split | dsimp only
instance fresh (z : Ora Γ) : Steady (M.fresh C key part z) := by
  unfold M.fresh
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply guess | apply mint
    | exact alter fun _ => ⟨rfl, rfl, id⟩ | intro _ | split | dsimp only
attribute [local irreducible] M.again M.fresh
instance oracle (z : Ora Γ) : Steady (M.oracle C key part z) := by
  rcases z with _ | _ | _ | _ | (_ | _ | _ | _ | _ | y)
  case other.fips => exact fips y
  all_goals exact seq book fun _ => option (seq (fresh C key part _) fun _ => seq (change _) fun _ => pure _) fun _ => pure _
instance other (z : Other Γ) : Steady (M.other C key part z) := oracle ..
attribute [local irreducible] M.oracle M.other
instance opening (x m lst a) : Steady (M.opening C key part Y x m lst a) := by
  unfold M.opening
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply mint | apply program | apply inner
    | exact alter fun _ => ⟨rfl, rfl, id⟩ | intro _ | split | dsimp only
instance enter (pid ct b) : Steady (M.enter C key part j pid ct b) := by
  unfold M.enter
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply inner | apply again
    | exact alter fun _ => ⟨rfl, rfl, id⟩ | intro _ | split | dsimp only
instance closing (pid ct b p) : Steady (M.closing C key part Y pid ct b p) := by
  unfold M.closing
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply other
    | exact alter fun _ => ⟨rfl, rfl, id⟩ | intro _ | split | dsimp only
attribute [local irreducible] M.closing
instance expose (pid ct b msg p) : Steady (M.expose C key part Y pid ct b msg p) := by
  unfold M.expose
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply closing | apply inner | apply program
    | exact alter fun _ => ⟨rfl, rfl, id⟩ | intro _ | split | dsimp only
instance folding (ct n l h v) : Steady (M.folding C key part j ct n l h v) := by
  induction n generalizing l h v with
  | zero => exact pure _
  | succ n ih =>
    unfold M.folding
    repeat' first
      | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
      | apply oracle | apply inner | apply ih
      | exact alter fun _ => ⟨rfl, rfl, id⟩ | intro _ | split | dsimp only
attribute [local irreducible] M.opening M.enter M.expose M.folding
instance vault (y u msg x) : Steady (M.vault C key part Y j y u msg x) := by
  unfold M.vault
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply bytes | apply note | apply inner | apply again | apply draw | apply mint | apply opening | apply enter | apply program
    | apply expose | apply other | apply oracle | apply folding
    | exact alter fun _ => ⟨rfl, rfl, id⟩ | intro _ | split | dsimp only
attribute [local irreducible] M.vault
instance mirrored (X : Ctx Γ) (y u msg) (code : Acts Γ α) : Steady (X.mirrored Y j y u msg code) :=
  serve (fun x => by cases x; exacts [oracle .., vault ..]) code
instance stepping (p i n x) : Steady (M.stepping C p part i n x) := by
  unfold M.stepping
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply note | apply serve | apply oracle | apply vault
    | exact alter fun _ => ⟨rfl, rfl, id⟩ | intro _ | split | dsimp only
instance resource (p who x) : Steady (M.resource C p part who x) := by
  unfold M.resource
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply inner
    | exact alter fun _ => ⟨rfl, rfl, id⟩ | intro _ | split | dsimp only
attribute [local irreducible] M.stepping M.resource
instance move (p x) : Steady (M.move C p part x) := by
  unfold M.move
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply oracle | apply stepping | apply resource
    | exact alter fun _ => ⟨rfl, rfl, id⟩ | intro _ | split | dsimp only
end Steady

theorem stays : Stays := fun _ X x s L r hr =>
  have a := (Steady.move X.C X.part X.p x).grows _ s L r hr
  ⟨a.record, a.tapes, fun h => h.grows a⟩
end Pingo.Game
