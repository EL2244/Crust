import LargeRobust.Proof.Wire.Board.Tools

/-! # The boards between the first and the last one, and code on a table with known cells -/
noncomputable section
namespace LargeRobust.Wire.Board
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
open MoulinTables (Name)
open LargeTables (Profile Listing)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} (C C' : Finset p.Party) {α β Z : Type} {V : Z → Type}

/-- The honest signers. -/
abbrev hon (v : View W) : Finset p.Party := v.list.signers \ C
abbrev Pads (W : Wires p) := Sym2 p.Party → p.Party → W.E
abbrev Blinds (W : Wires p) := (Fin p.T → W.E) × W.E
abbrev Fix (R : Rings W) := (z : Table R) → z.Val
/-- Code with s in place of the tables. -/
def ev (s : (z : Table R) → Prog Z V z.Val) (q : Bare R α) : Prog Z V α := q.via fun | .inr z => s z
section Ev
variable (s : (z : Table R) → Prog Z V z.Val)
theorem onCells_eq (q : Bare R α) : onCells q = ev call q := rfl
theorem via_onCells (q : Bare R α) : (onCells q).via s = ev s q := by
  rw [onCells, via_via, ev]; congr 1; funext z; rcases z with z | z; exacts [z.elim, via_call ..]
theorem ev_pure (a : α) : ev s (pure a) = pure a := rfl
theorem ev_bind (q : Bare R α) (f : α → Bare R β) : ev s (q >>= f) = ev s q >>= fun a => ev s (f a) := via_bind ..
theorem ev_map (f : α → β) (q : Bare R α) : ev s (f <$> q) = f <$> ev s q := via_map ..
theorem ev_sample (l : PMF α) : ev s (sample l) = sample l := rfl
theorem ev_each {n} (f : Fin n → Bare R α) : ev s (each n f) = each n fun i => ev s (f i) := via_each ..
theorem ev_ite (c : Prop) [Decidable c] (q q' : Bare R α) : ev s (if c then q else q') = if c then ev s q else ev s q' := via_ite ..
theorem ev_look (z : Table R) : ev s (look z) = s z := via_call ..
theorem ev_key (v j) : ev s (look (.key v j) : Bare R W.E) = s (.key v j) := via_call ..
theorem ev_blinds (a) : ev s (look (.blinds a) : Bare R (Blinds W)) = s (.blinds a) := via_call ..
theorem ev_pads (u v) : ev s (look (.pads u v) : Bare R (Pads W)) = s (.pads u v) := via_call ..
theorem ev_vote (w i j) : ev s (look (.vote w i j) : Bare R W.E) = s (.vote w i j) := via_call ..
theorem ev_tag (v j k) : ev s (look (.hash (.tag v j k)) : Bare R Tag) = s (.hash (.tag v j k)) := via_call ..
theorem ev_wrap (v j k) : ev s (look (.hash (.wrap v j k)) : Bare R W.F) = s (.hash (.wrap v j k)) := via_call ..
theorem ev_lock (v j k) : ev s (look (.hash (.lock v j k)) : Bare R (Vec 5 Fq)) = s (.hash (.lock v j k)) := via_call ..
theorem ev_tagged (v j) : ev s (look (.tagged v j) : Bare R Tag) = s (.tagged v j) := via_call ..
theorem ev_wrapped (v j) : ev s (look (.wrapped v j) : Bare R W.F) = s (.wrapped v j) := via_call ..
theorem ev_locked (v j) : ev s (look (.locked v j) : Bare R (Vec 5 Fq)) = s (.locked v j) := via_call ..
theorem ev_foldlM {γ : Type} (f : α → γ → Bare R α) (l : List γ) (a : α) : ev s (l.foldlM f a) = l.foldlM (fun a c => ev s (f a c)) a := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp only [List.foldlM_cons, ev_bind, ih]
end Ev

variable (R) in
/-- Points and terms on the blinds b and the keys k. -/
def pts (b : Blinds W) (N : Names W) (v : View W) (x : Values W) : p.Party → Mine W := points R C' N v { x with blind := b.1, refusal := b.2 }
variable (R) in
def tm (b : Blinds W) (k : p.Party → W.E) (N : Names W) (v : View W) (x : Values W) (u : Use) (j : p.Party) : p.Party → W.E :=
  term R u v (pts R C' b N v x j) (if j ∈ hon C v ∧ (u = .number ∨ u = .release) then k j else 0) j
variable {s : (z : Table R) → Prog Z V z.Val} {M : Notes W} {v : View W} {b : Blinds W} {k : p.Party → W.E}
theorem ev_points (hb : s (.blinds v.attempt) = pure b) : ev s (M.points C' v) = pure (pts R C' b M.names v (M.values v.list)) := by
  rw [Notes.points, ev_map, ev_blinds, hb]; rfl
theorem ev_terms (hb : s (.blinds v.attempt) = pure b) (u) (hk : u = .number ∨ u = .release → ∀ j ∈ hon C v, s (.key v j) = pure (k j)) :
    ev s (M.terms C C' u v) = pure (tm R C C' b k M.names v (M.values v.list) u) := by
  rw [Notes.terms, ev_bind, ev_points C' hb, pure_bind, ev_each, ← each_pure]
  congr 1; funext j
  rw [ev_ite, tm]
  split_ifs with c
  · rw [ev_map, ev_key, hk c.2 j c.1]; rfl
  · rfl
theorem each_ite_pure {n : ℕ} (c : Fin n → Prop) [DecidablePred c] (f f' : Fin n → α) :
    (each n fun i => if c i then pure (f i) else pure (f' i) : Prog Z V _) = pure fun i => if c i then f i else f' i := by
  simp only [← apply_ite pure, each_pure]
theorem ev_voting {g : Fix R} (hs : ∀ w i j, s (.vote w i j) = pure (g (.vote w i j))) (w j) :
    ev s (voting C w j) = pure { votes := fun i => if i ∉ C ∧ i ≠ j then g (.vote w j i) else 0 } := by
  simp -index only [voting, ev_map, ev_each, ev_ite, ev_look, hs, ev_pure]; erw [each_ite_pure]; rfl
theorem ev_counted {g : Fix R} (hs : ∀ w i j, s (.vote w i j) = pure (g (.vote w i j))) (w j G t) :
    ev s (counted C w j G t) = pure ({i ∈ G | i ∈ C ∨ i = j ∨ t i = g (.vote w i j)} : Finset p.Party) := by
  simp -index only [counted, ev_map, ev_each, ev_ite, ev_look, hs, ev_pure]; erw [each_ite_pure]
  rw [map_pure]; congr 1
  refine filter_congr fun i hi => ?_
  by_cases a : i ∈ C <;> by_cases b : i = j <;> simp [a, b, hi]
theorem pure_true (y : Prop) : (PMF.pure y : PMF Prop) True = ind y := by rw [← mean_ind_true, mean_pure]
def mask (u : Use) (v : View W) (y : p.Party → W.E) (l : p.Party) : W.E := if l ∈ u.owners v.list.signers then y l else 0
def noted (M : Notes W) (u : Use) (v : View W) (j : p.Party) (y : p.Party → W.E) : Notes W :=
  { M with sent := update M.sent u (update (M.sent u) v (update (M.sent u v) j (some y))) }
/-- Notes.say on the terms t. -/
def sayOn (M : Notes W) (u : Use) (v : View W) (j : p.Party) (last : Prop) (t : p.Party → p.Party → W.E) : Prog Z V ((p.Party → W.E) × Notes W) :=
  (fun y => (y, noted M u v j y)) <$> (M.pads u v).elim (if last then pure (∑ i ∈ hon C v, t i - ∑ i ∈ (hon C v).erase j, (M.sent u v i).getD 0)
    else mask u v <$> sample (unif (p.Party → W.E))) fun π => pure (padded C u v π (t j) j)
theorem ev_say {u t} (ht : ev s (M.terms C C' u v) = pure t) (j last) : ev s (M.say C C' u v j last) = sayOn C M u v j last t := by
  rw [Notes.say, sayOn, ev_bind, ← bind_pure_comp (fun y => (y, noted M u v j y))]
  congr 1
  rcases M.pads u v with _ | π
  · simp only [Option.elim]; rw [ev_ite, ev_map, ev_map, ht]; rfl
  · simp only [Option.elim]; rw [ev_map, ht]; rfl
/-- The honest signers that have sent. -/
def sentOf (M : Notes W) (u : Use) (v : View W) : Finset p.Party := {j ∈ hon C v | M.sent u v j ≠ none}
/-- The pads π, put right for the messages of S, which exceed their terms by d. -/
def adj (u : Use) (v : View W) (S : Finset p.Party) (d : p.Party → p.Party → W.E) (π : Pads W) : Pads W := fun z =>
  π z + ∑ j ∈ S, ∑ i ∈ (hon C v).erase j, if (hon C v \ S).min.or (hon C v).min = i ∧ z = s(j, i) then signed j i (d j - padded C u v π 0 j) else 0
def fixedAt (M : Notes W) (u : Use) (v : View W) (π : Pads W) : Notes W := { M with pads := update M.pads u (update (M.pads u) v (some π)) }
theorem padded_eq (u : Use) (π : Pads W) (t j) : padded C u v π t j = mask u v t + padded C u v π 0 j := by
  funext l; simp only [padded, mask, Pi.add_apply, Pi.zero_apply]; split_ifs <;> simp
theorem ev_fix {u t} (ht : ev s (M.terms C C' u v) = pure t) : ev s (M.fix C C' u v) = if M.pads u v = none then
    (fun π => fixedAt M u v (adj C u v (sentOf C M u v) (fun j => (M.sent u v j).getD 0 - mask u v (t j)) π)) <$> s (.pads u v) else pure M := by
  rw [Notes.fix, ev_ite]
  split_ifs
  · rw [ev_bind, ht, pure_bind, ev_bind, ev_pads, ← bind_pure_comp]
    congr 1; funext π
    unfold adj fixedAt sentOf
    simp only [ev_pure, padded_eq C u π (t _), sub_sub]
  · rfl

/-! ## Boards -/
variable (R) in
abbrev Rv := Notes W → View W → Bare R (Notes W)
/-- saying and showing, with rv in place of Notes.reveal. -/
def sayingBy (rv : Rv R) (M : Notes W) (v : View W) (j : p.Party) (last : Prop) : Bare R (Sent W × Notes W) :=
  if v.toss = none then (fun y => ({ terms := y.1 }, y.2)) <$> M.say C C' .list v j last
  else if v.chal = none then pure ({}, M) else if v.poly = none then do
    let (t, M) ← M.say C C' .number v j last
    let M ← if last then rv M v else pure M
    pure ({ terms := t, tag := ← look (.tagged v j), wrap := ← look (.wrapped v j) }, M)
  else do
    let (t, M) ← M.say C C' .release v j last; let (t', M) ← M.say C C' .refusal v j last
    let M ← if last ∧ (M.values v.list).bit then rv M v else pure M
    pure ({ terms := t, refusal := t', tag := ← look (.tagged v j), lock := ← look (.locked v j) }, M)
def showingBy (rv : Rv R) (M : Notes W) (o : Opening) (v : View W) (j : p.Party) (signer : Prop) : Bare R (Sent W × Notes W) := do
  let M ← (o.uses v).1.elim (pure M) fun u => M.fix C C' u.1 u.2
  let M ← (o.uses v).2.elim (pure M) fun u => do rv (← M.fix C C' u v) v
  let m := o.cut v ((← M.points C' v) j)
  if signer then do
    let k : W.E ← (o.uses v).2.elim (pure 0) fun _ => look (.key v j)
    pure ({ bare := m, key := k, pads := own C v (((o.uses v).1.bind fun u => M.pads u.1 u.2).getD 0) j, pads' := own C v (((o.uses v).2.bind (M.pads · v)).getD 0) j }, M)
  else pure ({ bare := m }, M)
def signing (M : Notes W) (v : View W) (signer : Prop) : Notes W := { M with book := { lists := fun _ _ => if signer then some (M.names.down C' v) else none } }
/-- The true tag, wrap and lock of j. -/
def sealed (v : View W) (m : Mine W) (j : p.Party) : Bare R (Tag × W.F × Vec 5 Fq) := do
  let k : W.E ← look (.key v j); let tag : Tag ← look (.hash (.tag v j k))
  if v.poly = none then (fun w : W.F => (tag, m.number + w, 0)) <$> look (.hash (.wrap v j k)) else (fun w : Vec 5 Fq => (tag, 0, m.response + w)) <$> look (.hash (.lock v j k))
/-- Reads these values of Hash for all honest signers. -/
def touch : Rv R := fun M v => (hon C v).toList.foldlM (fun M j => (fun _ => M) <$> sealed v {} j) M
variable (R) in
/-- Pads as the translator makes them, with true tags, wraps and locks. -/
def first : (x : Post W) → Notes W → OnCells R (x.Reply × Notes W)
  | .hash z, M => onCells ((·, M) <$> look (.hash z))
  | .send N v x j last, M => onCells do
    let r ← sayingBy C C' (touch C) (knowing M N x) v j last
    if v.toss = none ∨ v.chal = none then pure r else do
      let y ← sealed v (← mineOf C' N v x j) j
      pure ({ r.1 with tag := y.1, wrap := y.2.1, lock := y.2.2 }, r.2)
  | .key v j k _, M => onCells ((fun y => (k = y, M)) <$> look (.key v j))
  | .vote w j, M => onCells ((·, M) <$> voting C w j)
  | .count w j G t _, M => onCells ((·, M) <$> counted C w j G t)
  | .bare o N v x j s, M => onCells (showingBy C C' (touch C) (signing C' (knowing M N x) v s) o v j s)

variable (W) in
inductive Guess | key (v : View W) (j : p.Party) (k : W.E) | vote (w : Vote W) (i j : p.Party) (t : W.E)
variable (R) in
def Guess.cell : Guess W → Table R | key v j _ => .key v j | vote w i j _ => .vote w i j
variable (R) in
def Guess.check : Guess W → OnCells R Prop
  | key v j k => (fun y : W.E => k = y) <$> call (R := Table.Val) (.key v j) | vote w i j t => (fun y : W.E => t = y) <$> call (R := Table.Val) (.vote w i j)
variable (R) in
def lost : List (Guess W) → OnCells R Prop | [] => pure False | q :: l => do let a ← q.check R; let b ← lost l; pure (a ∨ b)
def Guess.True (g : Fix R) : Guess W → Prop | key v j k => k = g (.key v j) | vote w i j t => t = g (.vote w i j)
def at' : Hash W → View W × p.Party × W.E | .wrap v j k | .lock v j k | .tag v j k => (v, j, k)
/-- A value of Hash that an honest signer may read. -/
def Shape (z : Hash W) : Prop := (at' z).2.1 ∈ hon C (at' z).1 ∧ (at' z).1.toss ≠ none ∧ (at' z).1.chal ≠ none ∧
  match z with | .wrap v .. => v.poly = none | .lock v .. => v.poly ≠ none | .tag .. => True
variable (R) in
def Shut (B : Rec W) (z : Hash W) : Prop := Shape C z ∧ ¬ B.Shown R C (at' z).1
variable (R) in
/-- The guesses that a post holds. -/
def guesses (B : Rec W) : Post W → List (Guess W)
  | .hash z => if Shut R C B z then [.key (at' z).1 (at' z).2.1 (at' z).2.2] else []
  | .key v j k _ => if B.Shown R C v then [] else [.key v j k]
  | .count w j G t _ => ({i ∈ G \ C | i ≠ j ∧ i ∉ B.voted w} : Finset p.Party).toList.map fun i => .vote w i j (t i)
  | _ => []
variable (W) in
abbrev Logged (σ : Type) := σ × Rec W × List (Guess W)
/-- A board with the record and the guesses. -/
def logged {σ : Type} (h : (x : Post W) → Rec W → σ → OnCells R (x.Reply × σ)) (x : Post W) (s : Logged W σ) : OnCells R (x.Reply × Logged W σ) :=
  (fun r => (r.1, r.2, s.2.1.after x r.1, guesses R C s.2.1 x ++ s.2.2)) <$> h x s.2.1 s.1
variable (R) in
/-- The chance of a test at the end of a run. -/
def ends {σ : Type} (h : (x : Post W) → σ → OnCells R (x.Reply × σ)) (s : σ) (D : Prog (Post W) Post.Reply Prop) (test : Prop × σ → OnCells R Prop) : ℝ≥0∞ :=
  lazy Table.law (D.serve h s >>= test) (fun _ => none) True
theorem win_ends {σ : Type} (h : (x : Post W) → σ → OnCells R (x.Reply × σ)) (s D) : win h s D = ends R h s D fun r => pure r.1 := by
  rw [win, ends, LargeFew.Wire.Fresh.lazy_true, mean_lawWith_seq]; simp only [mean_lawWith_pure]
instance (z : Table R) : Countable z.Val := by
  rcases z with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> (dsimp only [Table.Val, Hash.Val]; infer_instance)

theorem saying_eq (M : Notes W) (v j last) : saying (R := R) C C' M v j last = sayingBy C C' (fun M v => M.reveal C C' v) M v j last := rfl
theorem bind_leaves {P : α → Prop} {c : Prog Z V α} (h : Leaves P c) {f f' : α → Prog Z V β} (e : ∀ a, P a → f a = f' a) : c >>= f = c >>= f' := by
  induction c with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun a => ih a (h a))
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun a => ih a (h a))
theorem leaves_seq {P : α → Prop} {P' : β → Prop} {c : Prog Z V α} {f : α → Prog Z V β} (h : Leaves P c) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_then {P : β → Prop} (c : Prog Z V α) {f : α → Prog Z V β} (hf : ∀ a, Leaves P (f a)) : Leaves P (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_foldlM {γ : Type} {P : α → Prop} {f : α → γ → Prog Z V α} (h : ∀ a c, P a → Leaves P (f a c)) (l : List γ) {a} (i : P a) : Leaves P (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact i
  | cons c l ih => rw [List.foldlM_cons]; exact leaves_seq (h a c i) fun _ => ih
theorem showing_eq (M : Notes W) (o v j signer) :
    showing (R := R) C C' M o v j signer = showingBy C C' (fun M v => M.reveal C C' v) (signing C' M v signer) o v j signer := by
  let P (M' : Notes W) : Prop := M'.book = (signing C' M v signer).book ∧ M'.names = M.names
  have fix (M' : Notes W) (u v) (h : P M') : Leaves P (M'.fix (R := R) (X := Empty) (Y := fun _ => Unit) C C' u v) := by
    unfold Notes.fix; split_ifs; exacts [leaves_then _ fun _ => leaves_then _ fun _ => h, h]
  have rev (M' : Notes W) (h : P M') : Leaves P (M'.reveal (R := R) (X := Empty) (Y := fun _ => Unit) C C' v) :=
    leaves_then _ fun _ => leaves_foldlM (fun a c i => leaves_then _ fun _ => leaves_then _ fun _ => leaves_then _ fun _ => leaves_then _ fun _ => i) _ h
  rw [showing, Notes.baring, showingBy, _root_.map_bind]
  refine bind_leaves (P := P) (by rcases (o.uses v).1 with _ | u; exacts [⟨rfl, rfl⟩, fix _ _ _ ⟨rfl, rfl⟩]) fun M₁ h₁ => ?_
  rw [_root_.map_bind]
  refine bind_leaves (P := P) (by rcases (o.uses v).2 with _ | u; exacts [h₁, leaves_seq (fix _ _ _ h₁) rev]) fun M₂ h₂ => ?_
  rw [_root_.map_bind]
  congr 1; funext m
  have : M₂.book.lists j v.list.coin = some (M₂.names.down C' v) ↔ signer := by rw [h₂.1, h₂.2, signing]; by_cases c : signer <;> simp [c]
  simp only [this]
  split_ifs
  · rw [_root_.map_bind]; rfl
  · rfl

end LargeRobust.Wire.Board
