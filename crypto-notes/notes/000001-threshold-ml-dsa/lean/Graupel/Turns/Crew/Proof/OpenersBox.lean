import Graupel.Turns.Crew.Proof.OpenersStep
/-! # Graupel by turns: the game with masks drawn first, as a caller of the box that holds the openers -/
noncomputable section
namespace Graupel.Turns.Crew.Hidden
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice serve_then)
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) {α β : Type}

/-- The pieces are the openers by name, and the oracle is that of the commitments to w. -/
abbrev box : Sealed.Setting where
  O := Cells
  C := Name
  N := Opener
  K := Opener
  X := Name
  Y := Digest × Rounded
  Ω := Given E × Conf F Z
  V := Cells.Ans
  ν := Cells.dist
  start := opening F Z C oraCell
  needs _ x := [x]
  key _ x g := some (g x)
abbrev Up := Prog (Sealed.Call (box F Z C)) (Sealed.Call.Reply (box F Z C))
variable {F Z C}
/-- Cells as calls of the box. A name gives 0. If commit holds, a commitment is made at the opener that the box holds. -/
def route (commit : Bool) : (c : Cells) → Up F Z C c.Ans
  | .inl (.inl (.wCommit rid a i o)) => if commit then call (Sealed.Call.eval (S := box F Z C) (i, rid, a))
      else call (Sealed.Call.ask (S := box F Z C) o (i, rid, a))
  | .inr (.inr _) => pure 0
  | c => call (Sealed.Call.other (S := box F Z C) c)
def up (p : Here α) : Up F Z C α := p.via (route false)
def piece (n : Name) : Up F Z C Opener := call (Sealed.Call.piece (S := box F Z C) n)
/-- Asks the box for the openers of a list. -/
def reveal : List Name → Up F Z C (Name → Opener)
  | [] => pure 0
  | n :: L => piece n >>= fun v => (update · n v) <$> reveal L
/-- Tests the party's own entries of the list o. -/
def tests (i : Party) (rid : Digest) (kept : ByAttempt (Kept E)) (o : Attempt → ByParty Opener) : Up F Z C Prop :=
  (fun v => ∀ a, v a = true) <$> each 56 fun a =>
    if (kept a).isSome then call (Sealed.Call.test (S := box F Z C) ((o a i).getD 0) (i, rid, a)) else pure true

/-- The side state, which marks the strings that hide an opener. -/
structure Hid where
  (signers : Party → ℕ → Finset Party) (sent : List Piece) (touched : List (Session × Attempt)) (flips : Session → Attempt → Prop)
def Hid.late (u : Hid) (nm : Name → Opener) : Late :=
  ⟨u.signers, u.sent, u.touched, fun x a => if u.flips x a then nm (x.party, x.rid, a) else 0⟩
variable (C) in
def Hid.Open (u : Hid) (handle : Digest) (x : Session) : Prop := ∀ c ∈ needs C handle x, c ∈ u.sent
variable (F Z C)
def answer : (z : Oracle) → (Party → State E) → Hid → Up F Z C (z.Ans × Hid)
  | .inl z, _, u => (·, u) <$> up (oraCell z)
  | .inr q, state, u => let x := q.session; let p := (state x.party).secrets
    if x.party ∉ C ∧ u.Open C p.handle x then up ((maskKeys p x).via (answers F C true p)) >>= fun keys => if keys = q.keys then do
        let y ← up (ownCell (.own x q.attempt))
        let o ← if u.flips x q.attempt then piece (x.party, x.rid, q.attempt) else pure 0
        pure (xor y o, { u with touched := (x, q.attempt) :: u.touched })
      else (·, u) <$> up (ownCell (.base q))
    else (·, u) <$> up (ownCell (.base q))
def opens (r : ℕ) (S : Finset Party) (rid : Digest) (I : Finset Attempt) (msg : Bytes) (s : State E) (u : Hid) :
    Up F Z C ((Output × State E) × Hid) := match s.run r, s.batch rid with
  | .idle, some (.ready t view x kept) => if Z.Opens S t.signers I kept then do
      let p := s.secrets; let i := p.id; let A := t.signers
      let μ ← up (digest (fun y => oraCell (.H y)) p.table.pk msg)
      let session : Session := ⟨F.hash (.request view I (code S ++ μ)), i, rid, A, S, μ⟩
      let others ← up ((among (A.erase i) fun j => gateValue p session.view j j).via (answers F C true p))
      let taken a := if a ∈ I then kept a else none
      let f ← reveal ((I.filter fun a => (session, a) ∈ u.touched).toList.map (i, rid, ·))
      let masked ← up (each 56 fun a => (taken a).elim (pure none) fun _ => (fun y => some (if (session, a) ∈ u.touched then
        xor (f (i, rid, a)) (xor y (if u.flips session a then f (i, rid, a) else 0)) else y)) <$> ownCell (.own session a))
      pure ((.openers session.view A masked others, (s.put r (.opened t rid session.view μ x taken)).store rid
          (.ready t view x fun a => if a ∈ I then none else kept a)),
        { signers := update u.signers i (update (u.signers i) r S)
          sent := ((A.erase i \ C).toList.map fun j => .gate (min i j) (max i j) session.view j) ++ u.sent
          touched := I.toList.map (session, ·) ++ u.touched
          flips := update u.flips session fun a => u.flips session a ∨ (session, a) ∉ u.touched ∧ a ∈ I })
    else pure ((.other .refused, s), u)
  | _, _ => pure ((.other .refused, s), u)
/-- A step of Graupel. -/
def usual (commit : Bool) (r : ℕ) (x : Graupel.Input) (s : State E) : Up F Z C (Output × State E) :=
  ((step Z s r (.other x)).via (answers F C true s.secrets)).via (route commit)
def act (r : ℕ) : Input → State E → Hid → Up F Z C ((Output × State E) × Hid)
  | .opening S rid I msg, s, u => opens F Z C r S rid I msg s u
  | .approval S rid D msg, s, u => (fun y => (y.1, { u with sent := y.2.1.sent })) <$> up (Late.approval F Z C S rid D msg s (u.late 0))
  | .other x, s, u => (·, u) <$> match s.run r, x with
    | .opened t rid view μ _ kept, .openers o => let i := s.secrets.id
      (if u.Open C s.secrets.handle ⟨view, i, rid, t.signers, u.signers i r, μ⟩ then
        (fun f => ∀ a, (kept a).isSome → (o a i).getD 0 = f (i, rid, a)) <$>
          reveal ((univ.filter fun a => (kept a).isSome).toList.map (i, rid, ·))
      else tests i rid kept o) >>= fun ok => if ok then usual F Z C false r (.openers o) (dressed s r none (.openers o))
        else usual F Z C false r (.openers fun _ _ => none) s
    | .coinOpened .., .coinOpeners o => usual F Z C true r (.coinOpeners o) s
    | _, x => usual F Z C false r x s
def caller (aim : Aim F Z α) (A : Given E → Prog (Move (scheme F Z)) (Moves F Z) α) : Sealed.Caller (box F Z C) := fun ω =>
  (A ω.1).serve (hosting F Z (answer F Z C) fun r x s _ => act F Z C r x s) (ω.2, ⟨fun _ _ => ∅, [], [], fun _ _ => False⟩) >>= fun y =>
    up (verdict F Z aim y.1 y.2.1.log)

/-! ## The box at a fixed table -/
variable {F Z C}
/-- The cell of the box that stands for a cell of the game. -/
def place : Cells → Sealed.Cell (box F Z C)
  | .inl (.inl (.wCommit rid a i o)) => .base o (i, rid, a)
  | .inr (.inr n) => .piece n
  | c => .other c
theorem place_ans (c : Cells) : (place (F := F) (Z := Z) (C := C) c).Ans _ = c.Ans := by
  rcases c with (z | c) | z | n
  · cases z <;> rfl
  all_goals rfl
variable (g : (c : Sealed.Cell (box F Z C)) → c.Ans _) (guard : Bool) (ω : (box F Z C).Ω)
/-- The table of the game. -/
def pull (c : Cells) : c.Ans := cast (place_ans c) (g (place c))
def names (n : Name) : Opener := g (.piece n)
/-- The table as the caller reads it through route. -/
def seen (commit : Bool) : (c : Cells) → c.Ans
  | .inl (.inl (.wCommit rid a i o)) => pull g (.inl (.inl (.wCommit rid a i (if commit then names g (i, rid, a) else o))))
  | .inr (.inr _) => 0
  | c => pull g c
/-- A program of the caller, served by the box. -/
def run (p : Up F Z C α) (b : List Name) : PMF (α × List Name) := fixed g (p.serve (Sealed.host _ false guard ω) b)
variable {g guard ω} {b : List Name}
theorem run_pure (a : α) : run g guard ω (pure a) b = .pure (a, b) := rfl
theorem run_bind (p : Up F Z C α) (f : α → Up F Z C β) :
    run g guard ω (p >>= f) b = (run g guard ω p b).bind fun y => run g guard ω (f y.1) y.2 :=
  (congrArg (fixed g) (serve_then ..)).trans (fixed_bind ..)
theorem run_next {p : Up F Z C α} {a b'} (h : run g guard ω p b = .pure (a, b')) (f : α → Up F Z C β) :
    run g guard ω (p >>= f) b = run g guard ω (f a) b' := by rw [run_bind, h, PMF.pure_bind]
theorem run_map (p : Up F Z C α) (f : α → β) : run g guard ω (f <$> p) b = (run g guard ω p b).map fun y => (f y.1, y.2) :=
  (congrArg (fixed g) (serve_map ..)).trans (fixed_map ..)
theorem fixed_look (x : Name) : fixed g (Sealed.look (box F Z C) ω x) = .pure (some (names g x)) := by
  simp only [Sealed.look, List.mapM_cons, List.mapM_nil]
  refine (fixed_eval _ ?_).trans ?_
  · exact noDraw_map _ (noDraw_bind (noDraw_map _ (noDraw_call _)) fun _ => trivial)
  · simp [names]
theorem run_route (commit : Bool) (c : Cells) : run g guard ω (route commit c) b = .pure (seen g commit c, b) := by
  rcases c with (z | c) | z | n
  · cases z
    case wCommit rid a i o =>
      cases commit
      · rfl
      · show fixed g (((·, b) <$> (Sealed.look (box F Z C) ω (i, rid, a) >>= _)) >>= _) = _
        rw [fixed_bind, fixed_map, fixed_bind, fixed_look, PMF.pure_bind]
        exact (congrArg (PMF.bind · _) (PMF.pure_map ..)).trans (PMF.pure_bind ..)
    all_goals rfl
  all_goals rfl
theorem run_via (commit : Bool) (p : Here α) : run g guard ω (p.via (route commit)) b = (fixed (seen g commit) p).map (·, b) := by
  induction p with
  | ret a => exact (PMF.pure_map (fun x => (x, b)) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact (run_next (run_route commit x) _).trans (ih _)
theorem run_up {p : Here α} (h : NoDraw p) : run g guard ω (up p) b = .pure (eval (seen g false) p, b) := by
  rw [up, run_via, fixed_eval _ h, PMF.pure_map]
theorem run_piece (n : Name) : run g guard ω (piece n) b = .pure (names g n, n :: b) := rfl
theorem run_reveal (L : List Name) : ∀ b, ∃ f b', run g guard ω (reveal L) b = .pure (f, b') ∧ (∀ n ∈ L, f n = names g n) ∧
    ∀ n, n ∈ b' ↔ n ∈ L ∨ n ∈ b := by
  induction L with
  | nil => exact fun b => ⟨0, b, rfl, nofun, by simp⟩
  | cons m L ih =>
    intro b
    obtain ⟨f, b', e, h, h'⟩ := ih (m :: b)
    refine ⟨update f m (names g m), b', ?_, fun n u => ?_, fun n => ?_⟩
    · rw [reveal, run_next (run_piece m), run_map, e, PMF.pure_map]
    · by_cases v : n = m
      · subst v; exact update_self ..
      · rw [update_of_ne v]; exact h n ((List.mem_cons.1 u).resolve_left v)
    · rw [h']; simp only [List.mem_cons]; tauto
theorem run_each {n : ℕ} {f : Fin n → Up F Z C α} {v : Fin n → α} (h : ∀ i, run g guard ω (f i) b = .pure (v i, b)) :
    run g guard ω (each n f) b = .pure (v, b) := by
  induction n with
  | zero => exact congrArg (fun x => PMF.pure (x, b)) (funext (·.elim0))
  | succ n ih =>
    rw [each, run_next (h 0), run_next (ih fun i => h i.succ)]
    exact congrArg (fun x => PMF.pure (x, b)) (Fin.cons_self_tail v)
theorem run_tests (i rid) (kept : ByAttempt (Kept E)) (o) : run g guard ω (tests i rid kept o) b = .pure
    ((∀ a, (kept a).isSome → (guard → (i, rid, a) ∈ b) ∧ (o a i).getD 0 = names g (i, rid, a)), b) := by
  rw [tests, run_map, run_each (v := fun a => decide ((kept a).isSome →
    (guard → (i, rid, a) ∈ b) ∧ (o a i).getD 0 = names g (i, rid, a))) fun a => ?_, PMF.pure_map]
  · simp only [decide_eq_true_eq]
  split_ifs with u
  · show fixed g (((·, b) <$> (if guard ∧ ¬ Sealed.Shown (box F Z C) ω b (i, rid, a) then pure false else _)) >>= _) = _
    rw [fixed_bind, fixed_map]
    split_ifs with v
    · refine (congrArg (PMF.bind · _) (PMF.pure_map ..)).trans ((PMF.pure_bind ..).trans ?_)
      rw [decide_eq_false fun w => v.2 (by simpa [Sealed.Shown] using (w u).1 v.1)]; rfl
    · rw [fixed_map, fixed_look, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
      refine congrArg (fun x => PMF.pure (x, b)) (decide_eq_decide.2 ⟨fun w _ => ⟨fun y => ?_, (Option.some.inj w).symm⟩,
        fun w => congrArg some (w u).2.symm⟩)
      simpa [Sealed.Shown, y] using v
  · rw [decide_eq_true fun w => (u w).elim]; rfl
end Graupel.Turns.Crew.Hidden
