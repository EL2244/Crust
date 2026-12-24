import MoulinTables.Statement.Two.Engine.Joined
import MoulinCores.Proof.Cells

/-! # The two games for each way to draw the noise and each value that is shown first -/
noncomputable section
namespace MoulinTables.Two.Run
open Common Common.KeyOnly Common.Negacyclic Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame
/-- The value that is shown first, and the noise of a party on its own points and on named points. -/
class Draws where
  W : Type
  shown : Key → PMF W
  left : ∀ {p : Profile} {R : Rings p}, Mine R → p.Party → Name → PMF Pair
  right : ∀ {p : Profile} {R : Rings p}, Named R → Finset p.Party → Name → Pair → p.Party → PMF Pair
  same : ∀ {p : Profile} {R : Rings p} (m : Mine R) j a (n : Named R) C' x,
    m.shares j a = (fun i => some (n.share₁ C' a x.1 j i).val, fun i => some (n.share₂ C' a x.2 j i).val) → n.move₁ = 0 → n.move₂ = 0 →
    left m j a = right n C' a x j
variable [Draws]
section Left
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
variable (N : ℕ) {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B)
def turnBy (key : Key) (υ : F.Dg → F.Rounds) : (x : F.Turn C C' Z) → F.Home → Frame.Code F Q A (x.Reply β B × F.Home)
  | .hash z, s => (·, s) <$> look (.hash z)
  | .key named ring gram, s => if s.desk.book.keyed then pure (s.desk.book.key, s) else do
      let k := if KeyTest key.2 then some key.pub else none
      let v (l : F.R.Slot × Entry) : F.words.R := coefficient key l.2
      let g (i : Fin 128) : F.L := F.up (gained p key i)
      if k.isSome then
        (univ : Finset (F.R.Slot × Entry)).toList.forM fun l =>
          port (E.store (.ring p.row.wideTop) l (v l) (F.words.pts.fill (F.words.slot l.1) C'.1 (v l) (ring k l)))
        (List.finRange 128).forM fun i => port (E.store .wide i (g i) (F.ptsL.fill 0 C'.1 (g i) (gram k i)))
      pure (k, { s with
        desk := { s.desk with book := { s.desk.book with key := k, keyed := True } }
        mine := fun j => { s.mine j with s₁ := fun t l => F.R.ptsQ.fill (F.R.lanes.x t) C'.1 (key.2.1 l) ((named k).s₁ t · l) j } })
  | .fix k, s => if s.fixed then pure ((), s) else
      (fun _ => ((), { s with fixed := True })) <$> port (E.fix { k with src := fun rid => withRounds (k.src rid) (υ rid) })
  | .read rid, s => pure (if s.fixed ∧ s.desk.book.key ≠ none then some (υ rid) else none, s)
  | .draw j, s => if s.desk.book.key = none then pure (none, s) else
      (fun g => (g, if g.isSome then { s with salts := update s.salts j (s.salts j + 1) } else s)) <$> port (E.draw j)
  | .start j x, s => if s.fixed ∧ s.desk.book.key ≠ none then (fun b => (b, match b, x with
      | some b, .inl o => { s with runs := update s.runs j (update (s.runs j) (s.salts j) (some (b.1, o))) }
      | _, _ => s)) <$> port (E.start j x) else pure (none, s)
  | .collect j n ρ, s => (s.runs j n).elim (pure (False, s)) fun r => (fun out => out.elim (False, s) fun out =>
      let ρ := (s.pairs r.1).getD ρ
      (True, { s with
        desk := { s.desk with book := (r.2.items r.1).foldl (fun B y => still C C'.1 N B (.hold j y)) s.desk.book }
        pairs := update s.pairs r.1 (some ρ)
        -- The keys that the party has formed stay.
        mine := update s.mine j (learn (s.mine j) r.1 out ρ) })) <$> port (E.result j n)
  | .commit j a, s => let B := s.desk.book
    if s.desk.Waits j a ∧ (a ∈ B.committed ∨ B.tries < N) then do
      let B := if a ∈ B.committed then B else { B with committed := insert a B.committed, tries := B.tries + 1 }
      let m := s.mine j
      let y ← sample (Draws.left m j a); let t ← aside' a; let u ← m.send C j [] t key.1.2 y (.commit a)
      pure (some ⟨.commit a, u⟩, { s with
        desk := { s.desk with book := B, committed := insert (j, a) s.desk.committed }
        mine := update s.mine j { m with keys := update m.keys a (m.bunch C j t a) } })
    else pure (none, s)
  | .show j n i k, s => pure (if ∃ a ∈ s.desk.sentAt j n i, k = (s.mine j).keys a true then
      (True, { s with desk := { s.desk with book := still C univ N s.desk.book (.reclaim j n i) } }) else (False, s))
  | .late x, s => if Frame.Late x ∧ s.desk.Admits x then do
      let ((r, B), V) ← Frame.beside key (Book.step C C'.1 N x s.desk.book) { shifts := s.shifts }
      let (W, sends) := s.desk.note (fun _ => {}) B x r
      match sends with
      | some (j, l) => do
        let (chals, V) ← Frame.beside key (W.picks l) V
        (fun u => ((r, some ⟨l, u⟩), { s with desk := W, shifts := V.shifts })) <$> (s.mine j).send C j chals 0 key.1.2 0 l
      | none => pure ((r, none), { s with desk := W, shifts := V.shifts })
    else pure ((x.refuse, none), s)
  | .engine z, s => (·, s) <$> port (E.pass z)
def playBy (P : Draws.W → F.Player C C' Z β B (Bytes × Sig)) : Prog Q A Prop := aside (fun _ => unif Out) <| aside Table.law do
  let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key); let υ ← sample (unif (F.Dg → F.Rounds))
  let ((msg, σ), s) ← (P w).serve (σ := F.Home) (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turnBy N E key υ x s) {}
  pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)
def onRunsBy (X : F.Rules C C') (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : ℝ := (func X.profile matching).Pr (playBy N (F.runPorts C C') P)
end Left
end MoulinTables.Two.Run

namespace MoulinTables.Two.Run
open Common Common.KeyOnly SeedEngine Finset Function Classical Wire
variable [Draws]
section Right
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) (Q : ℕ)
def moveBy (key : Key) : (x : Move R) → Desk R × Vault p → With R Bytes (fun _ => Out) (x.Reply × Desk R × Vault p)
  | .hash z, s => (·, s) <$> look (.hash z)
  | .commit j a, (W, V) => if W.Waits j a then do
      let m := W.at' (some (.attempt a))
      let ((_, B), _) ← Wire.beside key (Book.step C C' Q (.commit a (m.split C' a)) W.book) V
      if a ∈ B.committed then do
        let y ← sample (Draws.right m C' a (V.attempts a).x j); let u ← Wire.send C C' (W.setting []) (values key V) y j (.commit a)
        pure (some ⟨.commit a, u⟩, { W with book := B, committed := insert (j, a) W.committed }, V)
      else pure (none, W, V)
    else pure (none, W, V)
  | .show j n i k, (W, V) => (W.sentAt j n i).elim (pure (False, W, V)) fun a => do
      if k = (W.at' (some (.attempt a))).bunch C C' (← hidden a) a j true then
        (fun r => (True, { W with book := r.1.2 }, V)) <$> Wire.beside key (Book.step C univ Q (.reclaim j n i) W.book) V
      else pure (False, W, V)
  | .call x named, (W, V) => if W.Admits x then do
      let ((r, B), V) ← Wire.beside key (Book.step C C' Q x W.book) V
      let (W, sends) := W.note named B x r
      match sends with
      | some (j, l) => do
        let (chals, V) ← Wire.beside key (W.picks l) V
        (fun u => ((r, some ⟨l, u⟩), W, V)) <$> Wire.send C C' (W.setting chals) (values key V) 0 j l
      | none => pure ((r, none), W, V)
    else pure ((x.refuse, none), W, V)
def gameBy (A : Draws.W → Wire.Player R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key)
  let ((msg, σ), W, _) ← aside Table.law ((A w).serve (σ := Desk R × Vault p) (fun
    | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => moveBy C C' Q key x s) ({}, {}))
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ msg ∉ W.book.signed)
end Right
end MoulinTables.Two.Run

namespace MoulinTables.Two.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame
/-- Exact noise, and nothing shown. -/
@[reducible] def exactDraws : Draws where
  W := Unit
  shown _ := .pure ()
  left m j a := m.noise j a
  right n C' a x j := n.noise C' a x j
  same m j a n C' x e m₁ m₂ := by
    have e₁ (i) := Option.some.inj (congrFun (congrArg Prod.fst e) i)
    have e₂ (i) := Option.some.inj (congrFun (congrArg Prod.snd e) i)
    simp only [Mine.noise, Named.noise, e₁, e₂, m₁, m₂, Pi.zero_apply, add_zero]
/-- A sampler, and the masked values. -/
@[reducible] def drawsBy (ν : Shares → PMF Pair) : Draws where
  W := KeyShown
  shown key := maskedKey key.2
  left m j a := ν (m.shares j a)
  right n C' a x j := ν (fun i => some (n.share₁ C' a x.1 j i).val, fun i => some (n.share₂ C' a x.2 j i).val)
  same m j a n C' x e _ _ := congrArg ν e
section
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
variable (N : ℕ) {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B)
theorem same_aside {Y α : Type} {U : Y → Type} (ν : (y : Y) → PMF (U y)) {x y : Prog (Q ⊕ Y) (Two A U) α} (e : x.Same y) :
    (aside ν x).Same (aside ν y) := (e.serve _ _).map _
theorem turn_exact (key υ) : @turnBy exactDraws p F C C' N Q Z β A B E key υ = turn N E key υ := by
  funext x s; cases x <;> rfl
theorem turn_with (ν key υ) : @turnBy (drawsBy ν) p F C C' N Q Z β A B E key υ = turnWith ν N E key υ := by
  funext x s; cases x <;> rfl
theorem play_exact (P : F.Player C C' Z β B (Bytes × Sig)) : (@playBy exactDraws p F C C' N Q Z β A B E fun _ => P).Same (play N E P) := by
  refine same_aside _ (same_aside _ (Prog.Same.right _ fun key => (Prog.Same.sample_pure _ _).trans (.of_eq ?_)))
  simp only [turn_exact]
  congr! 8
theorem play_unread (P : F.Player C C' Z β B (Bytes × Sig)) : (playShown (exactNoise p.row.n p.dev · 0) N E fun _ => P).Same (play N E P) := by
  have e (key υ) : turnWith (exactNoise p.row.n p.dev · 0) N E key υ = turn N E key υ := by
    funext x s
    cases x
    case commit j a => simp only [turnWith, turn, Mine.noise, Mine.shares, exactNoise, Option.elim_some, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, add_zero]
    all_goals rfl
  refine same_aside _ (same_aside _ (Prog.Same.right _ fun key => (Prog.Same.sample_const _ _).trans (.of_eq ?_)))
  simp only [e]
  congr! 8
theorem play_with (ν) (P : KeyShown → F.Player C C' Z β B (Bytes × Sig)) : @playBy (drawsBy ν) p F C C' N Q Z β A B E P = playShown ν N E P := by
  simp only [playBy, playShown, turn_with]
  congr! 8
end
section
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) (Q : ℕ)
theorem move_exact (key) : @moveBy exactDraws p R C C' Q key = Wire.move C C' Q key := by
  funext x s; obtain ⟨W, V⟩ := s; cases x <;> rfl
theorem move_with (ν key) : @moveBy (drawsBy ν) p R C C' Q key = moveWith ν C C' Q key := by
  funext x s; obtain ⟨W, V⟩ := s; cases x <;> rfl
theorem game_exact (A : Wire.Player R (Bytes × Sig)) : (@gameBy exactDraws p R C C' Q fun _ => A).Same (Wire.game C C' Q A) := by
  refine Prog.Same.right _ fun key => (Prog.Same.sample_pure _ _).trans (.of_eq ?_)
  simp only [move_exact]
  congr! 8
theorem game_with (ν) (A : KeyShown → Wire.Player R (Bytes × Sig)) : @gameBy (drawsBy ν) p R C C' Q A = Wire.gameShown ν C C' Q A := by
  simp only [gameBy, Wire.gameShown, move_with]
  congr! 8
end
end MoulinTables.Two.Run
