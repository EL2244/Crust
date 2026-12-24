import OutsideTables.Known.Statement
import OutsideTables.Statement.Engine.Joined

/-! # Frazil for outside signers, on the engine: streams with a corrupt end

The game of `Engine/Joined`, where enrolment, hand-offs and the messages of signers run as in `Known/Statement`: each sum runs over all peers, and entries with a corrupt end
hold any values `κ`. One known term stays out: the test at Take sums the MACs of honest helpers only, as in `Wire/Game`. On ideal batches `Known.Shifts` covers it. -/
noncomputable section
namespace OutsideTables.Run.Known
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame
open MoulinTables (Shares KeyShown maskedKey)
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} (sampler : Shares → PMF Pair) (Cs : Finset p.Holder) (cap : ℕ)
  (κ : (z : Table F.R) → z.Val) {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B)

/-- `turnWith`, where the code of helpers and signers names no corrupt set. The adversary plays corrupt helpers itself. -/
def turn (key : Key) (υ : F.Dg → F.Rounds) : (x : F.Turn C C' Z) → F.Home → Frame.Code F Q A (x.Reply β B × F.Home)
  | .hand a n ν, s => if a ∈ C then pure (none, s) else (s.runs a n).elim (pure (none, s)) fun r => if (a, n) ∈ s.done then pure (none, s) else do
      (← port (E.result a n)).elim (pure (none, s)) fun out => do
        let b := F.number r.1; let x := r.2.toOrder; let ν := s.desk.naming b (parts ν)
        let W : Desk F.R := { s.desk with
          book := (List.range x.attempts).foldl (fun B i => counted cap B (nameOf b i)) s.desk.book, named := update s.desk.named b (some ν) }
        if ∀ i < x.attempts, nameOf b i ∈ W.book.committed then do
          let k := (truth key {} (← look .locks) 0).fill C'.1 0 (fun l => { toKeyPart := W.key l }) a
          let m := { learn fun s o => ((out.held s o).map (·.point)).getD 0 with toKeyPart := k.toKeyPart }
          (fun u => (some u, { s with desk := { W with handed := insert (a, b) W.handed }, done := insert (a, n) s.done })) <$>
            (hand ∅ ∅ m { ν with token := 0, seed := 0 } key.1.2 a (fun n => sampler (m.shares (ν.slot n) n a)) b x).via (Wire.Known.reading C Cs κ)
        else pure (none, { s with desk := W })
  | .late (.take j b w c τ), s => wired C C' Cs cap key (.take j b w c τ) s
  | .late x, s => if Frame.Late x then (fun r => (r.1, { s with desk := r.2.1, shifts := r.2.2.shifts })) <$>
      (Wire.Known.move C C'.1 Cs cap κ key x (s.desk, { shifts := s.shifts })).via fun | .inl z => hashed z | .inr z => look z
    else pure (F.refuse x, s)
  | x, s => Frame.turn Cs cap E key υ x s
/-- `playShown` on these moves. -/
def play (P : KeyShown → F.Player C C' Z β B (Bytes × Sig)) : Prog Q A Prop := aside (fun _ => unif Out) <| aside Table.law do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2); let υ ← sample (unif (F.Dg → F.Rounds))
  let ((msg, σ), s) ← (P w).serve (σ := F.Home) (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn sampler Cs cap κ E key υ x s) {}
  pure (s.clash ∨ (← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)

/-- One move of the player for `Engine/Joined`. It keeps the numbers of salts and the runs of helpers, and makes one move at most. -/
def shift : (x : Bytes ⊕ F.Turn C C' Z) → (p.Helper → ℕ) × (p.Helper → ℕ → Option (F.Dg × F.Order)) →
    F.Player C C' Z β B (Two (fun _ => Out) (Turn.Reply β B) x × (p.Helper → ℕ) × (p.Helper → ℕ → Option (F.Dg × F.Order))) :=
  let ask := call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') β B))
  fun
  | .inr (.draw a), t => (fun g : Option F.Dg => (g, if g.isSome then (update t.1 a (t.1 a + 1), t.2) else t)) <$> ask (.inr (.draw a))
  | .inr (.start a x), t => (fun b : Option (F.Dg × β) => (b, match b, x with
      | some b, .inl o => (t.1, update t.2 a (update (t.2 a) (t.1 a) (some (b.1, o)))) | _, _ => t)) <$> ask (.inr (.start a x))
  | .inr (.hand a n ν), t => if a ∈ C then pure (none, t) else (t.2 a n).elim (pure (none, t)) fun r =>
      (fun u : Option (Handed F.R) => (u.map (Wire.Known.handed C Cs κ a (F.number r.1) r.2.toOrder), t)) <$>
        ask (.inr (.hand a n (Wire.Known.naming Cs κ r.2.toOrder.signers ν)))
  | .inr (.late (.take j b w c τ)), t => (·, t) <$> ask (.inr (.late (.take j b w c τ)))
  | .inr (.late x), t => if Frame.Late x then (fun r => (r.1, t)) <$> (Wire.Known.shift C Cs κ (.inr x) fun _ => none).via fun
      | .inl z => ask (.inl z) | .inr y => ask (.inr (.late y)) else pure (F.refuse x, t)
  | x, t => (·, t) <$> ask x
def shifted {α : Type} (P : F.Player C C' Z β B α) : F.Player C C' Z β B α := Prod.fst <$> P.serve (shift Cs κ) (0, fun _ _ => none)

/-- **Known terms change nothing on the engine.** The chance of a win is that of the shifted player in the game of `JoinedOnEngine`, and no count of calls grows. So all bounds
on `onMessagesShown` hold for this game. -/
def ShiftsOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Helper) (C' : Sets p.Helper p.h) (Cs : Finset p.Holder) (X : F.Rules C C') (cap : ℕ)
  (sampler : Shares → PMF Pair) (κ : (z : Table F.R) → z.Val) (P : KeyShown → F.MailPlayer C C' (Bytes × Sig)),
  (real X.profile).Pr (play sampler Cs cap κ (F.mailPorts C C') P) = onMessagesShown sampler Cs cap X (fun w => shifted Cs κ (P w)) ∧
  ∀ w h g h' m u b, MailCalls (P w) h g h' m u b → MailCalls (shifted Cs κ (P w)) h g h' m u b

end OutsideTables.Run.Known
