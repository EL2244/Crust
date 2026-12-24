import Nunatak.Engine.Keygen.Statement.Signed
import Nunatak.Engine.Keygen.Proof.Bind.Top
/-! # The honest parties as a step over the oracles and at most one signature -/
noncomputable section
namespace Nunatak.Engine.Keygen.Signed
open Classical Function Common Nunatak.Protocol Nunatak.Whole
open Bind (Sent helloOf OProg act got draws started blank digestOf noteAfter Checks Gives Acts Tidy More Draws)
variable {G : FieldQ} {κ : Kem} {Γ : Scheme} {Yb Y α β σ : Type} {L : ℕ}

section Shut
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}
theorem shut_pure (a : α) : (shut (pure a) : Prog Q R α) = pure a := rfl
theorem shut_map (f : α → β) (p : Prog Empty (fun _ => Unit) α) : (shut (f <$> p) : Prog Q R β) = f <$> shut p := via_map ..
theorem shut_via (p : Prog Empty (fun _ => Unit) α) (g : (x : Q) → Prog Q' R' (R x)) : (shut p : Prog Q R α).via g = shut p := by
  rw [shut, via_via]
  exact congrArg (p.via ·) (funext fun e => e.elim)
theorem shut_serve (p : Prog Empty (fun _ => Unit) α) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    (shut p : Prog Q R α).serve h s = (·, s) <$> shut p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x => exact x.elim
theorem shut_calls (p : Prog Empty (fun _ => Unit) α) (o : Q → Bool) : (shut p : Prog Q R α).Calls o 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x => exact x.elim
theorem plain_eq {p : Prog Empty (fun _ => Unit) Prop} (h : NoDraw p) : p = pure (Leaves id p) := by
  cases p with
  | ret a => rfl
  | draw l k => exact h.elim
  | ask x => exact x.elim
theorem shut_law (p : Prog Empty (fun _ => Unit) α) : ∃ l : PMF α, ∀ (β : Type) (f : α → Prog Q R β),
    (shut p >>= f).Same (sample l >>= f) := by
  induction p with
  | ret a => exact ⟨.pure a, fun _ f => (Prog.Same.sample_pure a f).symm⟩
  | draw l k ih =>
    choose m hm using ih
    exact ⟨l.bind m, fun _ f => (Prog.Same.right (sample l) fun b => hm b _ f).trans (Prog.Same.sample_bind l m f).symm⟩
  | ask x => exact x.elim
theorem shut_comm (p : Prog Empty (fun _ => Unit) α) (x : Prog Q R β) {γ : Type} (f : α → β → Prog Q R γ) :
    (shut p >>= fun a => x >>= f a).Same (x >>= fun b => shut p >>= fun a => f a b) := by
  obtain ⟨l, h⟩ := shut_law (Q := Q) (R := R) p
  exact (h _ _).trans ((Prog.Same.sample_comm l x f).trans (Prog.Same.right x fun b => (h _ _).symm))
end Shut

/-- The runs of the game. -/
abbrev Runs (G : FieldQ) (κ : Kem) (Γ : Scheme) (Yb : Type) (L : ℕ) := List (Run G κ Γ (Yb × Wire.Link L))
variable (c : Party) (code : Party → Said κ → Bytes) (pk : Party → Γ.PK)
/-- The signature verifies. -/
def Valid (k : Γ.PK) (m : Bytes) (x : Γ.Sig) : Prop := Leaves id (Γ.verify k m x)
/-- The check passes. -/
def Passes (own : Option Str64) (i : Party) (d : Str64) (msg : Option (Said κ × Γ.Sig)) : Prop :=
  ∃ m, msg = some m ∧ own = some d ∧ m.1.1 = d ∧ Valid (pk (third i c)) (code (third i c) m.1) m.2
variable {code} in
theorem check_eq (h : Plain Γ code) (own i d msg) : check c code pk own i d msg = pure (Passes c code pk own i d msg) := by
  rcases msg with _ | m
  · exact congrArg pure (propext ⟨False.elim, by rintro ⟨_, ⟨⟩, -⟩⟩)
  · rw [check, plain_eq (h.1 ..), map_pure]
    exact congrArg pure (propext ⟨fun a => ⟨m, rfl, a⟩, by rintro ⟨_, ⟨⟩, a⟩; exact a⟩)
/-- The party is in round 2, and its check passes. -/
def Ok (r : Run G κ Γ Y) (i : Party) (d : Str64) (msg : Option (Said κ × Γ.Sig)) : Prop :=
  (r.run.party i).stage = 2 ∧ Passes c code pk (r.note.digest i) i d msg
/-- The run that the note names. -/
def srcOf (s : List (Run G κ Γ Y)) (i : Party) (msg : Option (Said κ × Γ.Sig)) (ok : Prop) : Option ℕ :=
  if ok then msg.bind fun m => source c s (third i c) m.1 else none
/-- The run after a delivery. -/
def nextRun (s : List (Run G κ Γ Y)) (r : Run G κ Γ Y) (i : Party) (bad : Option (Msg G κ)) (peer : Option (Hello κ)) (ik : Γ.PK)
    (d : Str64) (msg : Option (Said κ × Γ.Sig)) (y : Option (Sent G κ) × Option (Outbox G κ × PState G κ)) (g : Option Str64) : Run G κ Γ Y :=
  let ok := Ok c code pk r i d msg
  let v := Bind.nextRun c (s.map Run.base) r.base i bad peer d (srcOf c s i msg ok) y.1 (r.run.after i (r.run.party i).stage y.2) g
  ⟨v.run, v.note, if ok ∧ srcOf c s i msg ok = none then update r.note.forged i msg else r.note.forged,
    if (r.run.party i).stage = 1 then update r.note.head i (some (false, update pk c ik)) else r.note.head, r.note.abroad⟩
/-- What the party signs after it. -/
def signs (round : ℕ) (v : Run G κ Γ Y) (i : Party) : Option (Party × Bytes) :=
  if round = 1 then (said c v.base i).map fun w => (i, code i w) else none
/-- A new run. -/
def fresh (ρ : Roles) (w : Draws κ) : Run G κ Γ Y := ⟨started ρ w, blank ρ, fun _ => none, fun _ => none, []⟩
/-- The run with party `i` marked as opened. -/
def openAt (r : Run G κ Γ Y) (i : Party) : Run G κ Γ Y := { r with note := { r.note with opened := update r.note.opened i true } }
/-- The run with one more input that was signed abroad. -/
def lend (r : Run G κ Γ Y) (x : Input κ Γ) (g : Str64) : Run G κ Γ Y := { r with note := { r.note with abroad := (x, g) :: r.note.abroad } }

variable [Fintype Yb] [Nonempty Yb] (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ Γ)
/-- The input of a delivery, and the step on it. -/
def moves (r : Run G κ Γ (Yb × Wire.Link L)) (i : Party) (bad : Option (Msg G κ)) (peer : Option (Hello κ))
    (msg : Option (Said κ × Γ.Sig)) (ok : Prop) (xs : Party → Option Bytes) :
    OProg G κ (Option (Sent G κ) × Option (Outbox G κ × PState G κ)) :=
  (if (r.run.party i).stage = 1 ∨ (r.run.party i).stage = 2 then pure (given c (r.run.party i).stage i bad peer msg ok)
    else if (r.run.party i).stage ≤ 2 then pure (some (inboxOf c r.run i bad false))
    else got c C nm Mac F (r.run.coins i) (r.run.party i) i xs) >>= act c C nm Mac F expandA (r.run.coins i) (r.run.party i) i
/-- An answer up to its signature: what is to be signed, the reply from the signature, and the next runs. -/
def pre : (x : Call G κ ⊕ Ask G κ Γ Yb) → Runs G κ Γ Yb L →
    OProg G κ (Option (Party × Bytes) × (Option Γ.Sig → Two Call.Reply Ask.Reply x) × Runs G κ Γ Yb L)
  | .inl x, s => (fun v => (none, fun _ => v, s)) <$> call x
  | .inr (.key i), s => pure (none, fun _ => if i = c then none else some (pk i), s)
  | .inr (.other i (.inl m)), s => pure (if i = c ∨ m ∈ Set.range (code i) then none else some (i, m), id, s)
  | .inr (.other i (.inr (k, x, cts))), s => match s[k]? with
    | none => pure (none, id, s)
    | some r => if i = c ∨ ¬ Foreign c pk x.1 then pure (none, id, s) else
      (fun g => (some (i, code i (g, cts)), id, s.set k (lend r x g))) <$> dg x.1 x.2.1 x.2.2
  | .inr (.start ρ), s => (fun w => (none, fun _ => (), s ++ [fresh ρ w])) <$> draws
  | .inr (.deliver k i bad peer ik d msg xs), s => match s[k]? with
    | none => pure (none, fun _ => none, s)
    | some r => if i = c ∨ (r.run.party i).done then pure (none, fun _ => none, s) else
      moves c C nm Mac F expandA r i bad peer msg (Ok c code pk r i d msg) xs >>= fun y =>
        (fun g => (signs c code (r.run.party i).stage (nextRun c code pk s r i bad peer ik d msg y g) i,
          fun x => y.1.map (·, g.map (·, x)), s.set k (nextRun c code pk s r i bad peer ik d msg y g))) <$>
          digestOf c (dg (false, update pk c ik)) i bad peer y.1 (r.run.party i).stage r.note.toNote
  | .inr (.share k i), s => pure (none, fun _ => Bind.shareOf c (s.map Run.run) k i, s)
  | .inr (.batch k i p x), s => pure (none, fun _ => Bind.batchOf c F (s.map Run.run) k i p x, s)
  | .inr (.link k i), s => pure (none, fun _ => Bind.linkAt c (s.map Run.run) k i, s)
  | .inr (.opens k i), s => match s[k]? with
    | none => pure (none, fun _ => none, s)
    | some r => if i = c then pure (none, fun _ => none, s) else
      pure (none, fun _ => some (r.run.party i, r.run.coins i), s.set k (openAt r i))
variable {code} in
theorem host_eq (h : Plain Γ code) (x s) : host c code C nm Mac F expandA dg pk x s =
    (pre c code pk C nm Mac F expandA dg x s).via oracle >>= fun y =>
      (fun x => (y.2.1 x, y.2.2)) <$> y.1.elim (pure none) outerCall := by
  have runs : (s.map Run.base).map Bind.Run.run = s.map Run.run := by rw [List.map_map]; rfl
  rcases x with x | i | ⟨i, m | ⟨k, x, cts⟩⟩ | ρ | ⟨k, i, bad, peer, ik, d, msg, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
  · simp only [host, pre, via_map, via_call, bind_map_left, Option.elim, map_pure, bind_pure_comp]
  · rfl
  · simp only [host, pre, via_pure, pure_bind]
    split <;> rfl
  · simp only [host, pre]
    rcases s[k]? with _ | r
    · rfl
    dsimp only
    split
    · rfl
    · rw [via_map, bind_map_left]; rfl
  · rfl
  · simp only [host, pre]
    rcases s[k]? with _ | r
    · rfl
    dsimp only
    split
    · rfl
    have ok : (if (r.run.party i).stage = 2 then shut (check c code pk (r.note.digest i) i d msg) else pure False : SProg G κ Γ Prop) =
        pure (Ok c code pk r i d msg) := by
      rw [check_eq c pk h, shut_pure, Ok]
      split
      · next e => simp only [e, true_and]
      · next e => simp only [e, false_and]
    have step : (if (r.run.party i).stage = 1 ∨ (r.run.party i).stage = 2 then
          Bind.take c C nm Mac F expandA r.run i (given c (r.run.party i).stage i bad peer msg (Ok c code pk r i d msg))
        else Wire.deliver C nm Mac F c expandA .real .byRecord r.run i bad false xs : SProg G κ Γ _) =
        ((fun y => (y.1, r.run.after i (r.run.party i).stage y.2)) <$>
          moves c C nm Mac F expandA r i bad peer msg (Ok c code pk r i d msg) xs).via oracle := by
      unfold moves
      split
      · rw [Bind.take_eq, pure_bind]
      · rw [Bind.wire_eq]
    have e : deliver c code C nm Mac F expandA dg pk s r i bad peer ik d msg xs =
        (if (r.run.party i).stage = 2 then shut (check c code pk (r.note.digest i) i d msg) else pure False) >>= fun ok =>
        (if (r.run.party i).stage = 1 ∨ (r.run.party i).stage = 2 then
          Bind.take c C nm Mac F expandA r.run i (given c (r.run.party i).stage i bad peer msg ok)
        else Wire.deliver C nm Mac F c expandA .real .byRecord r.run i bad false xs) >>= fun z =>
        (Bind.mark c (dg (false, update pk c ik)) (s.map Run.base) r.base i bad peer d (srcOf c s i msg ok) z.1 z.2).via oracle >>= fun v =>
        (if (r.run.party i).stage = 1 then (said c v.2 i).elim (pure none) fun w => outerCall (i, code i w) else pure none) >>= fun x =>
        pure (v.1.map fun y => (y.1, y.2.map (·, x)), ⟨v.2.run, v.2.note,
          if ok ∧ srcOf c s i msg ok = none then update r.note.forged i msg else r.note.forged,
          if (r.run.party i).stage = 1 then update r.note.head i (some (false, update pk c ik)) else r.note.head, r.note.abroad⟩) := by
      unfold deliver
      dsimp only
      split <;> (congr 1; funext ok; split <;> (congr 1; funext z; congr 1; funext v; split <;> rfl))
    rw [e, ok, pure_bind, step]
    simp only [Bind.mark_eq, via_map, via_bind, bind_map_left, map_bind, bind_assoc, map_pure, Option.map_map]
    congr 1
    funext y
    congr 1
    funext g
    unfold signs nextRun
    dsimp only
    split
    · have aux (w : Option (Said κ)) : (w.elim (pure none) fun w => outerCall (i, code i w) : SProg G κ Γ _) =
          (w.map fun w => (i, code i w)).elim (pure none) outerCall := by cases w <;> rfl
      rw [aux, ← bind_pure_comp]
      rfl
    · rfl
  iterate 3 simp only [host, read, Bind.read, Bind.wire_host_eq, runs]; rfl
  simp only [host, pre]
  rcases s[k]? with _ | r
  · rfl
  dsimp only
  split <;> rfl
/-- The honest parties over the oracles, with the signer `sg`. -/
def hostBy (sg : Party × Bytes → OProg G κ (Option Γ.Sig)) (x : Call G κ ⊕ Ask G κ Γ Yb) (s : Runs G κ Γ Yb L) :
    OProg G κ (Two Call.Reply Ask.Reply x × Runs G κ Γ Yb L) :=
  pre c code pk C nm Mac F expandA dg x s >>= fun y => (fun x => (y.2.1 x, y.2.2)) <$> y.1.elim (pure none) sg
/-- The honest parties with the keys `ks`. -/
abbrev keyed (ks : Party → Γ.PK × Γ.SK) := hostBy c code (fun i => (ks i).1) C nm Mac F expandA dg fun m => shut (Γ.sign (ks m.1).2 m.2)
variable {code} in
theorem play_eq (h : Plain Γ code) (B : Adversary G κ Γ Yb α) : play c code C nm Mac F expandA dg B =
    keys c >>= fun ks => B.serve (keyed c code C nm Mac F expandA dg ks) [] := by
  unfold play
  congr 1
  funext ks
  rw [via_serve]
  congr 1
  funext x s
  rw [host_eq c _ C nm Mac F expandA dg h, via_bind, via_via]
  unfold keyed hostBy
  congr 1
  · exact (congrArg (Prog.via · _) (funext fun x => via_call ..)).trans (via_self _)
  · funext y
    rw [via_map]
    rcases y with ⟨_ | ⟨i, m⟩, y⟩
    · rfl
    · exact congrArg _ (via_call ..)
end Nunatak.Engine.Keygen.Signed
