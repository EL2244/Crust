import Nunatak.Engine.Keygen.Statement.Bind
import Nunatak.Engine.Keygen.Proof.Sound.Count
import Nunatak.Engine.Keygen.Proof.Sound.Frame
import Nunatak.Whole.Proof.Tools
/-! # A delivery reads one instance

In the real mode a delivery to an honest party reads that party's state and coins alone. So both hosts are programs over the
oracles in which a delivery is an input followed by the party's step. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind
open Classical Function Common Nunatak.Protocol Nunatak.Whole
variable {G : FieldQ} {κ : Kem} {Yb X α : Type} {RX : X → Type} {L : ℕ}
/-- A program over the oracles. -/
abbrev OProg (G : FieldQ) (κ : Kem) := Prog (Call G κ) Call.Reply
/-- The runs of the game. -/
abbrev Runs (G : FieldQ) (κ : Kem) (Yb : Type) (L : ℕ) := List (Run G κ (Yb × Wire.Link L))
variable (c : Party) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ)

/-- The answers to a party with the coins `cs`. -/
def ans (cs : Party → κ.Coins) : (x : PCall G κ) → OProg G κ x.Reply := honestAnswer F (fun _ => cs) 0
/-- The answers to one end of a link. -/
def lans (cs : Party → κ.Coins) (st : PState G κ) (i : Party) (rd : ℕ) (j w : Party) : (x : Wire.LCall G) → OProg G κ (x.Reply L)
  | .tag y => pure (Mac ((F (st.keys (third i j)) (.inr st.sid)).1.2.1 (Wire.place rd w)) y)
  | .pad x => pure ((F (st.keys (third i j)) (.inr x)).1.2.2 (Wire.place rd w))
  | .heads b => (Wire.headsFrom (st.keep rd j b) rd j).run.via (ans F cs)
/-- The input that bytes give. -/
def got (cs : Party → κ.Coins) (st : PState G κ) (i : Party) (xs : Party → Option Bytes) : OProg G κ (Option (Outbox G κ)) := do
  let take (j : Party) := (Wire.arrive (κ := κ) C nm st.roles st.sid (st.stage - 1) j i (xs j)).via
    (lans Mac F cs st i (st.stage - 1) j j)
  let a ← take c
  let b ← take (third i c)
  pure (a.bind fun a => b.map fun b => Wire.pairUp c i a b)
/-- The messages of a step as they travel. -/
def sends (cs : Party → κ.Coins) (st : PState G κ) (i : Party) (rd : ℕ) (out : Outbox G κ) : OProg G κ (Sent G κ) := do
  let put (j : Party) := (Wire.travel C nm st.sid (out j)).via (lans Mac F cs st i rd j i)
  let a ← put c
  let b ← put (third i c)
  pure (Wire.pairUp c i a b)
/-- The step on an input: what travels, and the messages with the new state. -/
def act (cs : Party → κ.Coins) (st : PState G κ) (i : Party) (ib : Option (Outbox G κ)) :
    OProg G κ (Option (Sent G κ) × Option (Outbox G κ × PState G κ)) := do
  let o ← ib.elim (pure none) fun ib => (st.step (fun _ => none) expandA ib).run.via (ans F cs)
  o.elim (pure (none, o)) fun x => (fun z => (some z, o)) <$> sends c C nm Mac F cs x.2 i st.stage x.1

variable [Fintype Yb] [Nonempty Yb]
theorem answer_real (r : Keygen.Run G κ (Yb × Wire.Link L)) (i : Party) :
    answer F c (.real : Mode G κ _ X RX) r i = fun x T => (·, T) <$> (ans F (r.coins i) x).via oracle := by
  funext x T
  cases x with
  | oracle x => simp only [answer, ans, honestAnswer, via_call]
  | derive p ss s => simp only [answer]; split_ifs <;> rfl
  | seed p k s => simp only [answer]; split_ifs <;> rfl
  | keypair j => rfl
  | encaps j ek => simp only [answer, Mode.real, ite_self]; rfl
  | decaps j ct => simp only [answer, Mode.real, ite_self]; rfl
theorem serve_answer (r : Keygen.Run G κ (Yb × Wire.Link L)) (i : Party) (p : Prog (PCall G κ) PCall.Reply α) (T) :
    p.serve (answer F c (.real : Mode G κ _ X RX) r i) T = (·, T) <$> (p.via (ans F (r.coins i))).via oracle := by
  rw [answer_real, serve_still, via_via]
theorem serve_link (r : Keygen.Run G κ (Yb × Wire.Link L)) (i : Party) (rd : ℕ) (j w : Party) (p : Wire.LProg G L α) (T) :
    p.serve (Wire.linkHost Mac F c (.real : Mode G κ _ X RX) .byRecord r i rd j w) T =
      (·, T) <$> (p.via (lans Mac F (r.coins i) (r.party i) i rd j w)).via oracle := by
  rw [via_via, ← serve_still]
  congr 1
  funext x T
  rcases x with y | y | b
  iterate 2 simp only [Wire.linkHost, ite_self, Wire.linkAt]; split <;> rfl
  exact serve_answer c F r i _ T
theorem take_eq (r : Keygen.Run G κ (Yb × Wire.Link L)) (i : Party) (ib : Option (Outbox G κ)) :
    take (X := X) (RX := RX) c C nm Mac F expandA r i ib = ((fun y => (y.1, r.after i (r.party i).stage y.2)) <$>
      act c C nm Mac F expandA (r.coins i) (r.party i) i ib).via oracle := by
  unfold take act
  rcases ib with _ | ib
  · rfl
  simp only [Option.elim, runStep, serve_answer, Functor.map_map, bind_map_left, map_bind, via_bind]
  congr 1
  funext o
  rcases o with _ | ⟨out, st⟩
  · rfl
  have mine : (r.after i (r.party i).stage (some (out, st))).party i = st := update_self ..
  have cs : (r.after i (r.party i).stage (some (out, st))).coins i = r.coins i := rfl
  simp only [Wire.send, serve_link, mine, cs, sends, bind_map_left, map_bind, via_bind, map_pure, via_pure, via_map]
theorem wire_eq (r : Keygen.Run G κ (Yb × Wire.Link L)) (i : Party) (bad honest xs) :
    Wire.deliver C nm Mac F c expandA (.real : Mode G κ _ X RX) .byRecord r i bad honest xs =
      ((fun y => (y.1, r.after i (r.party i).stage y.2)) <$>
        ((if (r.party i).stage ≤ 2 then pure (some (inboxOf c r i bad honest)) else got c C nm Mac F (r.coins i) (r.party i) i xs) >>=
          act c C nm Mac F expandA (r.coins i) (r.party i) i)).via oracle := by
  have e : Wire.deliver C nm Mac F c expandA (.real : Mode G κ _ X RX) .byRecord r i bad honest xs =
      Wire.receive C nm Mac F c .real .byRecord r i bad honest xs >>= fun y => (do
        let s := (r.party i).stage
        let (o, r) ← y.1.elim (pure (none, y.2)) (runStep F c expandA .real y.2 i fun _ => none)
        o.elim (pure (none, r.after i s o)) fun x =>
          (fun y => (some y.1, y.2)) <$> Wire.send C nm Mac F c .real .byRecord (r.after i s o) i s x.1) := rfl
  rw [e, map_bind, via_bind]
  simp only [← take_eq]
  unfold Wire.receive
  dsimp only
  split
  · rfl
  · simp only [serve_link, got, bind_map_left, via_bind, bind_assoc, via_pure, pure_bind]
    rfl

/-- The input of a delivery, and the step on it. -/
def moves (s : Runs G κ Yb L) (r : Run G κ (Yb × Wire.Link L)) (i : Party) (bad : Option (Msg G κ)) (peer : Option (Hello κ))
    (d : Str64) (src : Option ℕ) (xs : Party → Option Bytes) : OProg G κ (Option (Sent G κ) × Option (Outbox G κ × PState G κ)) :=
  (if (r.run.party i).stage = 1 ∨ (r.run.party i).stage = 2 then pure (given c s r i bad peer d src)
    else if (r.run.party i).stage ≤ 2 then pure (some (inboxOf c r.run i bad false))
    else got c C nm Mac F (r.run.coins i) (r.run.party i) i xs) >>= act c C nm Mac F expandA (r.run.coins i) (r.run.party i) i
/-- The draws of a run. -/
abbrev Draws (κ : Kem) := (Party → Str32) × (Party → Party → κ.Coins) × Str32
/-- The run on given draws. -/
def started {Y : Type} (ρ : Roles) (w : Draws κ) : Keygen.Run G κ Y :=
  ⟨ρ, w.2.1, fun i => .init i ρ (w.1 i), w.2.2, fun _ _ _ => none, (fun _ => none, fun _ _ => none)⟩
/-- The note of a new run. -/
def blank (ρ : Roles) : Note κ := 
  ⟨ρ, fun _ => none, fun _ => none, fun _ _ => default, fun _ => none, fun _ => none, fun _ => false⟩
/-- The reads of the byte game. -/
def shareOf (t : List (Keygen.Run G κ (Yb × Wire.Link L))) (k : ℕ) (i : Party) : Option Share :=
  if i = c then none else (t[k]?).bind fun r => (r.party i).kept
def batchOf (t : List (Keygen.Run G κ (Yb × Wire.Link L))) (k : ℕ) (i p : Party) (x : Str64) : Option Yb :=
  (t[k]?).bind fun r => if i = c ∨ p = i ∨ (r.party i).kept.isNone then none else some (F ((r.party i).keys p) (.inl x)).1.1
def linkAt (t : List (Keygen.Run G κ (Yb × Wire.Link L))) (k : ℕ) (i : Party) : Option (Str64 × Str32) :=
  (t[k]?).bind fun r => linkOf c r i
/-- The host of the byte game over the oracles, whose starts are `new`. -/
def wireOn (new : List (Keygen.Run G κ (Yb × Wire.Link L)) → OProg G κ (Draws κ)) : (x : Call G κ ⊕ Wire.Ask G κ Yb) →
    List (Keygen.Run G κ (Yb × Wire.Link L)) →
      OProg G κ (Two Call.Reply Wire.Ask.Reply x × List (Keygen.Run G κ (Yb × Wire.Link L)))
  | .inl x, t => (·, t) <$> call x
  | .inr (.start ρ), t => (fun w => ((), t ++ [started ρ w])) <$> new t
  | .inr (.deliver k i bad honest xs), t => match t[k]? with
    | none => pure (none, t)
    | some r => if i = c ∨ (r.party i).done then pure (none, t) else
      (fun y => (y.1, t.set k (r.after i (r.party i).stage y.2))) <$>
        ((if (r.party i).stage ≤ 2 then pure (some (inboxOf c r i bad honest)) else got c C nm Mac F (r.coins i) (r.party i) i xs) >>=
          act c C nm Mac F expandA (r.coins i) (r.party i) i)
  | .inr (.share k i), t => pure (shareOf c t k i, t)
  | .inr (.batch k i p x), t => pure (batchOf c F t k i p x, t)
  | .inr (.link k i), t => pure (linkAt c t k i, t)
/-- The host of the game over the oracles, whose starts are `new`. -/
def hostOn (new : Runs G κ Yb L → OProg G κ (Draws κ)) : (x : Call G κ ⊕ Ask G κ Yb) → Runs G κ Yb L →
    OProg G κ (Two Call.Reply Ask.Reply x × Runs G κ Yb L)
  | .inl x, s => (·, s) <$> call x
  | .inr (.start ρ), s => (fun w => ((), s ++ [⟨started ρ w, blank ρ⟩])) <$> new s
  | .inr (.deliver k i bad peer d src xs), s => match s[k]? with
    | none => pure (none, s)
    | some r => if i = c ∨ (r.run.party i).done then pure (none, s) else
      moves c C nm Mac F expandA s r i bad peer d src xs >>= fun y => (fun z => (z.1, s.set k z.2)) <$>
        mark c dg s r i bad peer d src y.1 (r.run.after i (r.run.party i).stage y.2)
  | .inr (.share k i), s => pure (shareOf c (s.map Run.run) k i, s)
  | .inr (.batch k i p x), s => pure (batchOf c F (s.map Run.run) k i p x, s)
  | .inr (.link k i), s => pure (linkAt c (s.map Run.run) k i, s)
  | .inr (.opens k i), s => match s[k]? with
    | none => pure (none, s)
    | some r => if i = c then pure (none, s) else pure (some (r.run.party i, r.run.coins i),
      s.set k { r with note := { r.note with opened := update r.note.opened i true } })
/-- The three draws of a run in order. -/
def draws {Q : Type} {R : Q → Type} : Prog Q R (Draws κ) := do
  pure (← sample (unif (Party → Str32)), ← sample (unif (Party → Party → κ.Coins)), ← sample (unif Str32))
theorem wire_host_eq (x : Call G κ ⊕ Wire.Ask G κ Yb) (t) :
    Wire.host C nm Mac F c expandA (fun _ => (.real : Mode G κ _ X RX)) (fun _ => .byRecord) x t =
      (wireOn c C nm Mac F expandA (fun _ => draws) x t).via oracle := by
  rcases x with x | ρ | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · simp only [Wire.host, Keygen.host, wireOn, via_map, via_call]
  · rfl
  · simp only [Wire.host, wireOn]
    rcases t[k]? with _ | r
    · rfl
    dsimp only
    split
    · rfl
    rw [wire_eq, via_map, via_map, Functor.map_map]
  · rfl
  · simp only [Wire.host, Keygen.host, wireOn, batchOf]
    rcases e : t[k]? with _ | r
    · rfl
    dsimp only [Option.bind_some]
    split_ifs
    · rfl
    · simp only [valsRec, Mode.real, pure_bind, map_pure, via_pure]
      obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 e
      rw [List.set_getElem_self]; rfl
    · rfl
  · rfl
theorem host_eq (x : Call G κ ⊕ Ask G κ Yb) (s) :
    host (X := X) (RX := RX) c C nm Mac F expandA dg x s = (hostOn c C nm Mac F expandA dg (fun _ => draws) x s).via oracle := by
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
  · simp only [host, hostOn, via_map, via_call]
  · rfl
  · simp only [host, hostOn]
    rcases s[k]? with _ | r
    · rfl
    dsimp only
    split
    · rfl
    simp only [deliver, moves]
    split
    · simp only [take_eq, pure_bind, via_map, bind_map_left, map_bind, via_bind]
    · simp only [wire_eq, via_map, bind_map_left, map_bind, via_bind, bind_assoc]
  iterate 3 simp only [host, read, wire_host_eq]; rfl
  simp only [host, hostOn]
  rcases s[k]? with _ | r
  · rfl
  dsimp only
  split <;> rfl
theorem via_oracle (p : OProg G κ α) {k : (x : Call G κ ⊕ Empty) → OProg G κ (Two Call.Reply (fun e : Empty => e.elim) x)}
    (hk : ∀ x, k (.inl x) = call x) : (p.via (oracle (X := Empty) (RX := fun e => e.elim))).via k = p := by
  rw [via_via]
  exact (congrArg (p.via ·) (funext fun x => (via_call k (.inl x)).trans (hk x))).trans (via_self p)
theorem chance_eq (E : α → List (Note κ) → Prop) (B : Adversary G κ Yb α) : chance c C nm Mac F expandA dg E B =
    (Env.random Call.law).Pr ((fun y => E y.1 (y.2.map Run.note)) <$>
      B.serve (hostOn c C nm Mac F expandA dg fun _ => draws) []) := by
  unfold chance play
  rw [via_map, via_serve]
  congr 3
  funext x s
  rw [host_eq]
  exact via_oracle _ fun _ => rfl
theorem wire_realPr_eq (A : Wire.Adversary G κ Yb) : Wire.realPr C nm Mac F c expandA A =
    (Env.random Call.law).Pr (Prod.fst <$> A.serve (wireOn c C nm Mac F expandA fun _ => draws) []) := by
  unfold Wire.realPr Wire.chance Wire.play
  rw [via_map, via_serve]
  congr 3
  funext x s
  rw [wire_host_eq]
  exact via_oracle _ fun _ => rfl
end Nunatak.Engine.Keygen.Bind
