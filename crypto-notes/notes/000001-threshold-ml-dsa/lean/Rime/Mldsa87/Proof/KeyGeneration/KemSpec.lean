import Rime.Mldsa87.Proof.KeyGeneration.Plan
/-! # Key generation at ML-DSA-87: the distinguisher for ML-KEM-1024

The layer toKem runs the box of secrets at level 3. It takes the encapsulation keys of runs, the ciphertexts and
shared keys between honest parties of the target runs, and each decapsulation from a game below on many keys (pairing
of Rime.Proof.Tools.BoxSpec). Real shared keys give level 3 and uniform ones level 4. The layer toPair of that module
narrows the game to one challenge. It draws one seed for each of the qRun runs in its first step. -/
noncomputable section
namespace Rime.Mldsa87.Keygen
open Classical Function Shared.Games Common
variable {G : Setting} {T : Signer G} {α : Type}
/-- The uses of the ML-KEM key of run m: its encapsulation key, a decapsulation, and the encapsulation from a to j. -/
inductive KemAsk (G : Setting) | key (m : ℕ) | dec (m : ℕ) (ct : G.W.kem.CT) | enc (m : ℕ) (a j : Party G)
abbrev KemAsk.Reply : KemAsk G → Type | key _ => Option G.W.kem.EK | dec .. => Option Key | enc .. => Option (G.W.kem.CT × Key)
/-- A program on the uses of ML-KEM keys, the oracles and the private tables. -/
abbrev KemLow (T : Signer G) := Prog (KemAsk G ⊕ Ora T ⊕ Cell G) (Two KemAsk.Reply (Below T))
/-- A program on the oracles and the private tables, as private work of a layer. -/
def kemSide {Q : Type} {R : Q → Type} (p : Low T α) : Prog (Q ⊕ Ora T ⊕ Cell G) (Two R (Below T)) α := p.via fun z => call (Sum.inr z)
variable (C' : PieceSet G) (ld : Party G) (s : Box' T)
/-- The number of the target run of a, if a is honest and the run exists. -/
def starAt (a : Party G) : Option ℕ := if Honest a then (s.star.map (· a)).filter fun m => (s.made m).isSome else none
/-- The call send at level 3, after the ciphertext and its shared key are given. -/
def sendRest (m : ℕ) (a j : Party G) (V : Dig) (rest : List Key) (c : G.W.kem.CT × Key) : Act T ((Parcel G × Dig) × Box' T) := do
  let s := { s with sent := update s.sent a (update (s.sent a) j (some (c.1, c.2, V))) }
  let p ← pairOf 3 s a j V (number a)
  let y ← if a = ld ∧ C' ∈ sent ld j then rest.set (slot C' ld j) <$> dealOf 3 s m (.seed C') else pure rest
  let x := hide y (← up (base (.h (.pad p)))); pure (((c.1, x), ← up (base (.h (.tag p x)))), s)
/-- The calls of the box at level 3, with each use of the ML-KEM key of a run asked of the game below. The call take asks
for no decapsulation of a ciphertext that an honest party sent to j. -/
def kemAct : (x : Op T) → OptionT (KemLow T) (x.Value × Box' T)
  | .ek m V => if s.kem m = none ∧ (s.made m).isSome then
      (·, { s with kem := update s.kem m (some V) }) <$> OptionT.mk (call (Sum.inl (KemAsk.key m))) else failure
  | .dec m ct => if (∀ ms ∈ s.star, ∀ a, Honest a → ms a ≠ m) ∧ (s.kem m).isSome then
      (·, { s with past := m :: s.past }) <$> OptionT.mk (call (Sum.inl (KemAsk.dec m ct))) else failure
  | .send a j V rest => match starAt s a, starAt s j with
    | some m, some n => if (s.kem n).isSome ∧ a < j ∧ s.sent a j = none ∧ j ∉ s.taken ∧ rest.length = (sent a j).length then
        OptionT.mk (call (Sum.inl (KemAsk.enc n a j))) >>= fun c => OptionT.mk (kemSide (sendRest C' ld s m a j V rest c).run)
      else failure
    | _, _ => failure
  | .take j i V ct => match starAt s j with
    | some n => if (s.kem n).isSome ∧ ¬ Honest i then (·, { s with taken := j :: s.taken }) <$>
        match (parties G).find? fun a => Honest a ∧ (s.sent a j).map (·.1) = some ct with
        | some a => OptionT.mk (kemSide (pairOf 3 s a j V (number i)).run)
        | none => OptionT.mk (call (Sum.inl (KemAsk.dec n ct))) >>= fun k =>
            OptionT.lift (kemSide (base (.h (.pair k V (number i) (number j) ct))))
      else failure
    | none => failure
  | x => OptionT.mk (kemSide (act C' ld 3 s x).run)
/-- The same rule as refuse, for these calls. -/
def kemRefuse (x : Op T) : KemLow T (Option x.Value × Box' T) := if s.lost ∨ s.won then pure (none, s) else
  (fun r => (r.map (·.1), (r.map (·.2)).getD { s with lost := true })) <$> (kemAct C' ld s x).run
/-- The four calls that use an ML-KEM key go by kemRefuse, and the others as at level 3. -/
def kemAnswer : (x : Op T) → Box' T → KemLow T (x.Reply × Box' T)
  | .ek m V, s => kemRefuse C' ld s (.ek m V) | .dec m ct, s => kemRefuse C' ld s (.dec m ct)
  | .send a j V y, s => kemRefuse C' ld s (.send a j V y) | .take j i V ct, s => kemRefuse C' ld s (.take j i V ct)
  | x, s => kemSide (answer C' ld 3 x s)
/-- The uses of the keys of runs with a number below qRun go to the game below. No run has another number. -/
def toPairing : (y : KemAsk G ⊕ Ora T ⊕ Cell G) → Prog (Pairing G.W.kem (Fin G.W.qRun) ⊕ Ora T ⊕ Cell G)
    (Two (Pairing.Reply G.W.kem) (Below T)) (Two KemAsk.Reply (Below T) y)
  | .inl (.key m) => if h : m < G.W.qRun then some <$> call (Sum.inl (Pairing.key ⟨m, h⟩))
      else (fun d => some (G.W.kem.gen d).1) <$> kemSide (cell (.kem m))
  | .inl (.dec m ct) => if h : m < G.W.qRun then call (Sum.inl (Pairing.dec ⟨m, h⟩ ct))
      else (fun d => some (G.W.kem.dec (G.W.kem.gen d).2 ct)) <$> kemSide (cell (.kem m))
  | .inl (.enc m ..) => if h : m < G.W.qRun then call (Sum.inl (Pairing.enc ⟨m, h⟩)) else pure none
  | .inr z => call (Sum.inr z)
/-- The first step of the box of secrets. -/
def boxFirst (T : Signer G) : Low T (Unit × Box' T) := do
  let x ← sample (unif (Key × Dig × Mat))
  pure ((), ⟨x.1, x.2.1, x.2.2, none, [], fun _ => none, [], none, [], none, fun _ => none, none, none, fun _ _ => none, [], [], [],
    none, none, none, none, none, fun _ => none, [], [], [], none, fun _ => T.empty, [], false, false⟩)
/-- The last step of the box of secrets, for the win c. -/
def boxLast (c : Win) (o : Option Dealt.Output) (s : Box' T) : Low T Bool := if s.won then pure true else if s.lost then pure false else
  match o, s.group with
  | some o, some g => verdict T c (fun y => base (.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
  | _, _ => pure false
/-- The distinguisher on many keys. It keeps all oracles as its own and returns the verdict of the box. -/
def toKem (T : Signer G) (c : Win) (C' : PieceSet G) (ld : Party G) : ToKem T where
  σ := Box' T
  Z := Ora T ⊕ Cell G
  V := Below T
  ν := laws Ora.law Cell.law
  first _ := kemSide (boxFirst T)
  host x s := (kemAnswer C' ld x s).via toPairing
  last o s := kemSide (boxLast c o s)
/-- The routine that answers an oracle call by f under upper and a solver's layer. Its values at messages are not read. -/
def callsBy {Q : Type} {R : Q → Type} (f : (z : Ora T) → Low T z.Ans) : (x : Call T) →
    Prog (Q ⊕ Empty ⊕ Ora T ⊕ Cell G) (Two R (Two Nothing (Below T))) x.Reply
  | .ora z => right (kemSide (f z)) | .name _ => pure () | .start _ | .step .. | .request .. | .away .. => pure none
  | .recover .. => pure (false, [])
/-- Under upper, the distinguisher answers an oracle call by one private call at the same point and reads no state for it.
Each step makes a bounded number of calls. -/
def KemShape : Prop := ∀ G (T : Signer G) c C' ld w r o', Fit T C' ld w → let L := (upper C' ld T r).comp (toKem T c C' ld)
  L.Reads Call.isOra o' (fun _ => ()) (fun _ => callsBy base) (fun _ => 1) ∧
  L.Steps Call.isOra (Sum.elim o' fun _ => true) (fun _ => True) (work G w * (work G w + 2))
end Rime.Mldsa87.Keygen
