import RimeCapped.Keygen.Proof.Plan
/-! # The layer to IND-CCA in key generation

The layer toKem runs the box of secrets at level 3. It takes the ML-KEM keys of runs, the ciphertexts between honest
parties of the attacked key generation with their keys, and each decapsulation from the game below. -/
noncomputable section
namespace RimeCapped.Keygen.Hops
open Classical Function Shared.Games Common
variable {G : Setting} {T : Signer G} {α : Type}
/-- The uses of the ML-KEM key of run m: its encapsulation key, a decapsulation, and the ciphertext from a to j under it. -/
inductive KemAsk (G : Setting) | key (m : ℕ) | dec (m : ℕ) (ct : G.W.kem.CT) | enc (m : ℕ) (a j : Party G)
/-- The replies to these uses. -/
abbrev KemAsk.Reply : KemAsk G → Type | key _ => Option G.W.kem.EK | dec .. => Option Key | enc .. => Option (G.W.kem.CT × Key)
/-- Code on these uses, the public oracles and the cells. -/
abbrev KemLow (T : Signer G) := Prog (KemAsk G ⊕ Ora T ⊕ Cell G) (Two KemAsk.Reply (Below T))
/-- Code on the oracles and the cells, beside a further kind of call. -/
def kemSide {Q : Type} {R : Q → Type} (p : Low T α) : Prog (Q ⊕ Ora T ⊕ Cell G) (Two R (Below T)) α := p.via fun z => call (Sum.inr z)
variable (C' : PieceSet G) (ld : Party G) (s : Box' T)
/-- The run of the honest party a in the attacked key generation, if it is named and made. -/
def starAt (a : Party G) : Option ℕ := if Honest a then (s.star.map (· a)).filter fun m => (s.made m).isSome else none
/-- The call send at level 3, given the ciphertext and its key. -/
def sendRest (a j : Party G) (V : Dig) (rest : List Key) (c : G.W.kem.CT × Key) : Act T ((Parcel G × Dig) × Box' T) := do
  let s := { s with sent := update s.sent a (update (s.sent a) j (some (c.1, c.2, V))) }
  let p ← pairOf 3 s a j V (number a)
  let x := hide rest (← up (base (.h (.pad p)))); pure (((c.1, x), ← up (base (.h (.tag p x)))), s)
/-- The calls ek, dec, send and take with the uses of ML-KEM keys sent below. Each other call is that of level 3. -/
def kemAct : (x : Op T) → OptionT (KemLow T) (x.Value × Box' T)
  | .ek m V => if s.kem m = none ∧ (s.made m).isSome then
      (·, { s with kem := update s.kem m (some V) }) <$> OptionT.mk (call (Sum.inl (KemAsk.key m))) else failure
  | .dec m ct => if (∀ ms ∈ s.star, ∀ a, Honest a → ms a ≠ m) ∧ (s.kem m).isSome then
      (·, { s with past := m :: s.past }) <$> OptionT.mk (call (Sum.inl (KemAsk.dec m ct))) else failure
  | .send a j V rest => match starAt s a, starAt s j with
    | some _, some n => if (s.kem n).isSome ∧ a < j ∧ s.sent a j = none ∧ j ∉ s.taken ∧ rest.length = (sent a j).length then
        OptionT.mk (call (Sum.inl (KemAsk.enc n a j))) >>= fun c => OptionT.mk (kemSide (sendRest s a j V rest c).run)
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
/-- It is refuse with kemAct in place of act. -/
def kemRefuse (x : Op T) : KemLow T (Option x.Value × Box' T) := if s.lost ∨ s.won then pure (none, s) else
  (fun r => (r.map (·.1), (r.map (·.2)).getD { s with lost := true })) <$> (kemAct C' ld s x).run
/-- The box's answer at level 3, with the calls ek, dec, send and take through kemRefuse. -/
def kemAnswer : (x : Op T) → Box' T → KemLow T (x.Reply × Box' T)
  | .ek m V, s => kemRefuse C' ld s (.ek m V) | .dec m ct, s => kemRefuse C' ld s (.dec m ct)
  | .send a j V y, s => kemRefuse C' ld s (.send a j V y) | .take j i V ct, s => kemRefuse C' ld s (.take j i V ct)
  | x, s => kemSide (answer C' ld 3 x s)
/-- Uses of the keys of runs numbered below qRun go to the game on ML-KEM keys. No run has another number. For such a
number the key is read from its cell, and an encapsulation is refused. -/
def toPairing : (y : KemAsk G ⊕ Ora T ⊕ Cell G) → Prog (Pairing G.W.kem (Fin G.W.qRun) ⊕ Ora T ⊕ Cell G)
    (Two (Pairing.Reply G.W.kem) (Below T)) (Two KemAsk.Reply (Below T) y)
  | .inl (.key m) => if h : m < G.W.qRun then some <$> call (Sum.inl (Pairing.key ⟨m, h⟩))
      else (fun d => some (G.W.kem.gen d).1) <$> kemSide (cell (.kem m))
  | .inl (.dec m ct) => if h : m < G.W.qRun then call (Sum.inl (Pairing.dec ⟨m, h⟩ ct))
      else (fun d => some (G.W.kem.dec (G.W.kem.gen d).2 ct)) <$> kemSide (cell (.kem m))
  | .inl (.enc m ..) => if h : m < G.W.qRun then call (Sum.inl (Pairing.enc ⟨m, h⟩)) else pure none
  | .inr z => call (Sum.inr z)
/-- The first step of the box: it draws the values ρ, sid and A that level 11 plants, and starts with empty records. -/
def boxFirst (T : Signer G) : Low T (Unit × Box' T) := do
  let x ← sample (unif (Key × Dig × Mat))
  pure ((), ⟨x.1, x.2.1, x.2.2, none, [], fun _ => none, [], none, [], none, fun _ => none, none, none, fun _ _ => none, [], [],
    none, none, none, none, none, fun _ => none, [], [], [], none, fun _ => T.empty, false, false⟩)
/-- The last step of the box: a win by an early guess or a repeated nonce, or the verdict on the forgery under the named
group if the game is not lost. -/
def boxLast (c : Win T) (o : Option Dealt.Output) (s : Box' T) : Low T Bool := if s.won then pure true else if s.lost then pure false else
  match o, s.group with
  | some o, some g => verdict T c (fun y => base (.f y)) g.pk s.records o.1 o.2.1 o.2.2
  | _, _ => pure false
/-- The layer from the box to the game on ML-KEM keys. It stands for level 3 if the keys of the ciphertexts are real and
for level 4 if they are random, and it outputs the box's verdict. -/
def toKem (T : Signer G) (c : Win T) (C' : PieceSet G) (ld : Party G) : ToKem T where
  σ := Box' T
  Z := Ora T ⊕ Cell G
  V := Below T
  ν := laws Ora.law Cell.law
  first _ := kemSide (boxFirst T)
  host x s := (kemAnswer C' ld x s).via toPairing
  last o s := kemSide (boxLast c o s)
/-- How a layer answers a call of an oracle, from public data alone. -/
def callsBy {Q : Type} {R : Q → Type} (f : (z : Ora T) → Low T z.Ans) : (x : Call T) →
    Prog (Q ⊕ Empty ⊕ Ora T ⊕ Cell G) (Two R (Two Nothing (Below T))) x.Reply
  | .ora z => right (kemSide (f z)) | .name _ => pure () | .start _ | .step .. | .request .. | .away .. => pure none
  | .recover .. => pure (false, [])
/-- The distinguisher for the key encapsulation answers a call of an oracle by one call, and makes at most work (work + 2) calls for each move. -/
def KemShape : Prop := ∀ G (T : Signer G) c C' ld w r o', Fit T C' ld w → let L := (upper C' ld T r).comp (toKem T c C' ld)
  L.Reads Call.isOra o' (fun _ => ()) (fun _ => callsBy base) (fun _ => 1) ∧
  L.Steps Call.isOra (Sum.elim o' fun _ => true) (fun _ => True) (work G w * (work G w + 2))
end RimeCapped.Keygen.Hops
