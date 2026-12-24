import Seed.Statement.SessionKem
import Seed.Statement.Sig
/-! # The seed's session with real signatures, a real KEM and real digests

The game of Seed.Statement.SessionKem, but each post carries a signature, and a post counts if its signature verifies.
A process signs under its session key (ML-DSA-87 in the protocol), and joins and roots under its party's long-term key
(ML-DSA-65). A signature names sender, context and body, and Seed.Statement.SessionHashed signs its digest. The
adversary gives the coins of each signature, and has long-term keys sign other messages O too, such as votes. The call
vouch tells if a signature on such a message is forged. Each holder has a scheme of its own, so a key may carry a label.
An instance models the protocol if all schemes of session keys, the adversary's too, verify alike.
Verification keys are shown to all, and a key's seed once its holder is exposed or corrupt. A key that a process holds
is named by that process and any other key by itself, so each key has one name, and a join that names it otherwise is
dropped. Long-term keys are made honestly, also those of parties corrupt from the start. The chain and the expansion
of one seed into a process's coins stay ideal, and adversaries are classical.

A written-out simulator turns each adversary into one of the game with ideal signatures, and each event keeps its chance
up to the term Forge: for each key the advantage of a written-out reduction against EUF-CMA security, and the chance
that two processes hold one key. So the EUF-CMA term is summed over all processes and parties, and twice that for
secrecy. No claim asks that honest signatures verify, since progress is not claimed. The reduction draws its tables
whole, and Seed.Statement.LazySession shows that their answers read few cells, but simulator and reduction make the
keys of all processes first. At N = 128, 2^64 calls, 2^43 rounds and 2^39 processes that do not restart, secrecy sums
2^48 IND-CCA terms, 2^40 EUF-CMA terms for session keys and two for each party, beside failures at 2^-126.7, guesses
near 2^-141 and, if two seeds give one key with chance 2^-256, collisions of keys near 2^-177. -/
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] (w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k) (Dg : Type)
  {Ss SK O Rn Sg : Type}

/-- A post as it is signed: sender, context and body, with the key itself in a join. -/
abbrev Signable := F × Ctx (S := S) (τ w Dg) × (EK × VK ⊕ Body p (τ w Dg))
variable (O) in
/-- What is signed: a post, or a message outside the session. -/
abbrev Msg := Signable w Dg ⊕ O
variable (O Rn Sg) in
inductive SCall
  | kem (x : KCall w Dg) | round (π : Pr) (x : Inbox p (τ w Dg)) (s : F → Sg) (coins : Rn)
  | fix (t : Tab w Dg) (s : F → Sg) | verifyKey (a : Pr ⊕ P) | signSeed (a : Pr ⊕ P) | sign (a : P) (o : O) (coins : Rn)
  | vouch (a : P) (o : O) (s : Sg)
variable {w Dg} (Y Ss) in
abbrev SCall.Reply : SCall w Dg O Rn Sg → Type
  | .kem x => Option (x.Reply Y) | .round .. => Option (Post p (τ w Dg)) × Option Sg | .fix .. => Unit
  | .verifyKey _ => VK | .signSeed _ => Option Ss | .sign .. => Option Sg | .vouch .. => Bool
/-- What a process checks signatures against: whether it reads joins, its context and its join list. -/
abbrev View := Bool × Ctx (S := S) (τ w Dg) × Joins (F := F) w.τ

/-! ## Signatures. sig (some a) is the scheme of the holder a, and sig none checks the adversary's session keys. -/
variable {w Dg} (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg) (vk : Pr ⊕ P → VK)
def msg (j : F) (c : Ctx (S := S) (τ w Dg)) (b : Body p (τ w Dg)) : Msg w Dg O := .inl (j, c, match b with
  | .join ek v => .inl (ek, v.elim (fun π => vk (.inl π)) id) | b => .inr b)
/-- A join does not name a process's key by its value. -/
def OneName (b : Body p (τ w Dg)) : Prop := ∀ ek v π, b = .join ek (.inr v) → vk (.inl π) ≠ v
/-- The key under which j's post is checked: a holder's or the adversary's. -/
def signer (v : View w Dg) (s : S) (j : F) : Option ((Pr ⊕ P) ⊕ VK) :=
  if v.1 then (if j ∈ p.committee s then some (.inl (.inr (p.party s j))) else none)
  else (v.2.2 j).map fun x => x.2.map .inl id
def Verifies (a : (Pr ⊕ P) ⊕ VK) (m : Msg w Dg O) (s : Sg) : Prop :=
  a.elim (fun a => (sig (some a)).verify (vk a) m s) fun v => (sig none).verify v m s
/-- The posts whose signatures verify. -/
def verified (v : View w Dg) (s : S) (x : Inbox p (τ w Dg)) (sg : F → Sg) : Inbox p (τ w Dg) := fun j =>
  (x j).filter fun y => OneName vk y.1 ∧ ∃ a ∈ signer v s j, Verifies sig vk a (msg vk j v.2.1 y.1) (sg j)
/-- T parties signed the root δ of the table t. -/
def Certified (t : Tab w Dg) (δ : Dg) (sg : F → Sg) : Prop := p.T t.s ≤
  #{j ∈ p.committee t.s | Verifies sig vk (.inl (.inr (p.party t.s j))) (msg vk j (.sid t.s) (.show δ)) (sg j)}
/-- The holder of the key that signs the post y of π, and the message. -/
def toSign (π : Pr) (y : Post p (τ w Dg)) : (Pr ⊕ P) × Msg w Dg O :=
  (if y.1 matches .sid _ then .inr (p.party (w.attempt π) (w.point π)) else .inl π, msg vk (w.point π) y.1 y.2.1)
def signWith (sd : Pr ⊕ P → Ss) (r : (Pr ⊕ P) × Msg w Dg O) (coins : Rn) : Sg :=
  (sig (some r.1)).sign ((sig (some r.1)).keygen (sd r.1)).2 r.2 coins
def keysOf (sd : Pr ⊕ P → Ss) (a : Pr ⊕ P) : VK := ((sig (some a)).keygen (sd a)).1
def joinList (s : S) (x : Inbox p (τ w Dg)) : Joins (F := F) w.τ := fun j => match x j with
  | some (.join ek v, _) => if j ∈ p.committee s then some (ek, v) else none | _ => none

/-! ## The game, over the frame w' with drawn secrets -/
variable [Fintype Pr] (w' : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k) (real : Bool) (z : Draws w Dg Y)
  (σ : State w' Dg)
def viewOf (π : Pr) : View w Dg := ((σ.mem π).last = some .join,
  context (plan (w := w') (z.to w')) (env (w := w') (z.to w') π (σ.mem π).joins) (σ.mem π), (σ.mem π).joins)
/-- One round, on the posts that verify. -/
def sOut (π : Pr) (x : Inbox p (τ w Dg)) (sg : F → Sg) : Out p (τ w Dg) :=
  let x : Inbox p (τ w Dg) := fun j => (verified sig vk (viewOf w' z σ π) (w'.attempt π) x sg j).filter fun y =>
    Parses (w := w') (z.to w') (w'.attempt π) y.1
  let J := if (σ.mem π).last = some .join then joinList (w'.attempt π) x else (σ.mem π).joins
  if p.party (w'.attempt π) (w'.point π) ∉ σ.book.corrupt ∧ (π ∉ σ.book.wiped ∨ (σ.mem π).last = some .gather) then
    round (plan (w := w') (z.to w')) (env (w := w') (z.to w') π J) (σ.mem π) x else none
/-- Rounds and roots come with signatures alone. -/
def KCall.Bare : KCall w Dg → Prop | .game (.round ..) | .game (.fix _) => True | _ => False
def sStep : SCall w Dg O Rn Sg → State w' Dg
  | .kem (.game x) => if KCall.Bare (.game x) then σ else step (z.to w') σ Safe (x.to w')
  | .round π x sg _ => match sOut sig vk w' z σ π x sg with
    | some (m, y) => { σ with
        mem := Function.update σ.mem π m, log := (π, y.1, y.2.1) :: σ.log
        named := if m.last = some .join then σ.named else name (z.to w') σ (w'.attempt π, m.joins)
        record := fun r => if m.passed ∧ r = (w'.attempt π, m.joins) ∧ σ.record r = none then
          some (m.counted, m.files) else σ.record r }
    | none => σ
  | .fix t sg => if Certified sig vk t (z.hash (.root t)) sg then { σ with fixed :=
      (t, #{j ∈ p.committee t.s | p.party t.s j ∈ σ.book.corrupt} ≤ p.f t.s) :: σ.fixed } else σ
  | _ => σ
/-- The signature that a call asks for. -/
def asked : SCall w Dg O Rn Sg → Option (((Pr ⊕ P) × Msg w Dg O) × Rn)
  | .round π x sg c => (sOut sig vk w' z σ π x sg).map fun o => (toSign vk π o.2, c)
  | .sign a o c => some ((.inr a, .inr o), c)
  | _ => none
/-- The outside messages that the calls had signed. -/
def said : List (SCall w Dg O Rn Sg) → List (P × O) := List.filterMap fun | .sign a o _ => some (a, o) | _ => none
/-- The answer, with the seeds sd, the outside messages signed so far and the signature s. -/
def sReply (sd : Pr ⊕ P → Ss) (told : List (P × O)) (s : Option Sg) : (x : SCall w Dg O Rn Sg) → x.Reply Y Ss
  | .kem x => if x.Bare then none else some (answerAt w' real z σ x)
  | .round π x sg _ => ((sOut sig vk w' z σ π x sg).map (·.2), s)
  | .fix .. => ()
  | .verifyKey a => vk a
  | .signSeed a => if Read w' σ.book a then some (sd a) else none
  | .sign .. => s
  | .vouch a o s => decide (Verifies sig vk (.inl (.inr a)) (.inr o) s ∧ (a, o) ∉ told ∧ a ∉ σ.book.corrupt)
/-- The signatures under holders' keys that a call hands in. -/
def offered : SCall w Dg O Rn Sg → List ((Pr ⊕ P) × Msg w Dg O × Sg)
  | .round π x sg _ => let v := viewOf w' z σ π
    (p.committee (w.attempt π)).toList.filterMap fun j => (x j).bind fun y =>
      ((signer v (w.attempt π) j).bind Sum.getLeft?).map (·, msg vk j v.2.1 y.1, sg j)
  | .fix t sg => (p.committee t.s).toList.map fun j =>
      (.inr (p.party t.s j), msg vk j (.sid t.s) (.show (z.hash (.root t))), sg j)
  | .vouch a o s => [(.inr a, .inr o, s)]
  | _ => []

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd] [Fintype Cn]
  [Nonempty Cn] [Fintype Ss] [Nonempty Ss] (kem : Kem Sd Cn EK DK Ct K)
abbrev SDraws (w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k) (Dg Y Ss : Type) :=
  (Secrets w × Draws w Dg Y) × (Pr ⊕ P → Ss)
instance : Fintype (SDraws w Dg Y Ss) := .ofFinite _
abbrev SAdversary (w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k) (Dg Y Ss O Rn Sg α : Type) :=
  Prog (SCall w Dg O Rn Sg) (SCall.Reply Y Ss) α
def sPlay (𝒜 : SAdversary w Dg Y Ss O Rn Sg α)
    (E : α → (w' : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k) → Draws w' Dg Y → State w' Dg → Prop) : ℝ :=
  chance (fun (y : SDraws w Dg Y Ss) x xs =>
      let w' := withSecrets w y.1.1 (onSeeds kem); let vk := keysOf sig y.2
      let σ : State w' Dg := xs.foldr (fun x σ => sStep sig vk w' y.1.2 σ x) {}
      (sReply sig vk w' real y.1.2 σ y.2 (said xs)
        ((asked sig vk w' y.1.2 σ x).map fun r => signWith sig y.2 r.1 r.2) x, x :: xs))
    [] 𝒜 fun a y xs => E a _ (y.1.2.to _)
      (xs.foldr (fun x σ => sStep sig (keysOf sig y.2) (withSecrets w y.1.1 (onSeeds kem)) y.1.2 σ x) {})

/-! ## The simulator and the reduction -/
def askKem (x : KCall w Dg) : Prog (KCall w Dg) (KCall.Reply Y) (x.Reply Y) := call x
/-- The simulator passes on the posts and roots that verify, and signs the posts that come back. It reads each process's
view v from its posts, and calls no signature forged. -/
def strip (sd : Pr ⊕ P → Ss) : (x : SCall w Dg O Rn Sg) → (Pr → View w Dg) →
    Prog (KCall w Dg) (KCall.Reply Y) (x.Reply Y Ss × (Pr → View w Dg))
  | .kem y, v => if y.Bare then pure (none, v) else (fun a => (some a, v)) <$> askKem y
  | .round π y sg c, v =>
    let y := verified sig (keysOf sig sd) (v π) (w.attempt π) y sg
    (fun o : Option (Post p (τ w Dg)) => ((o, o.map fun a => signWith sig sd (toSign (keysOf sig sd) π a) c),
      (o.map fun a => Function.update v π (a.2.1 matches .join .., a.1,
        if a.2.1 matches .deal _ then joinList (w.attempt π) y else (v π).2.2)).getD v)) <$> askKem (.game (.round π y))
  | .fix t sg, v => do
    let δ : Dg ← askKem (.game (.hash (.root t)))
    if Certified sig (keysOf sig sd) t δ sg then (fun _ => ((), v)) <$> askKem (.game (.fix t)) else pure ((), v)
  | .verifyKey a, v => pure (keysOf sig sd a, v)
  | .signSeed a, v => (fun o : Option Sd => (o.map fun _ => sd a, v)) <$> askKem (.keySeed a)
  | .sign a m c, v => pure (some (signWith sig sd (.inr a, .inr m) c), v)
  | .vouch .., v => pure (false, v)
/-- The simulator draws all signing keys. -/
def unsign (𝒜 : SAdversary w Dg Y Ss O Rn Sg α) : Prog (KCall w Dg) (KCall.Reply Y) α := do
  let sd ← sample (unif (Pr ⊕ P → Ss))
  let o ← 𝒜.serve (strip sig sd) fun π => (false, .sid (w.attempt π), fun _ => none)
  pure o.1
/-- The game's state with the outside messages signed, the messages sent to the signer, and the forgery once it is
found. -/
abbrev Forging (w' : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k) (Dg O M Sg : Type) :=
  (State w' Dg × List (P × O)) × List M × Option (M × Sg)
/-- One answer of the reduction for the holder a, on the draws y and with the challenge's key as a's. It notes the first
signature under this key on a message that it did not send to the signer, and then asks the signer no more. -/
def forger (a : Pr ⊕ P) (y : SDraws w Dg Y Ss) (key : VK) (x : SCall w Dg O Rn Sg)
    (st : Forging (withSecrets w y.1.1 (onSeeds kem)) Dg O (Msg w Dg O) Sg) :
    Prog (Option (Msg w Dg O × Rn)) (Sig.Reply VK Sg)
      (x.Reply Y Ss × Forging (withSecrets w y.1.1 (onSeeds kem)) Dg O (Msg w Dg O) Sg) :=
  let w' := withSecrets w y.1.1 (onSeeds kem); let vk := Function.update (keysOf sig y.2) a key
  let found := st.2.2 <|> ((offered vk w' y.1.2 st.1.1 x).find? fun o =>
    o.1 = a ∧ (sig (some a)).verify key o.2.1 o.2.2 ∧ o.2.1 ∉ st.2.1).map (·.2)
  let answer (s : Option Sg) := sReply sig vk w' real y.1.2 st.1.1 y.2 st.1.2 s x
  let σ' := (sStep sig vk w' y.1.2 st.1.1 x, said [x] ++ st.1.2)
  match asked sig vk w' y.1.2 st.1.1 x with
  | none => pure (answer none, σ', st.2.1, found)
  | some r => if r.1.1 ≠ a then pure (answer (some (signWith sig y.2 r.1 r.2)), σ', st.2.1, found)
    else if found.isSome then pure (answer none, σ', st.2.1, found)
    else (fun s : Sg => (answer (some s), σ', r.1.2 :: st.2.1, found)) <$>
      call (R := Sig.Reply VK Sg) (some (r.1.2, r.2))
def forgeOn (a : Pr ⊕ P) (𝒜 : SAdversary w Dg Y Ss O Rn Sg α) (key : VK) :
    Prog (Option (Msg w Dg O × Rn)) (Sig.Reply VK Sg) (Option (Msg w Dg O × Sg)) := do
  let y ← sample (unif (SDraws w Dg Y Ss))
  let o ← 𝒜.serve (forger sig real kem a y key) (({}, []), [], none)
  pure o.2.2.2
def toEuf (a : Pr ⊕ P) (𝒜 : SAdversary w Dg Y Ss O Rn Sg α) :
    Prog (Option (Msg w Dg O × Rn)) (Sig.Reply VK Sg) (Option (Msg w Dg O × Sg)) :=
  call (R := Sig.Reply VK Sg) none >>= forgeOn sig real kem a 𝒜

/-! ## The claims -/
/-- The chance that two processes hold one key, summed over pairs. -/
def keysMeet {M : Type} (sig : Option (Pr ⊕ P) → Sig Ss VK SK M Rn Sg) : ℝ :=
  ∑ d ∈ (univ : Finset Pr).offDiag, (sig (some (.inl d.1))).meets (sig (some (.inl d.2)))
/-- The term Forge. -/
def forge (𝒜 : SAdversary w Dg Y Ss O Rn Sg α) : ℝ :=
  ∑ a : Pr ⊕ P, (sig (some a)).euf (toEuf sig real kem a 𝒜) + keysMeet sig
variable (Y)
/-- Each event keeps its chance up to Forge. -/
def Carries : Prop := ∀ (α : Type) real (𝒜 : SAdversary w Dg Y Ss O Rn Sg α) E,
  |sPlay sig real kem 𝒜 E - kPlay real kem (unsign sig 𝒜) E| ≤ forge sig real kem 𝒜
/-- The reduction asks for the key once, and for one signature a call at most. -/
def Asks : Prop := ∀ (α : Type) real a (𝒜 : SAdversary w Dg Y Ss O Rn Sg α) q, 𝒜.Calls (fun _ => true) q →
  (toEuf sig real kem a 𝒜).Calls (fun _ => true) (q + 1)
/-- The claims of Seed.Statement.SessionKem in the adversary's own counts, with the term T added. The simulator makes
two calls at most for one. -/
def SBounds (T : (α : Type) → Bool → SAdversary w Dg Y Ss O Rn Sg α → ℝ) : Prop :=
  ∀ N B ε η γ, w.Ok N B ε η → Spread kem γ → 2 * N < Fintype.card F →
  Fintype.card Dg ≤ Fintype.card (Point p w.τ) → Fintype.card Dg ≤ Fintype.card (Col → F) →
  (∀ real (𝒜 : SAdversary w Dg Y Ss O Rn Sg Unit) (q c n l : ℕ), 𝒜.Calls (fun _ => true) q →
    𝒜.Calls (· matches .round ..) c → 𝒜.Calls (· matches .kem (.game (.hashPad ..))) n →
    𝒜.Calls (· matches .kem (.game (.hashWeigh ..))) l →
      let d := collide Dg N (2 * q) c + added real kem N (2 * q) c γ (unsign sig 𝒜) + T _ real 𝒜
      sPlay sig real kem 𝒜 (fun _ _ _ σ => TwoRecords σ) ≤ d ∧
      sPlay sig real kem 𝒜 (fun _ _ z σ => Untrue z σ) ≤
        split (Pr := Pr) N B η l + d ∧
      sPlay sig real kem 𝒜 (fun _ _ z σ => OtherValue z σ) ≤
        (n + Fintype.card Pr * Fintype.card V * N ^ 2) * ε + split (Pr := Pr) N B η l + d ∧
      sPlay sig real kem 𝒜 (fun _ _ z σ => FalseField z σ) ≤
        Fintype.card Pr * Fintype.card V * N ^ 2 * ε + split (Pr := Pr) N B η l + d) ∧
  ∀ (𝒜 : SAdversary w Dg Y Ss O Rn Sg Bool) (q c n l m : ℕ), 𝒜.Calls (fun _ => true) q →
    𝒜.Calls (· matches .round ..) c → 𝒜.Calls (· matches .kem (.game (.hashPad ..))) n →
    𝒜.Calls (· matches .kem (.game (.hashWeigh ..))) l → 𝒜.Calls (· matches .kem (.game (.hashSeed ..))) m →
      |sPlay sig true kem 𝒜 (fun b _ _ _ => b = true) - sPlay sig false kem 𝒜 (fun b _ _ _ => b = true)| ≤
        n / Fintype.card K + m / Fintype.card F ^ p.a + split (Pr := Pr) N B η l + 2 * collide Dg N (2 * q) c +
          ∑ b : Bool, (added b kem N (2 * q) c γ (unsign sig 𝒜) + T _ b 𝒜)
def SClaim : Prop := Carries Y sig kem ∧ Asks Y sig kem ∧ SBounds Y sig kem fun _ real => forge sig real kem
end Seed.Session.Real
