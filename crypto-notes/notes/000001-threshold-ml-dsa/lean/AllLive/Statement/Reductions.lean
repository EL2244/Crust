import AllLive.Statement.Game
import AllLive.Statement.Simulator
/-! # The all-live signer: the reductions

Each reduction runs the adversary once. `toCpa j` plays the game with the challenge of IND-CPA in the parcel of party `j`.
`outer` plays the dealer's parcels, the digests, the pads and the masks over the simulator of `Statement/Simulator`, and the
two together give the distinguisher for MLWE and the solver of SelfTargetMSIS. All oracles but the hash of FIPS 204 are
tables of the reduction's own.

The reductions test none of the events at which the games of the proof abort, which only adds wins. Where 32 draws of a
piece fail the piece is 0. Pads are read by their digest, so each complete session is simulated and no log of calls is
kept. -/
noncomputable section
namespace AllLive
open Classical Common Common.Hop Finset Function
open Rime (Key Strings gaussianSample)

/-! ## The KEM -/
/-- The KEM on uniform seeds and coins. -/
def Kem.drawn (κ : Kem) : Common.Kem Empty Nothing Key :=
  ⟨κ.EK, κ.DK, κ.CT, κ.gen <$> sample (unif Dig), fun ek => κ.enc ek <$> sample (unif Key), fun dk ct => pure (κ.dec dk ct)⟩
/-- IND-CPA for one key and one challenge: the game of IND-CCA for a distinguisher that asks for no decapsulation. -/
def Kem.cpa (κ : Kem) (D : κ.EK × κ.CT × Key → Closed Bool) : ℝ :=
  κ.drawn.cca .closed fun x => (· = true) <$> (D x).via fun e => e.elim
/-- The chance that an honest ciphertext under an honest key does not give its shared key back. -/
def Kem.fails (κ : Kem) : ℝ := ((unif (Dig × Key)).toOuterMeasure
  {x | κ.dec (κ.gen x.1).2 (κ.enc (κ.gen x.1).1 x.2).1 ≠ (κ.enc (κ.gen x.1).1 x.2).2}).toReal

variable {G : Setting}
/-- An honest party takes the parcel that was dealt to it and no other, and it gets the dealt values. -/
def loadDealt (d : Dealt G.r G.κ) (i : G.Party) (p : Parcel G.r G.κ) : G.Code (Option (Signer G.r)) :=
  if p = d.parcels i then (fun g => some ⟨g, i, d.x i, d.keys i⟩) <$> groupOf d.record else pure none
/-- The oracles, and beside them the dealer's values. -/
abbrev Apart (G : Setting) : Ora G.r G.κ ⊕ Use G.r → Type := Two Ora.Ans Use.Ans
/-- Honest code reads the dealer's values from a table that the adversary cannot call. -/
def apart : (z : Ora G.r G.κ) → Prog (Ora G.r G.κ ⊕ Use G.r) (Apart G) z.Ans
  | .inr (.deal _ u) => call (R := Apart G) (.inr u)
  | z => call (R := Apart G) (.inl z)
/-- The encapsulation for party `i`, when party `j` gets the pair `c` and honest parties below `j` get uniform keys. -/
def hybrid (j : G.Party) (c : G.κ.CT × Key) (ek : G.Party → G.κ.EK) (i : G.Party) : G.Code (G.κ.CT × Key) :=
  if i = j then pure c else do
    let y ← encapsulate (fun u => H (.deal 0 u)) ek i
    if i ∉ G.C ∧ i < j then (y.1, ·) <$> sample (unif Key) else pure y
/-- The distinguisher for the key of the honest party `j`. It accepts on a win. -/
def toCpa (j : G.Party) : Layer (Input G) (Reply G) Output (G.κ.EK × G.κ.CT × Key) Nothing Bool where
  σ := (G.Party → G.κ.EK) × (G.κ.CT × Key) × State G
  Z := Ora G.r G.κ ⊕ Use G.r
  V := Apart G
  ν | .inl z => z.law | .inr u => u.law
  first i := do
    let seeds ← sample (unif (G.Party → Dig)); let ek := update (fun k => (G.κ.gen (seeds k)).1) j i.1
    pure (shown ek, ek, i.2, .start)
  host
    | .inl z, s => (·, s) <$> lower (call (R := Apart G) (.inl z))
    | .inr x, (ek, c, s) => (fun y => (y.1, ek, c, y.2)) <$> lower
        ((answer ek (fun ek => deal (fun u => H (.deal 0 u)) (hybrid j c ek) ek) loadDealt x s).via apart)
  last o s := lower ((verdict o s.2.2).via apart)

/-! ## The play over the simulator -/
namespace Outer
/-- The layer's own tables: the points, the digest of each Commit by its number, and the pads of a party by its digest. -/
inductive Side (G : Setting) | point (x : Point G.r G.κ) | digest (n : ℕ) | pads (gid : Dig) (j : G.Party) (cm : Dig)
abbrev Side.Ans : Side G → Type | point x => x.Ans | digest _ => Dig | pads .. => G.r.Wraps
def Side.law : (z : Side G) → PMF z.Ans | point x => x.law | digest _ => unif _ | pads .. => unif _
abbrev Code (G : Setting) := Prog (Inner.Call G.r ⊕ Side G) (Two Inner.Call.Reply Side.Ans)
def inner (x : Inner.Call G.r) : Code G x.Reply := call (Sum.inl x)
def side (z : Side G) : Code G z.Ans := call (Sum.inr z)
def fips (y : Bytes) : Code G Out := inner (.f y)
/-- A state of a party. `m` is the number of its session in the simulator. -/
inductive Stage (r : Row)
  | committed (cm : Dig) (sw : r.Wraps) | revealed (e : Session r) | flagged (m : ℕ) (lb : Dig) (bits : Fin r.K → Bool) | spent
/-- A bound session, the pads of the honest parties that bound it, and each response that left with its known masks. -/
structure Entry (r : Row) where (ssid : Dig) (pads : r.Party → r.Wraps) (sent : Fin r.K → r.Party → Vec 5 Fq × Vec 5 Fq)
/-- The digests and pads that were set at the seeds that Reveal sent. -/
abbrev Written (G : Setting) := Dig × G.Party × Seed → Option (Dig × G.r.Wraps)
/-- What the simulator showed, the honest keys, the table of pair keys, the state of the dealer and the parties (a loaded
party keeps the name of the group), the bindings, the written cells and the bound sessions. -/
structure State (G : Setting) where
  (given : Inner.Shown G.r) (ek : G.Party → G.κ.EK) (keys : G.Party → G.Party → Key) (asked : Bool)
  (dealt : Option (Record G.r × (G.Party → Parcel G.r G.κ))) (loaded : G.Party → Option Dig)
  (states : List (G.Party × Dig × Stage G.r)) (bound : List (Binding G)) (written : Written G) (entries : List (Entry G.r))
/-- The answer at a point. The matrix stands at its seed, a written value comes first, and a pad is read by its digest. -/
def look (a : Rho × Mat) (written : Written G) : (x : Point G.r G.κ) → Code G x.Ans
  | .expandA rho => if rho = a.1 then pure a.2 else side (.point (.expandA rho))
  | .commit gid j sd => (written (gid, j, sd)).elim (side (.point (.commit gid j sd))) (pure ·.1)
  | .commitPad gid j sd k => (written (gid, j, sd)).elim
      (do (· k) <$> side (.pads gid j (← side (.point (.commit gid j sd))))) (pure <| ·.2 k)
  | x => side (.point x)
/-- Whether `n` calls of Sample on uniform bytes all succeed. -/
def succeeds (n : ℕ) (v₁ v₂ : ℕ × ℕ) : PMF Bool :=
  (unif (Fin n → Strings)).map fun X => (whole fun k => gaussianSample v₁ v₂ (X k)).isSome
variable (s : State G)
def State.key (i j : G.Party) : Key := s.keys (min i j) (max i j)
def State.pk : PK := .of s.given.1 s.given.2.1
def State.find (ssid : Dig) : ℕ := s.entries.findIdx (·.ssid = ssid)
/-- The parcel of a corrupt party is real. That of an honest party holds a real ciphertext and uniform bytes. -/
def deal (ek : G.Party → G.κ.EK) : Code G (Record G.r × (G.Party → Parcel G.r G.κ)) := do
  let head : Head := ⟨s.given.1.1, high s.given.2.1, low s.given.2.1⟩
  let parcels ← each G.r.N fun i => do
    let c := G.κ.enc (ek i) (← sample (unif Key))
    if i ∈ G.C then do
      let e := Share.mix (pack (s.given.2.2 i), s.key i) (← side (.point (.parcelPad c.2)))
      pure (c.1, e, ← side (.point (.parcelTag c.2 i head e)))
    else (c.1, ·) <$> sample (unif (Share G.r × Key))
  pure (⟨head, ← each G.r.N fun i => side (.point (.parcel (parcels i)))⟩, parcels)
/-- The masks that party `i` shares with corrupt parties, with their signs. -/
def known (i : G.Party) (lb : Dig) (k : Fin G.r.K) : Code G (Vec 5 Fq) := do
  let m ← each G.r.N fun j => if j ∈ G.C then maskOf <$> side (.point (.mask (s.key i j) lb k)) else pure 0
  pure (∑ j, if i < j then m j else -m j)
def State.spend (n : ℕ) (i : G.Party) (gid : Dig) : State G := { s with states := s.states.set n (i, gid, .spent) }

def answer : (x : Req G) → State G → Code G (x.Rep × State G)
  | .deal ek', s => if s.asked then pure (none, s) else
      if G.κ.Fit (merged s.ek ek') then
        (fun d => (some d, { s with asked := true, dealt := some d })) <$> deal s (merged s.ek ek')
      else pure (none, { s with asked := true })
  | .load i p, s => match s.dealt with
    | some d => if i ∉ G.C ∧ s.loaded i = none ∧ p = d.2 i then
        (fun gid => (true, { s with loaded := update s.loaded i (some gid) })) <$> side (.point (.group d.1))
      else pure (false, s)
    | none => pure (false, s)
  | .commit i, s => match s.loaded i with
    | some gid => if s.states.length < G.qc then do
        if ← sample (succeeds G.r.K (32 * G.r.V, 1) (G.r.V, 1)) then do
          let cm ← side (.digest s.states.length); let sw ← sample (unif G.r.Wraps)
          pure (some (cm, sw), { s with states := s.states ++ [(i, gid, .committed cm sw)] })
        else pure (none, { s with states := s.states ++ [(i, gid, .spent)] })
      else pure (none, s)
    | none => pure (none, s)
  | .reveal n ctx msg cms sum, s => match s.states[n]? with
    | some (i, gid, .committed cm sw) => if Room s.bound i then
        if ctx.length < 256 ∧ cms i = cm then do
          let mu ← digest fips s.pk (format ctx msg); let ssid ← side (.point (.session gid mu cms sum))
          let m := s.find ssid
          let s ← if m < s.entries.length then pure s else do
            inner (.start fun p => mu.getD p 0); pure { s with entries := s.entries ++ [⟨ssid, 0, 0⟩] }
          let e := s.entries.getD m ⟨ssid, 0, 0⟩
          let pads ← each G.r.N fun j => if j = i then pure 0 else if j ∈ G.C then side (.pads gid j (cms j)) else pure (e.pads j)
          (← inner (.bind m i (sum - ∑ j, pads j - sw))).elim (pure (none, s.spend n i gid)) fun cells => do
            let sd ← sample (unif Seed)
            pure (some sd, { s with
              states := s.states.set n (i, gid, .revealed ⟨mu, ssid, cms, sum⟩), bound := (i, ssid, ctx, msg) :: s.bound
              written := update s.written (gid, i, sd) (some (cm, sw - cells))
              entries := s.entries.set m { e with pads := update e.pads i (sw - cells) } })
        else pure (none, s.spend n i gid)
      else pure (none, s)
    | _ => pure (none, s)
  | .flag n sds, s => match s.states[n]? with
    | some (i, gid, .revealed e) => do
      if (← each G.r.N fun j => look s.given.1 s.written (.commit gid j (sds j))) = e.cms then do
        let pads ← each G.r.N fun j => each G.r.K fun k => look s.given.1 s.written (.commitPad gid j (sds j) k)
        let picks ← each G.r.K fun k => G.r.steer fips s.pk.A s.given.2.1 e.mu (G.r.opened (e.sum k - ∑ j, pads j k))
        let lb ← side (.point (.label e.ssid fun k => (picks k).map (·.ctilde)))
        if ← sample (succeeds G.r.padDraws (2 ^ 31, 1) (1, 1)) then do
          let streams ← each G.r.K fun k => (picks k).elim (pure none) fun p => some <$> fips p.ctilde
          let m := s.find e.ssid
          (fun b => (b, { s with states := s.states.set n (i, gid, b.elim .spent (.flagged m lb)) })) <$> inner (.flag m i streams)
        else pure (none, s.spend n i gid)
      else pure (none, s.spend n i gid)
    | _ => pure (none, s)
  | .respond n want, s => match s.states[n]? with
    | some (i, gid, .flagged m lb bits) => if Wanted bits want then do
        let e := s.entries.getD m ⟨0, 0, 0⟩
        (← inner (.respond m i want)).elim (pure (none, s.spend n i gid)) fun sums => do
          let z ← each G.r.K fun k => if k ∈ want then do
              let out ← known s i lb k
              (fun z => some (z, out)) <$> (sums k).elim (sample (unif _)) fun sum =>
                pure (sum + out + ∑ j ∈ G.Cᶜ.erase i, ((e.sent k j).2 - (e.sent k j).1))
            else pure none
          pure (some fun k => (z k).map (·.1), { s.spend n i gid with
            entries := s.entries.set m { e with sent := fun k => update (e.sent k) i ((z k).getD 0) } })
      else pure (none, s.spend n i gid)
    | _ => pure (none, s)
end Outer
variable (G) in
/-- The layer that plays the game for the adversary over the simulator's interface. -/
def outer : Layer (Input G) (Reply G) Output (Inner.Shown G.r) (Inner.Call.Reply (r := G.r)) (Bytes × Sig) where
  σ := Outer.State G
  Z := Outer.Side G
  V := Outer.Side.Ans
  ν := Outer.Side.law
  first i := do
    let seeds ← sample (unif (G.Party → Dig)); let keys ← sample (unif (G.Party → G.Party → Key))
    let ek (j : G.Party) := (G.κ.gen (seeds j)).1
    pure (shown ek, ⟨i, ek, keys, false, none, fun _ => none, [], [], fun _ => none, []⟩)
  host
    | .inl (.inl y), s => (·, s) <$> Outer.fips y
    | .inl (.inr x), s => (·, s) <$> Outer.look s.given.1 s.written x
    | .inr x, s => Outer.answer x s
  last o _ := pure (format o.1 o.2.1, o.2.2)

variable (S : Finset G.Party) (A : Adversary G)
/-- The advantage against IND-CPA of the KEM, for the honest party `j`. -/
def advCpa (j : G.Party) : ℝ := G.κ.cpa ((toCpa j).run A)
/-- The advantage against MLWE with the row's secret, when `S` is the set of hidden pieces. -/
def advKey : ℝ := World.rom.mlwe G.r.secretLaw fun a b => (Inner.toKey G.C G.qs S).run ((outer G).run A) (a, b)
/-- The advantage against SelfTargetMSIS at the bounds of ML-DSA-65. -/
def advTarget : ℝ := World.rom.stmsis65 fun a t => (Inner.toTarget G.C G.qs S).run ((outer G).run A) (a, t)
end AllLive
