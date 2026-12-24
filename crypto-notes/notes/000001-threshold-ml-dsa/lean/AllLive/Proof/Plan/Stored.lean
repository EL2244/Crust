import AllLive.Proof.Plan.Deal
import AllLive.Proof.Plan.Box
/-! # Sessions: the games between the drawn dealer and the box of nonces, and the steps

One code serves all these games, and a record `Sim` says how it answers the hashes, makes a state, shows its seed, draws
the pads and coins of its tests, and masks a response. -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function Real
open Finset hiding image
open Rime (B Key Strings Challenge gaussianSample)
variable {G : Setting} {Q α : Type} {R : Q → Type}

/-! ## Cells -/
/-- What a state reads under its token. -/
inductive Under (r : Row) | seed | nonce (k : Fin r.K) | pad (lb : Dig) (n : Fin r.padDraws) | coin (lb : Dig)
abbrev Under.Ans {r : Row} : Under r → Type | seed => Seed | nonce _ | pad .. => Strings | coin _ => Fin r.K → B 8
def Under.law {r : Row} : (u : Under r) → PMF u.Ans | seed | nonce _ | pad .. | coin _ => unif _
/-- The points, the hash of FIPS 204, tokens under lasting keys and by number, the cells under the token of a number, the
digests of states by number, pads by digest, and the masks of honest pairs. -/
inductive Low (G : Setting)
  | s (x : Point G.r G.κ) | f (y : Bytes) | lasting (i : G.Party) (gid : Dig) (fresh : Seed) | name (n : ℕ)
  | under (n : ℕ) (u : Under G.r) | tok (n : ℕ) | pads (gid : Dig) (j : G.Party) (cm : Dig)
  | mk (i j : G.Party) (lb : Dig) (k : Fin G.r.K)
abbrev Low.Ans : Low G → Type
  | s x => x.Ans | f _ => Out | lasting .. | name _ | tok _ => Dig | under _ u => u.Ans | pads .. => G.r.Wraps | mk .. => Vec 5 Fq
def Low.law (even : Bool) : (z : Low G) → PMF z.Ans
  | s x => x.law | f _ => unif _ | lasting .. | name _ | tok _ => unif _ | under _ u => u.law | pads .. => unif _
  | mk .. => if even then unif _ else maskLaw
abbrev L (G : Setting) := Prog (Low G) Low.Ans
/-- The cell of a use under the token `tk`. -/
def Under.at (tk : Dig) : (u : Under G.r) → L G u.Ans
  | .seed => call (Low.s (.seed tk)) | .nonce k => call (Low.s (.nonce tk k))
  | .pad lb n => call (Low.s (.scorePad tk lb n)) | .coin lb => call (Low.s (.coin tk lb))

/-! ## States and records -/
/-- A state with its number. -/
structure Tok (r : Row) where (n : ℕ) (fresh : Seed) (y : Fin r.K → Pair) (sd : Seed) (cm : Dig) (sw : r.Wraps)
inductive Phase (r : Row)
  | committed (a : Tok r) | revealed (a : Tok r) (e : Session r)
  | flagged (a : Tok r) (e : Session r) (lb : Dig) (picks : Fin r.K → Option Pick) (bits : Fin r.K → Bool) | spent
/-- The written cells, the log of digests that honest code read, and by session and attempt each response that left with
the part of it that is no mask of an honest pair. No step reads `opened`, the Reveals that answered, or `tested`, the Flags
whose seeds passed, with the pads that they read. -/
structure Kept (G : Setting) where
  (written : Outer.Written G) (log : List (Low G × Dig)) (sent : Dig × Fin G.r.K → G.Party → Option (Vec 5 Fq × Vec 5 Fq))
  (opened : List (G.Party × Tok G.r × Session G.r)) (tested : List (G.Party × Tok G.r × Session G.r × (G.Party → G.r.Wraps)))
def Kept.empty : Kept G := ⟨fun _ => none, [], fun _ _ => none, [], []⟩
def Kept.note (K : Kept G) (z : Low G) (d : Dig) : Kept G := { K with log := (z, d) :: K.log }
def Kept.Apart (K : Kept G) : Prop := ∀ a ∈ K.log, ∀ b ∈ K.log, a.2 = b.2 → a.1 = b.1
/-- What is fixed at the start: the key, the honest encapsulation keys, and the table of keys. -/
structure Fixed (G : Setting) where (k : Start G.r) (ek : G.Party → G.κ.EK) (table : G.Party → G.Party → Key)
def Fixed.key (b : Fixed G) (i j : G.Party) : Key := b.table (min i j) (max i j)
structure Sim (G : Setting) {Q : Type} (R : Q → Type) where
  (h : Fixed G → Outer.Written G → (x : Point G.r G.κ) → Prog Q R x.Ans) (f : Bytes → Prog Q R Out)
  (close : Fixed G → (gid : Dig) → G.Party → ℕ → Prog Q R (Option (Tok G.r))) (shown : Tok G.r → Prog Q R (Tok G.r))
  (test : Fixed G → (gid : Dig) → G.Party → Tok G.r → (lb : Dig) → Prog Q R (Option (Fin G.r.K → ℤ × B 8)))
  (mask : Fixed G → G.Party → (ssid lb : Dig) → Fin G.r.K → Vec 5 Fq → Kept G → Prog Q R (Vec 5 Fq × Kept G))
abbrev KS (G : Setting) {Q : Type} (R : Q → Type) := StateT (Kept G) (Prog Q R)
def head (o : Out) : Dig := fun i => o (i.castLE (by decide))
def cellsOf (A : Mat) (y : Fin G.r.K → Pair) : G.r.Wraps := fun k => G.r.cell (image A (y k))
variable (m : Sim G R) (b : Fixed G)
def up (p : Prog Q R α) : KS G R α := fun K => (·, K) <$> p
/-- A call at a point, with no entry in the log. -/
def ask (x : Point G.r G.κ) : KS G R x.Ans := fun K => (·, K) <$> m.h b K.written x
/-- A call at a point whose answer `v` is the digest `d v`, with an entry in the log. -/
def noted (x : Point G.r G.κ) (d : x.Ans → Dig) : KS G R Dig := fun K => (fun v => (d v, K.note (.s x) (d v))) <$> m.h b K.written x
/-- The digest at a seed. It is logged unless a written cell answers. -/
def opens (gid : Dig) (j : G.Party) (sd : Seed) : KS G R Dig := fun K =>
  (fun v => (v, if (K.written (gid, j, sd)).isSome then K else K.note (.s (.commit gid j sd)) v)) <$> m.h b K.written (.commit gid j sd)
/-- Code on the hash of FIPS 204, with each call in the log. -/
def onF (p : P α) : KS G R α := fun K => p.serve (fun y K => (fun o => (o, K.note (.f y) (head o))) <$> m.f y) K
/-- The masks that party `i` shares with corrupt parties, with their signs. -/
def known (i : G.Party) (lb : Dig) (k : Fin G.r.K) : KS G R (Vec 5 Fq) := do
  let x ← each G.r.N fun j => if j ∈ G.C then maskOf <$> ask m b (.mask (b.key i j) lb k) else pure 0
  pure (∑ j, if i < j then x j else -x j)
def dealing (ek : G.Party → G.κ.EK) : KS G R (Record G.r × (G.Party → Parcel G.r G.κ)) := do
  let head : Head := ⟨b.k.a.1, high b.k.t, low b.k.t⟩
  let parcels ← each G.r.N fun i => do
    let c := G.κ.enc (ek i) (← up (sample (unif Key)))
    if i ∈ G.C then do
      let e := Share.mix (pack (b.k.x i), b.key i) (← ask m b (.parcelPad c.2))
      pure (c.1, e, ← ask m b (.parcelTag c.2 i head e))
    else (c.1, ·) <$> up (sample (unif (Share G.r × Key)))
  pure (⟨head, ← each G.r.N fun i => ask m b (.parcel (parcels i))⟩, parcels)
structure Front (G : Setting) where
  (asked : Bool) (dealt : Option (Record G.r × (G.Party → Parcel G.r G.κ))) (loaded : G.Party → Option Dig)
  (states : List (G.Party × Dig × Phase G.r)) (bound : List (Binding G))
def Front.put (s : Front G) (n : ℕ) (i : G.Party) (gid : Dig) (p : Phase G.r) : Front G := { s with states := s.states.set n (i, gid, p) }
/-- The answer to a request. -/
def step : (x : Req G) → Front G → KS G R (x.Rep × Front G)
  | .deal ek', s => if s.asked then pure (none, s) else
      if G.κ.Fit (merged b.ek ek') then (fun d => (some d, { s with asked := true, dealt := some d })) <$> dealing m b (merged b.ek ek')
      else pure (none, { s with asked := true })
  | .load i p, s => match s.dealt with
    | some d => if i ∉ G.C ∧ s.loaded i = none ∧ p = d.2 i then
        (fun gid => (true, { s with loaded := update s.loaded i (some gid) })) <$> ask m b (.group d.1)
      else pure (false, s)
    | none => pure (false, s)
  | .commit i, s => match s.loaded i with
    | some gid => if s.states.length < G.qc then do
        (← up (m.close b gid i s.states.length)).elim (pure (none, { s with states := s.states ++ [(i, gid, .spent)] })) fun a => do
          modify (·.note (.tok s.states.length) a.cm)
          pure (some (a.cm, a.sw), { s with states := s.states ++ [(i, gid, .committed a)] })
      else pure (none, s)
    | none => pure (none, s)
  | .reveal n ctx msg cms sum, s => match s.states[n]? with
    | some (i, gid, .committed a) => if Room s.bound i then
        if ctx.length < 256 ∧ cms i = a.cm then do
          let mu ← onF m (digest call b.k.pk (format ctx msg)); let ssid ← noted m b (.session gid mu cms sum) id
          let a ← up (m.shown a); let e : Session G.r := ⟨mu, ssid, cms, sum⟩
          modify fun K => { K with written := update K.written (gid, i, a.sd) (some (a.cm, a.sw - cellsOf b.k.a.2 a.y))
                                   opened := (i, a, e) :: K.opened }
          pure (some a.sd, { s.put n i gid (.revealed a e) with bound := (i, ssid, ctx, msg) :: s.bound })
        else pure (none, s.put n i gid .spent)
      else pure (none, s)
    | _ => pure (none, s)
  | .flag n sds, s => match s.states[n]? with
    | some (i, gid, .revealed a e) => do
      if (← each G.r.N fun j => opens m b gid j (sds j)) = e.cms then do
        let pads ← each G.r.N fun j => each G.r.K fun k => ask m b (.commitPad gid j (sds j) k)
        let picks ← each G.r.K fun k => up (G.r.steer m.f b.k.a.2 b.k.t e.mu (G.r.opened (e.sum k - ∑ j, pads j k)))
        let lb ← noted m b (.label e.ssid fun k => (picks k).map (·.ctilde)) id
        (← up (m.test b gid i a lb)).elim (pure (none, s.put n i gid .spent)) fun u => do
          modify fun K => { K with tested := (i, a, e, pads) :: K.tested }
          let bits (k : Fin G.r.K) : Bool := (picks k).any fun p => acceptAt G.r (b.k.x i) (a.y k) p.c (u k)
          pure (some bits, s.put n i gid (.flagged a e lb picks bits))
      else pure (none, s.put n i gid .spent)
    | _ => pure (none, s)
  | .respond n want, s => match s.states[n]? with
    | some (i, gid, .flagged a e lb picks bits) => if Wanted bits want then do
        let z ← each G.r.K fun k => match picks k with
          | some p => if k ∈ want then do
              some <$> m.mask b i e.ssid lb k (modq (a.y k + shift p.c (b.k.x i)).1 + (← known m b i lb k))
            else pure none
          | none => pure none
        pure (some z, s.put n i gid .spent)
      else pure (none, s.put n i gid .spent)
    | _ => pure (none, s)
abbrev All (G : Setting) := Fixed G × Front G × Kept G
def reply : (x : Ora G.r G.κ ⊕ Req G) → All G → Prog Q R (Reply G x × All G)
  | .inl (.inl y), s => (·, s) <$> m.f y
  | .inl (.inr x), s => (·, s) <$> m.h s.1 s.2.2.written x
  | .inr x, s => (fun y => (y.1.1, s.1, y.1.2, y.2)) <$> step m s.1 x s.2.1 s.2.2
/-- The verdict, and if `sharp` holds, on a log that is apart. -/
def final (sharp : Bool) (o : Output) (s : All G) : Prog Q R Bool :=
  (fun y => decide (¬ s.1.k.lost ∧ s.2.1.dealt.isSome ∧ y.1 ∧ o.1.length < 256 ∧ Unbound s.2.1.bound o.1 o.2.1 ∧ (sharp → y.2.Apart))) <$>
    onF m (accepts call 55 s.1.k.pk (format o.1 o.2.1) o.2.2) s.2.2
def begin (σ : PMF (Start G.r)) : Prog Q R (Input G × All G) := do
  let k ← sample σ; let seeds ← sample (unif (G.Party → Dig)); let table ← sample (unif (G.Party → G.Party → Key))
  pure (shown (eks seeds), ⟨k, eks seeds, table⟩, ⟨false, none, fun _ => none, [], []⟩, .empty)
def stored (σ : PMF (Start G.r)) (even : Bool) (m : Sim G (Low.Ans (G := G))) (sharp : Bool) : Play G :=
  .on (Low.law even) (begin σ) (reply m) (final m sharp)

/-! ## The ways to answer -/
/-- The matrix stands at its seed. -/
def planted (b : Fixed G) : (x : Point G.r G.κ) → L G x.Ans
  | .expandA rho => if rho = b.k.a.1 then pure b.k.a.2 else call (Low.s (.expandA rho))
  | x => call (Low.s x)
/-- A written cell comes first. If `split` holds, a pad is read by its digest. -/
def reads (split : Bool) (b : Fixed G) (w : Outer.Written G) : (x : Point G.r G.κ) → L G x.Ans
  | .commit gid j sd => (w (gid, j, sd)).elim (call (Low.s (.commit gid j sd))) (pure ·.1)
  | .commitPad gid j sd k => (w (gid, j, sd)).elim
      (if split then do (· k) <$> call (Low.pads gid j (← call (Low.s (.commit gid j sd)))) else call (Low.s (.commitPad gid j sd k)))
      (pure <| ·.2 k)
  | x => planted b x
/-- How a state reads under its token. -/
abbrev Token (G : Setting) := Fixed G → (gid : Dig) → G.Party → (n : ℕ) → (fresh : Seed) → (u : Under G.r) → L G u.Ans
def byKey : Token G := fun b gid i _ fresh u => do u.at (← call (Low.s (.token gid i (b.key i i) fresh)))
def byLasting : Token G := fun _ gid i _ fresh u => do u.at (← call (Low.lasting i gid fresh))
def byName : Token G := fun _ _ _ n _ u => do u.at (← call (Low.name n))
def byCell : Token G := fun _ _ _ n _ u => call (Low.under n u)
def byDraw : Token G := fun _ _ _ _ _ u => sample u.law
/-- The mask of an honest pair: under the pair's key, or from a cell of the pair. -/
def pairMask (keyed : Bool) (b : Fixed G) (i j : G.Party) (lb : Dig) (k : Fin G.r.K) : L G (Vec 5 Fq) :=
  if keyed then maskOf <$> call (Low.s (.mask (b.key i j) lb k)) else call (Low.mk (min i j) (max i j) lb k)
def inner (keyed : Bool) (b : Fixed G) (i : G.Party) (_ lb : Dig) (k : Fin G.r.K) (v : Vec 5 Fq) (K : Kept G) :
    L G (Vec 5 Fq × Kept G) := (fun x => (v + ∑ j, if i < j then x j else -x j, K)) <$>
  each G.r.N fun j => if j ≠ i ∧ j ∉ G.C then pairMask keyed b i j lb k else pure 0
/-- A response is uniform, but for the last one of its attempt, which makes the masks of honest pairs cancel. -/
def summed (_ : Fixed G) (i : G.Party) (ssid _ : Dig) (k : Fin G.r.K) (v : Vec 5 Fq) (K : Kept G) : Prog Q R (Vec 5 Fq × Kept G) :=
  (fun z => (z, { K with sent := update K.sent (ssid, k) (update (K.sent (ssid, k)) i (some (z, v))) })) <$>
    if ∀ j ∈ G.Cᶜ.erase i, (K.sent (ssid, k) j).isSome then
      pure (v - ∑ j ∈ G.Cᶜ.erase i, (K.sent (ssid, k) j).elim 0 fun y => y.1 - y.2)
    else sample (unif _)
/-- The nonces of a Commit. -/
def nonces (tok : Token G) (b : Fixed G) (gid : Dig) (i : G.Party) (n : ℕ) (fresh : Seed) : L G (Option (Fin G.r.K → Pair)) :=
  whole <$> each G.r.K fun k => gaussianSample (32 * G.r.V, 1) (G.r.V, 1) <$> tok b gid i n fresh (.nonce k)
/-- The games in which a Commit reads its digest and pads at its seed. -/
def tokened (tok : Token G) (keyed : Bool) : Sim G (Low.Ans (G := G)) where
  h b _ := planted b
  f y := call (Low.f y)
  close b gid i n := do
    let fresh ← sample (unif Seed)
    (← nonces tok b gid i n fresh).elim (pure none) fun y => do
      let sd ← tok b gid i n fresh .seed; let cm ← call (Low.s (.commit gid i sd))
      let pad ← each G.r.K fun k => call (Low.s (.commitPad gid i sd k))
      pure (some ⟨n, fresh, y, sd, cm, cellsOf b.k.a.2 y + pad⟩)
  shown := pure
  test b gid i a lb := do
    let g ← each G.r.padDraws fun n => gaussianSample (2 ^ 31, 1) (1, 1) <$> tok b gid i a.n a.fresh (.pad lb n)
    let coins ← tok b gid i a.n a.fresh (.coin lb)
    pure ((whole g).map fun g k => (padOf G.r g k, coins k))
  mask := inner keyed
def early : Sim G (Low.Ans (G := G)) := tokened byDraw false
/-- A Commit draws its digest and pads, and Reveal draws the seed and writes them there. -/
def late : Sim G (Low.Ans (G := G)) := { early with
  h := reads false
  close := fun b gid i n => do
    (← nonces byDraw b gid i n 0).elim (pure none) fun y => do
      let v ← sample (unif (Dig × G.r.Wraps)); pure (some ⟨n, 0, y, 0, v.1, cellsOf b.k.a.2 y + v.2⟩)
  shown := fun a => (fun sd => { a with sd := sd }) <$> sample (unif Seed) }
/-- A Commit reads whether a draw fails, the digest of its number and uniform cells. Reveal draws the nonces. -/
def redrawn (split exact : Bool) : Sim G (Low.Ans (G := G)) := { early with
  h := reads split
  close := fun _ _ _ n => do
    if ← sample (Outer.succeeds G.r.K (32 * G.r.V, 1) (G.r.V, 1)) then
      pure (some ⟨n, 0, 0, 0, ← call (Low.tok n), ← sample (unif G.r.Wraps)⟩)
    else pure none
  shown := fun a => do
    let sd ← sample (unif Seed)
    pure { a with sd := sd, y := ← sample (each G.r.K fun _ => if exact then nonceLaw G.r else sampLaw (32 * G.r.V, 1) (G.r.V, 1)) }
  test := fun _ _ _ _ _ => do
    if ← sample (Outer.succeeds G.r.padDraws (2 ^ 31, 1) (1, 1)) then some <$> sample (testLaw G.r exact) else pure none }
def flat : Sim G (Low.Ans (G := G)) := { redrawn true true with mask := summed }

/-! ## The steps -/
/-- The key is drawn at the start, and states are stored by their fresh bytes (modules Sessions/Start). -/
def Starts : Prop := Each fun G A => (drawn G true).chance A ≤ (stored (startDealt G.r) false (tokened byKey true) false).chance A
/-- Lasting keys and the keys of honest pairs (modules Sessions/Keys). -/
def HidesKeys : Prop := Ruled fun G A v M => ∀ σ, Hidden (stored σ false (tokened byKey true) false)
  (stored σ false (tokened byLasting false) false) A v M (honest G * (honest G + 1) / 2) (2 ^ 256)
/-- Repeated fresh bytes (modules Sessions/Names). -/
def Names : Prop := Each fun G A => ∀ σ, (stored σ false (tokened byLasting false) false).chance A ≤
  (stored σ false (tokened byName false) false).chance A + G.qc ^ 2 / 2 ^ 385
/-- Tokens (modules Sessions/Tokens). -/
def HidesTokens : Prop := Ruled fun G A v M => ∀ σ,
  Hidden (stored σ false (tokened byName false) false) (stored σ false (tokened byCell false) false) A v M G.qc (2 ^ 512)
/-- Each cell under a token is read once (modules Sessions/Draw). -/
def Draws : Prop := Each fun _ A => ∀ σ, (stored σ false (tokened byCell false) false).chance A ≤ (stored σ false early false).chance A
/-- Seeds that were not sent (modules Sessions/Hide). -/
def Seals : Prop := Ruled fun G A v M => ∀ σ, let μ : ℝ := G.qc / 2 ^ 384
  ∃ p : ℝ, 0 ≤ p ∧ (stored σ false early false).chance A ≤ p + G.qc ^ 2 / 2 ^ 385 ∧
    Near p ((stored σ false late false).chance A) (v.hideX 1 (mine G M) μ) (v.hideE 1 (mine G M) μ)
/-- Nonces are drawn at Reveal (modules Sessions/Redraw). -/
def Redraws : Prop := Each fun _ A => ∀ σ, (stored σ false late false).chance A ≤ (stored σ false (redrawn false false) false).chance A
/-- Collisions among digests (modules Sessions/Apart). -/
def Parts : Prop := Ruled fun G A v M => ∀ σ, (stored σ false (redrawn false false) false).chance A ≤
  (stored σ false (redrawn false false) true).chance A + v.collide 1 (mine G M) (1 / 2 ^ 512)
/-- Pads are read by their digests (modules Sessions/Factor). -/
def Factors : Prop := Ruled fun G A v M => ∀ σ, (stored σ false (redrawn false false) true).chance A ≤
  (stored σ false (redrawn true false) true).chance A + v.factor 1 (mine G M) (2 ^ 512)
/-- The hidden pieces are drawn once, and the matrix must be good (modules Sessions/Once). -/
def Onces : Prop := FewBad → Each fun G A => ∀ (S : Finset G.Party) even m sharp, 0 < G.r.π →
  (stored (startDealt G.r) even m sharp).chance A ≤ (1 / 2 ^ 219 + (stored (startOnce S true) even m sharp).chance A) / G.r.π ^ #S
/-- Exact nonces, rounded normal pads and uniform masks (modules Sessions/Exact). -/
def Exacts : Prop := Samples → Masks → Each fun G A => ∀ σ, (stored σ false (redrawn true false) true).chance A ≤
  exp (Λs G) * (stored σ true (redrawn true true) true).chance A ^ (1 - 1 / 2 ^ 14 : ℝ)
/-- Responses are uniform until the last (modules Sessions/Flat). -/
def Flats : Prop := Each fun _ A => ∀ σ, (stored σ true (redrawn true true) true).chance A ≤ (stored σ true flat true).chance A
/-- The box (modules Sessions/Box). -/
def Boxes : Prop := Each fun G A => ∀ σ, (stored σ true flat true).chance A ≤ (held G.C G.qs σ false false).chance ((outer G).run A)
/-- Gains pass through the outer layer (modules Sessions/Count). -/
def Relays : Prop := Ruled fun G A v M => (v.under (max · 2) (mine G M)).Bounds Inner.Call.isOra ((outer G).run A)
end AllLive.Proof
