import QuantumLedger.LedgerDefinitions
/-! The events, the flag of one form, and the lists of calls that the finders search. -/
namespace BindingLedger.Par
variable {W : Type} {P : Par W}

/-- Approve's log: account number and request. -/
abbrev Log (P : Par W) := List (ℕ × P.Req)
def Live (ch : List P.Mined) (o : P.Opening) : Prop :=
  ∃ β, o.cm ∈ notes ch β ∧ ∀ f, β ≤ f → f < 2 ^ P.dE → o.nf f ∉ F ch f
/-- Slot i of the form shows a name of o. -/
def Shows (f : P.Form) (i : ℕ) (o : P.Opening) : Prop :=
  i < f.sd.n ∧ ∃ g < 2 ^ P.dE, f.nf0 i = o.nf g ∨ f.nf1 i = o.nf g
/-- Slot i shows the names of o at their dates. -/
def ShowsAll (f : P.Form) (i : ℕ) (o : P.Opening) : Prop :=
  f.nf0 i = o.nf (P.ix f.l) ∧ (P.pb f.l = true → f.nf1 i = o.nf (P.ix f.l + 1))

def Sup (ch : List P.Mined) (cl : List P.Opening) : Prop :=
  cl.Nodup ∧ (∀ o ∈ cl, Live ch o) ∧ pool ch < ((cl.map (·.v)).sum : ℕ)
def Dbl (ch : List P.Mined) (named : List P.Opening) : Prop :=
  (∃ o ∈ named, ∃ k k' : Fin ch.length, ∃ i i', (k, i) ≠ (k', i') ∧ Shows ch[k].f i o ∧ Shows ch[k'].f i' o) ∨
  (∃ k k' : Fin ch.length, k ≠ k' ∧ P.tid ch[k].f.sd = P.tid ch[k'].f.sd) ∨
  ¬ (ch.flatMap (·.f.cms)).Nodup
def Dev (A : ℕ → P.Acct) (lg : Log P) (ch : List P.Mined) (named : List P.Opening) : Prop :=
  ∃ x ∈ ch, ∃ z ∈ lg, P.tid x.f.sd = P.tid (z.2.sd (A z.1)) ∧
    (x.f.sd ≠ z.2.sd (A z.1) ∨ z.2.cap < x.f.fee ∨ z.2.lmax < x.f.l ∨ x.f.cm0 ≠ ((A z.1).op (z.2.change (A z.1) x.f.fee)).cm ∨
     ∃ o ∈ named, ∃ i < x.f.sd.n, ((z.2.plan (A z.1)).c i = some o.cm ∧ (¬ ShowsAll x.f i o ∨ Live ch o)) ∨
       (Shows x.f i o ∧ (z.2.plan (A z.1)).c i ≠ some o.cm))
/-- Output j of the request pays address u of account b. -/
def Pays (A : ℕ → P.Acct) (r : P.Req) (j b u v : ℕ) (rcm : P.K) (text : P.Text) (coin : P.Coin) : Prop :=
  1 ≤ j ∧ j < r.n ∧ u < P.J ∧ r.outs j = .pay ((A b).ak u) ((A b).N u) ((A b).ek u) v rcm text coin
def Lost (A : ℕ → P.Acct) (lg : Log P) (ch : List P.Mined) : Prop :=
  ∃ x ∈ ch, ∃ z ∈ lg, P.tid x.f.sd = P.tid (z.2.sd (A z.1)) ∧
    (z.2.change (A z.1) x.f.fee ∉ (A z.1).scan ch ∨
     ∃ j b u v rcm text coin, Pays A z.2 j b u v rcm text coin ∧ (⟨u, rcm, v, z.2.a (A z.1), j⟩ : P.InR) ∉ (A b).scan ch)
def Miss (A : ℕ → P.Acct) (lg : Log P) : Prop :=
  ∃ z ∈ lg, ∃ j b u v rcm text coin, Pays A z.2 j b u v rcm text coin ∧
    P.Dec ((A b).dk u) (P.Enc ((A b).ek u) (v, rcm, text) coin) ≠ some (v, rcm, text)
/-- Theft from account b at slot i of form f (that b is unrevealed matters for the bound on Forge only). -/
def ThfAt (A : ℕ → P.Acct) (lg : Log P) (b : ℕ) (o : P.Opening) (f : P.Form) (i : ℕ) : Prop :=
  o.kd = (A b).kd ∧ Shows f i o ∧ ¬ ∃ r, (b, r) ∈ lg ∧ P.tid (r.sd (A b)) = P.tid f.sd ∧ i < r.n ∧
    (r.plan (A b)).c i = some o.cm
/-- The signature read from the ports with the keys of o. -/
def readSig (o : P.Opening) (q : P.Ports) (i : ℕ) : P.Sig := P.sxor q.ct (P.st (P.xor (q.wr i) (o.pad q.ν i)))
def ForgeAt (A : ℕ → P.Acct) (lg : Log P) (b : ℕ) (o : P.Opening) (f : P.Form) (q : P.Ports) (i : ℕ) : Prop :=
  P.Ver (A b).vk (P.tid f.sd) (readSig o q i) ∧ ¬ ∃ r, (b, r) ∈ lg ∧ P.tid (r.sd (A b)) = P.tid f.sd

/-! Calls -/
def Opening.calls (o : P.Opening) : List P.Cl := [.ak o.bl o.kd, P.ccall o.op o.a o.j, .pin .nk o.nk, .pin .ow o.rcm]
def Opening.wide (o : P.Opening) : List P.Cl := o.calls ++ (List.range (2 ^ P.dE)).map fun f => .nf o.kx o.cm f
def Opening.short (o : P.Opening) : List P.Cl := (List.range (2 ^ P.dE)).map fun f => .nm (o.y f)
variable (P) in
def tcalls (tr : Bool) (lf : ℕ → W) : ℕ → ℕ → List P.Cl
  | 0, _ => []
  | d+1, p => .nd tr (d+1) (P.tn tr lf d (2*p)) (P.tn tr lf d (2*p+1)) :: (tcalls tr lf d (2*p) ++ tcalls tr lf d (2*p+1))
variable (P) in
def pcalls (tr : Bool) : ℕ → W → List (Bool × W) → List P.Cl
  | _, _, [] => []
  | ht, x, z :: zs => P.up tr ht x z :: pcalls tr (ht+1) (P.h (P.up tr ht x z)) zs
variable (P) in
def fileCalls (l : List ℕ) : List P.Cl :=
  P.tcalls true (fun j => P.h (P.fcall l j)) P.dF 0 ++ (List.range (2 ^ P.dF)).map (P.fcall l)
variable (P) in
def kcalls (vk : P.VK) (uw : W) : List P.Cl := [.vk vk, .kd (P.h (.vk vk)) uw]
def Wit.inCalls (w : P.Wit) (f : P.Form) (i : ℕ) : List P.Cl :=
  [w.ycall i (P.ix f.l), w.ycall i (P.ix f.l + 1)] ++ if (w.ins i).real then
    (w.op i).calls ++ P.pcalls false 0 (P.leaf (w.op i).cm (w.ins i).β) (w.ins i).path ++
    ((List.range (P.ix f.l)).filter ((w.ins i).β ≤ ·)).flatMap fun g => P.rcall ((w.ins i).read g) ::
      P.pcalls true 0 (P.h (P.rcall ((w.ins i).read g))) ((w.ins i).read g).path else []
/-- The calls of one witness. -/
def Wit.calls (w : P.Wit) (f : P.Form) : List P.Cl := P.kcalls w.vk w.uw ++ (List.range f.sd.n).flatMap (w.inCalls f)
/-- The note tree of a history and its files below era e. -/
def hcalls (hs : List P.Mined) (e : ℕ) : List P.Cl :=
  P.tcalls false (nleaf hs) (P.dE + P.dN) 0 ++ (List.range e).flatMap fun g => P.fileCalls (F hs g)
def Leaf.call (z : P.Leaf) : P.Cl := P.ccall z.op z.1.1.f.sd.a z.2
/-- Tie's calls under cm. -/
def cmCalls (Z : List P.Item) : List P.Cl := (leaves Z).map (·.call)
/-- The calls under tx, nm and na of validator and Tie. -/
def tieCalls (f : P.Form) (q : P.Ports) : List P.Cl :=
  [.tx f.sd, acall f q] ++ (List.range f.sd.n).flatMap fun i => [.nm (q.y0 i), .nm (q.y1 i)]
/-- No two distinct calls of C agree on omega bytes; on the 254 bits; on all 64 bytes. -/
abbrev NC (P : Par W) (C : List P.Cl) : Prop := TapeTheorems.NoColl (fun c => P.cut (P.h c)) C
abbrev NS (P : Par W) (C : List P.Cl) : Prop := TapeTheorems.NoColl (fun c => P.bits (P.h c)) C
abbrev NF (P : Par W) (C : List P.Cl) : Prop := TapeTheorems.NoColl P.h C

/-- The calls of Z's trees and Ties. -/
def Label.calls (b : P.Label) : List P.Cl := hcalls (chain b.Z) (P.ix b.x.f.l) ++ cmCalls b.Z

/-! One form -/
variable (P) in
/-- none is void. -/
structure Charge where
  (i d f : ℕ)
  o : P.Opening
  θ : Option P.K
  key : Option (P.VK × W)
def Charge.calls (χ : P.Charge) : List P.Cl :=
  .nf χ.o.kx χ.o.cm χ.f :: χ.o.calls ++ χ.key.elim [] fun k => P.kcalls k.1 k.2
def Ports.y (q : P.Ports) (d i : ℕ) : W := if d = 0 then q.y0 i else q.y1 i
/-- The Tie call of the first leaf of Z with the output of the call c. -/
def tieOf (Z : List P.Item) (c : P.Cl) : Option P.Cl := ((leaves Z).find? (·.cm = P.cut (P.h c))).map (·.call)
section
variable (s : Bool) (b : P.Label) (χ : P.Charge)
def R1 : Prop := χ.f ≠ P.ix b.x.f.l + χ.d ∨ ∃ d ≤ (P.pb b.x.f.l).toNat, b.q.y d χ.i ≠ χ.o.y (P.ix b.x.f.l + d)
def R2 : Prop := (¬ ∃ β, χ.o.cm ∈ notes (chain b.Z) β) ∨ ∃ β, χ.o.cm ∈ notes (chain b.Z) β ∧
  (∀ β', χ.o.cm ∈ notes (chain b.Z) β' → β' ≤ β) ∧ ∃ g, β ≤ g ∧ g < P.ix b.x.f.l ∧ χ.o.nf g ∈ F (chain b.Z) g
def R3 : Prop := ∃ θ, χ.θ = some θ ∧ b.q.B.1 = P.tg .pl θ ∧ b.q.c θ χ.i ≠ P.cw (some χ.o.cm)
def R4 : Prop := ∃ k, χ.key = some k ∧ χ.o.kd = P.kd k.1 k.2 ∧ ¬ P.Ver k.1 (P.tid b.x.f.sd) (readSig χ.o b.q χ.i) ∧
  (s = true → tieOf b.Z (P.ccall χ.o.op χ.o.a χ.o.j) = some (P.ccall χ.o.op χ.o.a χ.o.j))
structure Ref : Prop where
  sound : b.Sound
  i : χ.i < b.x.f.sd.n
  d : χ.d ≤ (P.pb b.x.f.l).toNat
  f : χ.f < 2 ^ P.dE
  fits : χ.o.Fits
  y : b.q.y χ.d χ.i = χ.o.y χ.f
  bad : R1 b χ ∨ R2 b χ ∨ R3 b χ ∨ R4 s b χ
end
variable (P) in
/-- The longer word, and its calls under cm. -/
structure Omega' extends P.Omega where
  ak : ℕ → W
  (a v j : ℕ → ℕ)
def Omega'.call (Ω : P.Omega') (i : ℕ) : P.Cl :=
  P.ccall ⟨P.mkOw (Ω.ak i) (P.tg .nk (Ω.nk i)) (Ω.rcm i), P.tg .cv (P.rv (Ω.rcm i)), P.msk (Ω.v i) (P.rv (Ω.rcm i))⟩ (Ω.a i) (Ω.j i)
def Hit (b : P.Label) (Ω : P.Omega') : Prop := b.Sound ∧ ∃ i < b.x.f.sd.n, ∃ c, tieOf b.Z (Ω.call i) = some c ∧ c ≠ Ω.call i
def Wit.omega' (w : P.Wit) : P.Omega' :=
  ⟨w.omega, fun i => (w.op i).ak, fun i => (w.ins i).a, fun i => (w.ins i).v, fun i => (w.ins i).j⟩

/-- What a clean run shows: chain with ports, accounts 0 .. U-1, log, named openings. -/
structure View (P : Par W) where
  len : ℕ
  items : List P.Item
  U : ℕ
  A : ℕ → P.Acct
  lg : Log P
  named : List P.Opening
namespace View
variable (V : View P)
abbrev ch : List P.Mined := chain V.items
/-- Clear calls compared on omega bytes. -/
def wide : List P.Cl :=
  V.ch.flatMap (fun x => hcalls (pre V.ch x.f.l) (P.ix x.f.l)) ++ cmCalls V.items ++
  (List.range V.U).flatMap (fun b => P.kcalls (V.A b).vk (V.A b).uw) ++ V.named.flatMap (·.wide)
/-- Clear calls under nm, na and tx, compared on the 254 bits. -/
def short : List P.Cl :=
  V.items.flatMap (fun x => tieCalls x.1.f x.2) ++
  V.lg.flatMap (fun z => [.tx (z.2.sd (V.A z.1)), z.2.acall (V.A z.1)]) ++ V.named.flatMap (·.short)
/-- Accepted by the native rules, with ports that pass Tie. -/
structure Clean : Prop where
  valid : Valid V.len V.ch
  tr : Tr V.ch
  tie : ∀ x ∈ V.items, Tie x.1.f x.2
  approved : ∀ z ∈ V.lg, z.2.Ok
  fits : ∀ o ∈ V.named, o.Fits
def label (u : P.Item) : P.Label := ⟨stmt V.ch u.1.f, u.2, upto V.items u.1.f.l, True⟩
/-- The event False: a mined form has its label in Theta. -/
def Fls : Prop := ∃ u ∈ V.items, ¬ ∃ Ω, Val (V.label u) Ω
open Classical in
/-- The charge of slot i of form f, named with o and perhaps an account: read from output and log alone. -/
noncomputable def charge (f : P.Form) (i : ℕ) (o : P.Opening) (b : Option ℕ) : Option P.Charge :=
  (([0, 1] ×ˢ List.range (2 ^ P.dE)).find? fun z => decide ((if z.1 = 0 then f.nf0 i else f.nf1 i) = o.nf z.2)).map fun z =>
    ⟨i, z.1, z.2, o, (V.lg.find? fun z => decide (P.tid f.sd = P.tid (z.2.sd (V.A z.1)))).map (·.2.θ),
      b.map fun b => ((V.A b).vk, (V.A b).uw)⟩
/-- That charge has Ref. -/
def Flag (s : Bool) (u : P.Item) (i : ℕ) (o : P.Opening) (b : Option ℕ) : Prop :=
  ∃ χ, V.charge u.1.f i o b = some χ ∧ Ref s (V.label u) χ
/-- Some charge has Ref, over all slots, named openings and accounts. -/
def Flagged (s : Bool) : Prop := ∃ u ∈ V.items, ∃ i, ∃ o ∈ V.named, ∃ b : Option ℕ, (∀ a ∈ b, a < V.U) ∧ V.Flag s u i o b
/-- The clause of Dev that existence leaves. -/
def Astray (u : P.Item) (z : ℕ × P.Req) (i : ℕ) (o : P.Opening) : Prop :=
  P.tid u.1.f.sd = P.tid (z.2.sd (V.A z.1)) ∧ Shows u.1.f i o ∧ (z.2.plan (V.A z.1)).c i ≠ some o.cm
def Thf (Rev : ℕ → Prop) : Prop := ∃ b < V.U, ¬ Rev b ∧ ∃ o ∈ V.named, ∃ x ∈ V.ch, ∃ i, ThfAt V.A V.lg b o x.f i
def Forge (Rev : ℕ → Prop) : Prop :=
  ∃ b < V.U, ¬ Rev b ∧ ∃ o ∈ V.named, ∃ x ∈ V.items, ∃ i < x.1.f.sd.n, ForgeAt V.A V.lg b o x.1.f x.2 i
end View
end BindingLedger.Par
