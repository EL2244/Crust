import Extraction.Ledger
/-! The ledger with binding ports. Words W have 64 bytes, K 32 bytes, Cm omega bytes; names and numbers are naturals.
Inputs and outputs count from 0; families indexed by inputs or outputs are maps on the naturals, read below n.
pid, the ledger's fixed parameter identifier, is a constant of the encoding of calls. -/
namespace BindingLedger

/-- Signed data. rest holds branch, expiry and the transparent part; ents and chg are the memo. -/
structure Signed (Cm Rest Ent : Type) where
  n : ℕ
  vbal : ℤ
  rest : Rest
  outs : List Cm
  ents : List Ent
  chg : ℕ
  a : ℕ

/-- The four kinds of pin: nk, ow, cv, B. -/
inductive Tg where
  | nk | ow | cv | pl
  deriving DecidableEq
/-- ow: the pin of rcm, then ad = (ak, pin of nk) masked. B: the pin of theta, the masked numbers, the masked words c_i. -/
abbrev Ow (W S : Type) := S × W × S
abbrev Pb (W Hd S : Type) := S × Hd × List W

/-- The tagged calls of h, cut to 64 bytes; na is the call under the tag pn, which gives a. id is none (0) or some input. nd false / true: note tree / file. uw is the upgrade word. -/
inductive Call (W K S Hd Cm VK Id Rest Ent Dem : Type) where
  | pin (t : Tg) (r : K)
  | vk (v : VK)
  | kd (x uw : W)
  | ak (bl : K) (kd : W)
  | cm (ow : Ow W S) (tv : S) (a j x : ℕ)
  | k1 (nk : K) (c : Cm)
  | k2 (rc : K) (c : Cm)
  | nf (kx : K) (c : Cm) (f : ℕ)
  | dm (s : K) (f : ℕ)
  | nm (y : W)
  | na (B : Pb W Hd S) (ow : Ow W S) (tv : S) (id : Option Id) (n : ℕ)
  | tx (s : Signed Cm Rest Ent)
  | en (d : Dem)
  | ch (ok : K) (η : W)
  | pd (ok : K) (a : ℕ)
  | w1 (kx ν : K) (i : ℕ)
  | w2 (bl ν : K) (i : ℕ)
  | nd (file : Bool) (ht : ℕ) (l r : W)
  | fl (k0 k1 k2 k3 : ℕ)

/-- Parameters: an arbitrary h, cuts, formats, signer, delivery, time and capacity. -/
structure Par (W : Type) where
  (K Cm VK Sig Id Rest Ent Dem DK EK Text Coin S Hd : Type)
  [dCm : DecidableEq Cm] [dId : DecidableEq Id] [dW : DecidableEq W]
  h : Call W K S Hd Cm VK Id Rest Ent Dem → W
  /-- first omega bytes, first 32 bytes, first 7 bytes -/
  cut : W → Cm
  c32 : W → K
  c7 : W → ℕ
  c7_lt : ∀ x, c7 x < 2 ^ 56
  /-- 32 bytes as an integer, bit 255 cleared, bit 0 set: strictly between the sentinels 0 and top of a sorted list -/
  fmt : K → ℕ
  top : ℕ
  fmt_pos : ∀ k, 0 < fmt k
  fmt_lt : ∀ k, fmt k < top
  xor : K → K → K
  xor_cancel : ∀ a b, xor (xor a b) b = a
  sxor : Sig → Sig → Sig
  sxor_cancel : ∀ a b, sxor (sxor a b) b = a
  /-- the stream under tag st: any function -/
  st : K → Sig
  /-- tg t r is the pin of r, ky t r = (r', r''); the two fix the output of the call. num reads r' as a number;
  pa, sb, c24 mask ad, c_i and the numbers: any functions -/
  tg : Tg → K → S
  ky : Tg → K → K × K
  pin_h : ∀ t r r', tg t r = tg t r' → ky t r = ky t r' → h (.pin t r) = h (.pin t r')
  num : K → ℕ
  pa : K → W × S
  sb : K → ℕ → W
  wxor : W → W → W
  wxor_cancel : ∀ a b, wxor (wxor a b) b = a
  nxor : S → S → S
  nxor_cancel : ∀ a b, nxor (nxor a b) b = a
  c24 : K → Hd
  hxor : Hd → Hd → Hd
  hxor_cancel : ∀ a b, hxor (hxor a b) b = a
  /-- (w, cap, lmax) in 24 bytes, and back -/
  hd : ℕ × ℕ × ℕ → Hd
  unh : Hd → ℕ × ℕ × ℕ
  unh_hd : ∀ w c l, w < 2 ^ 51 → c < 2 ^ 51 → l < 2 ^ 56 → unh (hd (w, c, l)) = (w, c, l)
  Ver : VK → K → Sig → Prop
  Enc : EK → ℕ × K × Text → Coin → Ent
  Dec : DK → Ent → Option (ℕ × K × Text)
  dem : Ent → Dem
  J : ℕ
  (E γ Λ dE dN dF room : ℕ)
  E_pos : 0 < E
  lag : γ + Λ ≤ E
  fitN : E * room ≤ 2 ^ dN
  fitF : E * room / 3 < 2 ^ dF
  /-- the words 0 and (cm, beta, 1); beta has a field of X values -/
  zero : W
  leaf : Cm → ℕ → W
  X : ℕ
  X_ge : 2 ^ dE ≤ X
  leaf_inj : ∀ c c' β β', β < X → β' < X → leaf c β = leaf c' β' → c = c' ∧ β = β'
  leaf_ne : ∀ c β, leaf c β ≠ zero
  /-- transparent inputs named in the signed data; capacity of the type of (branch, n, l), if any;
  the remaining tests at height t (expiry, branch, transparent side) -/
  tins : Rest → List Id
  cap : Rest → ℕ → ℕ → Option ℕ
  ok : ℕ → Signed Cm Rest Ent → Bool
attribute [instance] Par.dCm Par.dId

namespace Par
variable {W : Type} (P : Par W)
abbrev Cl := Call W P.K P.S P.Hd P.Cm P.VK P.Id P.Rest P.Ent P.Dem
abbrev Sd := Signed P.Cm P.Rest P.Ent
/-- The first 32 bytes in the format fmt, which fixes two of the 256 bits and leaves the 254 bits. -/
def bits (x : W) : ℕ := P.fmt (P.c32 x)
def name (y : W) : ℕ := P.bits (P.h (.nm y))
def tid (s : P.Sd) : P.K := P.c32 (P.h (.tx s))
def idOf (s : P.Sd) : Option P.Id := (P.tins s.rest).head?
def kd (vk : P.VK) (uw : W) : W := P.h (.kd (P.h (.vk vk)) uw)
/-- The matrix binds: equal pins have equal r', r''. -/
def Bind : Prop := ∀ t r r', P.tg t r = P.tg t r' → P.ky t r = P.ky t r'
/-- nk', rcm', rv = rcm'', the pad rv', vx from v and v from vx. -/
def nks (nk : P.K) : P.K := (P.ky .nk nk).1
def rcs (rcm : P.K) : P.K := (P.ky .ow rcm).1
def rv (rcm : P.K) : P.K := (P.ky .ow rcm).2
def vpad (rv : P.K) : ℕ := P.num (P.ky .cv rv).1
def msk (v : ℕ) (rv : P.K) : ℕ := (v + P.vpad rv) % 2 ^ 51
def unm (x : ℕ) (rv : P.K) : ℕ := (x + (2 ^ 51 - P.vpad rv % 2 ^ 51)) % 2 ^ 51
def mkOw (ak : W) (N : P.S) (rcm : P.K) : Ow W P.S :=
  (P.tg .ow rcm, P.wxor ak (P.pa (P.rcs rcm)).1, P.nxor N (P.pa (P.rcs rcm)).2)
/-- The ports of one output. -/
structure Op where
  ow : Ow W P.S
  tv : P.S
  x : ℕ
def ccall (op : P.Op) (a j : ℕ) : P.Cl := .cm op.ow op.tv a j op.x
def com (op : P.Op) (a j : ℕ) : P.Cm := P.cut (P.h (P.ccall op a j))
def kx (nk rcm : P.K) (c : P.Cm) : P.K := P.xor (P.c32 (P.h (.k1 (P.nks nk) c))) (P.c32 (P.h (.k2 (P.rcs rcm) c)))
def yf (nk rcm : P.K) (c : P.Cm) (f : ℕ) : W := P.h (.nf (P.kx nk rcm c) c f)
/-- The word c: 0, or (cm, 0, 1). -/
def cw (c : Option P.Cm) : W := c.elim P.zero (P.leaf · 0)

structure Opening where
  kd : W
  (bl nk rcm : P.K)
  (v a j : ℕ)
/-- What B opens to. -/
structure Plan where
  θ : P.K
  n : ℕ
  c : ℕ → Option P.Cm
  (w cap lmax : ℕ)
/-- A form; nf1 is 0 (absent) when p = 0. -/
structure Form where
  sd : P.Sd
  (l fee : ℕ)
  cm0 : P.Cm
  (nf0 nf1 : ℕ → ℕ)
structure Stmt where
  f : P.Form
  rt : W
  R : List W
structure Ports where
  (y0 y1 : ℕ → W)
  B : Pb W P.Hd P.S
  out : ℕ → P.Op
  ν : P.K
  wr : ℕ → P.K
  ct : P.Sig
structure Read (W : Type) where
  (k0 k1 k2 k3 : ℕ)
  path : List (Bool × W)
structure InW where
  real : Bool
  (bl nk rcm : P.K)
  (v a j β : ℕ)
  s : P.K
  path : List (Bool × W)
  read : ℕ → Read W
structure Wit where
  vk : P.VK
  uw : W
  σ : P.Sig
  (k θ : P.K)
  (w cap lmax : ℕ)
  rv : ℕ → P.K
  v' : ℕ → ℕ
  ins : ℕ → P.InW
/-- A form with the height of its block. -/
structure Mined where
  t : ℕ
  f : P.Form
/-- A slot as the validator sees it. -/
structure Slot where
  (t e : ℕ)
  p : Bool
  (nf0 nf1 : ℕ)

variable {P}
namespace Opening
variable (o : P.Opening)
def ak : W := P.h (.ak o.bl o.kd)
def op : P.Op := ⟨P.mkOw o.ak (P.tg .nk o.nk) o.rcm, P.tg .cv (P.rv o.rcm), P.msk o.v (P.rv o.rcm)⟩
def cm : P.Cm := P.com o.op o.a o.j
def kx : P.K := P.kx o.nk o.rcm o.cm
def y (f : ℕ) : W := P.yf o.nk o.rcm o.cm f
def Fits : Prop := o.v < 2 ^ 51 ∧ o.a ≤ P.top ∧ o.j < 256
def nf (f : ℕ) : ℕ := P.name (o.y f)
def pad (ν : P.K) (i : ℕ) : P.K := P.xor (P.c32 (P.h (.w1 o.kx ν i))) (P.c32 (P.h (.w2 o.bl ν i)))
end Opening
def Plan.B (q : P.Plan) : Pb W P.Hd P.S :=
  (P.tg .pl q.θ, P.hxor (P.hd (q.w, q.cap, q.lmax)) (P.c24 (P.ky .pl q.θ).2),
    (List.range q.n).map fun i => P.wxor (P.cw (q.c i)) (P.sb (P.ky .pl q.θ).1 i))

/-! Time -/
variable (P)
def era (t : ℕ) : ℕ := t / P.E
def ix (l : ℕ) : ℕ := (l - P.γ) / P.E
def pb (l : ℕ) : Bool := decide (P.ix l < P.era (l + P.Λ - 1))

/-! Trees and files -/
def tn (tr : Bool) (lf : ℕ → W) : ℕ → ℕ → W
  | 0, p => lf p
  | d+1, p => P.h (.nd tr (d+1) (tn tr lf d (2*p)) (tn tr lf d (2*p+1)))
def up (tr : Bool) (ht : ℕ) (x : W) (z : Bool × W) : P.Cl := if z.1 then .nd tr (ht+1) z.2 x else .nd tr (ht+1) x z.2
/-- Climb from x at height ht; directions are free. -/
def climb (tr : Bool) : ℕ → W → List (Bool × W) → W
  | _, x, [] => x
  | ht, x, z :: zs => climb tr (ht+1) (P.h (P.up tr ht x z)) zs
def key (l : List ℕ) (j : ℕ) : ℕ := (0 :: l.mergeSort (fun a b => decide (a ≤ b))).getD j P.top
def fcall (l : List ℕ) (j : ℕ) : P.Cl := .fl (P.key l (3*j)) (P.key l (3*j+1)) (P.key l (3*j+2)) (P.key l (3*j+3))
def fileRoot (l : List ℕ) : W := P.tn true (fun j => P.h (P.fcall l j)) P.dF 0

variable {P}
def Form.cms (f : P.Form) : List P.Cm := f.cm0 :: f.sd.outs
def Mined.slot (x : P.Mined) (i : ℕ) : Slot := ⟨x.t, P.ix x.f.l, P.pb x.f.l, x.f.nf0 i, x.f.nf1 i⟩
def Mined.slots (x : P.Mined) : List Slot := (List.range x.f.sd.n).map x.slot
variable (P) in
/-- The name dated with the era of the block. -/
def filed (s : Slot) : ℕ := if P.era s.t = s.e then s.nf0 else s.nf1
variable (P) in
/-- Slot b, tested after the submission of a, is not refused on its account. -/
def Passes (a b : Slot) : Prop :=
  ¬ (P.era a.t = b.e ∧ P.filed a = b.nf0) ∧ ¬ (b.p = true ∧ P.era a.t = b.e + 1 ∧ P.filed a = b.nf1)
def pre (ch : List P.Mined) (l : ℕ) : List P.Mined := ch.filter (·.t < l)
def slots (ch : List P.Mined) : List Slot := ch.flatMap (·.slots)
def F (ch : List P.Mined) (f : ℕ) : List ℕ := ((slots ch).filter (P.era ·.t = f)).map P.filed
def notes (ch : List P.Mined) (β : ℕ) : List P.Cm := (ch.filter (P.era ·.t = β)).flatMap (·.f.cms)
def nleaf (ch : List P.Mined) (p : ℕ) : W :=
  ((notes ch (p / 2 ^ P.dN))[p % 2 ^ P.dN]?).elim P.zero (P.leaf · (p / 2 ^ P.dN))
def root (ch : List P.Mined) : W := P.tn false (nleaf ch) (P.dE + P.dN) 0
/-- The statement of a form over the history hs, and the one that the validator derives. -/
def onto (hs : List P.Mined) (f : P.Form) : P.Stmt :=
  ⟨f, root hs, (List.range (P.ix f.l)).map fun g => P.fileRoot (F hs g)⟩
def stmt (ch : List P.Mined) (f : P.Form) : P.Stmt := onto (pre ch f.l) f
def pool (ch : List P.Mined) : ℤ := - (ch.map fun x => x.f.sd.vbal + (x.f.fee : ℤ)).sum
def load (ch : List P.Mined) (t : ℕ) : ℕ := ((ch.filter (·.t = t)).map (·.f.sd.n)).sum

/-- Formats of signed data. -/
structure Fmt (s : P.Sd) : Prop where
  two : 2 ≤ s.n
  few : s.n ≤ 16
  vbal : s.vbal.natAbs < 2 ^ 51
  shape : s.outs.length + 1 = s.n
  ents : s.ents.length + 1 = s.n
  chg : s.chg < 2 ^ 56
  a : s.a < P.top
/-- The tests that read one form and its height. -/
structure Mined.Ok (x : P.Mined) : Prop where
  since : x.f.l ≤ x.t
  till : x.t < x.f.l + P.Λ
  fee0 : 0 < x.f.fee
  fee1 : x.f.fee < 2 ^ 51
  fmt : Fmt x.f.sd
  one : P.pb x.f.l = false → ∀ i < x.f.sd.n, x.f.nf1 i = 0
  eras : P.era x.t + 1 < 2 ^ P.dE
  ty : ∃ K, P.cap x.f.sd.rest x.f.sd.n x.f.l = some K ∧ P.ix x.f.l ≤ K
  ok : P.ok x.t x.f.sd = true
/-- The native rules of the unpruned validator on a chain of len blocks. -/
structure Valid (len : ℕ) (ch : List P.Mined) : Prop where
  sorted : ch.Pairwise (·.t ≤ ·.t)
  below : ∀ x ∈ ch, x.t < len
  each : ∀ x ∈ ch, x.Ok
  names : (slots ch).Pairwise P.Passes
  room : ∀ t, load ch t ≤ P.room
/-- What the proof uses of Tr. -/
structure Tr (ch : List P.Mined) : Prop where
  once : (ch.flatMap fun x => P.tins x.f.sd.rest).Nodup
  funded : ∀ x ∈ ch, x.f.sd.vbal < 0 → P.tins x.f.sd.rest ≠ []

/-! The relation -/
def Read.Gap (r : Read W) (x : ℕ) : Prop := (r.k0 < x ∧ x < r.k1) ∨ (r.k1 < x ∧ x < r.k2) ∨ (r.k2 < x ∧ x < r.k3)
variable (P) in
def Read.Fits (r : Read W) : Prop := r.k0 ≤ P.top ∧ r.k1 ≤ P.top ∧ r.k2 ≤ P.top ∧ r.k3 ≤ P.top
variable (P) in
def rcall (r : Read W) : P.Cl := .fl r.k0 r.k1 r.k2 r.k3
namespace Wit
variable (w : P.Wit)
def op (i : ℕ) : P.Opening :=
  ⟨P.kd w.vk w.uw, (w.ins i).bl, (w.ins i).nk, (w.ins i).rcm, (w.ins i).v, (w.ins i).a, (w.ins i).j⟩
def c (i : ℕ) : Option P.Cm := if (w.ins i).real then some (w.op i).cm else none
def ycall (i f : ℕ) : P.Cl := if (w.ins i).real then .nf (w.op i).kx (w.op i).cm f else .dm (w.ins i).s f
def plan (n : ℕ) : P.Plan := ⟨w.θ, n, w.c, w.w, w.cap, w.lmax⟩
end Wit
structure Rel (x : P.Stmt) (q : P.Ports) (w : P.Wit) : Prop where
  path : ∀ i < x.f.sd.n, (w.ins i).real = true → (w.ins i).β < P.X ∧ (w.ins i).path.length = P.dE + P.dN ∧
    P.climb false 0 (P.leaf (w.op i).cm (w.ins i).β) (w.ins i).path = x.rt
  y0 : ∀ i < x.f.sd.n, q.y0 i = P.h (w.ycall i (P.ix x.f.l))
  y1 : ∀ i < x.f.sd.n, q.y1 i = if P.pb x.f.l then P.h (w.ycall i (P.ix x.f.l + 1)) else P.zero
  dummy : ∀ i < x.f.sd.n, (w.ins i).real = false → (w.ins i).v = 0
  fits : ∀ i < x.f.sd.n, (w.ins i).real = true → (w.op i).Fits
  read : ∀ i < x.f.sd.n, (w.ins i).real = true → ∀ f, (w.ins i).β ≤ f → f < P.ix x.f.l →
    ((w.ins i).read f).Gap ((w.op i).nf f) ∧ ((w.ins i).read f).Fits P ∧ ((w.ins i).read f).path.length = P.dF ∧
    x.R[f]? = some (P.climb true 0 (P.h (P.rcall ((w.ins i).read f))) ((w.ins i).read f).path)
  outs : ∀ j < x.f.sd.n, (q.out j).tv = P.tg .cv (w.rv j) ∧ (q.out j).x = P.msk (w.v' j) (w.rv j) ∧ w.v' j < 2 ^ 51
  chg : w.v' 0 + x.f.fee = w.w
  fee : x.f.fee ≤ w.cap
  cap : w.cap ≤ w.w
  wlt : w.w < 2 ^ 51
  last : x.f.l ≤ w.lmax
  lmx : w.lmax < 2 ^ 56
  bal : (∑ i ∈ Finset.range x.f.sd.n, (w.ins i).v : ℕ) =
    ((∑ j ∈ Finset.Ico 1 x.f.sd.n, w.v' j : ℕ) : ℤ) + w.w + x.f.sd.vbal
  B : q.B = (w.plan x.f.sd.n).B
  ver : P.Ver w.vk (P.tid x.f.sd) w.σ
  ct : q.ct = P.sxor w.σ (P.st w.k)
  wr : ∀ i < x.f.sd.n, (w.ins i).real = true → q.wr i = P.xor w.k ((w.op i).pad q.ν i)
def acall (f : P.Form) (q : P.Ports) : P.Cl := .na q.B (q.out 0).ow (q.out 0).tv (P.idOf f.sd) f.sd.n
structure Tie (f : P.Form) (q : P.Ports) : Prop where
  n0 : ∀ i < f.sd.n, f.nf0 i = P.name (q.y0 i)
  n1 : P.pb f.l = true → ∀ i < f.sd.n, f.nf1 i = P.name (q.y1 i)
  a : f.sd.a = P.bits (P.h (acall f q))
  outs : f.cms = (List.range f.sd.n).map fun j => P.com (q.out j) f.sd.a j
  x : ∀ j < f.sd.n, (q.out j).x < 2 ^ 51
  len : q.B.2.2.length = f.sd.n

/-! The history with ports, the word Omega and its test -/
variable (P) in
abbrev Item := P.Mined × P.Ports
variable (P) in
/-- A form and an index: an output (a leaf) or an input (a slot). -/
abbrev Leaf := P.Item × ℕ
abbrev chain (Z : List P.Item) : List P.Mined := Z.map (·.1)
def upto (Z : List P.Item) (l : ℕ) : List P.Item := Z.filter (·.1.t < l)
def leaves (Z : List P.Item) : List P.Leaf := Z.flatMap fun y => (List.range y.1.f.sd.n).map (y, ·)
def Leaf.op (z : P.Leaf) : P.Op := z.1.2.out z.2
def Leaf.cm (z : P.Leaf) : P.Cm := P.com z.op z.1.1.f.sd.a z.2
/-- The history repeats a cm. -/
def Rep (Z : List P.Item) : Prop := ¬ ((leaves Z).map (·.cm)).Nodup
variable (P) in
structure Omega where
  θ : P.K
  (nk rcm rv : ℕ → P.K)
/-- What theta reads from B: (w, cap, lmax) and the word c_i. -/
def Ports.nums (q : P.Ports) (θ : P.K) : ℕ × ℕ × ℕ := P.unh (P.hxor q.B.2.1 (P.c24 (P.ky .pl θ).2))
def Ports.c (q : P.Ports) (θ : P.K) (i : ℕ) : W := P.wxor (q.B.2.2.getD i P.zero) (P.sb (P.ky .pl θ).1 i)
namespace Omega
variable (Ω : P.Omega) (Z : List P.Item) (q : P.Ports)
abbrev nums : ℕ × ℕ × ℕ := q.nums Ω.θ
abbrev c (i : ℕ) : W := q.c Ω.θ i
/-- The leaf that c_i names; values unmasked. -/
def leaf (i : ℕ) : Option P.Leaf := (leaves Z).find? fun z => @decide _ (P.dW (P.cw (some z.cm)) (Ω.c q i))
def vin (i : ℕ) : ℕ := (Ω.leaf Z q i).elim 0 fun z => P.unm z.op.x (P.rv (Ω.rcm i))
def vout (j : ℕ) : ℕ := P.unm (q.out j).x (Ω.rv j)
end Omega
/-- nk and rcm open the ports op. -/
structure Opens (op : P.Op) (nk rcm : P.K) : Prop where
  tag : op.ow.1 = P.tg .ow rcm
  N : P.nxor op.ow.2.2 (P.pa (P.rcs rcm)).2 = P.tg .nk nk
  tv : op.tv = P.tg .cv (P.rv rcm)
structure Val0 (Z : List P.Item) (f : P.Form) (q : P.Ports) (Ω : P.Omega) : Prop where
  tag : q.B.1 = P.tg .pl Ω.θ
  there : ∀ i < f.sd.n, Ω.c q i ≠ P.zero → (Ω.leaf Z q i).isSome
  opens : ∀ i < f.sd.n, ∀ z, Ω.leaf Z q i = some z → Opens z.op (Ω.nk i) (Ω.rcm i)
  y0 : ∀ i < f.sd.n, ∀ z, Ω.leaf Z q i = some z → q.y0 i = P.yf (Ω.nk i) (Ω.rcm i) z.cm (P.ix f.l)
  y1 : ∀ i < f.sd.n, ∀ z, Ω.leaf Z q i = some z → P.pb f.l = true → q.y1 i = P.yf (Ω.nk i) (Ω.rcm i) z.cm (P.ix f.l + 1)
  gap : ∀ i < f.sd.n, ∀ z, Ω.leaf Z q i = some z → ∀ g, P.era z.1.1.t ≤ g → g < P.ix f.l →
    P.name (P.yf (Ω.nk i) (Ω.rcm i) z.cm g) ∉ F (chain Z) g
  tv : ∀ j < f.sd.n, (q.out j).tv = P.tg .cv (Ω.rv j)
  chg : Ω.vout q 0 + f.fee = (Ω.nums q).1
  fee : f.fee ≤ (Ω.nums q).2.1
  cap : (Ω.nums q).2.1 ≤ (Ω.nums q).1
  wlt : (Ω.nums q).1 < 2 ^ 51
  last : f.l ≤ (Ω.nums q).2.2
  bal : (∑ i ∈ Finset.range f.sd.n, Ω.vin Z q i : ℕ) =
    ((∑ j ∈ Finset.Ico 1 f.sd.n, Ω.vout q j : ℕ) : ℤ) + (Ω.nums q).1 + f.sd.vbal
variable (P) in
structure Label where
  x : P.Stmt
  q : P.Ports
  Z : List P.Item
  /-- Z's tables are those that branch, n, l fix on its matrix, and e ≤ K -/
  ty : Prop
/-- wide: what the byte widths of Z give. -/
structure Label.Sound (b : P.Label) : Prop where
  ty : b.ty
  fmt : Fmt b.x.f.sd
  eras : P.ix b.x.f.l + 1 < 2 ^ P.dE
  tie : ∀ y ∈ b.Z, Tie y.1.f y.2
  roots : b.x = onto (chain b.Z) b.x.f
  wide : (∀ y ∈ b.Z, y.1.f.sd.n ≤ 256) ∧ ∀ g, ∀ y ∈ F (chain b.Z) g, y ≤ P.top
def Label.Plain (b : P.Label) : Prop := b.Sound ∧ ¬ Rep b.Z
def Val (b : P.Label) (Ω : P.Omega) : Prop := ¬ b.Plain ∨ Val0 b.Z b.x.f b.q Ω
/-- The word of a witness: a projection. -/
def Wit.omega (w : P.Wit) : P.Omega := ⟨w.θ, fun i => (w.ins i).nk, fun i => (w.ins i).rcm, w.rv⟩

/-! Device and Scan -/
variable (P)
structure Acct where
  vk : P.VK
  uw : W
  (bl nk : ℕ → P.K)
  dk : ℕ → P.DK
  ek : ℕ → P.EK
  ok : P.K
inductive Out where
  | pay (ak : W) (N : P.S) (ek : P.EK) (v : ℕ) (rcm : P.K) (text : P.Text) (coin : P.Coin)
  | fill (ow : Ow W P.S) (rv : P.K) (e : P.Ent)
structure InR where
  u : ℕ
  rcm : P.K
  (v a j : ℕ)
/-- A request; outs j is read for 1 ≤ j < n. -/
structure Req where
  n : ℕ
  vbal : ℤ
  rest : P.Rest
  θ : P.K
  (w cap lmax : ℕ)
  ins : ℕ → Option P.InR
  outs : ℕ → P.Out
variable {P}
def Acct.kd (A : P.Acct) : W := P.kd A.vk A.uw
def Acct.ak (A : P.Acct) (u : ℕ) : W := P.h (.ak (A.bl u) A.kd)
def Acct.N (A : P.Acct) (u : ℕ) : P.S := P.tg .nk (A.nk u)
def Acct.op (A : P.Acct) (r : P.InR) : P.Opening := ⟨A.kd, A.bl r.u, A.nk r.u, r.rcm, r.v, r.a, r.j⟩
def Acct.rcm0 (A : P.Acct) (e : P.Ent) : P.K := P.c32 (P.h (.ch A.ok (P.h (.en (P.dem e)))))
def Acct.pad (A : P.Acct) (a : ℕ) : ℕ := P.c7 (P.h (.pd A.ok a))
def Out.ow : P.Out → Ow W P.S
  | .pay ak N _ _ rcm _ _ => P.mkOw ak N rcm
  | .fill x _ _ => x
def Out.v : P.Out → ℕ
  | .pay _ _ _ v _ _ _ => v
  | .fill _ _ _ => 0
def Out.rv : P.Out → P.K
  | .pay _ _ _ _ rcm _ _ => P.rv rcm
  | .fill _ r _ => r
def Out.op (o : P.Out) : P.Op := ⟨o.ow, P.tg .cv o.rv, P.msk o.v o.rv⟩
def Out.ent : P.Out → P.Ent
  | .pay _ _ ek v rcm text coin => P.Enc ek (v, rcm, text) coin
  | .fill _ _ e => e
namespace Req
variable (r : P.Req) (A : P.Acct)
def rcm0 : P.K := A.rcm0 (r.outs 1).ent
/-- The opening of B that the device computes and logs. -/
def plan : P.Plan := ⟨r.θ, r.n, fun i => (r.ins i).map fun z => (A.op z).cm, r.w, r.cap, r.lmax⟩
def acall : P.Cl :=
  .na (r.plan A).B (P.mkOw (A.ak 0) (A.N 0) (r.rcm0 A)) (P.tg .cv (P.rv (r.rcm0 A))) (P.tins r.rest).head? r.n
def a : ℕ := P.bits (P.h (r.acall A))
/-- The signed data that the device computes. -/
def sd : P.Sd :=
  ⟨r.n, r.vbal, r.rest, (List.range' 1 (r.n - 1)).map fun j => P.com (r.outs j).op (r.a A) j,
    (List.range' 1 (r.n - 1)).map fun j => (r.outs j).ent, r.w ^^^ A.pad (r.a A), r.a A⟩
def vin (i : ℕ) : ℕ := (r.ins i).elim 0 (·.v)
/-- The tests of Approve. -/
structure Ok : Prop where
  two : 2 ≤ r.n
  few : r.n ≤ 16
  cap : r.cap ≤ r.w
  wlt : r.w < 2 ^ 51
  lmx : r.lmax < 2 ^ 56
  vbal : r.vbal.natAbs < 2 ^ 51
  vin : ∀ i < r.n, ∀ z, r.ins i = some z → z.v < 2 ^ 51 ∧ z.a ≤ P.top ∧ z.j < 256
  vout : ∀ j < r.n, (r.outs j).v < 2 ^ 51
  bal : (∑ i ∈ Finset.range r.n, r.vin i : ℕ) = ((∑ j ∈ Finset.Ico 1 r.n, (r.outs j).v : ℕ) : ℤ) + r.w + r.vbal
/-- The change at a given fee. -/
def change (fee : ℕ) : P.InR := ⟨0, r.rcm0 A, r.w - fee, r.a A, 0⟩
end Req
/-- The trials of Scan on one form: Dec under dk_u on entry j, and the change trial. -/
def Acct.trials (A : P.Acct) (f : P.Form) : List P.InR :=
  (f.sd.ents.zipIdx 1).flatMap (fun z => (List.range P.J).filterMap fun u =>
    (P.Dec (A.dk u) z.1).map fun m => ⟨u, m.2.1, m.1, f.sd.a, z.2⟩) ++
  if f.fee ≤ f.sd.chg ^^^ A.pad f.sd.a ∧ f.sd.chg ^^^ A.pad f.sd.a < 2 ^ 51 then
  (f.sd.ents.head?.map fun e => ⟨0, A.rcm0 e, (f.sd.chg ^^^ A.pad f.sd.a) - f.fee, f.sd.a, 0⟩).toList else []
def Acct.scan (A : P.Acct) (ch : List P.Mined) : List P.InR :=
  ch.flatMap fun x => (A.trials x.f).filter fun z => decide (z.v < 2 ^ 51 ∧ x.f.cms[z.j]? = some (A.op z).cm)
end Par
end BindingLedger
