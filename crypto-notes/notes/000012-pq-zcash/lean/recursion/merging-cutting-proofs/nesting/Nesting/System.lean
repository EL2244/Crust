import Nesting.Strings
import Extraction.SixRoundNode
/-! The compiled node and the small leaf, as one system of types. -/
open Finset Classical
open Polynomial hiding funext
set_option linter.unusedSectionVars false
namespace TapeTheorems.Nesting
open NodeRounds CompiledLine CompiledLine.Car
variable {B K' K J I1 I2 A2 E σ Q : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K]
  [Algebra B K'] [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype J]
  [Fintype I1] [Fintype I2] [Nonempty I1] [Nonempty I2] [Fintype A2] [Fintype E] [Fintype σ] [Fintype Q] {k1 k2 : ℕ}
  (S : NodeRounds.Sys F2 B K J (I1 × I2) (Fin (k1 + 1)) A2 (Fin (k2 + 1)) E σ Q)

/-- The symbols of the six messages: port and subroots; g; P_1, P'; P_2; J, v; g'. -/
def Dm (Hs G G' : Type) (nr : ℕ) : ℕ → Type
  | 0 => Option (Fin (nr + 1)) × Hs
  | 1 => Fin (S.k + S.r) × G'
  | 2 => Fin S.cb × (Fin ((S.d + 1) * (Fintype.card (Fin (k1 + 1)) - 1) + 1) ⊕ Fin (Fintype.card (Fin (k1 + 1)) - 1 + 1)) × G
  | 3 => Fin S.cb × Fin ((S.d + 1) * (Fintype.card A2 - 1) + 1) × G
  | 4 => Fin S.cb × (Fin (2 * S.m - 2 + 1) ⊕ Fin S.k) × G
  | 5 => Fin (S.k - 1 + S.w + 1)
  | _ => Empty
variable (K') in
/-- The format. A hash value has symbols H × G, packed by κ. Message i takes nb i + 1 blocks and a column nc + 1; pl and pc place
their symbols, and cm, cc give the rest (tails, tags, padding). A one-block string holds two hash values at the places two,
under one of six tags. A digest drops the symbol jl. Paths have dp steps up to one of nr + 1 subroots. -/
structure Fmt where
  (Rt Cp H G G' : Type)
  [fR : Fintype Rt] [fC : Fintype Cp] [fH : Fintype H] [fG : Fintype G] [fG' : Fintype G']
  p : St B K Rt Cp → St B K Rt Cp
  κ : Module.Basis G B K
  κ' : Module.Basis G' B K'
  two : Bool × H × G ↪ Rt
  oi : H × G → Rt
  jl : H × G
  one : B
  (nr dp da dl nc : ℕ)
  nb : ℕ → ℕ
  pl : ∀ i, Dm S (H × G) G G' nr i ↪ Fin (nb i + 1) × Rt
  cm : ∀ i, Fin (nb i + 1) × Rt → B
  pc : I1 × I2 ↪ Fin (nc + 1) × Rt
  cc : Fin (nc + 1) × Rt → B
  tg : Fin 6 → Rt → B
  ix : S.Dom ↪ ℕ
  ix_lt : ∀ x, ix x < (nr + 1) * 2 ^ dp
  /-- the leaf's calls stand where a node's slot has path steps -/
  lf : Fin (dl + 1) ⊕ Fin 3 ↪ Q × Fin dp
  c0 : Fin S.cb
  st_ne : ∀ q, (S.St q).Nonempty
  th_ne : S.Th.Nonempty
attribute [instance] Fmt.fR Fmt.fC Fmt.fH Fmt.fG Fmt.fG'

namespace Fmt
variable {S} (F : Fmt K' S)
abbrev Hash := F.H × F.G → B
abbrev D := Dm S (F.H × F.G) F.G F.G' F.nr
/-- The hash h, on padded strings; the digest; h° -/
def h (l : List (F.Rt → B)) : F.Hash := fun j => (absorb F.p 0 l).1 (F.oi j)
def cut (v : F.Hash) (j : {j // j ≠ F.jl}) : B := v j
noncomputable def circ (v : F.Hash) : F.Hash := Function.update v F.jl F.one
noncomputable def blocks {X : Type} {n : ℕ} (pl : X ↪ Fin (n + 1) × F.Rt) (cs : Fin (n + 1) × F.Rt → B) (d : X → B) :
    List (F.Rt → B) := List.ofFn fun x r => Function.extend pl d cs (x, r)
noncomputable def pair (t : Fin 6) (x : F.Hash × F.Hash) : List (F.Rt → B) :=
  [Function.extend F.two (fun z => cond z.1 x.2 x.1 z.2) (F.tg t)]
abbrev Msg := Σ i : ℕ, F.D (i + 1) → B
noncomputable def get (m : F.Msg) (i : ℕ) : F.D (i + 1) → B := if h : m.1 = i then h ▸ m.2 else 0
/-- τ_i extends the padded τ_(i-1). -/
noncomputable def enc : Tau F.Hash (Fin (F.nr + 1) → F.Hash) F.Msg → List (F.Rt → B)
  | .first y rt => F.blocks (F.pl 0) (F.cm 0) fun z => z.1.elim y rt z.2
  | .next τ m => enc τ ++ F.blocks (F.pl (m.1 + 1)) (F.cm _) m.2

/-- A string of two halves with its selector. -/
abbrev Pr := (F.Hash × F.Hash) × F2
noncomputable def pick (s : F.Pr) : F.Hash := if s.2 = 0 then s.1.1 else s.1.2
noncomputable def hp (t : Fin 6) (s : F.Pr) : F.Hash := F.h (F.pair t s.1)
/-- The predicate on anchors: a path (inl), the pair (st, sp) (inr false), and the old and new anchors (inr true). -/
def Anchors (y' y : F.Hash) (s : Fin (F.da + 1) ⊕ Bool → F.Pr) : Prop :=
  (∀ j : Fin F.da, F.pick (s (.inl j.succ)) = F.circ (F.hp 1 (s (.inl j.castSucc)))) ∧
  (s (.inr false)).1.2 = F.circ (F.hp 1 (s (.inl (Fin.last _)))) ∧ (s (.inr true)).1.2 = F.circ (F.hp 2 (s (.inr false))) ∧
  (s (.inr true)).1.1 = F.pick (s (.inl 0)) ∧ (s (.inr true)).1.1 = y' ∧ y' = F.circ y' ∧ F.pick (s (.inr true)) = y
/-- The small leaf's relation: the key (inr 0, and again inr 1), a hidden path (inl), and the pair (st, sp) (inr 2). -/
def Spend (x y : F.Hash) (w : Fin (F.dl + 1) ⊕ Fin 3 → F.Pr) : Prop :=
  (∀ j : Fin F.dl, F.pick (w (.inl j.succ)) = F.hp 5 (w (.inl j.castSucc))) ∧
  F.hp 3 (w (.inr 0)) = x ∧ (w (.inr 1)).1.1 = (w (.inr 0)).1.1 ∧ (w (.inr 1)).1.2 = (w (.inr 0)).1.2 ∧
  F.pick (w (.inl 0)) = F.hp 4 (w (.inr 1)) ∧ (w (.inr 2)).1.1 = F.hp 5 (w (.inl (Fin.last _))) ∧ F.circ (F.hp 2 (w (.inr 2))) = y

/-! ### The calls of a slot -/
/-- Blocks of the messages, blocks of the opened columns, path steps, and the strings of the predicate. -/
abbrev Ca := (Σ i : Fin 6, Fin (F.nb i + 1)) ⊕ (Q × Fin (F.nc + 1)) ⊕ (Q × Fin F.dp) ⊕ (Fin (F.da + 1) ⊕ Bool)
def prev : F.Ca → Option F.Ca
  | .inl ⟨i, x⟩ => Fin.cases (Fin.cases none (fun i' => some (.inl ⟨i'.castSucc, Fin.last _⟩)) i)
      (fun x' => some (.inl ⟨i, x'.castSucc⟩)) x
  | .inr (.inl (q, x)) => Fin.cases none (fun x' => some (.inr (.inl (q, x'.castSucc)))) x
  | _ => none
abbrev V := F.Ca × Bool × F.Rt
def pm (i : ℕ) (d : F.D i) (h : i < 6 := by omega) : F.V := (.inl ⟨⟨i, h⟩, (F.pl i d).1⟩, false, (F.pl i d).2)
def hf (x : F.Ca) (b : Bool) (j : F.H × F.G) : F.V := (x, false, F.two (b, j))
def ou (x : F.Ca) (j : F.H × F.G) : F.V := (x, true, F.oi j)
def step (q : Q) (l : Fin F.dp) : F.Ca := .inr (.inr (.inl (q, l)))
def lev (q : Q) : Fin (F.dp + 1) → F.Ca := Fin.cases (.inr (.inl (q, Fin.last _))) (F.step q)
abbrev T := Tm B F.Ca F.Rt F.H F.G
def sy (v : F.H × F.G → F.V) : F.T := (fun j => .inl (v j), none)
noncomputable def cy (v : F.H × F.G → F.V) : F.T := (fun j => if j = F.jl then .inr F.one else .inl (v j), none)
def se (x : F.Ca) : F.T := (fun j => .inl (F.hf x false j), some x)
def lo (a : Fin (F.da + 1) ⊕ Bool) : F.Ca := .inr (.inr (.inr a))
noncomputable def anchors : Small B F.Ca F.Rt F.H F.G (Fin (F.da + 1) ⊕ Bool) (Fin F.da ⊕ Fin 6) where
  ι := F.lo
  tg := Sum.elim (fun _ => F.tg 1) fun _ => F.tg 2
  cond := Sum.elim (fun j => (F.se (F.lo (.inl j.succ)), some (F.cy (F.ou (F.lo (.inl j.castSucc))))))
    ![(F.sy (F.hf (F.lo (.inr false)) true), some (F.cy (F.ou (F.lo (.inl (Fin.last _)))))),
      (F.sy (F.hf (F.lo (.inr true)) true), some (F.cy (F.ou (F.lo (.inr false))))),
      (F.sy (F.hf (F.lo (.inr true)) false), some (F.se (F.lo (.inl 0)))),
      (F.sy (F.hf (F.lo (.inr true)) false), some (F.sy fun j => F.pm 0 (none, j))),
      (F.sy fun j => F.pm 0 (none, j), some (F.cy fun j => F.pm 0 (none, j))), (F.se (F.lo (.inr true)), none)]
def le (a : Fin (F.dl + 1) ⊕ Fin 3) : F.Ca := F.step (F.lf a).1 (F.lf a).2
noncomputable def spend (x : F.Hash) : Small B F.Ca F.Rt F.H F.G (Fin (F.dl + 1) ⊕ Fin 3) (Fin F.dl ⊕ Fin 6) where
  ι := F.le
  tg := Sum.elim (fun _ => F.tg 5) ![F.tg 3, F.tg 4, F.tg 2]
  cond := Sum.elim (fun j => (F.se (F.le (.inl j.succ)), some (F.sy (F.ou (F.le (.inl j.castSucc))))))
    ![(F.sy (F.ou (F.le (.inr 0))), some (fun j => .inr (x j), none)),
      (F.sy (F.hf (F.le (.inr 1)) false), some (F.sy (F.hf (F.le (.inr 0)) false))),
      (F.sy (F.hf (F.le (.inr 1)) true), some (F.sy (F.hf (F.le (.inr 0)) true))),
      (F.se (F.le (.inl 0)), some (F.sy (F.ou (F.le (.inr 1))))),
      (F.sy (F.hf (F.le (.inr 2)) false), some (F.sy (F.ou (F.le (.inl (Fin.last _)))))), (F.cy (F.ou (F.le (.inr 2))), none)]
/-- Constants: tails, tags and padding of messages, columns and path steps; digests. Ties: the steps of the paths. -/
abbrev Tc := (Σ i : Fin 6, {z // z ∉ Set.range (F.pl i)}) ⊕ (Q × {z // z ∉ Set.range F.pc}) ⊕
  ((Q × Fin F.dp) × {r // r ∉ Set.range F.two}) ⊕ (Fin 6 × {j // j ≠ F.jl})
abbrev Tt := Q × Fin (F.dp + 1) × F.H × F.G
abbrev C2 := SmallC F.two (Fin (F.da + 1) ⊕ Bool) (Fin F.da ⊕ Fin 6) ⊕ SmallC F.two (Fin (F.dl + 1) ⊕ Fin 3) (Fin F.dl ⊕ Fin 6)
abbrev Cn := (((Fin S.cb × Fin 5) ⊕ Unit ⊕ (Q × Bool)) ⊕ F.Tc ⊕ F.Tt) ⊕ F.C2
noncomputable def sh : Shape S F.Ca Unit (Fin S.cb) F.Cn := more F.C2 (shape S F.Tc F.Tt F.prev (F.lo (.inr true)))

/-! ### Carriers -/
/-- A header: the statement (leaf); names, types (true for a leaf) and sizes of the slots, and the height (node). -/
structure Hd (Lk : Type) where
  x : F.Hash
  nm : Fin S.cb → Lk
  kind : Fin S.cb → Bool
  sz : Fin S.cb → ℕ
  ht : ℕ
/-- One challenge set for all rounds; round i reads part i. -/
def Chal (_ : Fmt K' S) := (Fin (S.r + 1) → (I1 → K') × (I2 → K')) × ((σ → K) × (Fin (k1 + 1) → K) × (Fin (k2 + 1) → K)) × (K × K) × K ×
  (S.Th × K × K) × ∀ q, S.St q
noncomputable instance : Fintype F.Chal := by unfold Chal; infer_instance
noncomputable instance : Inhabited F.Chal :=
  ⟨(0, 0, 0, 0, (⟨_, F.th_ne.choose_spec⟩, 0), fun q => ⟨_, (F.st_ne q).choose_spec⟩)⟩
variable (Lk : Type) [Fintype Lk] [Nonempty Lk]
noncomputable abbrev car : Car where
  Ty := Bool
  Hd := F.Hd Lk
  Sl := Fin S.cb
  Port := F.Hash
  Msg := F.Msg
  Cl := (Fin S.cb → K) × ℕ
  Sym := I1 × I2 → B
  Salt := Unit
  Chal := F.Chal
  NV := K
  Wit := Fin (F.dl + 1) ⊕ Fin 3 → F.Pr
  Str := List (F.Rt → B)
  Hash := F.Hash
  Root := Fin (F.nr + 1) → F.Hash
  Dig := {j // j ≠ F.jl} → B
  Link := Lk
  K := K
  Word := Fin (k1 + 1) × Fin (k2 + 1) → K
  inhSym := ⟨0⟩
  inhWord := ⟨0⟩
  inhPort := ⟨0⟩
noncomputable def pos (ρ : F.Chal) (q : Q) : ℕ := F.ix (ρ.2.2.2.2.2 q)
variable {Lk}
noncomputable def cst (r : (F.car Lk).Rec) : F.Tc → F.V × B
  | .inl ⟨i, z⟩ => ((.inl ⟨i, z.1.1⟩, false, z.1.2), F.cm i z)
  | .inr (.inl (q, z)) => ((.inr (.inl (q, z.1.1)), false, z.1.2), F.cc z)
  | .inr (.inr (.inl (x, z))) => ((F.step x.1 x.2, false, z), F.tg 0 z)
  | .inr (.inr (.inr (i, j))) => (F.ou (.inl ⟨i, Fin.last _⟩) j, (r.st i).d j)
noncomputable def tie (ρ : F.Chal) (t : F.Tt) : F.V × F.V := (F.ou (F.lev t.1 t.2.1) t.2.2,
  Fin.lastCases (F.pm 0 (some (Fin.ofNat _ (F.pos ρ t.1 / 2 ^ F.dp)), t.2.2))
    (fun l => F.hf (F.step t.1 l) (F.pos ρ t.1 / 2 ^ (l : ℕ) % 2 ≠ 0) t.2.2) t.2.1)
/-- What the blocks bl hold: message i, the strings with selectors at calls ι, and the body of a child with last challenge ρ. -/
noncomputable def rdm (bl : F.Ca → F.Rt → B) (i : ℕ) (d : F.D i) : B :=
  if h : i < 6 then bl (F.pm i d h).1 (F.pm i d h).2.2 else 0
def strs {X : Type} (ι : X → F.Ca) (z : (F.Ca → F.Rt → B) × (F.Ca → F2)) (x : X) : F.Pr :=
  ((fun j => z.1 (ι x) (F.two (false, j)), fun j => z.1 (ι x) (F.two (true, j))), z.2 (ι x))
noncomputable def qf (ρ : F.Chal) (a : ℕ) : Option Q := Function.partialInv (F.pos ρ) a
variable (Lk) in
noncomputable def body (ρ : F.Chal) (bl : F.Ca → F.Rt → B) : (F.car Lk).Body where
  y j := F.rdm bl 0 (none, j)
  rt n j := F.rdm bl 0 (some n, j)
  m i := ⟨i - 1, F.rdm bl _⟩
  col a := (F.qf ρ a).elim 0 fun q i => bl (.inr (.inl (q, (F.pc i).1))) (F.pc i).2
  salt _ := ()
  path a := (F.qf ρ a).elim [] fun q => List.ofFn fun l j => bl (F.step q l) (F.two (a / 2 ^ (l : ℕ) % 2 = 0, j))
end Fmt

/-- The gates hold the permutation, and the shape of Check with the predicate fits every slot, on rows of its own. -/
structure Kit (F : Fmt K' S) where
  (Rr Ep JK Sp : Type)
  [fR : Fintype Rr] [fE : Fintype Ep] [fJ : Fintype JK] [fS : Fintype Sp]
  h : Holds S F.p (hw F.κ F.two) Rr Ep
  L : ∀ c, Fits F.Ca Unit (Fin S.cb) F.Cn h c JK Sp
  ok : S.OK
  r1 : 1 ≤ S.r
  tr : S.tr = Algebra.trace F2 B
  co : ∀ c, S.co c = (L c).co
  U : ∀ c, S.U c = (L c).U F.sh
  apart : ∀ c c' x x', (L c).pr x = (L c').pr x' → c = c'
attribute [instance] Kit.fR Kit.fE Kit.fJ Kit.fS
/-- The numbers of the analysis: Read's lines and draws (as a function of α_c), weights, caps, grinding, work factors. -/
structure Num (K : Type) where
  (l1 l2 l3 : ℕ)
  z1 : Fin l1 → K
  z2 : Fin l2 → K
  z3 : Fin l3 → K
  (ν1 ν2 ν3 : ℝ → ℕ)
  (α0 δ wb W W' : ℝ)
  (Nb hb e : ℕ)
  b : ℕ → ℕ

namespace Kit
variable {S} {F : Fmt K' S} (N : Kit S F) {Lk : Type} [Fintype Lk] [Nonempty Lk]
/-- Which pack of the port stands on the right of a condition. A leaf uses its slot c0 only. -/
noncomputable def u (id : Bool) (c : Fin S.cb) : F.C2 → Option F.H :=
  cond id (if c = F.c0 then Sum.elim (fun _ => none) ((F.spend 0).u F.two) else fun _ => none) (Sum.elim (F.anchors.u F.two) fun _ => none)
noncomputable def yv (id : Bool) (c : Fin S.cb) (y : F.Hash) : E → K :=
  (N.L c).rhs (Sum.elim 0 fun e => (u id c e).elim 0 (pk F.κ y))
noncomputable def wt {R G V : Type} [Field R] [Algebra B R] [Fintype G] (κ : Module.Basis G B R) (v : G → V) : V → R :=
  ∑ u, Pi.single (v u) (κ u)
noncomputable def enc (id : Bool) : Enc K' S F.V where
  y c := Function.extend (N.L c).pe (Sum.elim 0 (Sum.elim 0 (Sum.elim 0 (Sum.elim 0 (Sum.elim 0 fun e =>
    (u id c e).elim 0 fun h => wt F.κ fun t => F.pm 0 (none, h, t)))))) 0
  g n := wt F.κ' fun t => F.pm 1 (n, t)
  P1 c n := wt F.κ fun t => F.pm 2 (c, .inl n, t)
  P' c n := wt F.κ fun t => F.pm 2 (c, .inr n, t)
  P2 c n := wt F.κ fun t => F.pm 3 (c, n, t)
  Jp c n := wt F.κ fun t => F.pm 4 (c, .inl n, t)
  v c n := wt F.κ fun t => F.pm 4 (c, .inr n, t)
  g' n := F.pm 5 n
  col q i := (.inr (.inl (q, (F.pc i).1)), false, (F.pc i).2)
/-- The gate weights of a leaf, from its statement. -/
noncomputable def ΓL (x : F.Hash) (c : Fin S.cb) : S.Gam :=
  (N.L c).Γ F.sh (moreC noC (if c = F.c0 then Sum.elim 0 ((F.spend x).a F.κ F.two) else 0))
noncomputable def nat (Γ : S.Gam) (ρ1 ρ2 ρ3 ρ4 : F.Chal) : K :=
  (S.Gh (S.G2 Γ ρ1.2.1.1 ρ2.2.2.1.1 ρ3.2.2.2.1)).eval ρ4.2.2.2.2.1.2.2
/-- The native values that the verifier uses: a leaf computes its own. -/
noncomputable def nv (r : (F.car Lk).Rec) (c : Fin S.cb) : K :=
  cond r.id (nat (F := F) (N.ΓL r.hd.x c) (r.st 1).ρ (r.st 2).ρ (r.st 3).ρ (r.st 4).ρ) (r.nv c)
noncomputable def coins (r : (F.car Lk).Rec) : Coins S K' := ⟨Sys.psi (r.st 0).ρ.1, (r.st 1).ρ.2.1, (r.st 2).ρ.2.2.1,
  (r.st 3).ρ.2.2.2.1, (r.st 4).ρ.2.2.2.2.1, (r.st 5).ρ.2.2.2.2.2, (r.st 2).cl.1, N.nv r⟩
/-- The gate weights of a node's slot, from the child's record. -/
noncomputable def ΓN (c : Fin S.cb) (r : (F.car Lk).Rec) : S.Gam := (N.L c).Γ F.sh
  (moreC ((N.enc r.id).coef (N.coins r) (F.cst r) (F.tie (r.st 5).ρ)) (Sum.elim (F.anchors.a F.κ F.two) 0))
variable (Lk) in
noncomputable def six (id : Bool) : Six (F.car Lk) F2 B K' J I1 I2 (Fin (k1 + 1)) A2 (Fin (k2 + 1)) E σ Q where
  N _ := S
  sl _ c := c
  ix _ := F.ix
  col s := s
  c1 _ ρ := ρ.1
  c2 ρ := ρ.2.1
  c3 ρ := ρ.2.2.1
  c4 ρ := ρ.2.2.2.1
  c5 _ ρ := ρ.2.2.2.2.1
  c6 _ ρ := ρ.2.2.2.2.2
  m2 m := Sys.vp fun n => el F.κ' fun t => F.get m 0 (n, t)
  mP m c := Sys.vp fun n => el F.κ fun t => F.get m 1 (c, .inl n, t)
  mP' m c := Sys.vp fun n => el F.κ fun t => F.get m 1 (c, .inr n, t)
  m4 m c := Sys.vp fun n => el F.κ fun t => F.get m 2 (c, n, t)
  mJ m c := Sys.vp fun n => el F.κ fun t => F.get m 3 (c, .inl n, t)
  mv _ m c n := el F.κ fun t => F.get m 3 (c, .inr n, t)
  m6 m := Sys.vp fun n => F.get m 4 n
  ev cl := cl.1
  Γ hd c R := cond id (N.ΓL hd.x c) (R.head?.elim 0 (N.ΓN c))
  y _ := N.yv id
/-- The verifier: message i has format i, and the six checks hold for every slot. -/
def Ver (r : (F.car Lk).Rec) (b : (F.car Lk).Body) (f : ℕ → I1 × I2 → B) (ρ : F.Chal) : Prop :=
  (∀ i : Fin 5, (b.m (i + 1)).1 = i) ∧ ∀ c, (N.six Lk r.id).Acc r b f c (N.nv r c) ρ
noncomputable def parse (c : Fin S.cb) (Ω : Fin (k1 + 1) × Fin (k2 + 1) → K) := (N.L c).parse F.sh fun a t => Ω (a, t)
variable (n : Num K)
noncomputable def Ψ (hd : F.Hd Lk) (c : Fin S.cb) : ℝ := n.α0 * hd.sz c * (1 + n.δ) ^ hd.ht
noncomputable def α (hd : F.Hd Lk) (c : Fin S.cb) : ℝ := (n.α0 + n.δ * Ψ n hd c) / (1 + Ψ n hd c)
noncomputable def ε : ℕ → ℝ
  | 0 => (2 / Fintype.card K') ^ (S.r + 1) * (#S.Dom).choose (S.k + 2 * S.r + 1) / (S.Θ - S.r).choose (S.k + S.r)
  | 1 => (3 : ℕ) / Fintype.card K | 2 => S.e3 | 3 => S.e4 | 4 => S.e5 | _ => S.e6
variable (Lk) in
/-- The two types: the small leaf (true) and the node (false), each of whose slots holds a leaf or a node. -/
noncomputable abbrev sys : CompiledLine.Sys where
  toCar := F.car Lk
  leaf id := id = true
  last _ := 5
  ℓ _ := (F.nr + 1) * 2 ^ F.dp
  t _ := Fintype.card Q
  io _ := 1
  v _ := S.Θ + 1
  e _ := n.e
  depth _ := F.dp
  slots id := cond id {F.c0} univ
  types id hd c := cond id [] [hd.kind c]
  allowed id hd := id = false → hd.ht ≤ n.hb ∧ S.cb + ∑ c, hd.sz c ≤ n.Nb ∧ ∀ c, hd.kind c = true → hd.sz c = 0
  rule _ hd c R := ∃ r, R = [r] ∧ (r.id = false → r.hd.ht < hd.ht ∧ ∑ c', (1 + r.hd.sz c') ≤ hd.sz c)
  nm hd := hd.nm
  b _ := n.b
  law _ _ := Law.uniform _
  pos _ ρ := univ.image (F.pos ρ)
  V p nv ρ := match p.τ, p.past with
    | .next (.next (.next (.next (.next (.first y rt) m1) m2) m3) m4) m5, [e4, e3, e2, e1, e0] =>
      N.Ver ⟨p.id, p.hd, fun i => [e0, e1, e2, e3, e4].getD i e0, nv⟩
        ⟨y, rt, fun i => [m1, m1, m2, m3, m4, m5].getD i m1, 0, 0, fun _ => []⟩ p.f ρ
    | _, _ => False
  Nat id hd c R l := match l with
    | [_, e4, e3, e2, e1, _] => nat (F := F) ((N.six Lk id).Γ hd c R) e1.ρ e2.ρ e3.ρ e4.ρ
    | _ => 0
  h := F.h
  encLeaf z := F.blocks F.pc F.cc z.2
  encNode := F.pair 0
  cap _ rt a := rt (Fin.ofNat _ (a / 2 ^ F.dp))
  D _ _ τ := F.cut (F.h (F.enc τ))
  ε _ := ε (K' := K') (S := S)
  B p c R := (N.six Lk p.id).bad p.hd p.f p.cl c R p.τ p.past
  Rel _ hd y w := F.Spend hd.x y w
  Dec _ hd _ _ _ ps := F.strs F.le (N.parse F.c0 fun z => S.word ((N.six Lk true).dec hd n.e ps) F.c0 z.1 z.2)
  rp _ hd c := ⟨k1, k2, n.l1, n.l2, n.l3, n.ν1 (α n hd c), n.ν2 (α n hd c), n.ν3 (α n hd c), n.z1, n.z2, n.z3⟩
  pt _ _ _ ρ := ρ.2.1.2
  mat _ _ _ Ω := Ω
  emb _ _ _ Ω := Ω
  ev cl := cl.1
  Ω p c _ z := (N.six Lk p.id).Om p.hd p.f c p.τ p.past z.1 z.2
  slice _ _ c R j Ω := F.body Lk (R[j]?.elim default fun r => (r.st 5).ρ) (N.parse c Ω).1
  φ _ _ c _ y Ω := F.Anchors (fun j => F.rdm (N.parse c Ω).1 0 (none, j)) y (F.strs F.lo (N.parse c Ω))
  α _ := α n
  wn _ hd c := 1 + n.α0 + (1 + n.δ) * Ψ n hd c
  wb := n.wb
  W := n.W
  W' := n.W'
end Kit
end TapeTheorems.Nesting
