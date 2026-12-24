import Coordinator.Pit
import Coordinator.Decode
/-! What the coordinator meets at an honest holder. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section

structure SOk (s : Sheet) : Prop where
  nodup : s.S.Nodup
  dp : Distinct ptP s.S
  dq : Distinct ptQ s.S
  low : ∀ i ∈ s.S, i.val < 128
  f : 1 ≤ s.f ∧ 2 * s.f < s.S.length ∧ 2 * s.f < s.need ∧ s.S.length ≤ 128
  n : 1 ≤ s.n ∧ s.n ≤ 3 ∧ ∀ g, 6 ≤ g → back s.I g = []
variable (o : Ops) (U : Setup) (s : Sheet) (hon : Place → Prop)
def reqB : Bytes := 7 :: (s.ms ++ s.I.flatMap (le 2))
def comB (c : FP → List FP) (k : Nat) : Common := ⟨.nil, fun u => if u ∈ s.S then ⟨tab (s.len k) ((c (ptP u)).getD · 0), []⟩ else .nil, .none, []⟩
def echoB (c : FP → List FP) (k : Nat) (τ : Place → Bytes) (x : Bytes) (i : Place) : Bytes :=
  ({ rc := 0 } : Plan).wire (⟨⟨comB s c k, Hon.noPriv⟩, fun u => if u ∈ s.peers i then τ u else []⟩, x, [])
/-- The term for l in the part π of u, and the point at u from the part π of l, the value x and the term y. -/
def termB (π : List FP) (u l : Place) : List FP := tab 10 fun e => π.getD (1 + 10 * s.slot u l + e) 0
def pointB (π : List FP) (l u : Place) (x : FP) (y : List FP) : List FP :=
  let g := s.S.length - 1; let v := s.slot l u
  tab 10 fun e => if u = l then π.getD (1 + 10 * g + e) 0 else y.getD e 0 +
    (if s.f ≤ v then π.getD (11 + 10 * g + 10 * (v - s.f) + e) 0 else 0) * x +
    if 2 * s.f ≤ v then π.getD (11 + 10 * g + 10 * (g - s.f) + 10 * (v - 2 * s.f) + e) 0 else 0
theorem echo_eq (D : PhaseCoord) (k : Nat) (i : Place) (x : Bytes) :
    echo s D k i x = echoB s (val D k) k (fun u => if (D.partySlot i).gave u then etag s D k u i else zeros 32) x i := rfl
theorem term_eq (D : PhaseCoord) (l : Place) (j : Nat) (u : Place) : term s D l j u = termB s (((D.partySlot u).ent (2 + j)).getD []) u l := rfl
theorem point_eq (D : PhaseCoord) (l : Place) (j : Nat) (u : Place) :
    point s D l j u = pointB s (((D.partySlot l).ent (2 + j)).getD []) l u ((val D (2 + j) (ptP u)).headD 0) (term s D l j u) := rfl
/-- The process that started as Q lives and keeps its other items; the items after challenge g have returned. -/
def Alive (Q : SP) (x : Option SP) : Prop :=
  ∃ Q', x = some Q' ∧ UpS U Q' ∧ (∀ φ ∈ Q'.phases, Shape φ.I) ∧ ∀ u ∈ Q.unused, u ∉ s.I → u ∈ Q'.unused
def Back (Q : SP) (g : Nat) (x : Option SP) : Prop :=
  ∀ Q', x = some Q' → ∀ u ∈ back s.I g, u ∉ s.I → u ∉ Q.phases.flatMap (·.I) → u ∈ Q'.unused

/-- The true values. act: the honest holders that take the request. vt u i and et k u i: the tags that i expects from u. -/
structure Tru where
  act : Place → Prop
  g : Nat → Nat → FP → FP
  gz : Nat → Fq → Fq
  L : Option (List (Sig.NP Int × Sig.NP Int))
  chalIx : Nat
  (m1 sk encResp : Place → Bytes)
  (ent key : Place → Nat → List FP)
  (tags m3 : Place → Nat → Bytes)
  z : Place → List Fq
  vt : Place → Place → Bytes
  et : Nat → Place → Place → Bytes
  ok : Place → Nat → Place → List FP → Prop
  tk : Place → Nat → Place → List FP → Bytes
  F : Place → Nat → Nat → FP → FP
  st : Place → Nat → SP
def Tru.c (V : Tru) (k : Nat) (y : FP) : List FP := tab (s.len k) (V.g k · y)
def Tru.cz (V : Tru) (y : Fq) : List Fq := tab 1280 (V.gz · y)
def Tru.b (V : Tru) (j : Nat) : FP := V.g (2 + j) 0 0

variable (P : Place → Option SP) (V : Tru)
/-- The request, the seal and the two replies. -/
structure FaceA : Prop where
  act : ∀ i, V.act i → i ∈ s.S ∧ hon i ∧ P i = some (V.st i 0) ∧ UpS U (V.st i 0) ∧ ∀ c ∈ s.I, c ∈ (V.st i 0).unused
  idle : ∀ i ∈ s.S, hon i → ¬ V.act i → (serveS o U s (P i) i (reqB s)).1 = []
  up : ∀ i ∈ s.S, ∀ Q, hon i → P i = some Q → UpS U Q → Alive U s Q (some Q)
  req : ∀ i, V.act i → serveS o U s (some (V.st i 0)) i (reqB s) = (V.m1 i, some (V.st i 1))
  m1 : ∀ i, V.act i → Octs (96 * (s.S.length - 1) + 109) (V.m1 i) ∧ V.sk i = sumOf ((s.bound i).map (V.vt · i)) ∧
    ∀ u ∈ s.peers i, V.act u → slab (V.m1 u) (64 * s.slot u i) 64 = V.vt u i ∧ ∀ k, k < 2 → slab (V.tags u k) (32 * s.slot u i) 32 = V.et k u i
  opens : ∀ i, V.act i → ∀ h : PartySlot, h.m1 = some (V.m1 i) → unlock o s h i (V.sk i) =
    some { h with sum := some (V.sk i), ent := upd h.ent 0 (some (V.ent i 0)), tags := upd h.tags 0 (V.tags i 0) }
  «unseal» : ∀ i, V.act i → ∀ τ : Place → Bytes, (∀ u, (τ u).length = 64) → ∃ a,
    serveS o U s (some (V.st i 1)) i (8 :: phNo s.I :: 0 :: (s.peers i).flatMap τ) = (a, some (V.st i 1)) ∧
    (∀ u, u ∈ inMask a 0 ↔ u ∈ s.peers i ∧ τ u = V.vt u i) ∧
    if s.Wide i (· ∈ inMask a 0) then a.length = 80 ∧ a.drop 16 = V.sk i else a.length = 16
  m2 : ∀ i, V.act i → (V.ent i 1).length = 2 * s.n ∧ Octs (32 * (s.S.length - 1)) (V.tags i 1)
  one : ∀ i, V.act i → ∀ τ : Place → Bytes, (∀ u, Octs 32 (τ u)) →
    serveS o U s (some (V.st i 1)) i (8 :: phNo s.I :: 1 :: echoB s (V.c s 0) 0 τ (V.sk i) i) =
      if V.L ≠ none ∧ 2 * s.f ≤ ((s.peers i).filter fun u => τ u = V.et 0 u i).length then (encP (V.ent i 1) ++ V.tags i 1, some (V.st i 2))
      else ([], some (V.st i 1))
  two : ∀ i, V.act i → ∀ lk, lk < 4 ^ s.n → ∀ τ : Place → Bytes, (∀ u, Octs 32 (τ u)) →
    serveS o U s (some (V.st i 2)) i (8 :: phNo s.I :: 2 :: lk :: echoB s (V.c s 1) 1 τ [] i) =
      if 2 * s.f ≤ ((s.peers i).filter fun u => τ u = V.et 1 u i).length then (V.m3 i lk, some (V.st i 3)) else ([], some (V.st i 2))
/-- Message 3, its strings, check and free. -/
structure FaceB : Prop where
  m3 : ∀ i, V.act i → ∀ lk, (V.m3 i lk).length = s.encRespAt lk (2 * s.n) ∧ V.m3 i lk ≠ [] ∧
    valsRead s.part ((V.m3 i lk).take (lenP s.part)) = some (V.ent i 2)
  part : ∀ i, V.act i → ∀ lk j, j + 1 < s.n → V.b j = 0 →
    let t := under o (partPt (j + 1) (V.key i j)) (slab (V.m3 i lk) (s.partAt (j + 1)) (64 + lenP s.part))
    t.take 64 = zeros 64 ∧ valsRead s.part (t.drop 64) = some (V.ent i (3 + j))
  head : ∀ i, V.act i → V.chalIx < 6 → ∀ lk, slab (V.m3 i lk) (s.encRespAt lk V.chalIx) 64 = (V.encResp i).take 64 ∧
    (lk.testBit V.chalIx = true → slab (V.m3 i lk) (s.encRespAt lk V.chalIx) 3904 = V.encResp i)
  encResp : ∀ i, V.act i → V.chalIx < 6 → (V.encResp i).length = 3904 ∧ under o (encRespPt V.chalIx (V.key i (V.chalIx / 2))) ((V.encResp i).take 64) = zeros 64 ∧
    readQ 1280 ((under o (encRespPt V.chalIx (V.key i (V.chalIx / 2))) (V.encResp i)).drop 64) = some (V.z i)
  ten : ∀ i j, (V.key i j).length = 10
  check : ∀ i, V.act i → ∀ j, j < s.n → ∀ y : Place → List FP, (∀ u, (y u).length = 11) → ∃ a,
    serveS o U s (some (V.st i 3)) i (8 :: phNo s.I :: 3 :: j :: encP ((s.peers i).flatMap y)) = (a, some (V.st i 3)) ∧
    a.length = 32 * (s.S.length - 1) ∧ ∀ u ∈ s.peers i, cut a (32 * s.slot i u) 32 = if V.ok i j u (y u) then zeros 32 else V.tk i j u (y u)
  free : ∀ i, V.act i → V.chalIx < 6 → ∀ bit : Bool, ∃ x, serveS o U s (some (V.st i 3)) i
    (11 :: phNo s.I :: V.chalIx :: bit.toNat :: encP (V.key i (V.chalIx / 2))) = (if bit then V.encResp i else [], x) ∧
    Alive U s (V.st i 0) x ∧ Back s (V.st i 0) V.chalIx x
  /-- all other calls end no process -/
  soft : ∀ Q x i c, Alive U s Q x → c.head? = some 8 ∨ c = reqB s ∨ c = 11 :: phNo s.I :: 6 :: 0 :: zeros 45 → Alive U s Q (serveS o U s x i c).2
/-- Lists, bits, challenge and rows. -/
structure FaceC : Prop where
  poly : (∀ k t, IsPoly (s.f + 1) (V.g k t)) ∧ ∀ t, IsPoly (s.f + 1) (V.gz t)
  on : ∀ i, V.act i → (∀ k, k < 2 + s.n → (V.ent i k).take (s.len k) = V.c s k (ptP i)) ∧ V.z i = V.cz (ptQ i)
  picks : ∀ i, V.act i → (evalH o.H (pickSeed o.E (o.E.xa s.k.ρ) (s.mu o) (V.c s 0 0) (tab s.n s.w).zipIdx)).mapM id = V.L
  bit : ∀ i, V.act i → ∀ j, j < s.n → V.b j = 0 ∨ V.b j = 1 ∨ V.b j = -1
  chalIx : ∀ i, V.act i → (V.L = none → V.chalIx = 7) ∧ (V.L ≠ none → ∀ j, j < s.n → (∀ u, u < j → V.b u = 0) →
    (V.b j ≠ 0 → V.chalIx = 2 * j + if V.b j = 1 then 0 else 1) ∧ (V.b j = 0 → j + 1 = s.n → V.chalIx = 6)) ∧
    (V.chalIx < 6 → V.chalIx / 2 < s.n ∧ V.b (V.chalIx / 2) = if V.chalIx % 2 = 0 then 1 else -1)
  row : ∀ l, V.act l → ∀ j, j < s.n → (∀ e, IsPoly (2 * s.f + 1) (V.F l j e)) ∧
    (∀ x y, pointB s (V.ent l (2 + j)) l l x y = tab 10 (V.F l j · (ptP l))) ∧
    (∀ u ∈ s.peers l, ∀ y, V.ok l j u (V.g (2 + j) 0 (ptP u) :: y) →
      pointB s (V.ent l (2 + j)) l u (V.g (2 + j) 0 (ptP u)) y = tab 10 (V.F l j · (ptP u))) ∧
    (∀ u ∈ s.peers l, V.act u → V.ok l j u (V.g (2 + j) 0 (ptP u) :: termB s (V.ent u (2 + j)) u l)) ∧
    (j = 0 ∨ V.b (j - 1) = 0 → V.key l j = tab 10 fun e => (if j = 0 then [] else V.key l (j - 1)).getD e 0 + V.F l j e 0)
structure Face : Prop where
  sheet : SOk s
  few : (s.S.filter (¬ hon ·)).length ≤ s.f
  a : FaceA o U s hon P V
  b : FaceB o U s V
  c : FaceC o s V
/-- What the coordinator has kept and opens a true string is true, and no ticket on kept values is zero. -/
def CalmV (D : PhaseCoord) : Prop := ∀ i, V.act i →
  (∀ x (h : PartySlot), (D.partySlot i).sum = some x → h.m1 = some (V.m1 i) → unlock o s h i x ≠ none → x = V.sk i) ∧
  (∀ x ∈ (D.partySlot i).keys, ∀ lk, (∀ j, j + 1 < s.n → V.b j = 0 →
      (under o (partPt (j + 1) x) (slab (V.m3 i lk) (s.partAt (j + 1)) (64 + lenP s.part))).take 64 = zeros 64 → x = V.key i j) ∧
    (V.chalIx < 6 → under o (encRespPt V.chalIx x) (slab (V.m3 i lk) (s.encRespAt lk V.chalIx) 64) = zeros 64 → x = V.key i (V.chalIx / 2))) ∧
  ∀ j, j < s.n → ∀ u ∈ s.peers i, D.C (2 + j) ≠ none → (D.partySlot u).ent (2 + j) ≠ none →
    V.tk i j u ((val D (2 + j) (ptP u)).headD 0 :: term s D i j u) ≠ zeros 32
end
end Threshold.Moulin.Out
