import Freshet.Dealing.Proof.LazyViews.Run
/-! # The relation between a run of the lazy game and a run of the views game under `toViews`

Between two moves of the adversary, the lazy game has its state and the preparation's random oracles, and the views game
under the first layer of `toViews` has the reduction's state, its own state and its random oracles (`Joint`). The relation says that the
two runs hold the same values, up to three things in each session that the coupling fixes:
* the views game's free part of each view's polynomials, which the lazy game holds in its base rows: a base honest row of
  the lazy game is the reduction's row plus `Z(x_b) Z(Y) φ(x_b)`, and so for column values and decoded rows;
* the views game's lot of each key and nonce of the held plan, which is the vector that the bits of the lazy game's lot
  at the first honest place give; the reduction's own bits for that lot are not used;
* the views game's corrupt shares of those lots, which the reduction's repair of a finalize vote removes.
`Link` states the relation with *marks* that say which keys, nonces and locks went to the views game, which did not,
and at which points the own tables may differ, so that it also holds inside the loops of a move. The marks speak of the
session `κ` of the move, and each other session keeps its part of the relation between moves (`Own`). `Rel` sets the marks
by the reduction's flags. `Bad` is the part of the lazy game's bad event that a state shows and keeps. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function

variable {G : Setting}
/-! ## Oracles and draws -/
/-- The points of the preparation that the reduction answers from its own table and the lazy game from the base oracle:
a link's salt, the root of a link with a corrupt end, a header's digest, the weights and the digest of plan and keys. -/
def Rest : Point G → Prop
  | .salt .. | .header .. | .weights .. | .tab .. => True | .root _ i l .. => ¬ (i ∉ G.C ∧ l ∉ G.C) | _ => False
/-- `H` and `G` are equal on both sides, and the reduction's own table holds the lazy game's own table, but at the points
`ex`, and its base oracle at the other points that the adversary may call. -/
structure Tabs (ex : Point G → Prop) (σ : Joint G) : Prop where
  h : ∀ x, σ.TL (.h x) = σ.TV (.h x)
  g : ∀ z, σ.TL (.g z) = σ.TV (.g z)
  own : ∀ z : Point G, z.Own → ¬ ex z → σ.L.own z = σ.R.l.own z
  rest : ∀ z, Rest z → σ.TL z = σ.R.l.own z
/-- The oracle point of a hidden value that the lazy game has not drawn is still unread. -/
structure Fresh (L : LState G) (TL : TabL G) : Prop where
  pre : ∀ i, L.pre i = none
  lot : ∀ κ i b, L.lots κ i b = none → TL (.draw (κ, i, b) 0) = none
  seed : ∀ κ i b, L.seeds κ i b = none → TL (.list κ i 0 b) = none
  master : ∀ κ i (h : 0 < G.Λ), L.masters κ i = none → TL (.list κ i 1 ⟨0, h⟩) = none
  rows : ∀ κ i, L.rows κ i = none → TL (.coins κ i) = none
/-- A target: the lot at the first honest place of a key, or of a nonce within the supply, of the held plan. -/
def Target (s : State G) (κ : Fin G.U) (e : Party G × Lot G) : Prop :=
  ∃ π w i0, heldPlan s κ = some π ∧ π.Uses w ∧ firstHonest π w = some i0 ∧ π.place w i0 = e
/-- Both sides drew the same values, but for the bits of targets and the values of rows. -/
structure Draws (σ : Joint G) : Prop where
  sent : σ.L.sent = σ.R.l.sent
  seeds : σ.L.seeds = σ.R.l.seeds
  masters : σ.L.masters = σ.R.l.masters
  lotOp : ∀ κ' i b, (σ.L.lots κ' i b).map Prod.snd = (σ.R.l.lots κ' i b).map Prod.snd
  lotEq : ∀ κ' i b, ¬ Target σ.L.s κ' (i, b) → σ.L.lots κ' i b = σ.R.l.lots κ' i b
  rows : ∀ κ' i, (σ.L.rows κ' i).isSome = (σ.R.l.rows κ' i).isSome
  pre : ∀ i, σ.R.l.pre i = none

/-! ## Processes -/
/-- Two processes agree but for what honest dealers dealt, the column values received and the decoded rows. -/
structure SameP (p p' : Process G) : Prop where
  deal : p.deal = p'.deal
  plan : p.plan = p'.plan
  keys : p.keys = p'.keys
  table : p.table = p'.table
  v1 : p.v1 = p'.v1
  v3 : p.v3 = p'.v3
  gotC : ∀ i, i ∈ G.C → p.got i = p'.got i
  gotH : ∀ i, (p.got i).map (fun t => (t.1, t.2.1, t.2.2.2)) = (p'.got i).map fun t => (t.1, t.2.1, t.2.2.2)
  inbox : ∀ j, (p.inbox j).isSome = (p'.inbox j).isSome
  rows : p.rows.isSome = p'.rows.isSome
structure Same (s s' : State G) : Prop where
  dealt : s.dealt = s'.dealt
  sub : s.sub = s'.sub
  vouched : s.vouched = s'.vouched
  proc : ∀ κ l, SameP (s.proc κ l) (s'.proc κ l)
/-- What every state of the lazy game meets in session `κ`. -/
structure Inv (κ : Fin G.U) (L : LState G) : Prop where
  sentDealt : ∀ i, L.sent κ i ≠ none → L.s.dealt κ i
  gotH : ∀ l i t, i ∉ G.C → (L.s.proc κ l).got i = some t → ∃ snt, L.sent κ i = some snt ∧ t.2.1 = snt.cm
  dealOk : ∀ l d, (L.s.proc κ l).deal = some d →
    d.Ok ∧ ∀ i ∈ d.counted, ∃ t, (L.s.proc κ l).got i = some t ∧ t.2.1 = d.cm i
  planOk : ∀ l π, (L.s.proc κ l).plan = some π → L.s.HoldsDeal κ l π.deal ∧ π.Ok
  tableOk : ∀ l tab ent, (L.s.proc κ l).table = some (tab, ent) → ∃ π, L.s.HoldsPlan κ l π ∧ π.Entries ent
  v3Keys : ∀ l v, (L.s.proc κ l).v3 v ≠ none → (L.s.proc κ l).keys (keyOf v) ≠ none
/-- The record of a notarize vote, with the block under the name of session `κ`. -/
def named1 (κ : Fin G.U) (e : Bytes × Dig × (Fin 32 → Fin 256)) : Bytes × Dig × (Fin 32 → Fin 256) := (Names.named κ e.1, e.2)
/-- The views game's votes and tables are those of the honest parties in session `κ`, with blocks under the session's name,
and their keys are the views game's. -/
structure Votes (κ : Fin G.U) (σ : Joint G) : Prop where
  v1 : ∀ l v, l ∉ G.C → σ.VS.v1 l (G.index κ v) = ((σ.L.s.proc κ l).v1 v).map (named1 κ)
  v3 : ∀ l v, l ∉ G.C → σ.VS.v3 l (G.index κ v) = ((σ.L.s.proc κ l).v3 v).map (Names.named κ)
  tabs : ∀ l (k : Fin G.K), l ∉ G.C → σ.VS.tabs l (G.offset κ + k) =
    (σ.L.s.proc κ l).table.map fun t => (t.1, G.ents κ t.2 (G.offset κ + k))
  keys : ∀ l (k : Fin G.K) t, l ∉ G.C → (σ.L.s.proc κ l).keys k = some t →
    ∃ key, σ.VS.keys (G.offset κ + k) = some key ∧ key.t = t
  tabled : ∀ l, l ∉ G.C → (σ.L.s.proc κ l).table ≠ none → σ.R.tabled κ = true

/-! ## Keys, nonces and locks -/
variable (σ : Joint G) (κ : Fin G.U)
/-- The pad `pad` of the lot `e` with the digest `cm` is the one that an opening gives, or a late hit has occurred, or the
lot is a corrupt dealer's and no opening gives its digest yet. -/
def PadOK (e : Party G × Lot G) (cm : Dig) (pad : RangeKeys.Cover G.toSetting) : Prop :=
  (∃ op, σ.L.own (.commit (κ, e) op) = some (cm, pad)) ∨ σ.L.lateHit = true ∨
    (e.1 ∈ G.C ∧ ∀ op pad', σ.L.own (.commit (κ, e) op) ≠ some (cm, pad'))
/-- The honest lots at the places of a key or nonce are drawn. -/
def Drawn (π : Plan G) (w : Fin G.K ⊕ Fin G.V) : Prop :=
  ∀ i, (π.place w i).1 ∉ G.C → σ.L.lots κ (π.place w i).1 (π.place w i).2 ≠ none
/-- **Key `k` went to the views game**: the views' lot is the target's vector, and the views' key is the claimed sum less
the pads. -/
def KeyOK (k : Fin G.K) : Prop := ∃ π i0 y key, heldPlan σ.L.s κ = some π ∧ firstHonest π (.inl k) = some i0 ∧
  σ.L.lots κ (π.place (.inl k) i0).1 (π.place (.inl k) i0).2 = some y ∧ σ.VS.keys (G.offset κ + k) = some key ∧
  key.s = G.shape (π.place (.inl k) i0).2 y.1 ∧ key.r = 0 ∧ key.coins = σ.R.coinsK κ k ∧ Drawn σ κ π (.inl k) ∧
  ∃ pads : Fin G.D → RangeKeys.Cover G.toSetting, key.t = π.sum k - ∑ i, (pads i).1 ∧
    ∀ i, PadOK σ κ (π.place (.inl k) i) (π.deal.cm (π.place (.inl k) i).1 (π.place (.inl k) i).2) (pads i)
/-- Key `k` did not go to the views game, and no kept lot of it is drawn. -/
def KeyFree (k : Fin G.K) : Prop := σ.VS.keys (G.offset κ + k) = none ∧
  ∀ i b, σ.L.lots κ i b ≠ none → ∃ d, heldDeal σ.L.s κ = some d ∧ b ≠ d.key i k
/-- **Nonce number `v` went to the views game**: within the supply, the views' lot is the target's vector. -/
def NonceOK (v : Fin G.V) : Prop := ∃ π nn, heldPlan σ.L.s κ = some π ∧
  σ.VS.nonces (G.offset κ + keyOf v) (v.val % G.L) = some nn ∧ nn.coins = σ.R.coinsN κ v ∧
  (v.val < π.size → ∃ i0 y, firstHonest π (.inr v) = some i0 ∧
    σ.L.lots κ (π.place (.inr v) i0).1 (π.place (.inr v) i0).2 = some y ∧
    nn.y = G.shape (π.place (.inr v) i0).2 y.1 ∧ nn.g = π.rot v i0)
/-- The honest lots of nonce number `v` are drawn, within the supply. -/
def PlacesOK (v : Fin G.V) : Prop := ∃ π, heldPlan σ.L.s κ = some π ∧ (v.val < π.size → Drawn σ κ π (.inr v))
/-- The nonces of key `k` did not go to the views game. -/
def TableFree (k : Fin G.K) : Prop := ∀ n, σ.VS.nonces (G.offset κ + k) n = none
/-- No kept nonce lot of the session is drawn. -/
def KeptFree : Prop := ∀ i b, σ.L.lots κ i b ≠ none → ∃ d, heldDeal σ.L.s κ = some d ∧ ∀ n < G.ny, b ≠ d.kept i n
/-- The free part of a session's polynomials, by view and polynomial. -/
abbrev Free (G : Setting) := Fin G.V → Fin 4 → Fin (G.N - 2 * G.f) → Fin 1 → G.F
/-- **The session's locks went to the views game.** Each view's polynomials are those dealt by the base rows `ρ`: an honest
dealer's as the lazy game drew them, and a corrupt one's through its points at the honest parties that echoed. The
reduction's rows, column values and decoded rows are the lazy game's less the free part `φ`. -/
structure SessWith (d : Deal G) (φ : Free G) (ρ : Party G → Fin G.V → Fin 4 → Row G) : Prop where
  held : heldDeal σ.L.s κ = some d
  locks : ∀ v, ∃ P, σ.VS.locks (G.index κ v) = some P ∧
    ∀ k (x y : G.F), P k x y = Locks.dealt G.x d.base (fun b => ρ b v k) x y
  honest : ∀ b ∈ d.base, b ∉ G.C → σ.L.rows κ b = some (ρ b) ∧ ∃ r, σ.R.l.rows κ b = some r ∧
    ∀ v k y, Locks.evalRow (ρ b v k) y = Locks.evalRow (r v k) y + Locks.shift G.x G.C (φ v k) (G.x b) y
  corrupt : ∀ b ∈ d.base, b ∈ G.C → ∀ j ∈ σ.L.s.echoers κ d, ∀ v k,
    (σ.L.s.proc κ j).pt b v k = Locks.evalRow (ρ b v k) (G.x j)
  inbox : ∀ l j u u', (σ.L.s.proc κ l).inbox j = some u → (σ.R.l.s.proc κ l).inbox j = some u' →
    ∀ v k, u v k = u' v k + Locks.shift G.x G.C (φ v k) (G.x l) (G.x j)
  rows : ∀ l r r', (σ.L.s.proc κ l).rows = some r → (σ.R.l.s.proc κ l).rows = some r' →
    ∀ v k y, Locks.evalRow (r v k) y = Locks.evalRow (r' v k) y + Locks.shift G.x G.C (φ v k) (G.x l) y
def SessOK : Prop := ∃ d φ ρ, SessWith σ κ d φ ρ
/-- The session's locks did not go to the views game, and no row is drawn, sent or decoded. -/
structure SessFree : Prop where
  locks : ∀ v, σ.VS.locks (G.index κ v) = none
  rows : ∀ i, σ.L.rows κ i = none
  inbox : ∀ l j, (σ.L.s.proc κ l).inbox j = none
  decoded : ∀ l, (σ.L.s.proc κ l).rows = none
variable {σ κ}

/-! ## The relation -/
/-- Which points of the own tables may differ (`ex`), and in the session of the move which keys went to the views game (`kd`) and
which did not (`kf`), which nonces went (`nd`) and have all their honest lots drawn (`pd`), which keys' tables did not go
(`tf`), whether no kept nonce lot is drawn (`lf`), and whether the locks went (`sd`) or did not (`sf`). -/
structure Marks (G : Setting) where
  (ex : Point G → Prop) (kd kf : Fin G.K → Prop) (nd pd : Fin G.V → Prop) (tf : Fin G.K → Prop) (lf sd sf : Prop)
/-- The marks that the reduction's flags give. -/
def marksOf (κ : Fin G.U) (R : Sim G) : Marks G where
  ex _ := False
  kd _ := R.keyed κ = true
  kf _ := R.keyed κ = false
  nd _ := R.tabled κ = true
  pd _ := R.tabled κ = true
  tf _ := R.tabled κ = false
  lf := R.tabled κ = false
  sd := ∃ v, R.dealtV κ v = true
  sf := ∀ v, R.dealtV κ v = false
/-- The reduction's flags between moves: nonces go after keys, and the session's views go together. -/
structure Flags (κ : Fin G.U) (R : Sim G) : Prop where
  keyed : R.tabled κ = true → R.keyed κ = true
  dealt : ∀ v v', R.dealtV κ v = true → R.dealtV κ v' = true
/-- The part of the relation that belongs to one session, between moves. -/
structure Own (τ : Fin G.U) (σ : Joint G) : Prop where
  inv : Inv τ σ.L
  votes : Votes τ σ
  kd : ∀ k, (marksOf τ σ.R).kd k → KeyOK σ τ k
  kf : ∀ k, (marksOf τ σ.R).kf k → KeyFree σ τ k
  nd : ∀ v, (marksOf τ σ.R).nd v → NonceOK σ τ v
  pd : ∀ v, (marksOf τ σ.R).pd v → PlacesOK σ τ v
  tf : ∀ k, (marksOf τ σ.R).tf k → TableFree σ τ k
  lf : (marksOf τ σ.R).lf → KeptFree σ τ
  sd : (marksOf τ σ.R).sd → SessOK σ τ
  sf : (marksOf τ σ.R).sf → SessFree σ τ
  flags : Flags τ σ.R
/-- A change that leaves session `τ` alone on both sides and in the views game. -/
structure Away (τ : Fin G.U) (σ σ' : Joint G) : Prop where
  procL : σ'.L.s.proc τ = σ.L.s.proc τ
  dealt : σ'.L.s.dealt τ = σ.L.s.dealt τ
  sent : σ'.L.sent τ = σ.L.sent τ
  lotsL : σ'.L.lots τ = σ.L.lots τ
  rowsL : σ'.L.rows τ = σ.L.rows τ
  own : ∀ e op, σ'.L.own (.commit (τ, e) op) = σ.L.own (.commit (τ, e) op)
  late : σ.L.lateHit = true → σ'.L.lateHit = true
  procR : σ'.R.l.s.proc τ = σ.R.l.s.proc τ
  rowsR : σ'.R.l.rows τ = σ.R.l.rows τ
  keyed : σ'.R.keyed τ = σ.R.keyed τ
  tabled : σ'.R.tabled τ = σ.R.tabled τ
  dealtV : σ'.R.dealtV τ = σ.R.dealtV τ
  coinsK : σ'.R.coinsK τ = σ.R.coinsK τ
  coinsN : σ'.R.coinsN τ = σ.R.coinsN τ
  keys : ∀ k : Fin G.K, σ'.VS.keys (G.offset τ + k) = σ.VS.keys (G.offset τ + k)
  nonces : ∀ k : Fin G.K, σ'.VS.nonces (G.offset τ + k) = σ.VS.nonces (G.offset τ + k)
  tabs : ∀ l (k : Fin G.K), σ'.VS.tabs l (G.offset τ + k) = σ.VS.tabs l (G.offset τ + k)
  locks : ∀ v, σ'.VS.locks (G.index τ v) = σ.VS.locks (G.index τ v)
  v1 : ∀ l v, σ'.VS.v1 l (G.index τ v) = σ.VS.v1 l (G.index τ v)
  v3 : ∀ l v, σ'.VS.v3 l (G.index τ v) = σ.VS.v3 l (G.index τ v)
/-- **The relation inside a move of session `κ`, with marks.** -/
structure Link (κ : Fin G.U) (m : Marks G) (σ : Joint G) : Prop where
  tabs : Tabs m.ex σ
  fresh : Fresh σ.L σ.TL
  draws : Draws σ
  same : Same σ.L.s σ.R.l.s
  others : ∀ τ, τ ≠ κ → Own τ σ
  inv : Inv κ σ.L
  votes : Votes κ σ
  kd : ∀ k, m.kd k → KeyOK σ κ k
  kf : ∀ k, m.kf k → KeyFree σ κ k
  nd : ∀ v, m.nd v → NonceOK σ κ v
  pd : ∀ v, m.pd v → PlacesOK σ κ v
  tf : ∀ k, m.tf k → TableFree σ κ k
  lf : m.lf → KeptFree σ κ
  sd : m.sd → SessOK σ κ
  sf : m.sf → SessFree σ κ
/-- **The relation between moves**, read from session `κ`. It holds for one session exactly if for all (`Rel.centre`). -/
structure Rel (κ : Fin G.U) (σ : Joint G) : Prop where
  link : Link κ (marksOf κ σ.R) σ
  flags : Flags κ σ.R

/-! ## The bad states -/
/-- A corrupt base dealer of a held deal whose points at some honest parties that echoed lie on no row. -/
def RowsBad (s : State G) : Prop := ∃ κ l d, s.HoldsDeal κ l d ∧ ∃ b ∈ d.base, b ∈ G.C ∧ ∃ v k, ∃ S : Finset (Party G),
  (∀ j ∈ S, j ∉ G.C ∧ (s.proc κ j).deal = some d ∧ (s.proc κ j).got b ≠ none) ∧
  ¬ ∃ p : Row G, ∀ j ∈ S, (s.proc κ j).pt b v k = Locks.evalRow p (G.x j)
/-- Two openings with one digest at the label of a corrupt dealer's lot or of a drawn lot, where no write comes. -/
def TwoOps (L : LState G) : Prop := ∃ κ i b, ∃ (op op' : Op) (d : Dig), op ≠ op' ∧ (i ∈ G.C ∨ L.lots κ i b ≠ none) ∧
  (L.own (.commit (κ, i, b) op)).map Prod.fst = some d ∧ (L.own (.commit (κ, i, b) op')).map Prod.fst = some d
/-- **A bad state of the lazy game.** -/
def Bad (L : LState G) : Prop := RowsBad L.s ∨ TwoOps L ∨ L.lateHit = true

/-! ## What steps keep -/
/-- A step that draws hidden values keeps the lazy game's processes and the reduction's flags. -/
structure Kept (σ σ' : Joint G) : Prop where
  s : σ'.L.s = σ.L.s
  dealt : ∀ κ v, σ.R.dealtV κ v = true → σ'.R.dealtV κ v = true
  keyed : ∀ κ, σ.R.keyed κ = true → σ'.R.keyed κ = true
  tabled : ∀ κ, σ.R.tabled κ = true → σ'.R.tabled κ = true
/-- A held deal's locks, a held plan's keys, and its nonces went to the views game. -/
def SessReady (κ : Fin G.U) (σ : Joint G) : Prop := (heldDeal σ.L.s κ).isSome → ∀ v, σ.R.dealtV κ v = true
def KeysReady (κ : Fin G.U) (σ : Joint G) : Prop := (heldPlan σ.L.s κ).isSome → σ.R.keyed κ = true
def NoncesReady (κ : Fin G.U) (σ : Joint G) : Prop := (heldPlan σ.L.s κ).isSome → σ.R.tabled κ = true
/-- A step that only reads oracles: the tables grow, and nothing else changes but the flag of late hits. -/
structure Reads (σ σ' : Joint G) : Prop where
  L : σ'.L = { σ.L with own := σ'.L.own, lateHit := σ'.L.lateHit }
  R : σ'.R = { σ.R with l := { σ.R.l with own := σ'.R.l.own } }
  VS : σ'.VS = σ.VS
  ownL : ∀ z v, σ.L.own z = some v → σ'.L.own z = some v
  ownR : ∀ z v, σ.R.l.own z = some v → σ'.R.l.own z = some v
  TL : ∀ z v, σ.TL z = some v → σ'.TL z = some v
  TV : ∀ z v, σ.TV z = some v → σ'.TV z = some v
  late : σ.L.lateHit = true → σ'.L.lateHit = true
/-- Each honest process's record of each honest dealer is up to date with the draws. -/
def Synced (κ : Fin G.U) (st : LState G) : Prop :=
  ∀ l i t, i ∉ G.C → (st.s.proc κ l).got i = some t → t.2.2.1 = holdingAt κ st i l
end Freshet.Dealing.LazyViews
