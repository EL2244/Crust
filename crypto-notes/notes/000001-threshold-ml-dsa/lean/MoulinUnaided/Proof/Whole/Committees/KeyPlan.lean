import MoulinUnaided.Proof.Whole.Channels.KeyPlan
import MoulinUnaided.Proof.Whole.Committees.VaultPlan
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
open scoped ENNReal
variable {G : Setup} {T : Kinds} {α β : Type} {N : Hosts G}

variable {I₀ Q₀ : Type} {R₀ : Q₀ → Type}
variable (B : Net G T I₀ R₀) (H : Bytes → Out) [U : Under B]
variable {B} (g : Ghost B.sight)

abbrev Ground (B : Net G T I₀ R₀) [Under B] (N : Hosts G) := B.sight.St × Vault N T × Table N T
variable (K : Kem) (nb : ℕ) (f : Prf G T) (sk pk : Host N → Bytes) (tab : Slot N → Bytes)
def server (seals : Bool) : (y : Low B N) → Ground B N → M (y.Reply × Ground B N)
  | .aim x, (z, w) => (fun r => (r.1, (z.1, r.2), w)) <$> (B.aim x z.1).serve B.answer z.2
  | .go x v, (z, w) => (fun r => (r.1.1, (r.1.2, r.2), w)) <$> (B.go x v z.1).serve B.answer z.2
  | .ora x, (z, w) => (fun r => (r.1, (z.1, r.2), w)) <$> B.answer x z.2
  | .logged i n d x, (z, w) => pure (decide (B.sight.logged z i n d x), z, w)
  | .sealed d i j, (z, w) => pure (if seals then B.sight.sealed z.2 d i j else 0, z, w)
  | .refit x t n π r, (z, w) => let y := B.sight.refit x t n π (r, z.2); pure (y.1, (z.1, y.2), w)
  | .svc y, (z, v, F) => (fun r => (r.1.1, z, r.1.2, r.2)) <$> (vault f 3 tab y v).serve (random K sk) F
def ground (seals : Bool) (p : Lay B N β) (w : Ground B N) : PMF (β × Ground B N) :=
  distM H (p.serve (server K f sk tab seals) w)
def runs (text seals : Bool) (A : Prog (Up B N) (Up.Reply B N) α) (u : Notes N T) (w : Ground B N) :
    PMF (α × Notes N T × Ground B N) := lawWith (fun x z =>
  (ground H K f sk tab seals (layer K nb text pk tab x z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)) A (u, w)
structure Inv (text : Bool) (u : Notes N T) (z : B.sight.St) (v : Vault N T) (F : Table N T) : Prop where
  good : g.Good z
  calm : v.lost = false
  rid : u.rid = g.rid z
  own : ∀ c j t, g.born z c = some (j, t) → t.Ok ∧ j ∈ crew t ∧ (∀ i, ¬ Keyed t j i → u.own c i = none) ∧
    (∀ i ∉ G.C, Keyed t j i → ∃ s, u.own c i = some (.inl s) ∧ s.sender = j ∧ s.receiver = i) ∧
    ∀ no ∈ B.record t, j ∈ t.old → (u.rings (.inr no, j)).isSome
  ring : ∀ r j, (u.rings (.inl r, j)).isSome ↔ ∃ c t, g.Is z c j t r
  once : ∀ c j t c' j' t' r, g.Is z c j t r → g.Is z c' j' t' r → t = t' ∧ (j = j' → c = c')
  named : ∀ c j t r, g.Is z c j t r → ∀ i ∈ (crew t).erase j,
    ∃ k, v.key (u.key (.inl r) j i) = .inr k ∧ whose k = (min i j, max i j)
  taken : ∀ c j t r, g.Is z c j t r → ∀ no ∈ B.record t, ∀ i, ¬ Keyed t j i → j ∈ t.old → u.key (.inl r) j i = u.key (.inr no) j i
  records : ∀ no, ∀ a ∉ G.C, (u.rings (.inr no, a)).isSome → ∀ b ∈ (G.on (G.home a) \ G.C).erase a, (u.rings (.inr no, b)).isSome ∧
    ∃ k, v.key (u.key (.inr no) a b) = .inr k ∧ v.key (u.key (.inr no) b a) = .inr k ∧ whose k = (min a b, max a b)
  met : ∀ c j t r, g.Is z c j t r → g.met z c → ∀ i ∈ (crew t).erase j,
    (∃ c', g.Is z c' i t r) ∧ v.key (u.key (.inl r) j i) = v.key (u.key (.inl r) i j)
  unmet : ∀ c, g.rid z c = none → ¬ g.met z c
  unborn : ∀ c, g.born z c = none → g.rid z c = none
  sent : ∀ k e, (k, e) ∈ v.sent → ∃ c t r, g.Is z c e.i t r ∧ g.root z e.d = some (t, r) ∧
    v.key (u.key (.inl r) e.i e.j) = .inr k ∧ B.sight.logged z e.i e.name e.d e.x ∧ (e.name ≠ .inl .one → g.met z c) ∧
    (e.name = .inl .one → e.i ∈ t.old → e.j ∈ (t.new \ G.C).erase e.i → (F (.named k (.encryption r e.i e.j))).isSome)
  passed : ∀ r, g.passed z r → ∃ t, (crew t).Nonempty ∧ ∀ a ∈ crew t, ∃ c, g.Is z c a t r
  seals : ∀ k r i j, (F (.named k (.encryption r i j))).isSome → (u.rings (.inl r, i)).isSome
  pads : ∀ k r, (F (.named k (.pad r))).isSome ∨ (F (.named k (.share r))).isSome → g.passed z r
  waves : ∀ k n d, (F (.named k (.request n d))).isSome → (g.stored z n d).isSome
  stored : text → ∀ n d, ∀ π ∈ g.stored z n d, ∃ t r, g.root z d = some (t, r) ∧ g.passed z r ∧ ∀ a b, a < b → a ∈ t.old \ G.C → b ∈ t.old \ G.C →
    ∃ k, v.key (u.key (.inl r) a b) = .inr k ∧ F (.named k (.request n d)) = some (π a b)
  host : u.host = v.host
  bound : ∀ c i s, u.own c i = some (.inl s) → u.host s.receiver = some s.slot.1 ∧ (u.host s.sender).isSome
def Safe (text : Bool) (u : Notes N T) (w : Ground B N) : Prop := g.lost w.1.2 ∨ Inv g text u w.1 w.2.1 w.2.2
def ForNets (p : ∀ (G : Setup) (T : Kinds) (N : Hosts G) {I₀ Q₀ : Type} {R₀ : Q₀ → Type} (B : Net G T I₀ R₀) [Under B],
    Ghost B.sight → (Bytes → Out) → Kem → ℕ → Prf G T → (Host N → Bytes) → (Host N → Bytes) → (Slot N → Bytes) → Prop) : Prop :=
  ∀ G T N {I₀ Q₀ : Type} {R₀ : Q₀ → Type} (B : Net G T I₀ R₀) [Under B] g H K nb f sk pk tab, Lawful' H g →
    p G T N B g H K nb f sk pk tab
def KeepsEcho : Prop := ForNets fun _ _ _ _ _ _ B _ g H K _ f sk _ tab => ∀ text seals x a e u (w : Ground B _) r n d y rid,
  Inv g text u w.1 w.2.1 w.2.2 → g.Is w.1 a.run a.seat a.task rid → g.root w.1 d = some (a.task, rid) →
  B.sight.logged w.1 a.seat n d y → (n ≠ .inl .one → g.met w.1 a.run) →
  ∀ o ∈ (ground H K f sk tab seals (adds K text tab x a e u r (.echo n d y)) w).support, Safe g text o.1.2 o.2
def KeepsMoves (which : ∀ {G T}, Step G T → Prop) : Prop := ForNets fun _ _ _ _ _ _ B _ g H K _ f sk pk tab =>
  ∀ text seals x a e u (w : Ground B _), which a.step → Inv g text u w.1 w.2.1 w.2.2 → g.Aims w.1 x (some a) → g.Aimed w.1 a →
  ∀ o ∈ (ground H K f sk tab seals (moves K text pk tab x a e u) w).support, Safe g text o.1.2 o.2
def KeepsEarly : Prop := KeepsMoves fun s => s matches .start | .first ..
def KeepsLate : Prop := KeepsMoves fun s => s matches .test .. | .other
def Keeps : Prop := ForNets fun _ _ _ _ _ _ B _ g H K nb f sk pk tab => ∀ text seals x u (w : Ground B _), Safe g text u w →
  ∀ o ∈ (ground H K f sk tab seals (layer K nb text pk tab x u) w).support, Safe g text o.1.2 o.2
def HopSeals : Prop := ForNets fun _ _ _ _ _ _ B _ g H K nb f sk pk tab => ∀ (α : Type) (pay : α → B.σ → ℝ≥0∞) A i z, g.Pays pay →
  (i, z) ∈ (distM H B.init).support → let w : Ground B _ := ((B.notes i, z), .empty, fun _ => none)
  mean (runs H K nb f sk pk tab true true A .init w) (fun r => pay r.1 r.2.2.1.2) ≤
    mean (runs H K nb f sk pk tab true false A .init w) (fun r => pay r.1 r.2.2.1.2)
def HopPads : Prop := ForNets fun _ _ _ _ _ _ B _ g H K nb f sk pk tab => ∀ (α : Type) (pay : α → B.σ → ℝ≥0∞) A i z, g.Pays pay →
  (i, z) ∈ (distM H B.init).support → let w : Ground B _ := ((B.notes i, z), .empty, fun _ => none)
  mean (runs H K nb f sk pk tab true false A .init w) (fun r => pay r.1 r.2.2.1.2) ≤
    mean (runs H K nb f sk pk tab false false A .init w) (fun r => pay r.1 r.2.2.1.2)
end MoulinUnaided.Whole.Pairwise.OnHosts
