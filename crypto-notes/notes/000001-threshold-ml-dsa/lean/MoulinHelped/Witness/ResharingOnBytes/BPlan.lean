import MoulinHelped.Witness.OnBytes.HandWalk
import MoulinHelped.Witness.ResharingOnBytes.BLow
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.ByteMove.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped

structure Mach2 (g : Oracles) (T : Table Tri) (rid₁ rid₂ : Dig) (wd : Sit → Vals) (tab : Wit.Tab kit) (h : Bytes → Dig)
    (L : Low2 Below g h) : Prop where
  fair : Wit.Fair kit tab
  ora : Wit.oraTab kit tab = g
  hash : ∀ y, tab (Wit.funAt kit (.hash y)) = h y
  sound : ∀ q m r m', L.act q m r m' → (r, m') ∈ (fixed tab (raise (Wit.handler kit q m))).support
  core : ∀ m, L.core m = m.1.2
  first : ∃ pk m, (pk, ({ pk := pk }, m.1), m.2) ∈ (fixed tab (raise ((Wit.Γ kit).first ()))).support ∧ Keys pk ∧
    L.core m = .init ∧ 30 ≤ L.room m
  make : ∀ (l : Link Tri) r p m e y z, l.runBelow = .inl e → l.task = tK → l.party ∈ act tK → l.seeds = [] → l.sid = List.ofFn rid₁ →
    (l.n = 1 → Marked L m l) →
    (y, z) ∈ (fixed g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf tK T l.party else fun _ => none } 0
      (if l.n = 23 then wd l.party else 0)).answer (L.core m))).support →
    ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
  hand : ∀ (l : Link Tri) key r p m e y z, l.runBelow = .inl e → l.task = tH key → l.seeds = [] → l.sid = List.ofFn rid₂ → (l.n = 1 → Marked L m l) →
    (y, z) ∈ (fixed g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf (tH key) 0 l.party else fun _ => none } 0 0).answer
      (L.core m))).support → ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
  next : ∀ (l : Link Tri) r p m e y z, l.runBelow = .inr e → l.fast = false → (y, z) ∈ (fixed g ((StepCall.next e r p).answer (L.core m))).support →
    ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
def Machine2 : Prop := kit.Ok ∧ ∀ (g : Oracles) (T : Table Tri) (rid₁ rid₂ : Dig) (wd : Sit → Vals) (h : Bytes → Dig), Plain tK T →
  (∀ j, wd j ∈ (fixed g drawWideMask).support) → (List.ofFn rid₁).headD 0 ≠ (List.ofFn rid₂).headD 0 →
  ∃ tab L, Mach2 g T rid₁ rid₂ wd tab h L
end MoulinHelped.ByteMove.Hand
