import MoulinMajority.Witness.OnBytes.HandWalk
import MoulinMajority.Witness.OnBytes.RunMachine
import MoulinMajority.Witness.SigningOnBytes.Low
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority

def Batch (t : Task Tri) : Prop := ∃ key : KeyInfo, key.committee = 0 ∧ t = .batch univ key 4
structure Mach2 (g : Oracles) (T₁ T₂ : Table Tri) (rid₁ rid₂ : Dig) (wd : Sit → Vals) (tab : Wit.Tab kit) (h : Bytes → Dig)
    (L : Low2 Below g h) : Prop where
  fair : Wit.Fair kit tab
  ora : Wit.oraTab kit tab = g
  hash : ∀ y, tab (Wit.funAt kit (.hash y)) = h y
  sound : ∀ q m r m', L.act q m r m' → (r, m') ∈ (fixed tab (raise (Wit.handler kit q m))).support
  core : ∀ m, L.core m = m.1.2
  first : ∃ pk m, (pk, ({ pk := pk }, m.1), m.2) ∈ (fixed tab (raise ((Wit.Γ kit).first ()))).support ∧ Keys pk ∧
    L.core m = .init ∧ 6 ≤ L.room m
  make : ∀ (l : Link Tri) r p m e y z, l.runBelow = .inl e → l.task = .keygen 0 → (l.n = 2 → l.seeds = []) → l.sid = List.ofFn rid₁ →
    (l.n = 1 → Marked L m l) →
    (y, z) ∈ (fixed g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf T₁ l.party else fun _ => none } 0
      (if l.n = 23 then wd l.party else 0)).answer (L.core m))).support →
    ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
  batch : ∀ (l : Link Tri) r p m e y z, l.runBelow = .inl e → Batch l.task → l.sid = List.ofFn rid₂ → (l.n = 1 → Marked L m l) →
    (y, z) ∈ (fixed g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf T₂ l.party else fun _ => none } 0 0).answer
      (L.core m))).support → ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
  next : ∀ (l : Link Tri) r p m e y z, l.runBelow = .inr e → (y, z) ∈ (fixed g ((StepCall.next e r p).answer (L.core m))).support →
    ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
def Machine2 : Prop := ∀ (g : Oracles) (T₁ T₂ : Table Tri) (rid₁ rid₂ : Dig) (wd : Sit → Vals) (h : Bytes → Dig), Plain T₁ →
  Plain T₂ → (∀ j, wd j ∈ (fixed g drawWideMask).support) → (List.ofFn rid₁).headD 0 ≠ (List.ofFn rid₂).headD 0 →
  ∃ tab L, Mach2 g T₁ T₂ rid₁ rid₂ wd tab h L
end MoulinMajority.ByteMove.Run.Sign
