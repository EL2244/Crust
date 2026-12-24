import MoulinHelped.Witness.OnBytes.HandWalk
import MoulinHelped.Witness.OnBytes.RunMachine
import MoulinHelped.Witness.SigningOnBytes.Low
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped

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
  next : ∀ (l : Link Tri) r p m e y z, l.runBelow = .inr e → l.fast = false → (y, z) ∈ (fixed g ((StepCall.next e r p).answer (L.core m))).support →
    ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
  brief : (∀ i j, T₂ i j .online = 0) → ∀ (l : Link Tri) e ts msg m y z, l.task.receivers = ∅ → l.digest.length = 64 → l.digest.getD 0 0 ≠ (List.ofFn rid₁).headD 0 →
    (y, z) ∈ (fixed g ((StepCall.fastSign e ts msg 0).answer (L.core m))).support → ∃ m', L.act (.fastSign l e ts msg) m y m' ∧ L.core m' = z
  onward : (∀ i j, T₂ i j .online = 0) → ∀ (l : Link Tri) r p m e y z, l.runBelow = .inr e → l.fast = true → l.extra = 0 → l.task.receivers = ∅ → l.digest.length = 64 →
    l.digest.getD 0 0 ≠ (List.ofFn rid₁).headD 0 → (y, z) ∈ (fixed g ((StepCall.fastNext e r 0).answer (L.core m))).support →
    ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z
  owed : (∀ i j, T₂ i j .online = 0) → ∀ (l : Link Tri) m, l.task.receivers = ∅ → l.ctx.length = 64 → l.ctx.getD 0 0 ≠ (List.ofFn rid₁).headD 0 →
    l.sid.length = 64 → l.sid.getD 0 0 ≠ (List.ofFn rid₁).headD 0 → L.act (.owed l) m 0 m
  peek : ∀ e r m y, (y, L.core m) ∈ (fixed g ((StepCall.move (.online (.peek e r))).answer (L.core m))).support → L.act (.peek e r) m y m
def Machine2 : Prop := ∀ (g : Oracles) (T₁ T₂ : Table Tri) (rid₁ rid₂ : Dig) (wd : Sit → Vals) (h : Bytes → Dig), Plain T₁ →
  Plain T₂ → (∀ j, wd j ∈ (fixed g drawWideMask).support) → (List.ofFn rid₁).headD 0 ≠ (List.ofFn rid₂).headD 0 →
  ∃ tab L, Mach2 g T₁ T₂ rid₁ rid₂ wd tab h L
end MoulinHelped.ByteMove.Run.Sign
