import MoulinHelped.Witness.OnBytes.Low
import MoulinHelped.Witness.OnBytes.RunPlan
open Common.Hop
noncomputable section
namespace MoulinHelped.ByteMove.Run
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Approvals (Does hashOf)
abbrev Below := (Wit.Mid Tri).σ × (Wit.Lows kit).σ
def namedOf (T : Table Tri) (j i : Sit) : Option (PairStreams × PairStreams) := if i = j then none else some (T j i, T i j)
def Machine : Prop := kit.Ok ∧ ∀ (g : Oracles) (T : Table Tri) (rid : Dig) (wd : Sit → MoulinMajority.Vals), Plain T → (∀ j, wd j ∈ (fixed g drawWideMask).support) →
  ∃ (tab : Wit.Tab kit) (h : Bytes → Dig) (L : Low Below g h), Wit.Fair kit tab ∧ (∀ parts, hashOf h "rid" parts = List.ofFn rid) ∧
    (∀ q m r m', L.act q m r m' → (r, m') ∈ (fixed tab (raise (Wit.handler kit q m))).support) ∧ (∀ m, L.core m = m.1.2) ∧
    (∃ pk m, (pk, ({ pk := pk }, m.1), m.2) ∈ (fixed tab (raise ((Wit.Γ kit).first ()))).support ∧ Keys pk ∧ L.core m = .init ∧ 6 ≤ L.room m) ∧
    (∀ (l : Link Tri) r p m e y z, l.runBelow = .inl e → (l.task = .keygen 0 ∨ ∃ key, key.committee = 0 ∧ l.task = .batch univ key 4) → (l.n = 2 → l.seeds = []) →
      l.sid.length = 64 → (y, z) ∈ (fixed g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf T l.party else fun _ => none } 0
        (if l.n = 23 ∧ l.task matches .keygen _ then wd l.party else 0)).answer (L.core m))).support →
      ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m') ∧
    (∀ (l : Link Tri) r p m e y z, l.runBelow = .inr e → l.fast = false → (y, z) ∈ (fixed g ((StepCall.next e r p).answer (L.core m))).support →
      ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m') ∧
    ∀ (l : Link Tri) m e keys d z, l.runBelow = .inl e → Does g (.abort e) (L.core m) (.disclosed keys d) z → (∀ x ∈ l.seeds, L.named m x) →
      (∀ i ∈ l.task.partners l.party, L.named m (l.runs i)) →
      ∃ y m', L.act (.abort l) m (some y) m' ∧ y.length = 64 * (l.seeds.length + (l.task.partners l.party).length)
end MoulinHelped.ByteMove.Run
