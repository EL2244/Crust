import ExactSeeds.SlotRuns.Statement.Simulator
import Common.Tools.OracleTable
/-! Pads, covers, blinds and MACs as one host with a hidden table, and a host that draws its answers as it goes. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine
open SeedEngine (signed lagrange)
open scoped ENNReal
variable {Γ : Profile} (G : Engine Γ)

/-- What all senders under one digest share: the round, the senders of each place under pads, the online set, the rings of Verdict, the
label of its blinds, and the bundles that are sent. -/
structure Frame where
  (r : ZMod (2 ^ 16)) (S : Fin G.most → G.Spot → Finset G.H) (O : Finset G.H) (rings : Rg → Prop) (lab : G.Tag × Fin 3)
  (B : Rg → Fin G.room → Prop)
/-- What one sender adds: its message without hidden pads, blinds and covers, and the factors of the hidden blinds. -/
structure Own where (t : G.Msg) (b : G.H → G.Ver) (κ : G.Blinds) (p : G.Packet)
inductive BoxCall
  | send (g : G.Dg) (j : G.H) (f : Frame G) (d : Own G)
  | test (g : G.Dg) (v : G.H) (f : Frame G) (d : Own G) (y : G.Ver)
  | mac (g : G.Dg) (j : G.H) (ends : Finset G.H)
  | admit (g : G.Dg) (v : G.H) (S : Finset G.H) (y : G.Mac)
variable {G}
@[reducible] def BoxCall.Ans : BoxCall G → Type | .send .. => G.Sent | .mac .. => G.H → G.Mac | .test .. | .admit .. => Prop
variable (G) in
structure BoxLog where
  (sent : G.Dg → G.H → Option (Frame G × Own G × G.Sent)) (macs : G.Dg → G.H → Option (Finset G.H × (G.H → G.Mac))) (foul : Prop)
def BoxLog.start : BoxLog G := ⟨fun _ _ => none, fun _ _ => none, False⟩

variable (C : Finset G.H)
/-- The value of Verdict from `j` toward `v`. -/
def realTo (w : G.Streams) (g : G.Dg) (j : G.H) (f : Frame G) (d : Own G) (v : G.H) : G.Ver := fun c =>
  if f.rings c then d.b v c + G.cut c (∑ i, w.blind f.lab.1 G.plus f.lab.2 v c i * d.κ c i) +
    ∑ l ∈ (f.O \ C).erase j, signed j l (w.verdict g v s(j, l) c) else 0
/-- The hidden part of the cover of `j` among `O`, from the values `z` of the keys. -/
def hiddenCover (c : Rg) (O : Finset G.H) (z : Finset G.H → G.P c) (j : G.H) : G.P c :=
  (G.slots c).cover O {B ∈ G.family | B ⊆ O ∧ Disjoint B C} z j
/-- The answers from the hidden table `w`. -/
def boxReal (w : G.Streams) : (x : BoxCall G) → x.Ans
  | .send g j f d => (fun a x => if j ∈ f.S a x then d.t a x + ∑ l ∈ (f.S a x \ C).erase j, signed j l (w.pad f.r g s(j, l) a x) else 0,
      fun v => if v ∈ f.O.erase j then realTo C w g j f d v else 0,
      fun c n => if j ∈ f.O ∧ f.B c n then d.p c n + hiddenCover C c f.O (w.cover f.r g · c n) j else 0)
  | .test g v f d y => ∀ c, f.rings c → y c + realTo C w g v f d v c = 0
  | .mac g j ends => fun v => if v ∈ ends then w.mac g j v else 0
  | .admit g v S y => y = ∑ j ∈ S, w.mac g j v

namespace BoxLog
variable (L : BoxLog G)
/-- The sum of an entry of the log over the honest members of `S` but `j`. -/
def total {A : Type} [AddCommMonoid A] (g : G.Dg) (S : Finset G.H) (j : G.H) (φ : Own G × G.Sent → A) : A :=
  ∑ l ∈ (S \ C).erase j, ((L.sent g l).map fun y => φ y.2).getD 0
/-- The factors of the hidden blinds cancel in the ring `c`. -/
def Cancels (g : G.Dg) (j : G.H) (f : Frame G) (d : Own G) (c : Rg) : Prop := ∀ i, d.κ c i + L.total C g f.O j (·.1.κ c i) = 0
/-- The honest members of `O` that have sent under `g`. -/
def earlier (g : G.Dg) (O : Finset G.H) : Finset G.H := {l ∈ O \ C | L.sent g l ≠ none}
/-- The message from uniform values `u`, `u'`, `u''`. -/
def message (g : G.Dg) (j : G.H) (f : Frame G) (d : Own G) (u : G.Msg) (u' : G.H → G.Ver) (u'' : G.Packet) : G.Sent :=
  (fun a x => if j ∈ f.S a x then
      if Others C (f.S a x) j (L.sent g) then d.t a x + L.total C g (f.S a x) j fun y => y.1.t a x - y.2.1 a x else u a x
    else 0,
  fun v c => if v ∈ f.O.erase j ∧ f.rings c then
      if v ∈ C ∧ Others C f.O j (L.sent g) ∧ L.Cancels C g j f d c then d.b v c + L.total C g f.O j fun y => y.1.b v c - y.2.2.1 v c
      else u' v c
    else 0,
  fun c n => if j ∈ f.O ∧ f.B c n then
      if #(L.earlier C g f.O) + G.kappa < #(f.O \ C) then u'' c n else
        d.p c n + lagrange (Sum.elim (G.slots c).a (G.pts c).x) (univ.disjSum (f.O ∩ C ∪ L.earlier C g f.O))
          (Sum.elim 0 fun l => if l ∈ C then 0 else ((L.sent g l).map fun y => y.2.2.2.2 c n - y.2.1.p c n).getD 0) ((G.pts c).x j)
    else 0)
/-- The call breaks the discipline under which the two hosts agree. -/
def Fouls : BoxCall G → Prop
  | .send g j f _ => L.sent g j ≠ none ∨ j ∉ f.O \ C ∨ (∃ l y, L.sent g l = some y ∧ y.1 ≠ f) ∨
      (Others C f.O j (L.sent g) ∧ (∃ c, f.rings c) ∧ ∃ g' l y, g' ≠ g ∧ L.sent g' l = some y ∧ y.1.lab = f.lab ∧ (∃ c, y.1.rings c) ∧
        ∀ l' ∈ y.1.O \ C, L.sent g' l' ≠ none) ∨
      ((∃ c n, f.B c n) ∧ ¬ (G.Spare ∧ #f.O = Γ.M))
  | .test g v f d _ => (¬ ∃ m, L.sent g v = some (f, d, m)) ∨ ¬ ∃ c, f.rings c
  | .mac g j _ => L.macs g j ≠ none
  | .admit .. => False
end BoxLog
/-- The answers with no hidden table. -/
def boxIdeal : (x : BoxCall G) → BoxLog G → PMF (x.Ans × BoxLog G)
  | .send g j f d, L => (unif G.Msg).bind fun u => (unif (G.H → G.Ver)).bind fun u' => (unif G.Packet).map fun u'' =>
      let m := L.message C g j f d u u' u''
      (m, { L with sent := update L.sent g (update (L.sent g) j (some (f, d, m))), foul := L.foul ∨ L.Fouls C (.send g j f d) })
  | .test g v f d y, L => .pure (Others C f.O v (L.sent g) ∧ ∀ c, f.rings c →
      L.Cancels C g v f d c ∧ y c + d.b v c + L.total C g f.O v (fun z => z.1.b v c - z.2.2.1 v c) = 0,
      { L with foul := L.foul ∨ L.Fouls C (.test g v f d y) })
  | .mac g j ends, L => (unif (G.H → G.Mac)).map fun u =>
      let m := fun v => if v ∈ ends then u v else 0
      (m, { L with macs := update L.macs g (update (L.macs g) j (some (ends, m))), foul := L.foul ∨ L.Fouls C (.mac g j ends) })
  | .admit g v S y, L => .pure ((∀ j ∈ S, ∃ z, L.macs g j = some z ∧ v ∈ z.1) ∧ y = ∑ j ∈ S, ((L.macs g j).map (·.2 v)).getD 0, L)

/-- The hidden table against drawn answers, up to a foul, for each test of Verdict `1/k` and for each test of MACs `1/|Mac|`. -/
def BoxLe : Prop := ∀ (Γ : Profile) (G : Engine Γ) (C : Finset G.H) (k : ℕ), #C ≤ Γ.f → (∀ c, Surjective (G.cut c)) →
  (∀ c, k ≤ Fintype.card (G.Vd c)) →
  ∀ (α : Type) (p : Prog (BoxCall G) BoxCall.Ans α) (n n' : ℕ), p.Calls (fun | .test .. => true | _ => false) n →
    p.Calls (fun | .admit .. => true | _ => false) n' → ∀ F : α → ℝ≥0∞, (∀ a, F a ≤ 1) →
    mean (unif G.Streams) (fun w => mean (fixed (boxReal C w) p) F) ≤
      mean (lawWith (boxIdeal C) p .start) (fun r => if r.2.foul then 1 else F r.1) + n / k + n' / Fintype.card G.Mac
end ExactSeeds.SlotRuns.Proof
