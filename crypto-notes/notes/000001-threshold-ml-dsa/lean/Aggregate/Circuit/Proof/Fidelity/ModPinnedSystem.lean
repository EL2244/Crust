import Aggregate.Circuit.Proof.Fidelity.ModPinsTie
import Aggregate.Circuit.Proof.Fidelity.ModTie
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fields Aggregate.Iop.Mod.Systems

open Classical Finset
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tie
open Aggregate.Iop.Fidelity.Shown (System sorts)
open Aggregate.Iop.Fidelity.Pinned (Rest)
open Aggregate.Iop.Fidelity.PinsTie (Row)

namespace Aggregate.Iop.Mod.Fidelity.End

open Aggregate.Iop.Fields (K E4)

theorem stacked_len {P : Inner.Pins} {ids : Finset ℕ} {l : Decode.InnerStmt} {msg : ℕ → ℕ → BitVec 64}
    {T : Inner.Tables.Tabs} {bm : Finset ℕ} {s : ℕ} {L : ℕ → ℕ} {MU M Cz : ℕ} {key : List (ClaimFold.Entry E4)}
    (h : Top.Stacked ⟨P, T.rm β bm s, ids, l, msg⟩ MU M Cz key) :
    Top.Stacked ⟨P, { T.rm β bm s with len := L }, ids, l, msg⟩ MU M Cz key := h

def Sizes (y : All.Circuit) (x : Row) : Prop :=
  y.k ∈ [1, 4] ∧ y.c.n + 2 ≤ y.cz ∧ y.cz ≤ y.S.mu ∧ 18 ≤ y.S.m ∧ y.cz + 24 ≤ 911 ∧ y.S.lty = 4 ∧
    y.payload = 36 + 4 * (y.S.mu + y.S.m + 6) ∧ x.pins.n = y.c.n ∧ 2 ^ y.c.n - 16 < 2 ^ 16 ∧
    y.c.coms = 1 + 7 * 2 ^ x.pins.capLog

instance (y : All.Circuit) (x : Row) : Decidable (Sizes y x) := by unfold Sizes; infer_instance

theorem circuit_of (b : ℕ) (hb : b ∈ bytes) : ∃ y x, All.circuitOf b = some y ∧
    classes.find? (fun x => x.c.n = y.c.n) = some x ∧ x.c = y.c ∧ Sizes y x := by
  rw [show bytes = [16, 18, 20, 22, 24, 26, 28, 30, 48, 50, 52, 54] by decide] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, _, rfl, rfl, rfl, by decide⟩

noncomputable def made (nm : sorts.Dig) (y : All.Circuit) (x : Row) (r : Systems.System) (L : Terms) :
    Shown.System Rest :=
  { pinned := ⟨nm, y.S.mu, y.S.m, y.cz, y.c.n, y.k, r.pin.ly.mu, r.pin.ly.sl, r.pin.ly.cut,
      Stack.keyOf L, univ.filter fun k => zOf y.S.mu y.S.m y.cz k = none⟩
    kind := kind x, levels := y.height, verify := All.verify ops Q.limb y 0
    ran := fun X σ o => Top.runOf X embAlg σ (All.top y.c y.S) (Pinned.opened σ) o.rest }

structure Got (name : ℕ → sorts.Dig) (file : ℕ → List UInt8) (b : ℕ) (y : All.Circuit) (x : Row)
    (r : Systems.System) (L : Terms) : Prop where
  circuit : All.circuitOf b = some y
  cls : x ∈ classes ∧ x.c = y.c ∧ Sizes y x
  pin : Systems.systems.find? (fun c => c.pin.byte = b) = some r ∧ y.S.mu = r.pin.MU ∧ y.S.m = r.pin.M
  list : Tie.read (file b) = some L
  system : system name file b = some (made (name b) y x r L)
  stacked : ∀ (Z : Statement) bm s, Has x Z → Z.M = { x.tabs.rm β bm s with
    len := itemLen pinned x.tabs.n x.tabs.nq } → Top.Stacked Z.old y.S.mu y.S.m y.cz (Stack.keyOf L)
  key : MessageClaim.KeyOk y.S.mu y.c.n r.pin.ly.mu r.pin.ly.sl r.pin.ly.cut (Stack.keyOf L)
  sum : ∀ gm st (P : ℕ → E4),
    (r.pin.sys gm (mats L) st).tab P = entrySum r.pin.MU r.pin.M (Stack.keyOf L) fun i => P i

theorem class_of {x : Row} (hx : x ∈ classes) {c} (hc : c ∈ pinnedClasses) (h : c.1.n = x.pins.n) :
    c.2 = x.tabs := by
  simp only [pinnedClasses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases mem_classes hx with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

theorem has_of (name : ℕ → sorts.Dig) {file : ℕ → List UInt8} {P : ℕ → Tie.Cert} (hP : Passed file P)
    {b : ℕ} (hb : b ∈ bytes) : ∃ y x r L, Got name file b y x r L := by
  obtain ⟨y, x, h1, h2, hc, hs⟩ := circuit_of b hb
  have hx := List.mem_of_find?_eq_some h2
  obtain ⟨c, hc', ht⟩ := (hP b hb).2.1
  obtain ⟨L, y', hL, h1', hn, ⟨r₀, hr₀, hrb⟩, all⟩ := stack_sound hc' ht
  obtain rfl : y = y' := by simpa [h1] using h1'
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨r₀, hr₀, decide_eq_true hrb⟩ :
    (Systems.systems.find? fun c => c.pin.byte = b).isSome = true)
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := all r (List.mem_of_find?_eq_some hr)
    (by simpa using List.find?_some hr)
  have ct := class_of hx hc' (hn.symm.trans hs.2.2.2.2.2.2.2.1.symm)
  rw [ct, ← a₁, ← a₂] at a₃
  rw [← a₁, ← hn] at a₄
  refine ⟨y, x, r, L, h1, ⟨hx, hc, hs⟩, ⟨hr, a₁, a₂⟩, hL, ?_,
    fun Z bm s _ hM => ?_, a₄, a₅⟩
  · simp only [End.system, h1, Option.bind_some, h2, hr, hL, Option.map_some]
    rfl
  · obtain ⟨P, M, ids, l, msg⟩ := Z
    dsimp only at hM
    subst hM
    exact stacked_len (a₃ ⟨P, x.tabs.rm β bm s, ids, ⟨l.R, l.bm, l.msg, 0⟩, msg⟩ bm s rfl)

variable {name : ℕ → sorts.Dig} {file : ℕ → List UInt8} {b : ℕ} {y : All.Circuit} {x : Row}
  {r : Systems.System} {L : Terms}

theorem Got.whole (h : Got name file b y x r L) :
    (made (name b) y x r L).whole = All.whole ops Q.limb y {} := by
  obtain ⟨-, hc, -, -, -, -, -, h4, hp, hn, -, hm⟩ := h.cls
  have d : (made (name b) y x r L).dims = y.dims := by
    show (⟨y.height, 2 ^ x.pins.n / 64, y.k, 1 + 7 * 2 ^ x.pins.capLog,
      36 + 4 * (y.S.mu + y.S.m + 6), x.c.descPre⟩ : Dims) = _
    rw [hn, ← hm, ← hp, hc]; rfl
  have s : (made (name b) y x r L).stack = y.S := by
    show (⟨y.S.mu, y.S.m, 4⟩ : Stack) = _
    rw [← h4]
  unfold System.whole All.whole
  rw [d, s]
  rfl

theorem Got.recording (h : Got name file b y x r L) :
    (made (name b) y x r L).whole.2 = All.recording ops Q.limb b := by
  rw [h.whole, All.recording, h.circuit]

end Aggregate.Iop.Mod.Fidelity.End
