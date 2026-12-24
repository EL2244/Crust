import Refine.OutsideTables.Statement.Coordinator
import Refine.Frazil.Statement.Honest
/-! # Rows, shares and sums fit

Sections 3 to 5 of specs/outside-tables.md, on the specification alone, for parties that follow it. -/
noncomputable section
namespace Refine.OutsideTables
open Aeneas Aeneas.Std Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp pointP)
open Refine.Frazil (deg slotK firstCell)
open Refine.Frazil.Honest (Shares)

/-- Each party in A and each party in B hold the same layer key for each other. -/
def Paired2 (layer : ℕ → List Bytes) (A B : List ℕ) : Prop := ∀ a ∈ A, ∀ j ∈ B, (layer a)[j]! = (layer j)[a]!
/-- The points x a of the helpers in O share the values v in slot s with degree d. -/
def SharesAt (p : Profile) (d s : ℕ) (O : List ℕ) (x : ℕ → Vals) (v : Vals) : Prop := ∀ i,
  Shares pointP (-(s : Fp)) d (setOf O) (fun a => (x a).1 i) (v.1 i) ∧
  Shares (pointE (deg p.inner)) (slotK p.inner s) d (setOf O) (fun a => (x a).2 i) (v.2 i)

/-- **Layer keys, rows and shares.** Equal pair keys of one run give equal layer keys. The weighed rows and the shares of all signers add up to the
weighed first sums, and these give the value in each slot if the senders are d + κ or more. Points modulo q give the value at -1. The arcs have these numbers for the degrees
h and 2h. -/
def RowsFit : Prop :=
  (∀ (x y : Pairs) kid, x.«name» = y.«name» → x.me.val < y.keys.val.length → y.me.val < x.keys.val.length →
    (keyList x.keys)[y.me.val]! = (keyList y.keys)[x.me.val]! → (layerOf x kid)[y.me.val]! = (layerOf y kid)[x.me.val]!) ∧
  ∀ p, Row p → (∀ layer O O' z v s n (x r σ : ℕ → Vals), Paired2 layer O O' →
      (∀ a ∈ O, total O' (fun j => pairOf (layer a)[j]! z v a j n) = some (r a)) → (∀ j ∈ O', share p (layer j) j z v O s n = some (σ j)) →
      (O.map fun a => (x a - r a) * weightAt p O a s).sum + (O'.map σ).sum = (O.map fun a => x a * weightAt p O a s).sum) ∧
    (∀ (O : List ℕ) d (x : ℕ → ℕ → Vals) (v : ℕ → Vals), O.Nodup → (∀ a ∈ O, a < p.m.val) → d + slots p ≤ O.length →
      (∀ s < slots p, SharesAt p d s O (x s) (v s)) → ∀ s < slots p,
        (O.map fun a => (∑ t ∈ Finset.range (slots p), indicator p t a * x t a) * weightAt p O a s).sum = v s) ∧
    (∀ (O : List ℕ) d x v, O.Nodup → (∀ a ∈ O, a < p.m.val) → d < O.length → SharesAt p d 0 O x v → (O.map fun a => x a * weightAt p O a 0).sum = v) ∧
    (∀ (O : List ℕ) d (x : ℕ → Fq) v, O.Nodup → (∀ a ∈ O, a < p.m.val) → d < O.length → Shares pointQ (-1) d (setOf O) x v →
      (O.map fun a => x a * weight pointQ (-1) (setOf O) a).sum = v) ∧
    ∀ τ y S, (sendersOf p τ y).length = p.h.val + slots p ∧ (everyone p).length = 2 * p.h.val + slots p ∧
      (enrollers p S).length = 2 * p.h.val + 1

/-- **Pads cancel,** among the signers of a list and among makers. -/
def PadsCancel : Prop :=
  (∀ (s : ℕ → list.Lasting) (o : Opened) p d kind i l long r, (∀ j ∈ numbers p o.S, (s j).record.profile = p ∧ (s j).me.val = j) →
    Paired2 (fun j => layerAt (s j)) (numbers p o.S) (numbers p o.S) → total (numbers p o.S) (fun j => o.pads (s j) d kind i l long) = some r → r = 0) ∧
  ∀ (sh : ℕ → key.Share) layer x v n (O : List ℕ) r, (∀ a ∈ O, (sh a).me.val = a) → O.Nodup → Paired2 layer O O →
    total O (fun a => makerPad (sh a) (layer a) x v n O) = some r → r = 0

/-- The sum of two enrolments. -/
def Keyed.plus (a b : Keyed) : Keyed := ⟨a.s₁ + b.s₁, a.wires + b.wires, a.products + b.products⟩
/-- **The forms are linear,** so the messages and the coordinator's own values add up to the form on the values. On true products Open
gives λ (T(c) + r̂ - D) - a^P and λ' (1 + b) + a² for the verdict bit b at D. On these values Answer gives f^P ∘ λ (T(c) + r̂ - D), f⁰ λ' b and
f¹ λ' (1 + b), so at a true D the terms on each κ^P vanish, and b decides on which of κ⁰ and κ¹ the term vanishes. No token and no test
of rejection enters. -/
def FormsFit : Prop := ∀ p c D,
  (∀ k k' u u' (w w' y y' e : Vals), maskForm c (k.plus k') (u + u') (w + w') = maskForm c k u w + maskForm c k' u' w' ∧
    openForm p c (k.plus k') D (u + u') (w + w') (y + y') = openForm p c k D u w y + openForm p c k' D u' w' y' ∧
    answerForm e (w + w') (y + y') = answerForm e w y + answerForm e w' y' ∧ scaledBy c (k.plus k').s₁ = scaledBy c k.s₁ + scaledBy c k'.s₁) ∧
  ∀ (k : Keyed) (u lu : ℕ → Fp) (lock w : Vals) bit, let n := keepers p; let y := kitProducts n lock w bit
    let gap := maskForm c k u w - D; let b := bit (firstCell p.inner D); let e := openForm p c k D lu w y
    (∀ i < 4, k.wires.1 (128 + i) = lock.1 i) → k.wires.2 0 = lock.2 0 → (∀ i < 512, k.products.1 i = k.wires.1 (i / 4) * lock.1 (i % 4)) →
    (∀ i < 1024, lu i = u (i / 4) * lock.1 (i % 4)) →
    (∀ i < 4, e.1 i = lock.1 i * gap - w.1 (1 + i)) ∧ e.2 0 = lock.2 0 * (1 + b) + w.2 0 ∧ ∀ t < n,
      (∀ i < 6, (answerForm e w y).1 (6 * t + i) = circ (fun j => w.1 (5 + 8 * t + j)) (fun j => lock.1 j * gap) i) ∧
      (answerForm e w y).2 (2 * t) = w.2 (1 + 2 * t) * lock.2 0 * b ∧ (answerForm e w y).2 (2 * t + 1) = w.2 (2 + 2 * t) * lock.2 0 * (1 + b)

/-- All helpers hold shares of one key under the row p, and one layer key with each signer in S. -/
structure Crew (p : Profile) (sh : ℕ → key.Share) (layer : ℕ → List Bytes) (S : ℕ) : Prop where
  row : Row p
  shares : ∀ a < p.m.val, FitShare (sh a) ∧ pro (sh a) = p ∧ (sh a).me.val = a ∧ kidOf (sh a) = kidOf (sh 0)
  keys : Paired2 layer (everyone p) (numbers p S)
/-- **An honest enrolment** passes the coordinator's tests on its messages, and the sums and the shares of all signers add up to the weighed points of the senders. -/
def EnrolFit : Prop := ∀ p sh layer S (m : ℕ → Bytes) (σ : ℕ → Keyed), Crew p sh layer S →
  (∀ a < p.m.val, enrolment (sh a) (layer a) S = some (m a)) → (∀ j ∈ numbers p S, keyShare p (layer j) j (kidOf (sh 0)) S = some (σ j)) →
  let first := (enrollers p S).take (keepers p); let all (f : Keyed → Vals) := ((numbers p S).map fun j => f (σ j)).sum
  ∃ y, enrolSums p S ((everyone p).map m) = .ok y ∧
    (∀ i < 1280, y.s₁ i + ((numbers p S).map fun j => (σ j).s₁ i).sum =
      (first.map fun a => cast (nats (sh a).s1.val) i * weight pointQ (-1) (setOf first) a).sum) ∧
    upTo (132, 1) (y.wires + all (·.wires)) = upTo (132, 1) (first.map fun a => keyWires (sh a) * weightAt p first a 0).sum ∧
    upTo (512, 0) (y.products + all (·.products)) = upTo (512, 0) ((enrollers p S).map fun a => keyProducts (sh a) * weightAt p (enrollers p S) a 0).sum
/-- **An honest hand-off** gives sums at the coordinator, and its message passes the tests of Take on length and MACs at each signer. The refusal of a held short name is left out at both. For û, λ û and the kits the sums and the
shares of all signers add up to the weighed first sums of the senders. -/
def HandFit : Prop := ∀ p sh layer (o : order.Order) rid (made : ℕ → batch.Made) (fresh m : ℕ → Bytes), let O' := numbers p o.signers.val
  Crew p sh layer o.signers.val → (∀ a < p.m.val, FitMade p (made a) ∧ (made a).order = o ∧ bytes (made a).rid.val = rid ∧
    handOff (sh a) (layer a) (made a) (fresh a) = some (m a)) →
  ∃ H, handSums p o ((everyone p).map m) = .ok H ∧
    (∀ (s : list.Lasting) mac, s.record.profile = p → layerAt s = layer s.me.val → (s.me.val, mac) ∈ O'.zip H.macs →
      takes s rid o ((H.attempts.flatMap fun k => Frazil.Desk.shownBytes k.w ++ k.shown) ++ H.coins.flatten ++ mac) = .ok ()) ∧
    (∀ y, ∀ k ∈ H.attempts[y]?, ∀ σ τ : ℕ → ℕ → Fp, let O := sendersOf p o.turn.val y
      (∀ j ∈ O', roundShare p (layer j) j ⟨rid, 0, y⟩ O 1 = some (σ j) ∧ roundShare p (layer j) j ⟨rid, 0, y⟩ (everyone p) 4 = some (τ j)) →
      (∀ i < 256, k.u i + (O'.map (σ · i)).sum = (O.map fun a => spread p O a 1 (packedSecond (sh a) (made a) y).1 i).sum) ∧
      ∀ i < 1024, k.lu i + (O'.map (τ · i)).sum = ((everyone p).map fun a => spread p (everyone p) a 4 (packedLocked (sh a) (made a) y).1 i).sum) ∧
    ∀ y, ∀ k ∈ H.kits[y]?, ∀ σ τ : ℕ → Vals, let b := y / slots p; let s := y % slots p; let O := sendersOf p o.turn.val b
      (∀ j ∈ O', share p (layer j) j (.hand ⟨rid, 1, b⟩) (0, 1) O s (wireLens p).1 = some (σ j) ∧
        share p (layer j) j (.hand ⟨rid, 1, b⟩) (2, 3) (everyone p) s (productLens p).1 = some (τ j)) →
      upTo (wireLens p) (k.1 + (O'.map σ).sum) = upTo (wireLens p) (O.map fun a => packedWires (sh a) (made a) b * weightAt p O a s).sum ∧
      upTo (productLens p) (k.2 + (O'.map τ).sum) =
        upTo (productLens p) ((everyone p).map fun a => packedProducts (sh a) (made a) b * weightAt p (everyone p) a s).sum

/-- **Such helpers exist,** where no length is asked of the lists of layer keys, so empty lists meet the test on them. -/
def CrewMet : Prop := Words64 → ∀ p, Row p → ∀ S, ∃ sh layer, Crew p sh layer S

end Refine.OutsideTables
