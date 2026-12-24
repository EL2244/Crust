import Gyre.Async.Proof.Keys.MapInjLate
import Gyre.Async.Proof.Keys.MapInjM
import Gyre.Async.Proof.Keys.Rel
open Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω : Ω I} {a : Foe L} {n : ℕ}

theorem linked_of (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) (hF : Fine E ω a n) :
    Linked E ω (Φ E a n ω) (realAt E ω a n).st (made E ω a n) (E.chg a n ω) where
  hash := linked_hash
  kept := linked_kept
  rest := linked_rest hE hp hS hF
  corrupt := linked_corrupt
  strm := linked_strm hE hp hS hF
  head := linked_head hE hp hS hF
  parts := linked_parts hE hp hS hF
  check := linked_check hE hp hS hF
  ends s k run pub m h pf hu hm hw hh j hj hon := by
    have hi := inside (ω := ω) (a := a) hE n
    rcases Top.usedPrescribed _ (Env.good hE).1 _ hi.reach hF.luck s _ run pub hu with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · have e : (E.move ω (E.chg a n ω)).proof s (.pre k) h pf = pf := by
        have h0 : pf.hashes = [] := noHashes hE hi hF.luck s _ h pf (.inr hh)
        obtain ⟨dg, hs, ts, ms⟩ := pf
        obtain rfl : hs = [] := h0
        rfl
      rw [e]
      exact ends_one hE hp hS hF s k pub m h pf hu hm hw hh j hj hon
    · exact ends_two hE hp hS hF s k pub m h pf hu hw hh j
  proof := linked_proof hE hp hS hF
  king s k pub l js hu h1 h2 _ := linked_king hE hF s k pub l js hu h1 h2
  share := linked_share
  tape := linked_tape hE hp hS hF
  still := linked_still hE hp hS hF
  give := linked_give hE hp hS hF
  out := linked_out hE hp hS hF
  encrypted := linked_encrypted hE hp hS hF
  blank := linked_blank hE hp hS hF
  opening := linked_opening hE hp hS hF
theorem used_state (μ : Both.Move₃ Fq (V L) ℕ) (σ : State ℕ (V L)) : used (μ.state σ) = used σ := by
  simp only [used, Both.Move₃.state, List.flatMap_map, Both.Move₃.proc, List.filterMap_map]
  refine List.flatMap_congr fun x _ => List.filterMap_congr fun y _ => ?_
  cases y <;> rfl
theorem phi_inj (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) : Set.InjOn (Φ E a n) {ω : Ω I | Fine E ω a n} := by
  intro ω h ω₂ h₂ e
  have st (j) (hj : j ≤ n) : (E.move ω (E.chg a n ω)).state (realAt E ω a j).st =
      (E.move ω₂ (E.chg a n ω₂)).state (realAt E ω₂ a j).st := by
    rw [← (rel_all hE hp h (linked_of hE hp hS h) j hj).state, e, (rel_all hE hp h₂ (linked_of hE hp hS h₂) j hj).state]
  have hl : ∀ j ≤ n, made E ω a j = made E ω₂ a j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih => rw [made, made, ih (by omega), pairs, pairs, ← used_state, st _ hj, used_state]
  have on {ω} (h : Fine E ω a n) : OnRun E ω (Φ E a n ω) (realAt E ω a n).st (realAt E ω a n).st (made E ω a n) (E.chg a n ω) :=
    ⟨hE, inside hE n, inside hE n, below le_rfl, h.luck, linked_of hE hp hS h⟩
  have t : Twins E a n ω ω₂ := twins_of hE hp hS h h₂ e (hl n le_rfl)
    (by rw [← hide_state (on h), st n le_rfl, hide_state (on h₂)]) (st n le_rfl)
  exact t.eq fun _ Ds _ => t.rowsM Ds
theorem exists_map (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) (n : ℕ) : ∃ Φ : Ω I → Ω I,
    Set.InjOn Φ {ω | Fine E ω a n} ∧ ∀ ω, Fine E ω a n → ∃ Δ, Linked E ω (Φ ω) (realAt E ω a n).st (made E ω a n) Δ :=
  ⟨Φ E a n, phi_inj hE hp hS, fun _ h => ⟨_, linked_of hE hp hS h⟩⟩
end Gyre.Async.Coupling
