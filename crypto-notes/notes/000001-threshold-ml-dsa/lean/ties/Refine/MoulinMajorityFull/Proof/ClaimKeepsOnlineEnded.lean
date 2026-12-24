import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.JoinOnlineState
import Refine.MoulinMajorityFull.Proof.StreamHash
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Simulation.ShapeDigest
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
variable {G : Setup} {X : Tables}

theorem onlineSettled_get {s : State G} {e0 : ℕ} {a0 : OnlineRun G} (ha0 : s.runs[e0]? = some a0) {pool : ReadyBatch}
    (tsL : List ℕ) (m : Bytes) (Kw : (Ask.spend pool.key pool.A m).Ans → Broadcast G → (Party G → Vals) → PostCommit G Bool)
    {e : ℕ} {a : OnlineRun G} (h : (onlineSettled X s e0 a0 pool tsL m Kw).runs[e]? = some a) (hk : a.result ≠ none) :
    (e = e0 ∧ a = { a0 with result := some (some { pool with image := fun x => if x ∈ tsL then none else pool.image x }) }) ∨
      (e ≠ e0 ∧ s.runs[e]? = some a) := by
  have he0 : e0 < s.runs.length := by
    rcases Nat.lt_or_ge e0 s.runs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at ha0; cases ha0
  by_cases hl : e = s.runs.length
  · subst hl
    simp only [onlineSettled, onlineState] at h
    rw [List.getElem?_set_self (by simp)] at h
    obtain rfl := Option.some_inj.mp h
    exact absurd rfl hk
  by_cases hie : e = e0
  · subst hie
    simp only [onlineSettled, onlineState] at h
    rw [List.getElem?_set_ne (by simp; omega), List.getElem?_append_left (by simp; omega), List.getElem?_set_self he0] at h
    exact Or.inl ⟨rfl, (Option.some_inj.mp h).symm⟩
  · right; refine ⟨hie, ?_⟩
    simp only [onlineSettled, onlineState] at h
    rcases Nat.lt_or_ge e s.runs.length with hlt | hge
    · rwa [List.getElem?_set_ne (by simpa using Ne.symm hl), List.getElem?_append_left (by simpa using hlt),
        List.getElem?_set_ne (Ne.symm hie)] at h
    · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h

theorem onlineSettled_wait {s : State G} {e0 : ℕ} {a0 : OnlineRun G} (ha0 : s.runs[e0]? = some a0) {pool : ReadyBatch}
    (tsL : List ℕ) (m : Bytes) (Kw : (Ask.spend pool.key pool.A m).Ans → Broadcast G → (Party G → Vals) → PostCommit G Bool)
    {e : ℕ} {a : OnlineRun G} (ha : s.runs[e]? = some a) :
    ∃ a', (onlineSettled X s e0 a0 pool tsL m Kw).runs[e]? = some a' ∧ a'.wait = a.wait := by
  have he : e < s.runs.length := by
    rcases Nat.lt_or_ge e s.runs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at ha; cases ha
  by_cases hie : e = e0
  · subst hie; rw [ha0] at ha; obtain rfl := Option.some_inj.mp ha
    refine ⟨{ a0 with result := some (some { pool with image := fun x => if x ∈ tsL then none else pool.image x }) }, ?_, rfl⟩
    simp only [onlineSettled, onlineState]
    rw [List.getElem?_set_ne (by simp; omega), List.getElem?_append_left (by simp; omega), List.getElem?_set_self he]
  · refine ⟨a, ?_, rfl⟩
    simp only [onlineSettled, onlineState]
    rw [List.getElem?_set_ne (by simp; omega), List.getElem?_append_left (by simp; omega), List.getElem?_set_ne (Ne.symm hie)]
    exact ha

end Refine.MoulinMajorityFull
