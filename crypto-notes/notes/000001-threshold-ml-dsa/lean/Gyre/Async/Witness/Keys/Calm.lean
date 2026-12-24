import Gyre.Async.Witness.Keygen.RunC
import Gyre.Async.Witness.Keygen.RunD
import Gyre.Async.Witness.Keygen.RunE
import Gyre.Async.Witness.Keys.Val
open Gyre.Async.Game
noncomputable section
namespace Gyre.Async
namespace JoinRun.Kg
open Gyre.Async.Arith Gyre.Async.Game.Wit
open Gyre.Async.Base.Wit
open Gyre.Async.Base
open Gyre.Async.Game (K48)
open Gyre.Async.Wit48
variable [Pick] {σ : State ℕ U} {s : Sid ℕ U} {D : Stmts ℕ U}

theorem shown_full {pids xs sh} (hS : Setting Wit.ctx σ s pids xs sh) (ht : s.hd.target = r4)
    (hk : s.hd.kind = .keygen ∨ s.fromBlank = true) : ∃ τ D vals o, Upto Wit.ctx .none 20000 σ τ ∧
      (Wit.ctx.NoLuck σ → Wit.ctx.NoLuck τ) ∧
      Shown Wit.ctx τ s (if s.fromBlank then some (Wit.ctx.keyOn s.f fun k => JoinRun.trueW Wit.ctx s D (.key k)) else none)
        (shareOf Wit.ctx s D vals) o ∧ (s.fromBlank = true → ∃ pub, Has0 τ (.used s .pub 1 pub) ∧ pub.deals = [D]) ∧
      Flat s D ∧
      Ctx.counted .none s 1 D = [1, 2, 3, 4].map (fun i => (i, hdOf Wit.ctx s i 0 (sh (i - 1)))) ∧
      (s.hd.kind = .keygen → vals = both s D) := by
  have hr : s.committee = r4 := hS.committee
  have hns : s.hd.kind ≠ .sign := by
    rcases hk with e | e
    · simp [e]
    · simp only [Sid.fromBlank, Bool.and_eq_true, decide_eq_true_eq] at e
      simp [e.1]
  have ht4 : s.t ≤ 4 := by simp [Sid.t, hr, r4]
  obtain ⟨D, σ1, s1, hD, hcnt, hposns, -, -, -, -, -, -, L1⟩ := dealing' ctx_good (hr ▸ ctx_committee) hS 0 rfl
  have hl : D.length = 4 := by simpa using congrArg List.length hposns
  have hF := flat_of hS (fun _ => by rw [Sid.n', ht]; rfl) hcnt hl
  obtain ⟨x, ks, b0, hd⟩ := between_of_Dealt hS.four hD
  have R0 := runs_first hF hns
  obtain ⟨σ2, s2, L2, Y1, b1, o1, f1, -⟩ := pre_step (k := 0) (vals := []) b0 (by rw [ctx_N]; decide) ht4 hF.counted hl
    (fun j hj => (hd j hj).fresh s _) (fun j _ => by rw [R0.reads]; rfl) R0.npre R0.runs R0.mode R0.ne
    fun _ => mulTrue_nil R0.reads
  by_cases hg : s.hd.kind = .keygen
  · have R1 := runs_second hF hg
    obtain ⟨σ3, s3, L3, Y2, b2, o2, f2, -⟩ := pre_step (k := 1) (vals := Wit.first s D) b1 (by rw [ctx_N]; decide) ht4 hF.counted hl
      (fun j hj => fresh_after ((hd j hj).fresh s _) (f1 j hj) (by simp))
      (fun j hj => by rw [R1.reads]; simp [Proc.openedAll, o1 j hj, Wit.first]) R1.npre R1.runs R1.mode R1.ne
      fun _ => mulTrue_one R1.reads R0.reads
    obtain ⟨τ, o, m, S, u⟩ := out_phase (vals := both s D) b2.four hr ht ctx_committee (fun q _ => ctx_cor q) hS.opn (fun j hj => by
      have e0 := (openedAt_keep (f2 j hj) (st' := .pre 0) (by simp)).trans (o1 j hj)
      have e1 := o2 j hj
      simp only [addMem_addMem] at e0 e1 ⊢
      refine ripe_of_dealt (hd j hj) (fun z hz => (List.mem_append.1 hz).elim (fun h => ⟨1, f2 j hj z h⟩)
        fun h => ⟨0, f1 j hj z h⟩) ?_
      rw [(outOk_keygen hF hg).2]
      simp [Proc.openedAll, e0, e1, both, Wit.first]) (outOk_keygen hF hg).1
    exact ⟨τ, D, _, o, (((s1.trans s2).trans s3).trans m.upto).mono, m.luck ∘ L3 ∘ L2 ∘ L1, S, u, hF, hcnt, fun _ => rfl⟩
  · have hb := hk.resolve_left hg
    obtain ⟨τ, o, m, S, u⟩ := out_phase (vals := Wit.first s D) b1.four hr ht ctx_committee (fun q _ => ctx_cor q) hS.opn
      (fun j hj => ripe_of_dealt (hd j hj) (fun z hz => ⟨0, f1 j hj z hz⟩) (by
        rw [(outOk_reshare hF hb).2]
        simp [Proc.openedAll, o1 j hj, Wit.first])) (outOk_reshare hF hb).1
    exact ⟨τ, D, _, o, ((s1.trans s2).trans m.upto).mono, m.luck ∘ L2 ∘ L1, S, u, hF, hcnt, (absurd · hg)⟩
end JoinRun.Kg
end Gyre.Async
