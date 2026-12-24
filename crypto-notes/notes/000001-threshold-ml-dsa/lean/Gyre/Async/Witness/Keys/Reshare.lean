import Gyre.Async.Witness.Keygen.RunC
import Gyre.Async.Witness.Keygen.RunD
import Gyre.Async.Witness.Keygen.RunE
import Gyre.Async.Witness.Keys.Val
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async
namespace JoinRun.Kg
section
open Gyre.Async.Opening
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A}
structure OutOkK (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) (vals : List (Step × List A)) : Prop where
  kind : s.hd.kind = .reshare
  keyed : s.key.isSome = true
  pre : ∀ st ∈ c.circ.reads s (shape1 c s D) .give, ∃ k, st = .pre k
  comsReads : c.circ.reads s (shape1 c s D) .coms = c.circ.reads s (shape1 c s D) .give
  give : c.circ.runs s (shape1 c s D) vals .give = true
  coms : c.circ.runs s (shape1 c s D) vals .coms = true
  binary : ∀ j ∈ positions4, binaryOpenings (shareOf c s D vals j) = true
theorem OutOkK.notBlank {vals : List (Step × List A)} (hc : OutOkK c s D vals) : s.fromBlank = false := by
  have := hc.keyed
  simp only [Sid.key, Option.isSome_bind] at this
  simp only [Sid.fromBlank, Bool.and_eq_false_iff]
  right
  cases h : s.out with
  | none => simp [h] at this
  | some o => simpa [h, Option.isSome_iff_ne_none] using this
theorem out_keyed {σ : State ℕ A} {p : ℕ → ℕ} {x : ℕ → Proc ℕ A} {vals : List (Step × List A)}
    (h : Four4 c σ s D p x) (hr : s.committee = r4) (ht : s.hd.target = r4) (hok : c.committeeOk r4 = true)
    (hcor : ∀ q < 4, c.cor q = false) (hopen : Ctx.openOk Faults.none s = true)
    (hx : ∀ j ∈ positions4, Ripe c s D vals (x j)) (hc : OutOkK c s D vals) :
    ∃ τ o, Moves c 10000 (fun pid => ∃ j ∈ positions4, pid = p j) σ τ ∧ Shown c τ s s.key (shareOf c s D vals) o := by
  have hN : 4 ≤ c.I.N := by
    simp only [Ctx.committeeOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have : 2 * 4 ≤ c.I.N := hok.1.2
    omega
  have hk : s.hd.kind ≠ .sign := by rw [hc.kind]; simp
  have hb : s.fromBlank = false := hc.notBlank
  have hposns : s.positions' = positions4 := by rw [Sid.positions', Sid.n', ht]; rfl
  obtain ⟨σ1, Y, r, m1, h1⟩ := give_phase h hr ht hok hcor hopen hk hc.give (fun j hj => (hx j hj).took)
    (fun j hj => (hx j hj).noFix) hc.binary
  have F1 : Four4 c σ1 s D p fun j => addMem (Y j) (x j) := ⟨h.four, h.inj, fun j hj => (h1 j hj).1, fun j hj =>
    (h.calm j hj).addMem fun y hy => by rcases (h1 j hj).2.1 y hy with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp⟩
  obtain ⟨σ2, Z, m2, F2, h2⟩ := fix_phase (pub := givePub D vals) (r := r) F1 hr ht hk (fun j hj => (hx j hj).noFix)
    (fun j hj y hy => by
      rcases mem_layers hy with hy | hy
      · rcases (h1 j hj).2.1 y hy with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
      · exact (hx j hj).mem y hy) fun j hj => (h1 j hj).2.2
  set acks := acksOf c s (givePub D vals) r with hacks
  set x2 := fun j => addMem (Z j) (readProc (addMem (Y j) (x j)) s.hd.sequencer (.fix s acks)) with hx2
  have X2 : ∀ j ∈ positions4, Fixed s acks (x2 j) := fun j hj => ⟨(h2 j hj).2, fun q b hz => by
    rcases mem_layers hz with hz | hz
    · rcases (h2 j hj).1 _ hz with e | e | ⟨_, e | e | e⟩ <;> cases e
    rcases List.mem_append.1 hz with hz | hz
    · rcases (h1 j hj).2.1 _ hz with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
    · exact (hx j hj).mem _ hz⟩
  have O2 : ∀ j ∈ positions4, ∀ st, (x2 j).openedAt s st = (x j).openedAt s st := fun j hj st => by
    rw [hx2, openedAt_addMem fun xs hz => by rcases (h2 j hj).1 _ hz with e | e | ⟨_, e | e | e⟩ <;> cases e]
    exact openedAt_addMem (x := x j) fun xs hz => by rcases (h1 j hj).2.1 _ hz with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
  have R2 : ∀ j ∈ positions4, Fresh (x2 j) s .coms := fun j hj z hz => by
    rcases mem_layers hz with hz | hz
    · rcases (h2 j hj).1 _ hz with rfl | rfl | ⟨_, rfl | rfl | rfl⟩ <;> simp [stepOfFact, Pay.name]
    rcases List.mem_append.1 hz with hz | hz
    · rcases (h1 j hj).2.1 _ hz with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
      · simp [stepOfFact]
      · simp [stepOfFact]
    · exact (hx j hj).fresh .coms (by simp) z hz
  have keep : ∀ {y : Proc ℕ A} {j : ℕ}, j ∈ positions4 → (∀ k, y.openedAt s (.pre k) = (x j).openedAt s (.pre k)) →
      y.openedAll s (c.circ.reads s (shape1 c s D) .give) = some vals := fun {y j} hj hy => by
    rw [← (hx j hj).took]
    exact openedAll_congr fun st hst => by obtain ⟨k, rfl⟩ := hc.pre st hst; exact hy k
  have hcv : trueVals c s ⟨[D], [], some acks, vals⟩ .coms 0 =
      c.comsVals Faults.none s (shape1 c s D) vals acks (trueW c s D) := rfl
  have hch : 0 < s.chunks' := by unfold Sid.chunks'; split_ifs <;> omega
  obtain ⟨σ3, x3, m3, F3, -, h3⟩ := open_after_fix (acks := acks) (st := .coms) (vals := vals) F2 hN (by simp) X2
    R2 (fun j hj => by rw [hc.comsReads]; exact keep hj fun k => O2 j hj _)
    (by simp [Ctx.steps, hc.kind, hb]) hc.coms
    (by
      rw [hcv, Output.comsVals_none]
      intro e
      have := Output.coms_length c (s := s) (η := shape1 c s D) (vals := vals) (x := trueW c s D)
      rw [(List.append_eq_nil_iff.1 e).1, hposns] at this
      simp at this
      omega)
  rw [hcv] at h3
  set cs := padded s.f (c.comsVals Faults.none s (shape1 c s D) vals acks (trueW c s D)) with hcs
  obtain ⟨τ, m6, hau⟩ := show_phase (cs := cs) (rho := []) (pb := []) F3 hr (fun j hj => (h3 j hj).1) fun j hj => by
    simp [Ctx.reshareOpened, (h3 j hj).2.1, hb]
  have hkey : c.newKey Faults.none s [] [] = s.key := by simp [Ctx.newKey, hb, Faults.none]
  refine ⟨τ, _, (((m1.trans m2).trans m3).trans m6).le, rfl, ht, hkey, fun q hq => hau (q + 1) (by simp; omega),
    fun j hj => ?_, fun j hj => ?_⟩
  · have hl : acks.lookup j = some (r j, c.encryptShare (j - 1) s j (r j) (shareOf c s D vals j)) := by
      simp only [positions4, List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> rfl
    rw [Ctx.readShare, Output.mkOut_slot c hcs (hposns ▸ hj), hl]
    exact congrArg some (Output.decrypt_encrypt c _ _ _ _ _)
  · simp only [Ctx.sharePass, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    refine ⟨⟨?_, .inr (hc.binary j hj)⟩, Output.mkOut_com c hcs (hposns ▸ hj)⟩
    rw [shareOf, Output.newShare_length]
    show s.chunks' = if (c.newKey Faults.none s [] []).isSome then 1 else 3
    rw [hkey, hc.keyed, Sid.chunks', if_neg (by rw [hc.kind]; simp), if_pos rfl]
end
section
open Gyre.Async.Arith Gyre.Async.Game Gyre.Async.Game.Wit
open Gyre.Async.Base.Wit
open Gyre.Async.Base
open Gyre.Async.Wit48
variable [Pick] {σ : State ℕ U} {s : Sid ℕ U} {D : Stmts ℕ U}
attribute [local irreducible] Wit.ctx
theorem outOk_keyed (h : Flat s D) (hk : s.hd.kind = .reshare) (hkey : s.key.isSome = true) :
    OutOkK Wit.ctx s D (first s D) ∧ Wit.ctx.circ.reads s (shape1 Wit.ctx s D) .give = [.pre 0] := by
  have hs : s.hd.kind ≠ .sign := by simp [hk]
  have rd : ∀ st, st = .give ∨ st = .coms → Wit.ctx.circ.reads s (shape1 Wit.ctx s D) st = [.pre 0] := by
    rintro _ (rfl | rfl) <;> rw [Wit.ctx_circ, reads_eq, if_neg hs, nsteps_reshare _ hk] <;> rfl
  have rn : ∀ st, Wit.ctx.circ.runs s (shape1 Wit.ctx s D) (first s D) st = true := fun st => by
    rw [shape1_eq', runs_eq Wit.ctx_circ hs, decide_eq_true h.allowed,
      bits_pass Wit.ctx_circ hs (h.ones hs) (vals := first s D) rfl]
    simp [hk]
  have g := rd _ (.inl rfl)
  exact ⟨⟨hk, hkey, fun st e => ⟨0, List.mem_singleton.1 (g ▸ e)⟩, (rd _ (.inr rfl)).trans g.symm, rn _, rn _,
    fun j hj => Plan.bitsOk ctx_fits s (shape1 Wit.ctx s D) _ (first s D) (by rw [g]; rfl) (preOn_first h hs) (rn _) j
      (positions_eq h hs ▸ hj)⟩, g⟩
theorem reshare_keyed {pids xs sh} (hS : Setting Wit.ctx σ s pids xs sh) (ht : s.hd.target = r4) (hk : s.hd.kind = .reshare)
    (hkey : s.key.isSome = true) : ∃ τ D o, Upto Wit.ctx .none 20000 σ τ ∧ (Wit.ctx.NoLuck σ → Wit.ctx.NoLuck τ) ∧ Flat s D ∧
      Ctx.counted .none s 1 D = [1, 2, 3, 4].map (fun i => (i, hdOf Wit.ctx s i 0 (sh (i - 1)))) ∧
      Shown Wit.ctx τ s s.key (shareOf Wit.ctx s D (first s D)) o := by
  have hr : s.committee = r4 := hS.committee
  have hns : s.hd.kind ≠ .sign := by simp [hk]
  have ht4 : s.t ≤ 4 := by simp [Sid.t, hr, r4]
  obtain ⟨D, σ1, s1, hD, hcnt, hposns, -, -, -, -, -, -, L1⟩ := dealing' ctx_good (hr ▸ ctx_committee) hS 0 rfl
  have hl : D.length = 4 := by simpa using congrArg List.length hposns
  have hF := flat_of hS (fun _ => by rw [Sid.n', ht]; rfl) hcnt hl
  obtain ⟨x, ks, b0, hd⟩ := between_of_Dealt hS.four hD
  have R0 := runs_first hF hns
  obtain ⟨σ2, s2, L2, Y1, b1, o1, f1, -⟩ := pre_step (k := 0) (vals := []) b0 (by rw [ctx_N]; decide) ht4 hF.counted hl
    (fun j hj => (hd j hj).fresh s _) (fun j _ => by rw [R0.reads]; rfl) R0.npre R0.runs R0.mode R0.ne
    fun _ => mulTrue_nil R0.reads
  obtain ⟨τ, o, m, S⟩ := out_keyed (vals := Wit.first s D) b1.four hr ht ctx_committee (fun q _ => ctx_cor q) hS.opn
    (fun j hj => ripe_of_dealt (hd j hj) (fun z hz => ⟨0, f1 j hj z hz⟩) (by
      rw [(outOk_keyed hF hk hkey).2]
      simp [Proc.openedAll, o1 j hj, Wit.first])) (outOk_keyed hF hk hkey).1
  exact ⟨τ, D, o, ((s1.trans s2).trans m.upto).mono, m.luck ∘ L2 ∘ L1, hF, hcnt, S⟩
end
end JoinRun.Kg
end Gyre.Async
