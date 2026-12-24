import Model.TR.Mono
import Model.TR.PhA
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s s' : RWorld K} {x : SB K} {σ σ' : Sh K} {z : RW K} {W : World}

def Near (Q Q' : RProc K) : Prop := Q' = { Q with dead := Q'.dead, unused := Q'.unused, phases := Q'.phases, psk := Q'.psk }
def kH (hd : Head) : Nat := if hd.kap = 0 then 9 else 10
theorem kH_eq (U : Setup) {hd : Head} (h : hd.kind = .batch) : (U.par hd).k = kH hd := by
  unfold kH Par.k
  by_cases e : hd.kap = 0
  · rw [if_pos e, if_neg fun p : (U.par hd).pk => p.2 e]
    unfold Par.lens; rw [if_pos (show (U.par hd).kind = .batch from h)]; rfl
  · rw [if_neg e, if_pos (show (U.par hd).pk from ⟨h, e⟩)]
def Rdy (P' : Proc) : Prop := P'.hd.kind = .batch ∧ ∃ l, P'.cs = some l ∧ l.length = kH P'.hd + 9
structure PStep (s s' : RWorld K) (σ σ' : Sh K) (W₀ W : World) : Prop where
  real : s' = { s with procs := s'.procs, log := s'.log }
  old : ∀ Q ∈ s.procs, ∃ Q' ∈ s'.procs, Near Q Q'
  new : ∀ Q' ∈ s'.procs, ∃ Q ∈ s.procs, Near Q Q'
  cnt : s'.procs.countP (·.rid.isSome) = s.procs.countP (·.rid.isSome)
  log : ∀ e ∈ s.log, e ∈ s'.log
  log_new : ∀ e ∈ s'.log, e ∈ s.log ∨ (∀ hd r i t th, e ≠ .tagged hd r i t th) ∧ ∀ hd p k, e ≠ .wrote hd p k
  sh : σ' = { σ with w := σ'.w, beg := σ'.beg, lau := σ'.lau, pm := σ'.pm, ret := σ'.ret }
  rids : σ'.w.rids = σ.w.rids
  beg : ∀ k ∈ σ.beg, k ∈ σ'.beg
  lau : σ.lau <+: σ'.lau
  pm : ∀ k m, look σ.pm k = some m → look σ'.pm k = some m
  ideal : W = { W₀ with procs := W.procs, tags := W.tags, log := W.log, appr := W.appr, holds := W.holds }
  len : W.procs.length = W₀.procs.length
  proc : ∀ (h : Nat) P', W₀.procs[h]? = some P' → ∃ u ph, W.procs[h]? = some { P' with unused := u, phases := ph } ∧
    (¬ Rdy P' → u = P'.unused ∧ ph = P'.phases)
  tags : ∀ t ∈ W₀.tags, t ∈ W.tags
  ilog : ∀ e ∈ W₀.log, e ∈ W.log
  appr : (∀ a ∈ W₀.appr, a ∈ W.appr) ∧ ∀ a ∈ W₀.holds, a ∈ W.holds
  ret : ∀ a ∈ σ.ret, a ∈ σ'.ret

theorem ph_static {P : RProc K} {a : List (RProc K)} {b : List REv} (h : Static c { s with procs := a, log := b } x P) : Static c s x P := by
  cases h; constructor <;> assumption
theorem ph_core {a : List (RProc K)} {b : List REv} {P u ρ} (h : Core c { s with procs := a, log := b } x P u ρ) : Core c s x P u ρ := by
  induction h with
  | first a1 a2 a3 a4 a5 a6 a7 sk Q e => exact .first (ph_static a1) a2 a3 a4 a5 a6 a7 sk Q e
  | run _ a2 a3 Q e ih => exact .run ih a2 a3 Q e
  | pass _ a2 a3 a4 a5 Q e ih => exact .pass ih a2 a3 a4 a5 Q e
  | seed _ a2 a3 a4 a5 a6 a7 a8 a9 Q e ih => exact .seed ih a2 a3 a4 a5 a6 a7 a8 a9 Q e
  | tz _ a2 a3 a4 a5 a6 a7 a8 Q e ih => exact .tz ih a2 a3 a4 a5 a6 a7 a8 Q e
  | tee _ a2 a3 a4 a5 a6 a7 Q e ih => exact .tee ih a2 a3 a4 a5 a6 a7 Q e
  | loaded _ a2 a3 a4 a5 a6 a7 Q e ih => exact .loaded ih a2 a3 a4 a5 a6 a7 Q e
  | storedK _ a2 a3 a4 a5 a6 a7 Q e ih => exact .storedK ih a2 a3 a4 a5 a6 a7 Q e
  | storedR _ a2 a3 a4 a5 a6 Q e ih => exact .storedR ih a2 a3 a4 a5 a6 Q e

theorem ph_len (B : Base c s x) {P u ρ} (h : Core c s x P u ρ) (k : P.hd.kind = .batch) : (P.cs.getD []).length ≤ (c.U.par P.hd).k + 8 := by
  have r := (B.says h).round
  have l : P.round ≤ (c.U.par P.hd).k + 10 := by
    rcases h.shape with a | a | a
    · omega
    · have := a.2.1; rw [last_ba (R := c.U.par P.hd) k] at this; exact this
    · exact absurd k a.2.2.1
  unfold csOf at r
  cases e : P.cs with
  | none => simp
  | some cs => rw [e] at r; simp only [Option.getD_some] at r ⊢; omega

namespace PStep
variable (T : PStep s s' σ σ' z.w.1 W)
include T
theorem ext : Ext s s' := by
  have e := T.real
  exact ⟨fun p d h => by rw [e]; exact h, fun p d h => by rw [e]; exact h, by rw [e]; exact List.prefix_rfl,
    fun p h => by rw [e]; exact h, fun p h => by rw [e]; exact h, fun p h => by rw [e]; exact h, T.log⟩
theorem mono : Mono s x σ z s' x σ' (z.pw W) := by
  have e := T.sh; have f := T.ideal
  exact { Mono.refl s x σ z with
    ext := T.ext, rids := T.rids ▸ List.prefix_rfl, names := by rw [e]; exact fun _ _ h => h, hs := by rw [e]; exact fun _ _ h => h
    two := by rw [e]; exact fun _ h => h, alts := by rw [e]; exact List.prefix_rfl, blk := by rw [e]; exact fun _ _ h => h
    recs := by rw [e]; exact fun _ _ h => h, msgs := by rw [e]; exact fun _ _ h => h, line := by rw [e]; exact fun _ _ h => h
    fin := by rw [e]; exact fun _ h => h, marked := by rw [e]; exact fun _ h => h, burnt := by rw [e]; exact fun _ h => h
    shown := by rw [e]; exact fun _ h => h, beg := T.beg, lau := T.lau, pm := T.pm
    runs := by show ∀ (n : Nat) r, _ → W.runs[n]? = _; rw [f]; exact fun _ _ h => h
    ptags := T.tags, disk := by show ∀ p d, _ → W.disk p = _ ∧ _; rw [f]; exact fun _ _ h => ⟨h, rfl⟩
    mark := by show ∀ p, _ → W.mark p = _; rw [f]; exact fun _ h => h
    appr := T.appr, ilog := T.ilog, precs := by rw [e]; exact fun _ _ h => h, ret := T.ret }
theorem core_eq : Core c s' x = Core c s x := by
  funext P u ρ
  exact propext ⟨fun h => ph_core (by rw [T.real] at h; exact h), fun h => h.grow T.ext (.refl x)⟩
theorem sent_eq : Sent c s' x = Sent c s x := by
  funext P m hs ρ
  exact propext ⟨fun h => ⟨T.core_eq ▸ h.core, h.round, h.tags, (T.log_new _ h.log).resolve_right fun a => a.1 _ _ _ _ _ rfl⟩,
    fun h => h.grow T.ext (.refl x)⟩
theorem two_eq : Two σ' = Two σ := by funext Q r; unfold Two; rw [T.sh]
theorem anc_eq : Anc σ' = Anc σ := by funext Q; unfold Anc; rw [T.sh]
theorem reg_eq : Reg c s' x σ' = Reg c s x σ := by
  have e : σ'.recs = σ.recs := by rw [T.sh]
  funext n P m hs ρ
  exact propext ⟨fun h => ⟨T.sent_eq ▸ h.sent, h.sealed, T.anc_eq ▸ h.anc, h.name, e ▸ h.entry⟩,
    fun h => ⟨T.sent_eq ▸ h.sent, h.sealed, T.anc_eq ▸ h.anc, h.name, e ▸ h.entry⟩⟩
theorem open_eq : Open c s' x σ' = Open c s x σ := by
  funext P m ρ; unfold Open; rw [T.reg_eq, show σ'.msgs = σ.msgs by rw [T.sh]]
theorem top_eq : Top c s' x σ' = Top c s x σ := by funext P m ρ; unfold Top; rw [T.open_eq]
theorem aud_eq : Aud c s' x σ' = Aud c s x σ := by funext a b d; unfold Aud; rw [T.open_eq]
theorem last_eq : Last c s' x σ' = Last c s x σ := by funext a b d; unfold Last Lists Ent; rw [T.open_eq]
theorem num_eq : σ'.num = σ.num := by funext r; unfold Sh.num; rw [T.rids]
theorem rid_eq : σ'.rid = σ.rid := by funext a b d e; unfold Sh.rid; rw [T.num_eq, show σ'.names = σ.names by rw [T.sh]]
theorem proc_eq : σ'.proc = σ.proc := by funext a b; unfold Sh.proc; rw [show σ'.hs = σ.hs by rw [T.sh]]
theorem party_eq : partyI c σ' = partyI c σ := by funext a b; unfold partyI; rw [T.rid_eq]
theorem alike_eq : Alike c σ' = Alike c σ := by
  funext a b d; unfold Alike; rw [T.party_eq, T.rid_eq, T.num_eq, show σ'.names = σ.names by rw [T.sh]]
theorem runAt_eq : RunAt c s' σ' (z.pw W) = RunAt c s σ z := by
  funext a b d; unfold RunAt RW.pw; rw [T.num_eq, T.rid_eq, show σ'.names = σ.names by rw [T.sh], T.ideal, T.real]
theorem pinv (B : Ground c s x σ) {P P' : RProc K} (h : PInv c s x σ P) (n : Near P P') (hd : P.dead = true → P'.dead = true)
    (h0 : (P.cs.getD []).length ≠ (c.U.par P.hd).k + 9 ∨ P.hd.kind ≠ .batch → P'.unused = P.unused ∧ P'.phases = P.phases ∧ P'.psk = P.psk)
    (h1 : P'.dead = false → ((∀ a ∈ P'.unused, a ∈ P.unused ∨ ∀ rid, P.rid = some rid → (rid, P.i, a) ∈ σ'.ret) ∧
      (PskOk c x P → PskOk c x P')) ∧ ∀ φ ∈ P'.phases, φ ∈ P.phases ∨
      ∀ rid k, P.rid = some rid → P.hd.kh = some k → PhReal c x σ' P rid k (csOf P) φ) : PInv c s' x σ' P' := by
  have h' := T.mono.pinv B h
  have dd : P'.dead = false → P.dead = false := fun e => by
    cases e' : P.dead with | false => rfl | true => rw [hd e'] at e; cases e
  have same : P'.dead = false → P'.unused = P.unused ∧ P'.phases = P.phases ∧ P'.psk = P.psk → P' = P := fun e q => by
    rw [n, q.1, q.2.1, q.2.2, e, ← dd e]
  refine ⟨by rw [n]; cases h'.static; constructor <;> assumption, fun e1 e2 => ?_, fun rid e1 e2 e3 => ?_, by rw [n]; exact h.dead_t⟩
  · have id := h.idle (by rw [n] at e1; exact e1) (dd e2)
    rw [same e2 (h0 (.inl (by rw [id.2.2.2.1]; exact (Nat.succ_ne_zero _).symm)))]; exact id
  · obtain ⟨P₀, u, ρ, a1, a2, a3, a4, a5⟩ := h'.live rid (by rw [n] at e1; exact e1) (dd e2) (by rw [n] at e3; exact e3)
    refine ⟨P₀, u, ρ, a1, a2, a3, a4, ?_⟩
    rcases a5 with rfl | ⟨⟨b1, b2, b3, b4, cm, b5, b6, b7⟩, b8, b9⟩
    · refine .inl (same e2 (h0 ?_))
      by_cases k : P.hd.kind = .batch
      · refine .inl fun q => ?_
        have := ph_len B.toBase (T.core_eq ▸ a1 : Core c s x P u ρ) k; omega
      · exact .inr k
    · have et : P'.th = P.th := by rw [n]
      refine .inr ⟨⟨b1, b2, b3, b4, cm, b5, et ▸ b6, ?_⟩, ⟨fun a q => by
          rw [n]; exact ((h1 e2).1.1 a q).elim (b8.1 a) fun g => .inr (g rid (by rw [n] at e1; exact e1)), (h1 e2).1.2 b8.2⟩, fun k q φ hφ => ?_⟩
      · rw [n, b7, e2]; congr 1; rw [← show P.dead = P₀.dead by rw [b7]]; exact (dd e2).symm
      · have q' : P.hd.kh = some k := by rw [n] at q; exact q
        rw [n]
        exact ((h1 e2).2 φ hφ).elim (b9 k q' φ) fun H => H rid k (by rw [n] at e1; exact e1) q'
end PStep

end E2E.TR
