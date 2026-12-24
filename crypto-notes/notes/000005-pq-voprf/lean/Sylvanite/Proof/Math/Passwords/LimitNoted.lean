import Sylvanite.Proof.Math.Passwords.LimitCap
import Sylvanite.Proof.Math.Passwords.LeakInst
import Sylvanite.Proof.Math.Cost.KeylessUc
import Sylvanite.Proof.Math.Passwords.InstFree
/-! The OPRF's terms with notes and leakage, for environments that stop after `r` refused responses. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Nizk Quantum
variable {Leak : Type}

section
variable {M : Model Bytes H} (hard : Stretch → Bytes → Bytes → Bytes) (r : ℕ)
/-- The term with `tries` in place of the number of responses. -/
noncomputable def Oprf.tried (o : Oprf M Leak) : Oprf M Leak :=
  { o with err := fun g A n => o.err g A { n with finish := tries r n (env hard g A) } }

theorem Oprf.tried_caps (o : Oprf M Leak) : (o.tried hard r).Caps hard (o.cap r) r :=
  ⟨rfl, fun g A n k T s => by
    have e : tries r n (env hard g A) = min r n.finish := if_pos s
    simp only [Oprf.tried, Oprf.cap, e]⟩

variable {W : World Bytes H Digest} {S : Scheme Bytes H Leak} {ver : Bool} {n : Count} {k : ℕ × ℕ}

/-- The simulation bound `ε` at each bound on refused responses. -/
def NearbyAt (S : Scheme Bytes H Leak) (X : Simulator M W Leak) (ver : Bool) (n : Count) (k : ℕ × ℕ)
    (ε : ℕ → Env M free Leak Bool → ℝ≥0∞) : Prop :=
  ∀ (R : ℕ) Z, R ≤ n.finish → Within Z Call.srvCalls Call.cliCalls n → Calls Z Call.wHash k.1 →
    Calls Z Call.wCorrupt k.2 → ucAdv S X ver R Z ≤ ε R Z

theorem NearbyAt.close {X : Simulator M W Leak} {W' : World Bytes H Digest} {X' : Simulator M W' Leak} {fits T}
    {ε : Count → ℕ × ℕ → ℕ → Env M free Leak Bool → ℝ≥0∞}
    (h : NearbyAt S X ver n k fun R => ε { n with finish := R } k T)
    (e : ∀ Z : Env M free Leak Bool, ideal S X' ver ⊤ Z = ideal S X ver ⊤ Z) :
    Close' Class.all (fun g => g.play S hard) hard S X' ver ((oprfOf hard fits ε).tried hard r) n k T := by
  rintro G RG α g w b A rfl rfl l - C hA
  refine (play_adv hard S X' ver l A).trans_le ((ucAdv_prune ..).symm.trans_le ?_)
  rw [ucAdv, e]
  have x := (C.within (hard := hard) hA).1
  have y := fun R a => h R _ a x (C.within hA).2 (C.corrupts hA)
  refine tries_cases (r := r) (n := w.count b) (Z := env hard g A)
    (fun R => _ ≤ ε { w.count b with finish := R } (w.extra b) T (env hard g A)) (fun s a => ?_) ?_
  · rw [real_stops _ s, ideal_stops _ _ _ s]; exact y _ a
  · rw [real_lim _ (Within.fin x), ideal_lim _ _ _ (Within.fin x)]; exact y _ le_rfl

variable {hard} {Γ : Played M Leak} {shape} {o o' : Oprf M Leak}
open Harden in
theorem Harden.Undeniable.congr (h : Undeniable Γ shape o) (f : o'.fits = o.fits)
    (e : ∀ A b T, Rogue.weights.Bounds A b →
      o.at' Rogue.weights b T (denying shape) A = o'.at' Rogue.weights b T (denying shape) A) :
    Undeniable Γ shape o' := fun A b T c => (h A b T ⟨c.1, f ▸ c.2⟩).trans_eq (e A b T c.1)
end

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)} (s : Std T)
  (hard : Stretch → Bytes → Bytes → Bytes) (r : ℕ) {κ : Numbers}

/-! ### Quantum -/
variable {M : Reg Bytes} {a b : ℕ} {c' : Uc.SimQ → ℕ}

section
variable (f : ℕ → Leak) {X : ℕ → Uc.QSim H Digest M ℕ} {v : Bool}

theorem nearbyAt_shown {n : Count} {g : ℕ × ℕ} {ε : ℕ → Env (Qrom M) (outside C) ℕ Bool → ℝ≥0∞}
    (h : ∀ (R : ℕ) Z, Within Z Call.srvCalls Call.cliCalls n → Calls Z Call.wHash g.1 → Calls Z Call.wCorrupt g.2 →
      ucAdv (T.sch.lower T.β.lower) ((X (n.key - 1)).simulator encD (Classical.arbitrary _)) v R Z ≤ ε R Z) :
    NearbyAt (specOf T f) (shown f X n.key) v n g fun R Z => ε R (seen f (wider s) Z) := fun R Z _ w₀ c₀ m₀ => by
  obtain ⟨w, c⟩ := seen_within f (wider s) w₀ c₀
  refine le_trans (le_of_eq ?_) (h R _ w c (seen_corrupt f s m₀))
  rw [ucAdv, ucAdv, seen, real_widen, ideal_widen, ← ideal_mapLeak,
    ideal_congr (S' := (T.sch.lower T.β.lower).mapLeak f) rfl rfl]
  exact congrArg (adv · _) (real_mapLeak ..)

end

end Sylvanite.Pw
