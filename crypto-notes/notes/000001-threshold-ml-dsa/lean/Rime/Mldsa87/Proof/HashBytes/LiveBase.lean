import Rime.Mldsa87.Proof.HashBytes.DigitLaw
import Rime.Mldsa87.Proof.HashBytes.OffsetLaw
import Rime.Mldsa87.Proof.HashBytes.Spec
import Rime.Mldsa87.Proof.HashBytes.WideCarry
import Rime.Mldsa87.Witness.Live.KeyWin
import Rime.Mldsa87.Witness.Live.SignToy
open Common.Hop Rime.Mldsa87.Live Rime.Mldsa87.Live.Sign Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Joined
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Stamped Rime.Mldsa87.Encoding Rime.Mldsa87.Whole Rime.Mldsa87.Wide
open Rime.Live (Play Goes sizes)
open Rime.Mldsa87.Live (Toy toyTable keyPlay keyState goes_key first_mem keyed_key Requests fine forged bare0 p0 rec0 group0)
open Rime.Mldsa87.Live.Sign (Move Handler sess hand calm)
open Rime.Mldsa87.Streamed (Streams flows Bases)
set_option maxRecDepth 100000
attribute [local irreducible] keyCheckOne gaussianSample cells admissible accept narrow
namespace Live
section
variable {G : Setting} {T : Signer G}
def moved (S : Streams T) (m : Move T) : Move S.signer := ⟨m.i, m.x, m.r, m.n⟩
theorem runs_on (S : Streams T) {v : Handler T} {v' : Handler S.signer} (hv : ∀ z, fixed v' (S.route z) = PMF.pure (v z))
    {r g a L l L'} (h : Mldsa87.Live.Sign.Runs T.step r v g a L l L') :
    Mldsa87.Live.Sign.Runs (T := S.signer) S.signer.step r v' g a L (l.map (moved S)) L' := by
  induction h with
  | nil L => exact Mldsa87.Live.Sign.Runs.nil (T := S.signer) L
  | cons h₁ h₂ _ ih => exact Mldsa87.Live.Sign.Runs.cons (T := S.signer) ((congrArg PMF.support (Rime.Live.Sign.fixed_via v' hv _)).ge h₁) h₂ ih
theorem same_signers {τ : (z : Ora T) → z.Ans} {s l s'} (go : Goes τ answer s l s') (h : ∀ c ∈ l, ∃ n k x, c.1 = .request n k x) :
    s'.signers = s.signers := by
  induction go with
  | nil => rfl
  | @cons s _ _ x _ _ m _ ih =>
    obtain ⟨n, k, y, rfl⟩ : ∃ n k y, x = .request n k y := h _ List.mem_cons_self
    have keep : Leaves (fun r => r.2.signers = s.signers) (answer (.request n k y) s) := by
      simp only [answer]; split
      exacts [leaves_map _ fun _ => rfl, rfl]
    exact (ih fun c hc => h c (List.mem_cons_of_mem _ hc)).trans (leaves_at τ keep _ m)
theorem pair_mem (g : (z : Ora T) → z.Ans) (o s p k) (h : s.description = some p) (l : s.log = [])
    (c : Rime.Live.ev g (check p o.recoveryData).run = some k)
    (e : ∀ msg, ∃ x, Rime.Live.ev g (pointOf (fun y => call (Ora.f y)) k.pk msg o.first) = some x) (n : o.ctx.length = 66) :
    true ∈ (fixed g (raise (pairLast T o s))).support := by
  obtain ⟨x, e⟩ := e (format o.ctx o.msg)
  rw [pairLast, raise_lower, h]
  refine Set.mem_of_eq_of_mem (Eq.symm ?_) (Rime.Live.ev_mem _ _)
  rw [Option.elim_some, Rime.Live.ev_bind, c, Option.elim_some, Rime.Live.ev_bind, e, Rime.Live.ev_pure, decide_eq_true_eq, l]
  exact ⟨n.ge, by omega, rfl, fun ⟨_, _, _, _, m⟩ => nomatch m⟩
theorem tries_mem (hT : ∀ msg x, ¬ T.Released [] msg x) (g : (z : Ora T) → z.Ans) (o s p k) (h : s.description = some p) (l : s.log = [])
    (c : Rime.Live.ev g (check p o.recoveryData).run = some k)
    (e : ∀ msg, ∃ x, Rime.Live.ev g (pointOf (fun y => call (Ora.f y)) k.pk msg o.first) = some x) (n : o.ctx.length = 66) :
    true ∈ (fixed g (raise ((game T .released).last o s))).support := by
  obtain ⟨x, e⟩ := e (format o.ctx o.msg)
  rw [Mldsa87.Live.last_eq T .released o s p h, raise_lower]
  refine Set.mem_of_eq_of_mem (Eq.symm ?_) (Rime.Live.ev_mem _ _)
  rw [Rime.Live.ev_bind, c, Option.elim_some, verdict, Rime.Live.ev_bind, e, Rime.Live.ev_bind, Rime.Live.ev_pure, l]
  exact @decide_eq_true _ (_) ⟨by omega, x, rfl, hT _ _⟩
end
theorem key_fair {y : Toy} {T : Signer y.G} (C : Coding T) : ∀ x ∈ keyPlay T, C.Fair x.1 := by
  open Rime.Mldsa87.Live in
  simp only [keyPlay, play5, play4, play3, play2, play1, starts, Mldsa87.Live.steps, recovers, List.mem_append, List.mem_cons, List.mem_map]
  rintro x (((((((rfl | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩)) | ⟨_, -, rfl⟩) <;>
    first | trivial | exact Nat.zero_lt_succ _
theorem key_free {y : Toy} {T : Signer y.G} {s : State T} (h : s.signers = (keyState T).signers) : ¬ Marked s := fun ⟨a, ha, e⟩ => by
  rw [h] at ha
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  exact Carry.zero_plain.1 e
theorem hash_plain (y : Bytes) : ¬ Headed (B.bytes (Mldsa87.Live.Sign.hash fine y)) := by
  have k (b : Fin 256) : ¬ Headed (B.bytes (fun _ => b : Out)) := fun ⟨_, s, hs, e⟩ => by
    have d : ∀ s ∈ tags, (padded s)[0]? ≠ (padded s)[1]? := by decide +kernel
    exact d s hs (by rw [← e]; rfl)
  have f : ¬ Headed (B.bytes fine) ∧ ¬ Headed (B.bytes (Rime.Live.Sign.flip fine)) := by unfold Headed; decide +kernel
  unfold Mldsa87.Live.Sign.hash Mldsa87.Live.Sign.ballOf
  split_ifs
  exacts [f.2, f.1, k _, k _, k _]

variable {ρ : Row} {W : World ρ.n}
theorem digits_onto (h : Bases ρ) (d : Digits ρ) : Streamed.digitsOf (Streamed.plantDigits d 0) = d := by
  refine Streamed.digits_back h _ _ (not_lt.2 ?_)
  have := h.2.1
  rw [Streamed.kept_plant h, List.length_mapIdx, Streamed.kept, List.filter_eq_self.2 fun v hv => ?_, Streamed.bytes_len]
  · omega
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
    exact decide_eq_true (show 0 < _ by omega)
theorem offset_full (y : Offsets) (u : B 816) (r) (h : 80 ≤ (Streamed.taken Streamed.fits 0 (Streamed.words u)).length) :
    Streamed.offsetOf (Streamed.plantOffset y (u, r)) = y := by
  refine Streamed.offset_back _ _ (not_lt.2 ?_)
  rw [Streamed.plant_write, Streamed.count_eq,
    Streamed.write_taken (Streamed.state_back (Streamed.wide_weight _) (Streamed.Ranks.le _)).1, List.length_mapIdx, zero_add]
  exact h
theorem zero_full : 80 ≤ (Streamed.taken Streamed.fits 0 (Streamed.words 0)).length := by decide +kernel
def blank : (x : Stamped.Point ρ W) → Streamed.Side x
  | .digits .. => 0 | .offset .. => (0, fun _ => 0)
  | .commit .. | .handle _ | .token .. | .nonce .. | .stamp .. | .session .. | .challenges .. | .coin .. | .mask .. => ()
def flowing (x : Stamped.Point ρ W) : Streamed.Ans x := (flows ρ W).plant x (Sign.sess 0 (calm ρ) x) (blank x)
attribute [local irreducible] Streamed.digitsOf Streamed.plantDigits Streamed.offsetOf Streamed.plantOffset in
theorem read_flowing (h : Bases ρ) (x : Stamped.Point ρ W) : (flows ρ W).read x (flowing x) = Sign.sess 0 (calm ρ) x := by
  cases x
  case digits => exact digits_onto h _
  case offset => exact offset_full _ _ _ zero_full
  all_goals rfl
def handOn : Handler (Streamed.signer ρ W)
  | .h x => flowing x | .f y => Mldsa87.Live.Sign.hash fine y | .own u => W.prf.use 0 u | .pair _ u => W.prf.use 0 u
theorem route_hand (h : Bases ρ) (z) : fixed (handOn (W := W)) ((flows ρ W).route z) = PMF.pure (hand 0 (calm ρ) z) := by
  cases z with
  | h x => exact congrArg PMF.pure (read_flowing h x)
  | _ => rfl

end Live
end Rime.Mldsa87.Joined
