import Rime.BoundSessions.Witness.Sessions.Key
import Rime.Witness.Game.Sess
open Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Model.Wit
open Classical Finset Function Common Rime.Live Rime.BoundSessions.Masked
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_map)
open Rime.Live.Sign (chal byte msgOf mem_ev)
open Rime.Live.Sign.M (F)
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept
variable {ρ : Row} {C : Finset (Fin ρ.n)} {h : Fin ρ.n}
export Rime.Witness (W0 u v0 pts Rowed rowed mu pick0 ev_steer hinted ev_point hinted_none hinted_one encoded shift_small zero_small plain_hash plain_zero)
def sess {W : World ρ.n} : (x : Masked.Point ρ W) → x.Ans
  | .handle r => B.take 64 r | .commit _ _ sd => (B.take 64 sd, 0) | .token .. | .nonce .. | .coin .. | .mask .. | .session .. | .challenges .. => 0
theorem sess_support {W : World ρ.n} (x : Masked.Point ρ W) : sess x ∈ x.law.support := by cases x <;> exact Sign.mem_unif _
def hand {W : World ρ.n} : (x : Ask (setting ρ W) (Masked.Point ρ W)) → x.Reply Masked.Point.Ans
  | .h x => sess x | .f y => Sign.hash y | .own u => W.prf.use 0 u | .pair _ u => W.prf.use 0 u
def cont (S : SignerSet (setting ρ (W0 C h))) (b : Bool) (cms hds : Fin ρ.n → Dig) : Session ρ (W0 C h) := ⟨S, mu b, 0, cms, 0, hds⟩
structure Act (ρ : Row) (W : World ρ.n) where (y : Req ρ W) (o : Option y.Rep) (n : List (Note (setting ρ W)))
def offers (f : Seed) : Act ρ (W0 C h) := ⟨.offer, some (u f), [.offer]⟩
def commits (f f' : Seed) (S : SignerSet (setting ρ (W0 C h))) : Act ρ (W0 C h) :=
  ⟨.commit (u f) 0 S fun _ => u f, some (0, 0, u f'), [.offer, .commit]⟩
def reveals (f : Seed) (S : SignerSet (setting ρ (W0 C h))) (b : Bool) (cms : Fin ρ.n → Dig) : Act ρ (W0 C h) :=
  ⟨.reveal (u f) S cms 0 [] (msgOf b), some (0, 0), [.bind S 0 (format [] (msgOf b))]⟩
def signs (f : Seed) (b : Bool) (sd : Fin ρ.n → Seed) : Act ρ (W0 C h) := ⟨.sign (u f) sd 0, some fun _ => some 0, [.answer 0 (pts ρ b)]⟩
theorem draw_mem (f : Seed) : f ∈ (fixed (hand (W := W0 C h)) (sample (unif Seed))).support := by
  rw [Lifted.fixed_sample]; exact Sign.mem_unif f
theorem gated_zero : gated (0 : Seed) (0 : Fin ρ.n → B 80) = 0 := by
  unfold gated
  induction List.finRange ρ.n with
  | nil => rfl
  | cons j l ih => rw [List.foldr_cons, ih]; funext p; simp [Rime.xor, B.drop, B.slice]
theorem take_tag (j : Fin ρ.n) : B.take 32 ((0 : Fin ρ.n → B 80) j) = 0 := by funext p; simp [B.take, B.slice]
variable (hρ : Rowed ρ)
include hρ
theorem ev_values (g a hd salt) : Sign.ev (hand (W := W0 C h)) (values g a hd salt) = v0 ρ := by
  simp only [values, Sign.ev_bind, Sign.ev_pure, Sign.ev_each, Sign.ev_map, own, Masked.H, Sign.ev_call, hand, Sign.use_nonce, Sign.use_sd, sess,
    samp_zeroStr _ hρ.width, take_zero, v0]
end Rime.BoundSessions.Model.Wit
