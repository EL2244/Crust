import MoulinMajority.Witness.OnBytes.Sec
import MoulinMajority.Witness.PackedOnBytes.ReachWMachKit
import MoulinMajority.Witness.PackedOnBytes.ReachWMachT
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable (S : Streams) (g : Oracles) (h : Bytes → Dig)

theorem machu_next_out (s : Safe Tri) (n : ℕ) (hp : 2 ^ 25 < s.pos + n) :
    s.next true n = (fun s => (s.u.read s.pos n, { s with pos := s.pos + n })) <$> s.source true := by
  simp only [Safe.next, if_true]
  rw [if_pos hp]

theorem machu_read_len (u : Stream) (a n : ℕ) : (u.read a n).length = n := by simp [Stream.read]
theorem machu_enc_len (pk : Bytes) (c : Coins) : (kit.K.enc pk c).1.length = 1568 := kit_ok'.2.2.2 pk c

def renewed (m : Below) (v : Fin 64 → Fin 256) : Below :=
  (m.1, Wit.sourced m.2.1 (S.gs (label "source") (encode [List.ofFn v, m.2.1.hedge.1, le 8 m.2.1.hedge.2])), m.2.2)
def Renews (x : SecretCall Tri) (u : x.kept = false) (m : Below) : Prop :=
  fixed (machTab S g h) (raise (Wit.handler kit (.sec x u) m)) =
    (unif (Fin 64 → Fin 256)).bind fun v => fixed (machTab S g h) (raise (Wit.handler kit (.sec x u) (renewed S m v)))

theorem renews_nonce (u) (m : Below) (hp : 2 ^ 25 < m.2.1.pos + 64) : Renews S g h .nonce u m := by
  unfold Renews
  rw [Wit.sec_handler, Wit.sec_lows]
  dsimp only [Safe.answer]
  rw [machu_next_out _ _ hp]
  refine congrArg (PMF.bind _) (funext fun v => ?_)
  rw [Wit.sec_handler, Wit.sec_lows]
  dsimp only [Safe.answer]
  rw [Wit.sec_next (renewed S m v).2.1 _ (by simp [renewed, Wit.sourced])]
  rfl

theorem renews_seed (u) (m : Below) (hp : 2 ^ 25 < m.2.1.pos + 64) : Renews S g h .seed u m := by
  unfold Renews
  rw [Wit.sec_handler, Wit.sec_lows]
  dsimp only [Safe.answer]
  rw [machu_next_out _ _ hp]
  refine congrArg (PMF.bind _) (funext fun v => ?_)
  rw [Wit.sec_handler, Wit.sec_lows]
  dsimp only [Safe.answer]
  rw [Wit.sec_next (renewed S m v).2.1 _ (by simp [renewed, Wit.sourced])]
  rfl

theorem renews_enc (x : Sit ⊕ Bytes) (u) (m : Below) (hp : 2 ^ 25 < m.2.1.pos + 32) : Renews S g h (.enc x) u m := by
  unfold Renews
  rw [Wit.sec_handler, Wit.sec_lows]
  dsimp only [Safe.answer]
  rw [machu_next_out _ _ hp]
  refine congrArg (PMF.bind _) (funext fun v => ?_)
  rw [Wit.sec_handler, Wit.sec_lows]
  dsimp only [Safe.answer]
  rw [Wit.sec_next (renewed S m v).2.1 _ (by simp [renewed, Wit.sourced])]
  rfl

def seedIn (m : Below) : Below :=
  (m.1, ({ m.2.1 with pos := m.2.1.pos + 64, names := m.2.1.names ++ [m.2.1.u.read m.2.1.pos 64] } : Safe Tri), m.2.2)

end MoulinMajority.ByteMove.PkWit.R5
