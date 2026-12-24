import MoulinMajority.Witness.OnBytes.MachKit
import MoulinMajority.Witness.OnBytes.MachTSec
import MoulinMajority.Witness.OnBytes.SecRing
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove.Run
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

theorem Renews.ok {x u m} (e : Renews S g h x u m) (hs : SecOk S g h x u (renewed S m 0)) : SecOk S g h x u m := by
  obtain ⟨y, m', a, rest⟩ := hs
  refine ⟨y, m', ?_, rest⟩
  unfold machAct
  rw [e]
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨0, by simp, a⟩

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

theorem mach_sec_nonce (u) (m : Below) : SecOk S g h .nonce u m := by
  have inside (m : Below) (hp : m.2.1.pos + 64 ≤ 2 ^ 25) : SecOk S g h .nonce u m :=
    ⟨_, _, Wit.sec_nonce kit (machTab S g h) u m.1 m.2 hp, rfl, by simp [machRoom], fun _ hi => hi, machu_read_len _ _ _⟩
  by_cases hp : 2 ^ 25 < m.2.1.pos + 64
  · exact (renews_nonce S g h u m hp).ok S g h (inside _ (by simp [renewed, Wit.sourced]))
  · exact inside m (by omega)

def seedIn (m : Below) : Below :=
  (m.1, ({ m.2.1 with pos := m.2.1.pos + 64, names := m.2.1.names ++ [m.2.1.u.read m.2.1.pos 64] } : Safe Tri), m.2.2)

theorem mach_sec_seed (u) (m : Below) : SecOk S g h .seed u m := by
  have inside (m : Below) (hp : m.2.1.pos + 64 ≤ 2 ^ 25) : SecOk S g h .seed u m := by
    have e : fixed (machTab S g h) (raise (Wit.handler kit (.sec .seed u) m)) =
        PMF.pure ((m.2.1.names.length, seedIn m) : ℕ × Below) := by
      rw [Wit.sec_handler, Wit.sec_lows]
      dsimp only [Safe.answer]
      rw [Wit.sec_next m.2.1 64 hp]
      rfl
    refine ⟨m.2.1.names.length, seedIn m, ?_, rfl, by simp [machRoom, seedIn], fun i hi => mach_named_append m _ i hi, ?_⟩
    · unfold machAct
      rw [e]
      exact (PMF.mem_support_pure_iff _ _).2 rfl
    · show ((m.2.1.names ++ [_]).getD m.2.1.names.length []).length = 64
      rw [List.getD_append_right _ _ _ _ le_rfl]
      simp [Stream.read]
  by_cases hp : 2 ^ 25 < m.2.1.pos + 64
  · exact (renews_seed S g h u m hp).ok S g h (inside _ (by simp [renewed, Wit.sourced]))
  · exact inside m (by omega)

theorem mach_sec_outside (hh : Sit) (ct : Bytes) (y : List Bytes) (u) (m : Below) : SecOk S g h (.outside hh ct y) u m :=
  ⟨(S.prf (label "pair") (encode y)).read 0 64, m, (PMF.mem_support_pure_iff _ _).2 rfl, rfl, by simp, fun _ hi => hi, trivial⟩

theorem mach_sec_enc (x : Sit ⊕ Bytes) (u) (m : Below) (hr : 0 < machRoom m) : SecOk S g h (.enc x) u m := by
  have inside (m : Below) (hr : 0 < machRoom m) (hp : m.2.1.pos + 32 ≤ 2 ^ 25) : SecOk S g h (.enc x) u m := by
    rcases x with hh | key
    · have hc : m.2.2.2.length < kit.m ∧ kit.host hh = hh := ⟨by unfold machRoom at hr; omega, rfl⟩
      refine ⟨_, _, Wit.sec_enc_inl kit (machTab S g h) hh u m.1 m.2 hp hc (fun _ => 0, fun _ => 0), rfl, ?_,
        fun _ hi => hi, ⟨_, rfl, machu_enc_len (m.2.1.pk hh) fun i => (m.2.1.u.read m.2.1.pos 32).getD i 0⟩⟩
      simp only [machRoom, Wit.ringed1, List.length_append, List.length_singleton]
      simp only [↓reduceIte]
      omega
    · exact ⟨_, _, Wit.sec_enc_inr kit (machTab S g h) key u m.1 m.2 hp, rfl, by simp [machRoom], fun _ hi => hi,
        ⟨_, rfl, machu_enc_len key fun i => (m.2.1.u.read m.2.1.pos 32).getD i 0⟩⟩
  by_cases hp : 2 ^ 25 < m.2.1.pos + 32
  · exact (renews_enc S g h x u m hp).ok S g h (inside _ hr (by simp [renewed, Wit.sourced]))
  · exact inside m hr (by omega)
end MoulinMajority.ByteMove.Run
