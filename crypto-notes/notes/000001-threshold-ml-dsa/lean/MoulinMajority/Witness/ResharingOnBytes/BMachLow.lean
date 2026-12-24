import MoulinMajority.Witness.OnBytes.HandSec
import MoulinMajority.Witness.OnBytes.MarkBase
import MoulinMajority.Witness.OnBytes.SecRing
import MoulinMajority.Witness.ResharingOnBytes.MTSec
import MoulinMajority.Witness.ResharingOnBytes.MU
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove.Hand.Mach
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit
open MoulinMajority.ByteMove.Hand (Tri Sit kit Streams Nice machTab machAct machCore machRoom machNamed mach_named_append machu_read_len machu_enc_len renewed Renews renews_nonce renews_seed renews_enc seedIn mach_read_zero)
open Moulin.Proof.Box (Ora X)
variable (S : Streams) (g : Oracles) (h : Bytes → Dig)

def Pre (m m' : Hand.Below) : Prop := m.2.1.names <+: m'.2.1.names
theorem Pre.refl (m : Hand.Below) : Pre m m := List.prefix_refl _
def machAct2 (q : Vault Tri) (m : Hand.Below) (r : q.Reply) (m' : Hand.Below) : Prop := machAct S g h q m r m' ∧ Pre m m'
def SecOk2 (x : SecretCall Tri) (u : x.kept = false) (m : Hand.Below) : Prop :=
  ∃ y m', machAct2 S g h (.sec x u) m y m' ∧ machCore m' = machCore m ∧ machRoom m ≤ machRoom m' + (if x matches .enc _ then 1 else 0) ∧
    machNamed m ≤ machNamed m' ∧ Nice h (machNamed m') x y

theorem sec2_hash (y : Bytes) (u) (m : Hand.Below) : SecOk2 S g h (.hash y) u m :=
  ⟨_, _, ⟨Wit.hand_hash kit (machTab S g h) m.1 m.2 y u, Pre.refl m⟩, rfl, by simp, le_rfl, rfl⟩
theorem sec2_tag (n : ℕ) (y : List Bytes) (u) (m : Hand.Below) : SecOk2 S g h (.tag n y) u m := by
  refine ⟨_, _, ⟨Wit.hand_tag kit (machTab S g h) m.1 m.2 n y u, Pre.refl m⟩, rfl, by simp, le_rfl, ?_⟩
  show Stream.read (S.prf (label "echo") _) 0 32 = Hand.zeros 32
  rw [S.echo]
  exact mach_read_zero 0 32
theorem sec2_check (n : ℕ) (y : List Bytes) (τ : Bytes) (u) (m : Hand.Below) : SecOk2 S g h (.check n y τ) u m := by
  refine ⟨_, _, ⟨Wit.hand_check kit (machTab S g h) m.1 m.2 n y τ u, Pre.refl m⟩, rfl, by simp, le_rfl, fun hτ => ?_⟩
  show decide (τ = Stream.read (S.prf (label "echo") _) 0 32) = true
  rw [S.echo, hτ]
  exact decide_eq_true (mach_read_zero 0 32).symm
theorem sec2_brief (n : ℕ) (key : Bool) (y : List Bytes) (u) (m : Hand.Below) : SecOk2 S g h (.commitHash n key y) u m :=
  ⟨_, _, ⟨Wit.hand_brief kit (machTab S g h) m.1 m.2 n key y u, Pre.refl m⟩, rfl, by simp, le_rfl, trivial⟩
theorem sec2_run (n : ℕ) (y : List Bytes) (u) (m : Hand.Below) : SecOk2 S g h (.run n y) u m := by
  refine ⟨_, _, ⟨Wit.hand_run kit (machTab S g h) m.1 m.2 n y u, List.prefix_append _ _⟩, rfl, by simp [machRoom],
    fun i hi => mach_named_append m _ i hi, ?_⟩
  show ((m.2.1.names ++ [_]).getD m.2.1.names.length []).length = 64
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp [Stream.read]
theorem sec2_pair (hh : Sit) (ct : Bytes) (n : ℕ) (x y : List Bytes) (u) (m : Hand.Below) : SecOk2 S g h (.pair hh ct n x y) u m :=
  ⟨_, _, ⟨Wit.hand_pair kit (machTab S g h) m.1 m.2 hh ct n x y u, List.prefix_refl _⟩, rfl, by simp [machRoom], fun _ hi => hi, trivial⟩
theorem sec2_ask (f : Fun) (u) (m : Hand.Below) : SecOk2 S g h (.ask f) u m := by
  refine ⟨machTab S g h (.inr (.inl f)), m, ⟨(PMF.mem_support_pure_iff _ _).2 rfl, Pre.refl m⟩, rfl, by simp, le_rfl, ?_⟩
  cases f with
  | g w y => intro hw; subst hw; exact S.audit y
  | _ => trivial
theorem sec2_hedge (y : Bytes) (n : ℕ) (u) (m : Hand.Below) : SecOk2 S g h (.hedge y n) u m :=
  ⟨(), (m.1, ({ m.2.1 with hedge := (y, n) }, m.2.2)), ⟨(PMF.mem_support_pure_iff _ _).2 rfl, List.prefix_refl _⟩, rfl,
    by simp [machRoom], fun _ hi => hi, trivial⟩
theorem sec2_source (u) (m : Hand.Below) : SecOk2 S g h .source u m :=
  ⟨_, _, ⟨Wit.sec_source kit (machTab S g h) u m.1 m.2 0, List.prefix_refl _⟩, rfl, by simp [machRoom], fun _ hi => hi, trivial⟩
theorem sec2_outside (hh : Sit) (ct : Bytes) (y : List Bytes) (u) (m : Hand.Below) : SecOk2 S g h (.outside hh ct y) u m :=
  ⟨(S.prf (label "pair") (encode y)).read 0 64, m, ⟨(PMF.mem_support_pure_iff _ _).2 rfl, Pre.refl m⟩, rfl, by simp,
    fun _ hi => hi, trivial⟩
theorem sec2_refused (n : ℕ) (x : StreamId ⊕ List Bytes × Bool) (u) (m : Hand.Below) : SecOk2 S g h (.refused n x) u m := by
  refine ⟨words kit (machTab S g h) m.2.1 (n, x), m, ⟨?_, Pre.refl m⟩, rfl, by simp, le_rfl, trivial⟩
  exact (congrArg (_ ∈ PMF.support ·) (sec_refused kit (machTab S g h) n x u m.1 m.2)).mpr ((PMF.mem_support_pure_iff _ _).2 rfl)

theorem Renews.ok2 {x u m} (e : Renews S g h x u m) (hs : SecOk2 S g h x u (renewed S m 0)) : SecOk2 S g h x u m := by
  obtain ⟨y, m', ⟨a, p⟩, rest⟩ := hs
  refine ⟨y, m', ⟨?_, p⟩, rest⟩
  unfold machAct
  rw [e]
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨0, by simp, a⟩
theorem sec2_nonce (u) (m : Hand.Below) : SecOk2 S g h .nonce u m := by
  have inside (m : Hand.Below) (hp : m.2.1.pos + 64 ≤ 2 ^ 25) : SecOk2 S g h .nonce u m :=
    ⟨_, _, ⟨Wit.sec_nonce kit (machTab S g h) u m.1 m.2 hp, List.prefix_refl _⟩, rfl, by simp [machRoom], fun _ hi => hi,
      machu_read_len _ _ _⟩
  by_cases hp : 2 ^ 25 < m.2.1.pos + 64
  · exact Renews.ok2 S g h (renews_nonce S g h u m hp) (inside _ (by simp [renewed, Wit.sourced]))
  · exact inside m (by omega)
theorem sec2_seed (u) (m : Hand.Below) : SecOk2 S g h .seed u m := by
  have inside (m : Hand.Below) (hp : m.2.1.pos + 64 ≤ 2 ^ 25) : SecOk2 S g h .seed u m := by
    have e : fixed (machTab S g h) (raise (Wit.handler kit (.sec .seed u) m)) =
        PMF.pure ((m.2.1.names.length, seedIn m) : ℕ × Hand.Below) := by
      rw [Wit.sec_handler, Wit.sec_lows]
      dsimp only [Safe.answer]
      rw [Wit.sec_next m.2.1 64 hp]
      rfl
    refine ⟨m.2.1.names.length, seedIn m, ⟨?_, List.prefix_append _ _⟩, rfl, by simp [machRoom, seedIn],
      fun i hi => mach_named_append m _ i hi, ?_⟩
    · unfold machAct
      rw [e]
      exact (PMF.mem_support_pure_iff _ _).2 rfl
    · show ((m.2.1.names ++ [_]).getD m.2.1.names.length []).length = 64
      rw [List.getD_append_right _ _ _ _ le_rfl]
      simp [Stream.read]
  by_cases hp : 2 ^ 25 < m.2.1.pos + 64
  · exact Renews.ok2 S g h (renews_seed S g h u m hp) (inside _ (by simp [renewed, Wit.sourced]))
  · exact inside m (by omega)
theorem sec2_enc (x : Sit ⊕ Bytes) (u) (m : Hand.Below) (hr : 0 < machRoom m) : SecOk2 S g h (.enc x) u m := by
  have inside (m : Hand.Below) (hr : 0 < machRoom m) (hp : m.2.1.pos + 32 ≤ 2 ^ 25) : SecOk2 S g h (.enc x) u m := by
    rcases x with hh | key
    · have hc : m.2.2.2.length < kit.m ∧ kit.host hh = hh := ⟨by unfold machRoom at hr; omega, rfl⟩
      refine ⟨_, _, ⟨Wit.sec_enc_inl kit (machTab S g h) hh u m.1 m.2 hp hc (fun _ => 0, fun _ => 0), List.prefix_refl _⟩, rfl, ?_,
        fun _ hi => hi, ⟨_, rfl, machu_enc_len (m.2.1.pk hh) fun i => (m.2.1.u.read m.2.1.pos 32).getD i 0⟩⟩
      simp only [machRoom, Wit.ringed1, List.length_append, List.length_singleton]
      simp only [↓reduceIte]
      omega
    · exact ⟨_, _, ⟨Wit.sec_enc_inr kit (machTab S g h) key u m.1 m.2 hp, List.prefix_refl _⟩, rfl, by simp [machRoom],
        fun _ hi => hi, ⟨_, rfl, machu_enc_len key fun i => (m.2.1.u.read m.2.1.pos 32).getD i 0⟩⟩
  by_cases hp : 2 ^ 25 < m.2.1.pos + 32
  · exact Renews.ok2 S g h (renews_enc S g h x u m hp) (inside _ hr (by simp [renewed, Wit.sourced]))
  · exact inside m hr (by omega)

theorem sec2 (x : SecretCall Tri) (u : x.kept = false) (m : Hand.Below) (hr : x matches .enc _ → 0 < machRoom m) : SecOk2 S g h x u m := by
  cases x with
  | hash y => exact sec2_hash S g h y u m
  | tag n y => exact sec2_tag S g h n y u m
  | check n y τ => exact sec2_check S g h n y τ u m
  | commitHash n key y => exact sec2_brief S g h n key y u m
  | run n y => exact sec2_run S g h n y u m
  | pair hh ct n x y => exact sec2_pair S g h hh ct n x y u m
  | ask f => exact sec2_ask S g h f u m
  | hedge y n => exact sec2_hedge S g h y n u m
  | source => exact sec2_source S g h u m
  | nonce => exact sec2_nonce S g h u m
  | seed => exact sec2_seed S g h u m
  | enc e => exact sec2_enc S g h e u m (hr rfl)
  | outside hh ct y => exact sec2_outside S g h hh ct y u m
  | refused n x => exact sec2_refused S g h n x u m
  | onlinePad _ _ _ => exact absurd u (by simp [SecretCall.kept])
  | draws _ _ => exact absurd u (by simp [SecretCall.kept])
  | dither _ _ _ => exact absurd u (by simp [SecretCall.kept])
  | wideMask => exact absurd u (by simp [SecretCall.kept])
  | disclose _ _ => exact absurd u (by simp [SecretCall.kept])

theorem run_point (n : ℕ) (ys : List Bytes) (u) (m : Hand.Below) (y : ℕ) (m' : Hand.Below) (a : machAct S g h (.sec (.run n ys) u) m y m') :
    y = m.2.1.names.length ∧ m'.2.1.names = m.2.1.names ++ [(S.prf (label "run") (encode ys)).read 0 64] := by
  have e : fixed (machTab S g h) (raise (Wit.handler kit (.sec (.run n ys) u) m)) =
      PMF.pure (m.2.1.names.length, (m.1, ({ m.2.1 with names := m.2.1.names ++
        [(prfV kit (machTab S g h) (m.2.1.pairs.getD n []) "run" ys).read 0 64] }, m.2.2))) := rfl
  unfold machAct at a
  rw [e] at a
  have b := (PMF.mem_support_pure_iff _ _).1 a
  cases b
  exact ⟨rfl, rfl⟩
end MoulinMajority.ByteMove.Hand.Mach
