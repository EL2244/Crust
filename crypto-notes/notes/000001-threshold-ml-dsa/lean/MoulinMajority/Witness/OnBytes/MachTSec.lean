import MoulinMajority.Witness.OnBytes.HandSec
import MoulinMajority.Witness.OnBytes.MachTLow
import MoulinMajority.Witness.OnBytes.Sec
noncomputable section
namespace MoulinMajority.ByteMove.Run
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

def SecOk (S : Streams) (g : Oracles) (h : Bytes → Dig) (x : SecretCall Tri) (u : x.kept = false) (m : Below) : Prop :=
  ∃ y m', machAct S g h (.sec x u) m y m' ∧ machCore m' = machCore m ∧ machRoom m ≤ machRoom m' + (if x matches .enc _ then 1 else 0) ∧
    machNamed m ≤ machNamed m' ∧ Nice h (machNamed m') x y

theorem mach_read_zero (s n : ℕ) : Stream.read (fun _ => 0) s n = zeros n := by
  simp [Stream.read, zeros, Moulin.Engine.nth, List.map_const']

theorem mach_sec_hash (S : Streams) (g : Oracles) (h : Bytes → Dig) (y : Bytes) (u) (m : Below) : SecOk S g h (.hash y) u m :=
  ⟨_, _, Wit.hand_hash kit (machTab S g h) m.1 m.2 y u, rfl, by simp, le_rfl, rfl⟩

theorem mach_sec_tag (S : Streams) (g : Oracles) (h : Bytes → Dig) (n : ℕ) (y : List Bytes) (u) (m : Below) : SecOk S g h (.tag n y) u m := by
  refine ⟨_, _, Wit.hand_tag kit (machTab S g h) m.1 m.2 n y u, rfl, by simp, le_rfl, ?_⟩
  show Stream.read (S.prf (label "echo") _) 0 32 = zeros 32
  rw [S.echo]
  exact mach_read_zero 0 32

theorem mach_sec_check (S : Streams) (g : Oracles) (h : Bytes → Dig) (n : ℕ) (y : List Bytes) (τ : Bytes) (u) (m : Below) :
    SecOk S g h (.check n y τ) u m := by
  refine ⟨_, _, Wit.hand_check kit (machTab S g h) m.1 m.2 n y τ u, rfl, by simp, le_rfl, fun hτ => ?_⟩
  show decide (τ = Stream.read (S.prf (label "echo") _) 0 32) = true
  rw [S.echo, hτ]
  exact decide_eq_true (mach_read_zero 0 32).symm

theorem mach_sec_brief (S : Streams) (g : Oracles) (h : Bytes → Dig) (n : ℕ) (key : Bool) (y : List Bytes) (u) (m : Below) :
    SecOk S g h (.commitHash n key y) u m :=
  ⟨_, _, Wit.hand_brief kit (machTab S g h) m.1 m.2 n key y u, rfl, by simp, le_rfl, trivial⟩
theorem mach_named_append (m : Below) (v : Bytes) (n : ℕ) (hn : machNamed m n) :
    ((m.2.1.names ++ [v]).getD n []).length = 64 := by
  unfold machNamed at hn
  by_cases h : n < m.2.1.names.length
  · rw [List.getD_append _ _ _ _ h]; exact hn
  · rw [List.getD_eq_default _ _ (by omega)] at hn; simp at hn

theorem mach_sec_run (S : Streams) (g : Oracles) (h : Bytes → Dig) (n : ℕ) (y : List Bytes) (u) (m : Below) : SecOk S g h (.run n y) u m := by
  refine ⟨_, _, Wit.hand_run kit (machTab S g h) m.1 m.2 n y u, rfl, by simp [machRoom], fun i hi => mach_named_append m _ i hi, ?_⟩
  show ((m.2.1.names ++ [_]).getD m.2.1.names.length []).length = 64
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp [Stream.read]

theorem mach_sec_pair (S : Streams) (g : Oracles) (h : Bytes → Dig) (hh : Sit) (ct : Bytes) (n : ℕ) (x y : List Bytes) (u) (m : Below) :
    SecOk S g h (.pair hh ct n x y) u m :=
  ⟨_, _, Wit.hand_pair kit (machTab S g h) m.1 m.2 hh ct n x y u, rfl, by simp [machRoom], fun _ hi => hi, trivial⟩
theorem mach_sec_ask (S : Streams) (g : Oracles) (h : Bytes → Dig) (f : Fun) (u) (m : Below) : SecOk S g h (.ask f) u m := by
  refine ⟨machTab S g h (.inr (.inl f)), m, (PMF.mem_support_pure_iff _ _).2 rfl, rfl, by simp, le_rfl, ?_⟩
  cases f with
  | g w y => intro hw; subst hw; exact S.audit y
  | _ => trivial

theorem mach_sec_hedge (S : Streams) (g : Oracles) (h : Bytes → Dig) (y : Bytes) (n : ℕ) (u) (m : Below) : SecOk S g h (.hedge y n) u m :=
  ⟨(), (m.1, ({ m.2.1 with hedge := (y, n) }, m.2.2)), (PMF.mem_support_pure_iff _ _).2 rfl, rfl, by simp [machRoom],
    fun _ hi => hi, trivial⟩

theorem mach_sec_source (S : Streams) (g : Oracles) (h : Bytes → Dig) (u) (m : Below) : SecOk S g h .source u m :=
  ⟨_, _, Wit.sec_source kit (machTab S g h) u m.1 m.2 0, rfl, by simp [machRoom], fun _ hi => hi, trivial⟩
end MoulinMajority.ByteMove.Run
