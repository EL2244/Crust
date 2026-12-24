import Refine.FrazilRobust.Witness.Met
import Refine.FrazilRobust.Proof.Items.Source
import Refine.FrazilRobust.Proof.Calls
import Refine.Frazil.Proof.Profile.Served
/-! A source, signers and views of lists that fit. -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Staging
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Large (P)
open frazil.key (Group)
open Common (Bytes)
variable {g : Group} {s : items.Source} {S : ℕ}

/-- A batch of all holders with three attempts, two kits and two coins. -/
structure Batched (g : Group) (s : items.Source) : Prop where
  source : IsSource g s
  all : crew s = everyone g.profile
  counts : s.order.attempts.val = 3 ∧ s.order.kits.val = 2 ∧ s.order.coins.val = 2
theorem card_everyone (h : Robust g.profile) : card (everyone g.profile) = g.profile.n.val := by
  have := h.numbers
  rw [card, Proof.rising_everyone (by omega), List.length_range]
theorem everyone_lt : everyone g.profile < 2 ^ g.profile.n.val := Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
theorem source_met (h : Robust g.profile) : ∃ s, Batched g s := by
  have := h.numbers
  have big := @usize_big
  let o : items.Order := ⟨3#usize, 2#usize, 2#usize, false, Array.repeat 32#usize 0#u8⟩
  let z : Digest := Array.repeat 64#usize 0#u8
  let b : seed_engine.firm.tally.Birth := ⟨g.kid, g.setup, Script.set (everyone g.profile), bytesOf (bodyOf o), z, z⟩
  have e : b.preparers.val = everyone g.profile :=
    Nat.mod_eq_of_lt (everyone_lt.trans_le (Nat.pow_le_pow_right (by omega) (show _ ≤ 32 by omega)))
  refine ⟨⟨b, o, digestOf (SeedEngineFirm.birthName b), word (g.profile.f.val + 1)⟩, ⟨⟨rfl, rfl⟩, ⟨by simp [InBounds, o], ?_⟩, ?_, ?_, ?_⟩, e, rfl, rfl, rfl⟩
  · exact (bytes_bytesOf (by rw [bodyOf_length]; omega)).symm
  · rw [crew, e, card_everyone h]; exact ⟨everyone_lt, by omega⟩
  · exact bytes_digestOf (by simp [SeedEngineFirm.birthName, digest])
  · rw [crew, e, card_everyone h, word_val (by omega)]; omega

/-- T holders. -/
def Signers (g : Group) (S : ℕ) : Prop := card S = g.profile.t.val ∧ S < 2 ^ g.profile.n.val
theorem signers_met (h : Robust g.profile) {j : ℕ} (hj : j < g.profile.n.val) : ∃ S, Signers g S ∧ S.testBit j := by
  have := h.numbers
  have c := card_everyone h
  refine ⟨arcIn (everyone g.profile) j g.profile.t.val, ⟨card_arcIn (by omega) (by omega) _, Proof.arcIn_under everyone_lt _ _ fun _ => ?_⟩, ?_⟩
  · exact (show 0 < card _ by omega)
  · rw [Proof.testBit_arcIn, decide_eq_true_eq, Proof.rising_everyone (by omega)]
    exact ⟨0, by omega, by simp [Nat.mod_eq_of_lt hj, hj]⟩
theorem Signers.sized (h : Robust g.profile) (hS : Signers g S) (hs : Batched g s) :
    card S = g.profile.t.val ∧ S < 2 ^ 32 ∧ ∀ x ∈ [s], IsSource g x ∧ S &&& crew x = S := by
  have := h.numbers
  refine ⟨hS.1, hS.2.trans_le (Nat.pow_le_pow_right (by omega) (by omega)), ?_⟩
  simp [hs.source, hs.all, everyone, Nat.mod_eq_of_lt hS.2]

/-- The pick on the challenge 0. -/
def nothing : Chosen := ⟨0, ⟨0, zeros 48, 0⟩, 0⟩
theorem fit_nothing : MoulinTables.Fit nothing.pick.c := by
  have e : Common.Negacyclic.mul (0 : Fin 256 → ℤ) (Common.Negacyclic.conj 0) = 0 := by
    funext i; simp [Common.Negacyclic.mul]
  refine ⟨?_, by simp [nothing], by simp [nothing]⟩
  unfold MoulinTables.Admitted
  rw [show nothing.pick.c = 0 from rfl, e]
  simp [MoulinCores.sideSquares]

def naught (n : ℕ) : List ℕ := .replicate n 0
theorem naught_bounded {n m : ℕ} (h : 0 < m) : Bounded n m (naught n) := ⟨List.length_replicate, fun _ e => List.eq_of_mem_replicate e ▸ h⟩
@[irreducible] def many {α : Type} (n : ℕ) (x : α) : alloc.vec.Vec α := vec (.replicate n x)
theorem many_length {α : Type} {n : ℕ} {x : α} (h : n < 2 ^ 32) : (many n x).val.length = n := by
  rw [many, toVec_val (by simpa using h), List.length_replicate]
theorem many_sized {ty} {n m : ℕ} {x : UScalar ty} (h : n < 2 ^ 32) (e : x.val < m) : Sized n m (many n x).val :=
  ⟨many_length h, fun _ a => by rw [many, toVec_val (by simpa using h)] at a; exact List.eq_of_mem_replicate a ▸ e⟩
def seat (i : ℕ) : Seat := ⟨(0, i), (0, i), naught 256, (0, 0)⟩
/-- A list on attempt, kit and coin i, after its one body. -/
def single (S : ℕ) (s : items.Source) (i : ℕ) : Tale :=
  ⟨S, [s], (0, i), [seat i], zeros 64, zeros 64, [⟨zeros 64, 1, 0⟩, ⟨zeros 64, 0, 1⟩], [zeros 48], [0]⟩
/-- A list on two positions, at the step that asks for the second body. -/
def double (S : ℕ) (s : items.Source) : Tale :=
  ⟨S, [s], (0, 0), [seat 0, seat 1], zeros 64, zeros 64, [⟨zeros 64, 1, 0⟩, ⟨zeros 64, 1, 1⟩, ⟨zeros 64, 0, 1⟩], [zeros 48, zeros 48], [0, 0]⟩
theorem single_counts {i} : (single S s i).masked = 1 ∧ (single S s i).released = 1 := ⟨rfl, rfl⟩
theorem double_counts : (double S s).masked = 2 ∧ (double S s).released = 2 := ⟨rfl, rfl⟩
theorem single_public (h : Robust g.profile) (hS : Signers g S) (hs : Batched g s) {i} (hi : i < 2) : (single S s i).Public g 0 := by
  obtain ⟨a, k, c⟩ := hs.counts
  refine ⟨⟨⟨hS.sized h hs, by simp [single], ?_, by simp [single_counts], by simp, ?_⟩, ⟨by simp [single_counts]; simp [single], ?_⟩, ⟨rfl, ?_⟩, rfl, ?_⟩,
    fun _ => List.length_replicate, ?_⟩
  · simp [Tale.InTurn, single, Tale.maskedIn, Tale.releasedIn]
  · simp [Tale.Has, single, c, hi]
  · simp [Tale.Has, single, seat, a, k, hi]; omega
  · simp [single, zeros]
  · simp [single]
  · simp [single, seat, naught_bounded]
theorem double_public (h : Robust g.profile) (hS : Signers g S) (hs : Batched g s) : (double S s).Public g 0 := by
  obtain ⟨a, k, c⟩ := hs.counts
  refine ⟨⟨⟨hS.sized h hs, by simp [double], ?_, by simp [double_counts], by simp, ?_⟩, ⟨by simp [double_counts]; simp [double], ?_⟩, ⟨rfl, ?_⟩, rfl, ?_⟩,
    fun _ => List.length_replicate, ?_⟩
  · simp [Tale.InTurn, double, Tale.maskedIn, Tale.releasedIn]
  · simp [Tale.Has, double, c]
  · simp [Tale.Has, double, seat, a, k]
  · simp [double, zeros]
  · simp [double]
  · simp [double, seat, naught_bounded]
/-- The elements in the clear after the first body and m masks. -/
def clear (g : Group) (m : ℕ) : List Both :=
  [⟨[0, 0], []⟩, ⟨.replicate g.profile.t.val 0, []⟩, ⟨[], .replicate (g.profile.f.val + 1) 0⟩, ⟨[], []⟩, ⟨[], .replicate m 0⟩]
theorem single_sent {i} : (clear g 1).map (fun x => (x.k.length, x.p.length)) = (List.range 5).map fun kind =>
    countsOf (((single S s i).sheaves g.profile 0).filter (·.kind = kind)) := by
  simp [clear, single, Tale.sheaves, Tale.maskedIn, Tale.releasedIn, List.range_succ, countsOf, OverP, List.range']
theorem double_sent : (clear g 2).map (fun x => (x.k.length, x.p.length)) = (List.range 5).map fun kind =>
    countsOf (({ double S s with steps := (double S s).steps.take 2 }.sheaves g.profile 0).filter (·.kind = kind)) := by
  simp [clear, double, Tale.sheaves, Tale.maskedIn, Tale.releasedIn, List.range_succ, countsOf, OverP, List.range']
theorem single_wide {i} : 0 < (countsOf ((single S s i).sheaves g.profile 1)).2 := by
  simp [single, Tale.sheaves, Tale.maskedIn, Tale.releasedIn, countsOf, OverP, List.range']

/-- Two last digests that differ in their first bytes. -/
def last (n : U8) : Digest := Array.repeat 64#usize n
def one : Bytes := bytes (last 1#u8).val
def two : Bytes := bytes (last 2#u8).val
theorem one_length : one.length = 64 := by simp [one]
theorem two_length : two.length = 64 := by simp [two]
theorem one_two : one.take 8 ≠ two.take 8 := by decide

end Refine.FrazilRobust.Proof.Staging
