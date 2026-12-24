import Nunatak.Whole.Signed.Late.Statement
import Nunatak.Whole.Proof.Natural
/-! # What the game of the whole counts as a win, passes on, shows and counts

A bound survives each change that narrows the win, takes a call from the forger or counts more of its calls. These theorems fix the cases of the win after the
first stage, the wider win on the notes, the calls that reach key generation, the answers of its honest parties, the counts and three terms of the bound. -/
noncomputable section
namespace Nunatak.Whole.Signed.Pins
open Classical Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Engine.Keygen (Share third)
open Nunatak.Engine.Keygen.Signed (Scheme Said Note bases)
open Nunatak.Whole.Bytes (Both)
open Nunatak.Whole.Bound (pairAt)
set_option exponentiation.threshold 600
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {Γ : Scheme} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party)

section After
variable [EarlyRule] {X : Runs L} (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Wire.Record F M L) (H : Bytes → Out)
  (expandA : Rho → Mat) (C : Wire.Code F M L) (strong : Bool) (k : ℕ)
  (p : Nunatak.Key → Bool → BothProg X F M (.plain H expandA) (Bytes × Sig)) (u v : Share)
/-- The game reads both honest shares. On two that agree, the forger runs the batches and is told so. It wins by a valid signature on a message outside the log
(in the strong game, a pair outside the log), whatever else the log holds, and also by a slip or a fault. -/
theorem agreed_win (h : Agree c expandA u v) : ∃ f : Option Share → Option Share → _,
    after c e e' Fw H expandA C strong k p = (X.share k (c + 1) >>= fun a => X.share k (c + 2) >>= fun b => f a b) ∧
    f (some u) (some v) = (fun r => (verdict H (.of u.key.1 u.key.2) r.1.1.1 r.1.1.2 ∧
      (strong → (r.1.1.1, some r.1.1.2) ∉ r.1.2.1) ∧ (¬ strong → ∀ x, (r.1.1.1, x) ∉ r.1.2.1)) ∨ r.1.2.2 ∨ r.2) <$>
      handed c e e' Fw H expandA C k u v (p u.key true) := by
  refine ⟨_, rfl, ?_⟩
  simp only [pure_bind, if_pos h, accepts_pure, ← bind_pure_comp]
  congr 1
  funext r
  cases strong <;> simp
/-- Two shares that do not agree are a win. -/
theorem split_wins (h : ¬ Agree c expandA u v) : ∃ f : Option Share → Option Share → _,
    after c e e' Fw H expandA C strong k p = (X.share k (c + 1) >>= fun a => X.share k (c + 2) >>= fun b => f a b) ∧
    f (some u) (some v) = pure True := by
  refine ⟨_, rfl, ?_⟩
  simp only [if_neg h]
/-- If one honest party alone kept a share, each valid signature under its key is a win. -/
theorem lone_win : ∃ f : Option Share → Option Share → _,
    after c e e' Fw H expandA C strong k p = (X.share k (c + 1) >>= fun a => X.share k (c + 2) >>= fun b => f a b) ∧
    ∀ w ∈ [f (some u) none, f none (some u)],
      w = (fun r => verdict H (.of u.key.1 u.key.2) r.1 r.2) <$> alone H expandA (p u.key false) := by
  refine ⟨_, rfl, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, accepts_pure, ← bind_pure_comp, and_self]
end After

/-- The wider win counts under an unopened instance that passed its check on its peer or on a forged message, in any pair, if each opened instance that is paired
with it had formed its digest while this one was silent. -/
theorem later_reads (y : ℕ × Prop) (past) (N : List (Note κ Γ)) (i n) (hy : y.2) (hn : N[pairAt c y.1 i]? = some n)
    (hp : n.passed i = some (pairAt c y.1 (third i c)) ∨ (n.forged i).isSome) (ho : ¬ n.opened i)
    (h : ∀ a n', Keygen.Bind.Paired c (bases N) (pairAt c y.1 i) i a → N[a]? = some n' → n'.opened (third i c) →
      ∃ P ∈ past, Keygen.Bind.Silent P (pairAt c y.1 i) i ∧ Keygen.Bind.Formed P a (third i c)) : Late.WinsLater c y past N :=
  ⟨hy, i, n, hn, hp, ho, h⟩
/-- Each call of the forger but a read of a share or of a record reaches key generation. -/
theorem calls_pass (x : SignCall G κ Γ L) (h : ¬ x matches .inr (.share ..) | .inr (.batch ..)) : guard x = call x := by
  rcases x with x | x
  · rfl
  · cases x <;> simp_all [guard]

section Host
variable {Yb : Type} [Fintype Yb] [Nonempty Yb] (code : Party → Said κ → Bytes) (D : Keygen.Wire.Code G L')
  (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
  (prf : Keygen.Str32 → Keygen.Name → (Yb × Keygen.Wire.Link L') × Keygen.KRec G) (expandA : Rho → Mat)
  (dg : Keygen.Signed.Digest G κ Γ) (pk : Party → Γ.PK) (s : List (Keygen.Signed.Run G κ Γ (Yb × Keygen.Wire.Link L'))) (i : Party)
/-- An honest party signs each string that has not the form of one of its messages of round 1. -/
theorem signs_other (hi : i ≠ c) (m : Bytes) (hm : m ∉ Set.range (code i)) :
    Keygen.Signed.host c code D nm Mac prf expandA dg pk (.inr (.other i (.inl m))) s = (·, s) <$> Keygen.outerCall (i, m) := by
  simp only [Keygen.Signed.host]
  rw [if_neg (not_or.2 ⟨hi, hm⟩)]
/-- An opening shows the state of the instance and its coins. -/
theorem opening_shows (hi : i ≠ c) (k r) (hr : s[k]? = some r) :
    Leaves (·.1 = some (r.run.party i, r.run.coins i)) (Keygen.Signed.host c code D nm Mac prf expandA dg pk (.inr (.opens k i)) s) := by
  simp only [Keygen.Signed.host, hr, if_neg hi]
  rfl
end Host

/-- The counts in key generation read what they name: openings and reads of keys or links are not counted. -/
theorem reads_are_free {W : World} (k i out) :
    let B : Forger (signed G κ Γ L c) F M W := ⟨Unit, .ask (.inr (.opens k i)) fun _ => .ask (.inr (.key i)) fun _ =>
      .ask (.inr (.link k i)) fun _ => .ret (0, ()), fun _ _ _ => .ask (.inl (.inr (.opens k i))) fun _ => .ret out⟩
    Starts c B 0 0 ∧ Generates c B 0 0 := by
  refine ⟨⟨?_, fun _ _ => ?_⟩, fun _ _ => ?_, fun _ _ => ?_⟩ <;>
    first
    | exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
    | exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
/-- The count of requests reads steps 1 and 2 of signing alone. -/
theorem later_steps_are_free {W : World} {X : Runs L} (y : Protocol.Ask M) (h) (hy : ¬ y matches .step1 .. | .step2 ..) (out) :
    Forger.Requests (X := X) (F := F) (W := W) ⟨Unit, .ret (0, ()), fun _ _ _ => .ask (.inr (.inr (.pass (.sign y) h))) fun _ => .ret out⟩ 0 :=
  fun _ _ _ => ⟨by cases y <;> simp_all [Protocol.Ask.isRequest], fun _ => trivial⟩
/-- At `2^128` reads of seeds, `2^64` messages on the links and `2^128` calls that name pads, the engine's terms beside the slips sum to less than `2^-175`. -/
theorem engine_size (b : Budget) (h : b.reads ≤ 2 ^ 128) : engineLoss F b (2 ^ 64) (2 ^ 128) ≤ slipBound F b + 1 / 2 ^ 175 := by
  have : (b.reads : ℝ) ≤ 2 ^ 128 := by exact_mod_cast h
  simp only [engineLoss, Wire.linkLoss]
  push_cast
  linarith [div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 304),
    (by norm_num : (2 : ℝ) ^ 64 / 2 ^ 256 + (2 ^ 128 + 2 * 2 ^ 64) ^ 2 / 2 ^ 512 + 2 ^ 128 / 2 ^ 304 ≤ 1 / 2 ^ 175)]
/-- With the digest a random oracle, at `2^20` runs, `2^64` deliveries and `2^128` calls, the binding costs the two forgers and less than `2^-214`. -/
theorem binding_size [EarlyRule] [Nonempty Γ.Sig] (code : Party → Said κ → Bytes) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw) (D : Keygen.Wire.Code G L') (nm Mac prf expandA H C)
    (pt : Keygen.Signed.Head Γ → Keygen.Cts κ) (hp : Injective pt) (strong) (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) :
    binding c code e e' Fw D nm Mac prf expandA (Keygen.Signed.byOracle pt) H C strong B (2 ^ 20) (2 ^ 64) (2 ^ 128) ≤
      forgeries c code e e' Fw D nm Mac prf expandA (Keygen.Signed.byOracle pt) H C strong B + 1 / 2 ^ 214 := by
  rw [binding, if_pos ⟨pt, hp, rfl⟩, add_assoc]
  exact add_le_add_right (by norm_num) _
end Nunatak.Whole.Signed.Pins
