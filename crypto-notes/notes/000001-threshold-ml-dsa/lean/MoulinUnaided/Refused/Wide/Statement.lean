import MoulinUnaided.Refused.Keyed.First.Statement
/-! # Counts and premises at `2^190` calls

The figures of `Refused/Level`, `Refused/Keyed` and `Refused/Plain/Moved` take the counts `Level.Wide`, while `Active.Counted`, `Refused/Solvers` and `KeysFirst.Refused.Counted` take
`Active.Bounded`, which stops at `2^180` calls of the hash of commitments (`Beyond`). Here the same counts of calls are given under `Level.Wide`, with the screen and
without it. The solvers keep this hash and the engine's `G` as tables of their own, and work is not counted. The engine's solvers are not counted either. `Line` meets the premises on
members, caps and layout with a new committee for each move, as the specification asks. -/
noncomputable section
namespace MoulinUnaided.Active.Wide
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools AtCaps)
open Moulin.Engine (Crs)
open EngineWire (Limits naming compileParts)
open IdealSigner (Oracle)
open Keyed (screened)
section
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
/-- The adversary makes the holder of one KEM key decapsulate `d` ciphertexts at most, as in `Active.Bounded`. -/
def Opens (A : Player Q T L n κ σ X (Forgery τ)) (d : ℕ) : Prop := ∀ j x, (A x).Calls (Sum.elim (fun _ => false) (Crossed.Asks.opens j)) d
/-- The adversary calls the hash of commitments `c` times and hands in `f`. -/
def hashing (f : Forgery τ) : ℕ → Player Q T L n κ σ X (Forgery τ)
  | 0, _ => .ret f
  | c + 1, x => .ask (.inl (.ideal none (.inr (.G (0, c) 0 default)))) fun _ => hashing f c x
variable [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : MadeKeys.Storing T) (A : Player Q T L n κ σ X (Forgery τ))
/-- The counts of `Active.Counted`. -/
def Reduction (k s m w : ℕ) : Prop :=
  (∀ i, Law.Calls Move.isOracle (reduce party F₀ A i) k) ∧ Sends Move.isOracle (reduce party F₀ A) (5 * s + 2 * m) ∧
  ∀ x : (rest Q Z C R).face.I × Crs (naming L (Z.setup C R)).N,
    let p := (EngineWire.wiredParts L (plainly party F₀ A) (x.1, (naming L _).str x.2 ⟨.make L.first⟩)).serve
      (EngineWire.compilingParts L x.2) (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
    compileParts L (plainly party F₀ A) x = EngineWire.parted (Prod.fst <$> p) ∧
      p.Calls (· matches .inr (.whole _)) (w + 2 * m) ∧ p.Calls (· matches .inl (.coin ..)) m
/-- The counts of `Active.Refused.Solvers`. -/
def Solvers (k s m d : ℕ) : Prop :=
  Crossed.Counted party F₀ Ψ.prf (flat T) (game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law) (k + 39 * s + 5) (1280 * (s + m)) d ∧
  (Refused.toHash party F₀ A).Calls (fun _ => true) (k + 39 * s + 5)
end
/-- **Calls of the reduction and of the solvers for the KEM, the PRF and the hash**, for `Level.Figure` and, behind the screen, for `Keyed.Figure` and `Plain.Moved.Figure`. -/
def Counted : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀]
  [Inhabited K₀] (party : Fin σ.U → Fin Z.n) F₀ Ψ (A : Player Q T L n κ σ X (Forgery τ)) k s m w p, Level.Wide A k s m w p →
  ∀ B ∈ [A, screened party A], Reduction party F₀ B k s m w ∧ ∀ d, Opens A d → Solvers party F₀ Ψ B k s m d
open KeysFirst InUse in
/-- **The counts of `KeysFirst.Refused.Counted`**, for `KeysFirst.Keyed.Figure`. The last line is the premise on which `KeysFirst.Tasks` counts the solver for the hash of tasks. -/
def CountedFirst : Prop := ∀ Q (Z : Members) C R L n (K₀ X X' : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (T : Publics κ σ → Tools (Z.setup C R)) (party : Fin σ.U → Fin Z.n) (tag : Publics κ σ → X → X')
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plans T).all κ σ X') → Octets 32) (Ψ : Storing T) (A : ∀ e, Player Q (T e) L n κ σ X (Forgery τ)) x₀ k s m w p d,
  (∀ e, Level.Wide (A e) k s m w p) → (∀ e, Opens (A e) d) → let B e := screened party (A e)
  (∀ i, Law.Calls Move.isOracle (KeysFirst.reduce party tag F₀ B i) k) ∧ Sends Move.isOracle (KeysFirst.reduce party tag F₀ B) (5 * s + 2 * m) ∧
  let V := joint tag (KeysFirst.Refused.games B); let h (x : (plans T).all.H) := flat (T x.1) x.2; let k' := k + 39 * s + 5; let r := 1280 * (s + m)
  Crossed.Counted (π := (plans T).all) party F₀ Ψ.prf h V (.random Oracle.law) k' r d ∧ (KeysFirst.Refused.toHash party tag F₀ B x₀).Calls (fun _ => true) k' ∧
  (∀ t, Uses V t → InUse.Makers (π := (plans T).all) party F₀ Ψ.prf h V k' r t) ∧
  (∀ (W : Type) (G : K₀ → W → Octets 32) enc, Written.Makers (π := (plans T).all) party F₀ Ψ.prf h V G enc k' r d) ∧
  ∀ e, Crossed.Asking (KeysFirst.Refused.games B e) k' r d
/-- **The wider cap admits more.** An adversary with more than `2^180` calls of the hash of commitments, up to `2^190`, meets the premises here and not `Active.Bounded`. -/
def Beyond : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) f c, 2 ^ 180 < c → c ≤ 2 ^ 190 →
  let A : Player Q T L n κ σ X (Forgery τ) := hashing f c
  Level.Wide A 0 0 0 0 0 ∧ Opens A 0 ∧ ∀ k s m w p d, ¬ Bounded A k s m w p d

/-! ## A line of committees at the size of the tables -/
variable (K : ℕ)
/-- `K` committees of 25 at `T = 17` with no party in common, and 16 corrupt parties in each. -/
def seats : Members := ⟨25 * K, fun j => j / 25, fun j => j, fun _ => 17⟩
def taken : Finset ℕ := (Finset.range (25 * K)).filter (9 ≤ · % 25)
/-- A host for each honest membership, and 128 slots to each. -/
def hosts (u : Fin (9 * K)) : Fin (25 * K) := ⟨25 * (u / 9) + u % 9, by omega⟩
def slots : Slots := ⟨9 * K, 9 * K * 128, Fin.divNat, Fin.rev, Fin.rev_rev, fun s e => by have := congrArg Fin.val e; rw [Fin.val_rev] at this; omega⟩
/-- **The premises on members, caps and layout hold for `2^22` committees**, and the caps leave room for one key generation and `2^22 - 1` moves with no failed try, at the counts
of `Level.Met`. A host takes 49 encapsulations at most for the move in and 25 for the move out. These counts are assumed, and no schedule or run is played. -/
def Line : Prop := let K := 2 ^ 22; let Q : Caps := ⟨2 ^ 22, 2 ^ 55, 2 ^ 60, 1⟩; let runs := 25 + 17 * 2 ^ 55 + 50 * (2 ^ 22 - 1)
  (seats K).Ok (taken K) ∧ (∀ ρ < K, ((seats K).com ρ).parties = Finset.Ico (25 * ρ) (25 * ρ + 25) ∧ (((seats K).com ρ).parties.filter (· ∈ taken K)).card = 16) ∧
  Injective (hosts K) ∧ (∀ j : Fin (25 * K), j.val ∉ taken K ↔ j ∈ Set.range (hosts K)) ∧
  AtCaps Q (seats K) ⟨0, 2 ^ 22⟩ (2 ^ 62 + 2 ^ 55) 0 (2 ^ 72) (2 ^ 72) 0 ∧ (slots K).n ≤ 2 ^ 38 ∧
  (∀ u, (Finset.univ.filter ((slots K).host · = u)).card = 128) ∧ 49 + 25 ≤ 128 ∧
  IdealSigner.Range Q.signer 4096 ∧ runs ≤ 2 ^ 62 + 2 ^ 55 ∧ 20 * runs ≤ 2 ^ 72 ∧ 8 * runs + 6 * 17 * 2 ^ 60 ≤ 2 ^ 72
end MoulinUnaided.Active.Wide
