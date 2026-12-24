import Gyre.Party.Many.Statement.Claim
import Gyre.Party.Witness.Honest
/-! # What a run with two records needs of its world -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical Polynomial
open Gyre.Engine (Setup)

/-- A setup, primitives, draws and a decoder, a first record, a second record for each sharing that it may take over, the numbers of
the honest members of both with their parties, and the name of the batch that makes the key. -/
structure Cast where
  (p : Setup) (κ : Fixed) (K : ℕ) (g : Table) (ids : Fin p.N → Seed) (links : Fin K → Seed) (dec : Decoder)
  (c₁ : Committee) (c₂ : Sharing → Committee) (here₁ here₂ : List ℕ) (a₁ a₂ : ℕ → Fin p.N) (sid : Bytes)
namespace Cast
variable (w : Cast) (wide : Bool)
abbrev O : Oracles := oracles w.κ w.g
def me (i : ℕ) : Identity := identity w.κ w.ids (w.a₁ i) []
/-- The link seed of a slot. The members of the first record take the first slots, and those of the second record the next ones. -/
def link (a : ℕ) : Bytes := List.ofFn (Circuit.nth w.links a)
def slot₁ (i : ℕ) : ℕ := w.here₁.idxOf i
def slot₂ (j : ℕ) : ℕ := w.here₁.length + w.here₂.idxOf j
def fresh (_ : ℕ) : Bytes := List.ofFn (0 : Seed)
def x₁ : Task := (Job.keygen 0).task w.c₁ wide none
def x₂ (s : Sharing) : Task := (Job.reshare s.name (w.c₂ s) 0).task w.c₁ wide (some s)
/-- The share of member `i` of the first record. -/
def share (s : Sharing) (P : Fin 1280 → Fq[X]) (i : ℕ) : Share := ⟨s, w.c₁.name w.O, i, wide, fun t => (P t).eval (i : Fq), w.link (w.slot₁ i)⟩
/-- The record has its form, is valid and fit, and the members `here` are the honest parties `a`. -/
structure Seated (c : Committee) (here : List ℕ) (a : ℕ → Fin w.p.N) : Prop where
  formed : Formed w.p c
  valid : c.Valid w.O
  fit : Fit w.κ w.ids c
  nodup : here.Nodup
  some : here ≠ []
  honest : ∀ i ∈ here, a i ∉ w.p.C ∧ place w.κ w.ids (a i) c = i ∧ (identity w.κ w.ids (a i) []).vk ∈ c.keys
  all : ∀ j ∉ w.p.C, (identity w.κ w.ids j []).vk ∈ c.keys → ∃ i ∈ here, a i = j
variable (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)
/-- The run of an honest coordinator for at most `n` rounds. -/
abbrev run (n : ℕ) (c : Lead) (xs : ℕ → Member) := drive w.O H E Ends w.dec (fun _ _ _ _ => none) w.me n c xs
/-- The facts on the specification that the run in the game rests on. -/
structure Good : Prop where
  first : w.Seated w.c₁ w.here₁ w.a₁
  parent₁ : w.c₁.parent = zeros 64
  second : ∀ s : Sharing, s.name.length = 64 → w.Seated (w.c₂ s) w.here₂ w.a₂ ∧ (w.c₂ s).parent = w.c₁.name w.O ∧
    w.c₁.purpose w.O ≠ (w.c₂ s).purpose w.O
  outside : ∃ j ∈ w.here₂, (identity w.κ w.ids (w.a₂ j) []).vk ∉ w.c₁.keys
  slots : w.here₁.length + w.here₂.length ≤ w.K
  procs : 2 * w.here₁.length ≤ w.p.procs
  few : w.here₁.length ≤ 128 ∧ w.here₂.length ≤ 128
  one : ∀ b B, b.length < 2 ^ 62 → batchOf w.O (w.x₁ wide) b = some B → B.sid = w.sid
  key : ∃ c xs, ∃ n ≤ 27, ∃ s P, start w.O (w.x₁ wide) w.me (fun i => w.link (w.slot₁ i)) fresh (fun _ => none) w.here₁ = some (c, xs) ∧
    (∃ k : Circuit.KeyDraw, s.rho = k.2.2 ∧ s.t = image (E k.2.2) k.key ∧ ∀ t, (P t).eval 0 = modq k.key.1 t) ∧ Ends s.rho ∧
    (∀ t, (P t).natDegree ≤ w.c₁.f) ∧
    ∀ i ∈ w.here₁, ((w.run H E Ends n c xs).2.2 i).stored.map (·.1) = some (w.share wide s P i)
  move : ∀ (s : Sharing) P, s.name.length = 64 → (∀ t, (P t).natDegree ≤ w.c₁.f) →
    ∃ c xs, start w.O (w.x₂ wide s) w.me (fun i => w.link (w.slot₁ i)) fresh (fun i => some (w.share wide s P i)) w.here₁ = some (c, xs) ∧
    (w.run H E Ends 4 c xs).1 = .gifts ∧ ∃ (new : Sharing) (Q : Fin 1280 → Fq[X]), new.name ≠ s.name ∧
      (∀ t, (Q t).natDegree ≤ (w.c₂ s).f ∧ (Q t).eval 0 = (P t).eval 0) ∧ ∀ j ∈ w.here₂, ∃ b, (j, b) ∈ (w.run H E Ends 4 c xs).2.1.parcels ∧
      128 ≤ b.length ∧ b.length < 2 ^ 62 ∧ made w.O (b.take 64) (cut b 64 64) s.rho s.t = new ∧
      ∃ y, receive w.O w.dec (identity w.κ w.ids (w.a₂ j) (List.ofFn (0 : Seed))) (w.x₂ wide s) j (w.link (w.slot₂ j)) none b = .ok y ∧
        y.1.s1 = fun t => (Q t).eval (j : Fq)
  premises : ∀ 𝒜 : Adversary w.p, Bounded 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 100) (2 ^ 100) →
    ∃ enc₀, Premises wide w.p w.κ w.K w.dec enc₀ 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 100) (2 ^ 100) 6
end Cast
end Gyre.Party.Many.Witness
