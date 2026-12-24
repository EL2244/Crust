import TCB.Hashing
import Proof.Twin.Fips202
/-! # Contracts of routines use the round function at few points, and only in their results -/
namespace PQ.Terms
open Spec Spec.Keccak

/-- Every function with results of 25 lanes is a round function. -/
theorem any_round (r : State → Lane → State) (h : ∀ a rc, (r a rc).length = 25) : ∃ π : Perm, π.round = r := ⟨⟨r, h⟩, rfl⟩

@[reducible] def constant (c : Lane) : Perm := ⟨fun _ _ => .replicate 25 c, fun _ _ => List.length_replicate⟩

theorem permute_constant (c a) : @permute (constant c) a = .replicate 25 c := rfl

/-- The states of a hash determine its bytes. -/
theorem states_sponge [Perm] (rate suffix m i) : sponge rate suffix m i = byte (Hash.states (rate, suffix, m) (i / rate)) (i % rate) := rfl

/-! ## Terms -/

variable {π π' : Perm} {b : Bytes}

/-- The points at which a term evaluates the round function. -/
def points (π : Perm) (b : Bytes) : StateTerm → List (State × Lane)
  | .zero => []
  | .xor t _ | .rotate t _ => points π b t
  | .round t rc => (@StateTerm.eval π b t, rc) :: points π b t

theorem few : ∀ t, (points π b t).length < t.size
  | .zero => Nat.one_pos
  | .xor t _ | .rotate t _ => Nat.lt_succ_of_lt (few t)
  | .round t _ => Nat.succ_lt_succ (few t)

theorem agree : ∀ t, (∀ p ∈ points π b t, π'.round p.1 p.2 = π.round p.1 p.2) → @StateTerm.eval π' b t = @StateTerm.eval π b t
  | .zero, _ => rfl
  | .xor t _, h | .rotate t _, h => by simp only [StateTerm.eval, agree t h]
  | .round t _, h => by
    simp only [StateTerm.eval, agree t fun p m => h p (.tail _ m)]; exact h _ (.head _)

/-- The permutation of the first 200 bytes. -/
def permuted : StateTerm := roundConstants.foldl .round (.xor .zero ((List.range 25).map (8 * ·)))

theorem rounds_eval [Perm] : ∀ (l : List Lane) (t : StateTerm), (l.foldl .round t).eval b = l.foldl Perm.round (t.eval b)
  | [], _ => rfl
  | _ :: l, _ => rounds_eval l _

theorem permuted_eval [Perm] : permuted.eval b = absorbBlock zero b := by
  rw [permuted, rounds_eval]
  refine congrArg permute (List.ext_getElem (by simp [StateTerm.eval, zero, lanes]) fun i h _ => ?_)
  have : i < 25 := by simpa [StateTerm.eval] using h
  simp [StateTerm.eval, zero, lanes, this, -List.reduceReplicate]

theorem rotated [Perm] : (StateTerm.rotate (.xor .zero [1, 0]) [1, 8]).eval [7, 0x80, 0, 0, 0, 0, 0, 0, 0x80] = 0x101 :: 0x800700 :: .replicate 23 0 := by
  simp only [StateTerm.eval]; decide +kernel

/-! ## Contracts -/

variable {R : Routines} {f : String} {μ ν : Meaning}

/-- Signature, precondition and leakage are the same under all round functions. -/
theorem unchanged (h : R.at π f ν) (π') :
    ∃ ν', R.at π' f ν' ∧ ν'.sig = ν.sig ∧ ν'.pre = ν.pre ∧ ν'.shows = ν.shows ∧ ν'.fails = ν.fails ∧ ν'.hashes = ν.hashes := by
  rcases h with h | ⟨μ, n, l, h, rfl⟩
  · exact ⟨ν, .inl h, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, .inr ⟨μ, n, l, h, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- The results depend on the round function at fewer than 512 points for each word. -/
theorem results (h : R.at π f ν) : R.plain f ν ∨ ∃ Q : List Bytes → List (List (State × Lane)), (∀ i, ∀ l ∈ Q i, l.length < 512) ∧
    ∀ π' : Perm, ∃ ν', R.at π' f ν' ∧ ∀ i, (∀ p ∈ (Q i).flatten, π'.round p.1 p.2 = π.round p.1 p.2) → ν'.post i = ν.post i := by
  refine h.imp_right fun ⟨μ, n, l, h, e⟩ => ⟨fun i => l.map fun e => points π i.flatten e.1, fun i q m => ?_, fun π' => ⟨_, .inr ⟨μ, n, l, h, rfl⟩, fun i k => ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
    exact Nat.lt_of_lt_of_le (few _) ((R.small f μ n l h).2.2 x hx)
  · subst e
    simp only [Meaning.hashing]
    rw [List.map_congr_left fun e m => by rw [agree e.1 fun p q => k p (List.mem_flatten.2 ⟨_, List.mem_map_of_mem m, q⟩)]]

/-- A zero byte and a word. -/
def two : Meaning where
  sig := { a64 := false, params := [.output 1, .output 8] }
  pre _ := True
  post _ o := o = [[0]]

def single : Routines where
  plain _ _ := False
  hashing _ μ n l := μ = two ∧ n = 1 ∧ l = [(.round .zero 0, 3)]
  small := by rintro _ _ _ _ ⟨rfl, -, rfl⟩; exact ⟨by decide, nofun, by decide⟩

/-- The word is a lane of the round function in force. -/
theorem follows (h : single.at (constant 5) f ν) : ν.post [] [[0], [5, 0, 0, 0, 0, 0, 0, 0]] ∧
    ∀ o ∈ [[[0], [0, 0, 0, 0, 0, 0, 0, 0]], [[1], [5, 0, 0, 0, 0, 0, 0, 0]], [[0], [5]], [[0]]], ¬ν.post [] o := by
  rcases h with h | ⟨_, _, _, ⟨rfl, rfl, rfl⟩, rfl⟩
  · cases h
  · simp only [Meaning.hashing, two]; decide +kernel

def deep (n : Nat) : StateTerm := Nat.repeat (.round · 0) n .zero
def taking (l : List Nat) : Sig := { a64 := false, params := .input 8 :: l.map .const }

theorem small : Small (taking [1023, 1023]) [(permuted, 0), (deep 511, 24)] := by unfold Small; decide +kernel

/-- Three constant arguments, a large one, and a long term. -/
theorem large : ∀ x ∈ [(taking [0, 0, 0], []), (taking [1024], []), (taking [], [(.zero, 0), (deep 512, 0)])], ¬Small x.1 x.2 := by
  unfold Small; decide +kernel

theorem tables {n} (h : μ.sig = taking [0, 0, 0]) : ¬R.hashing f μ n [] := fun k => large _ (.head _) (h ▸ R.small f μ n [] k)

end PQ.Terms
