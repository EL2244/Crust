import Moulin.Counted.Kept.SoundValue
import MoulinMajority.Counted.Proof.Forgery.AnsShelfLay
open Cost MoulinMajority.Counted.Forgery MoulinMajority.Counted.Programs MoulinMajority.Counted.Programs.Ans
noncomputable section
set_option exponentiation.threshold 1100
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Kept.Gen
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Cost.Kept (Table value)
open Cost.Kept.Sound
open MoulinMajority.Counted.Programs.Ans (bit)
open MoulinMajority.Counted.Forgery.Ans (held joinC outV lowK highK heldK okP tieP headP)
variable {E : Library} {w : Kept.Table} {N S t K v u : Val} {y z k n n' : ℕ} {c c' ok : Code} {p : Prop}

theorem value_ev {α : Type} {e : α} {r : _root_.Cost.Rep α} (h : Ev E v e r c n) : ∃ u, value E w c v = some u ∧ r e u :=
  let ⟨u, m, h1, h2, _⟩ := h.out; ⟨u, by unfold value; rw [h1]; rfl, h2⟩
theorem ite_some (a b : Val) [Decidable p] : (if p then some a else some b) = some (if p then a else b) := by split <;> rfl
theorem ite_num (a b : ℕ) [Decidable p] : (if p then num a else num b) = num (if p then a else b) := by split <;> rfl
theorem nat_num (n : ℕ) : (num n).nat = n := rfl
theorem bit_zero : Ans.bit p = num 0 ↔ ¬ p := by by_cases h : p <;> simp [Ans.bit, code, h]
def joined (k : ℕ) (lo hi : Option Val) : Option Val := lo.bind fun a => hi.map fun b => num (a.nat + b.nat * 2 ^ k)
theorem value_join : value E w (ap .add c (ap .shl c' (.num k))) v = joined k (value E w c v) (value E w c' v) := by
  simp only [value_comp, value_pair, value_num, joined]
  rcases value E w c v with _ | a <;> rcases value E w c' v with _ | b <;> rfl
theorem value_held (h : value E w ok K = some (Ans.bit p)) : value E w (.ite (held ok) c c') (pair K u) =
    if p ∧ u.nat % 2 ≠ 0 then value E w c (pair K u) else value E w c' (pair K u) := by
  simp only [value_ite, value_comp, value_pair, value_fst, value_snd, value_num, value_op, Option.bind_some, Option.map_some, fst_pair, snd_pair, h,
    bit_zero, Op.run, nat_num, pow_one]
  by_cases q : p <;> by_cases e : u.nat % 2 = 0 <;> simp [q, e]
theorem value_low : value E w (ap .low (ap .shr .snd (.num n)) (.num k)) (pair K u) = some (num (u.nat / 2 ^ n % 2 ^ k)) := by
  simp only [value_comp, value_pair, value_snd, value_num, value_op, Option.bind_some, Option.map_some, fst_pair, snd_pair, Op.run, nat_num]
theorem value_rest : value E w (ap .shr .snd (.num n)) (pair K u) = some (num (u.nat / 2 ^ n)) := by
  simp only [value_comp, value_pair, value_snd, value_num, value_op, Option.bind_some, Option.map_some, fst_pair, snd_pair, Op.run, nat_num]
def answer (i j k : ℕ) (p q : Prop) (x : Val) (lo hi : Option Val) : Option Val :=
  joined k (if p ∧ x.nat % 2 ≠ 0 then some (num (x.nat / 2 ^ i % 2 ^ k)) else lo) (if q ∧ x.nat % 2 ≠ 0 then some (num (x.nat / 2 ^ j)) else hi)
theorem value_parts {i j : ℕ} {ok' : Code} {q : Prop} (h : value E w ok K = some (Ans.bit p)) (h' : value E w ok' K = some (Ans.bit q)) :
    value E w (ap .add (.ite (held ok) (ap .low (ap .shr .snd (.num i)) (.num k)) c) (ap .shl (.ite (held ok') (ap .shr .snd (.num j)) c') (.num k)))
      (pair K u) = answer i j k p q u (value E w c (pair K u)) (value E w c' (pair K u)) := by
  rw [value_join, value_held h, value_held h', value_low, value_rest, answer]
abbrev audits (y : ℕ) : Prop := y = 495020043142867338694195878546262814573
theorem value_genS (hN : Ans.cells 300 N N) (hz : z ≠ 0) :
    value E w Ans.genS (pair (pair (num 12) (pair (num y) (num z))) (pair N (pair S t))) =
      answer 1 10241 10240 (¬ tieP y z (Forgery.Ans.headP z) ∧ okP N y z (audits y)) (okP N y z (audits y)) (S.get (heldK N y z (audits y)).path)
        (w (.inr (1, pair (lowK N y z (audits y)) (num 10240)))) (w (.inr (1, pair (highK N y z (audits y)) (num 268425216)))) := by
  have s : value E w Ans.startS (pair (pair (num 12) (pair (num y) (num z))) (pair N (pair S t))) =
      some (pair (Ans.bit (audits y)) (pair (pair (num y) (num z)) (pair N S))) := by
    simp only [value_comp, value_pair, value_fst, value_snd, value_num, value_op, Option.bind_some, Option.map_some, fst_pair, snd_pair, Op.run,
      num.injEq]
    simp only [Ans.bit, code]; congr
  obtain ⟨o, e, rfl⟩ := value_ev (w := w) (Ans.prep.spec.2.1 E N S y z _ _ (audits y) hN le_rfl le_rfl
    (Nat.succ_le_succ (Nat.size_pos.2 (Nat.pos_of_ne_zero hz))))
  rw [value_comp, s, Option.bind_some, value_comp, e, Option.bind_some, value_comp, outV]
  simp only [value_pair, value_fst, value_comp (c' := .snd), value_snd, value_op, Option.bind_some, Option.map_some, fst_pair, snd_pair, Op.run]
  rw [value_parts (by rfl) (by rfl)]
  simp only [value_comp, value_fst, value_snd, value_keep, Option.bind_some, fst_pair, snd_pair]
end MoulinMajority.Counted.Kept.Gen
