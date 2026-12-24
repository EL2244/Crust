import Cost.Proof.ShapeSet
import MoulinMajority.Counted.Proof.Programs.ByteRep
import MoulinMajority.Counted.Proof.Programs.LawSplit
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 2100
namespace MoulinMajority.Counted.Programs.Code
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
variable {Q Z β : Type} {R : Q → Type} {V : Z → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {v : Val} {r : Cost.Rep β} {c : Code} {n b N : ℕ}

theorem code_bytes {k x : ℕ} (h : x < 2 ^ (8 * k)) :
    code (fun i : Fin k => Fin.ofNat 256 (x / 256 ^ i.val)) = num (x + 1 * 2 ^ (8 * k)) := by
  rw [show (fun i : Fin k => Fin.ofNat 256 (x / 256 ^ i.val)) = bytesOf k x from funext fun i => Fin.ext (by simp [pow8])]
  change num (Cost.pack _) = _
  rw [pack_eq, body_bytesOf h, List.length_ofFn, one_mul]
abbrev topped (m : ℕ) (c : Code) : Code := .comp (ap .add .id (ap .shl (.num 1) (.num m))) (.comp (.keep 1) c)
theorem keep_top [F : Flips E] {e : Z → ℕ × Val} {d : (z : Z) → Val → V z} {z : Z} {key : Val} {m j s π : ℕ} {r : Cost.Rep (V z)}
    (hc : run E c v = pure (pair key (num m), j)) (he : e z = (1, pair key (num m))) (hs : key.size ≤ s) (hm : m ≤ 2048)
    (ht : E.toll (.inr (e z)) ≤ π) (hr : ∀ x < 2 ^ m, r (d z (num x)) (num (x + 1 * 2 ^ m))) :
    Cost.Ex E δ (ownPort E e d) v (call z) r (topped m c) (j + 2 * s + π + 4 * m + 100) := by
  refine ⟨?_⟩
  simp only [run, hc]
  refine .ask (u := .inr (1, pair key (num m))) (congrArg Sum.inr he.symm) fun a u ⟨ha, hu⟩ => ?_
  rw [he, (F.bits _).1] at hu
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
  have lt : x.val < 2 ^ m := x.isLt
  have := Nat.size_le.2 lt
  have : m.size ≤ 12 := Nat.size_le.2 (by omega)
  refine .ret ⟨ha ▸ hr x lt, ?_⟩
  simp only [ownPort, Op.run, Val.fst, Val.snd, Val.nat, Val.size, (F.bits _).2, one_mul, Nat.size_pow, Nat.size_one]; omega

theorem again_fits : ∀ (k i : ℕ) (f : Fin k → Prog Q R β) (s : Val), i + k ≤ N →
    (∀ j : Fin k, Cost.Ex E δ J (pair v (num (i + j))) (f j) (fits b r) c n) →
    Sim δ J (fun g (y : Val × ℕ) e => (∀ j : Fin k, r (g j) (y.1.snd.get (num (i + j)).path)) ∧
      (∀ j < i, y.1.snd.get (num j).path = s.get (num j).path) ∧ y.2 + e ≤ k * (n + 4 * N.size + 28) + 1 ∧
      y.1.snd.size ≤ s.size + k * (b + 4 * N.size + 4))
      (each k f) (Cost.again (run E (Cost.round (eachBody c))) k (pair (pair v (num i)) s))
  | 0, i, f, s, _, _ => .ret ⟨fun j => j.elim0, fun _ _ => rfl, by simp, by simp [Val.snd]⟩
  | k + 1, i, f, s, hk, h => by
    rw [Cost.again, run_eachBody]
    refine Sim.bind ((h 0).out.right' _) ?_
    rintro a _ g ⟨y, ⟨h1, h2⟩, rfl⟩
    change Sim _ _ _ _ (Prog.bind (if num 1 = num 0 then _ else _) _)
    rw [if_neg (by simp)]
    refine ((again_fits k (i + 1) (fun j => f j.succ) (s.put (num i).path y.1) (by omega) fun j => by
      rw [Nat.add_right_comm]; exact h j.succ).maps _ _).mono ?_
    rintro _ _ g' ⟨a', z, ⟨h3, h4, h5, h6⟩, rfl, rfl⟩
    have := Nat.size_le_size (show i ≤ N by omega); have := Nat.size_le_size (show k + 1 ≤ N by omega)
    have := size_put y.1 (num i).path s; have := length_path (num i); have := h1.2
    refine ⟨fun j => ?_, fun j hj => ?_, by simp only [Nat.succ_mul] at *; omega, by simp only [Nat.succ_mul, Val.size] at *; omega⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · change r a (z.1.snd.get (num i).path); rw [h4 i (by omega), get_put, if_pos rfl]; exact h1.1
      · have := h3 j; rwa [Nat.add_right_comm] at this
    · change z.1.snd.get _ = _; rw [h4 j (by omega), get_put, if_neg (by simp; omega)]
theorem each_fits {k : ℕ} {f : Fin k → Prog Q R β} (h : ∀ j : Fin k, Cost.Ex E δ J (pair v (num j)) (f j) (fits b r) c n) :
    Cost.Ex E δ J v (each k f) (fits (1 + k * (b + 4 * k.size + 4)) (table r)) (times (.num k) (.num 0) (eachBody c))
           (k * (n + 4 * k.size + 28) + k.size + 13) := by
  refine ⟨?_⟩
  simp only [run]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Cost.again (run E (Cost.round (eachBody c))) k (pair (pair v (num 0)) (num 0))) _) _)
  refine ((again_fits (r := r) (N := k) (n := n) (b := b) k 0 f (num 0) (by omega) fun j => ?_).right' _).right _ ?_
  · rw [Nat.zero_add]; exact h j
  · rintro g _ e ⟨y, ⟨h1, -, h2, h3⟩, rfl⟩
    exact ⟨⟨fun j => by have := h1 j; rwa [Nat.zero_add] at this, h3⟩, by simp only [Nat.size_zero]; omega⟩

def stem (tag : ℕ) (a w y : Val) : Val := pair (num tag) (pair a (pair w y))
end MoulinMajority.Counted.Programs.Code
