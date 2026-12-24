import Sylvanite.Spec.Math.Quantum.PrfPwKey
import Sylvanite.Proof.Math.Quantum.PrfPwExp
import Sylvanite.Proof.Math.Quantum.PrfKeys
import Sylvanite.Proof.Math.Quantum.OmuNum
import Sylvanite.Proof.Math.Quantum.PrfPwPhase
/-!
Lemmas for the witness game on one key: probabilities of `among` experiments, a bound from every bare table, the cases
of `winFam`, and its hash and symbol calls.
-/
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {Q Y β : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q} {u : ℕ} [DecidableEq Q]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem pr_among (mk : Comp Q R β) (F : List β → Fin (u + 1) → Exp R M Y RY) (k g L) :
    (among mk F k).pr g L = Ex (PMF.uniformOfFintype (Fin (u + 1))) fun n =>
      Ex ((iter mk u).run (ro (unif R)) L) fun o => (F (o.1.insertIdx n k) n).pr g o.2 := by
  have : den ask ((among mk F k).with g) = coin (PMF.uniformOfFintype (Fin (u + 1))) >>= fun n =>
      iter mk u >>= fun ks => den ask ((F (ks.insertIdx n k) n).with g) := by
    rw [with_among]
    simp only [← den_liftR_bind]
    rfl
  simp only [Exp.pr, this, coin_bind, out_sample, out_bind, pr_bind_ex]

theorem pr_false (g L) : Exp.pr (pure false : Exp R M Y RY) g L = 0 :=
  pr_eq_zero (by simp [Exp.with, den, Sylvanite.out])

end Sylvanite.Quantum

namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Function Seeding Privacy
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N}
  {d : (C.suite N).ServerKey} {M : Reg (Q₂ C N)} {u : ℕ}

/-- A bound from every bare table is enough. -/
theorem after_ideal_bare {F : Family C N (u + 1) M} {b : ℝ≥0∞}
    (h : ∀ ks n L, Bare L → Ex (UF (C.suite N)) (fun G => (F ks n).pr (coe' G) L) ≤ b) :
    (F.after T d).restrict.IdealLe b := fun k L hL => by
  simp only [TAfter.restrict_eval _ _ _ _ _ (joined_joinTab L.one k.pk k.π k.kid)]
  rw [PMF.bind_comm, pr_bind_ex]
  refine ex_le_of_le _ fun x _ => ?_
  obtain ⟨L₂, hJ, hm⟩ := (into C N).exists_tab (joinTab L.one (kidTab k.pk k.π k.kid x))
  rw [pr_bind_ex]
  have hB : Bare L₂ := List.sum_eq_zero fun _ he => ?_
  · refine le_trans (le_of_eq (ex_congr _ fun G _ => ?_)) (?_ : Ex (UF (C.suite N)) (fun G =>
      Ex (PMF.uniformOfFintype (Fin (u + 1))) fun n =>
        Ex ((iter (mk₂ T) u).run (ro (unif (R₂ C N))) L₂) fun o =>
          (F (o.1.insertIdx n (blank T d k)) n).pr (coe' G) o.2) ≤ b)
    · rw [after_with]
      exact ((into C N).pr_exp _ _ hJ).trans (pr_among ..)
    · rw [Hidden.ex_comm]
      refine ex_le_of_le _ fun n _ => ?_
      rw [Hidden.ex_comm]
      exact ex_le_of_le _ fun o ho =>
        h _ _ _ (Bare.run (by simpa using iter_cost (mk₂_bare T) u) hB o ho)
  · obtain ⟨e, h₁, rfl⟩ := List.mem_map.1 he
    obtain ⟨e', he', m⟩ := hm e h₁
    have : (∃ s, e'.1 = .inr (.inl (.inl (.expA s)))) ∨ (∃ a b, e'.1 = .inr (.inl (.inl (.kid a b)))) ∨
        (∃ q, e'.1 = .inr (.inl (.inr q))) ∨ ∃ q, e'.1 = .inr (.inr q) := by
      simp only [joinTab, kidTab, List.mem_append, List.mem_map, List.mem_filter] at he'
      rcases he' with he' | ⟨a, ⟨ha, -⟩, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl | rfl <;> simp
      · simp only [Logs.one, Log.join, List.mem_append, List.mem_map] at ha
        rcases ha with ⟨a, ha, rfl⟩ | ⟨a, -, rfl⟩
        · rcases hL a ha with ⟨s, e⟩ | ⟨pk, π, e⟩ <;> simp [e]
        · simp
    obtain ⟨q, r⟩ := e
    rcases q with (_ | _ | _ | _ | _ | _) | _ <;> try rfl
    all_goals
      rw [← m] at this
      simp [into] at this

theorem winFam_cases {α} (B : Advs C N u M α) (E ks n) : (Distinct u ks ∧ ks.length = u) ∧
    winFam d B E ks n = witExp (keysOf (sks u d ks)) (symsOf (sks u d ks)) n (B n ks) E ∨
    ¬ (Distinct u ks ∧ ks.length = u) ∧ winFam d B E ks n = pure false :=
  (em _).imp (fun h => ⟨h, if_pos h⟩) fun h => ⟨h, if_neg h⟩

variable {α : Type} {E : α → Prop} {q qE qV : ℕ} {b : ℝ≥0∞}

open Classical in
theorem real_le_total {B : Advs C N u M α} (hd : Decrypts d)
    (h0 : ∀ ks n L, Distinct u ks → ks.length = u → key? ks n.1 = none → Bare L →
      Pr (witLaw (keysOf (sks u d ks)) (symsOf (sks u d ks)) (B n ks) L) (E ·.1) ≤ b) :
    ∑ n, Ex (phase T u) (fun o => if Distinct u o.1 then
        Pr (realLaw (sks u d o.1) (B n o.1) o.2) E else 0) ≤
      Ex (phase T u) (winFam d B E).total + u * b := by
  rw [← ex_sum]
  refine ex_le_add _ fun o ho => ?_
  obtain ⟨h1, h2, h3⟩ := phase_support T o ho
  rw [Family.total, show (u : ℝ≥0∞) * b = ∑ _ : Fin u, b by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  split_ifs with hD
  swap; · exact zero_le
  refine (real_le_wit _ (undec_zero hd h3 _) _ E).trans ?_
  cases hk : key? o.1 n.1 with
  | none => exact le_add_left (h0 _ _ _ hD h1 hk h2)
  | some k =>
    refine le_add_right (le_of_eq ?_)
    have : o.1[n.1]?.bind symsK = some (symK k.1.1.coins.k) := by
      simp only [key?] at hk
      obtain ⟨a, ha, hk⟩ := Option.bind_eq_some_iff.1 hk
      simp only [ha, symsK, hk, Option.bind_some]; rfl
    simp only [this, Option.elim, winFam, hD, h1, and_self]
    erw [witExp_pr]
    rw [Function.update_eq_self_iff.2]
    funext x
    simp only [symsOf, sks, hk, Option.elim]; rfl

variable [Nonempty (Fin (C.suite N).P.m)] {X : (C.suite N).pk.Sim} {Y r cp cv δ φ Ck} {T₀ : ℕ}

/-- The hash and symbol calls of the experiment. -/
abbrev winT (q qE qV : ℕ) : ℕ := q + 2 * qE + 3 * qV
abbrev winN (P : Params) (qE qV : ℕ) : ℕ := (P.nMain + P.nChk) * qE + qV

omit [Nonempty (Fin (C.suite N).P.m)] in
theorem winFam_hash {B : Advs C N u M α} (hB : ∀ n ks, Bounded (B n ks) q qE qV) (ks n) :
    (winFam d B E ks n).Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) (winT q qE qV) := by
  rcases winFam_cases (d := d) B E ks n with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
  exacts [witExp_hash (hB n ks) E, .pure _ _]

omit [Nonempty (Fin (C.suite N).P.m)] in
theorem winFam_sym {B : Advs C N u M α} (hB : ∀ n ks, Bounded (B n ks) q qE qV) (ks n) :
    (winFam d B E ks n).Cost (weight 0 (Sum.elim (fun _ => 0) fun _ => 1)) (winN P qE qV) := by
  rcases winFam_cases (d := d) B E ks n with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
  exacts [witExp_sym (hB n ks) E, .pure _ _]

end Sylvanite.Final.QPrf
