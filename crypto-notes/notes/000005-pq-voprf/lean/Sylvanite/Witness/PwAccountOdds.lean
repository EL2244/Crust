import Sylvanite.Witness.PwAccountRuns
/-! Runs that hold unless a coin repeats a given string. -/
open ENNReal
namespace Sylvanite.Pw.Account.Wit
open Final Final.Model Harden Web Ind Recover
variable {M : Model Bytes H} {α β : Type}

/-- Whatever answers the calls, `Φ` fails with probability `ε` at most. -/
def Mostly {Q R} (ε : ℝ≥0∞) (Φ : α → Prop) (c : Comp Q R α) : Prop :=
  ∀ (σ : Type) (h : ∀ q, σ → PMF (R q × σ)) s, Pr (c.run h s) (¬Φ ·.1) ≤ ε

theorem Mostly.bind {Q R ε ε' Φ} {Ψ : β → Prop} {c : Comp Q R α} {k} (h : Mostly ε Φ c) (hk : ∀ a, Φ a → Mostly ε' Ψ (k a)) :
    Mostly (ε + ε') Ψ (c >>= k) := fun σ g s => by
  classical
  rw [Comp.run_bind, pr_bind_ex]
  refine (ex_le_add _ (g := fun o => @ite _ (¬Φ o.1) (Classical.propDecidable _) 1 0) fun o _ => ?_).trans
    (add_le_add ((pr_eq_ex ..).symm.trans_le (h σ g s)) le_rfl)
  by_cases e : Φ o.1
  · simpa [e] using hk _ e σ g o.2
  · simp only [e, not_false_eq_true, if_true]
    exact ((pr_eq_ex ..).trans_le (ex_le_of_le _ fun _ _ => by split <;> simp)).trans le_self_add

theorem Mostly.of_all {Q R Φ} {c : Comp Q R α} (h : c.All Φ) : Mostly 0 Φ c := fun σ g s => by
  refine (pr_eq_zero fun o ho => not_not.2 ?_).le
  induction h generalizing s with
  | pure a h => cases (PMF.mem_support_pure_iff ..).1 ho; exact h
  | query q k _ ih => obtain ⟨x, -, e⟩ := (PMF.mem_support_bind_iff ..).1 ho; exact ih _ _ e
  | sample p k _ ih => obtain ⟨x, hx, e⟩ := (PMF.mem_support_bind_iff ..).1 ho; exact ih _ hx _ e

variable (f : Bytes → Block) (u : Bytes)

/-- As `Always`, if one chosen coin of 32 bytes is not `u`. -/
inductive Rare (Φ : α → Prop) : Hon ℕ ℕ ℕ α → Prop
  | now {k} : (∀ r : Bytes, r.length = 32 → r ≠ u → Always (P f) Φ (k r)) → Rare Φ (.query (.rand 32) k)
  | skip {k} : (∀ r : Bytes, r.length = 32 → Rare Φ (k r)) → Rare Φ (.query (.rand 32) k)

variable {f u} {Φ : α → Prop} {p : Hon ℕ ℕ ℕ α}

theorem Rare.bind {Ψ : β → Prop} {k} (h : Rare f u Φ p) (hk : ∀ a, Φ a → Always (P f) Ψ (k a)) : Rare f u Ψ (p >>= k) := by
  induction h with
  | now h => exact .now fun r l n => (h r l n).bind hk
  | skip _ ih => exact .skip ih

theorem Rare.calm (h : Rare f u Φ p) : Rare f u (fun o => ∃ a, o = (some a, []) ∧ Φ a) (faulty p []) := by
  induction h with
  | now h => exact .now fun r l n => Wit.calm f (h r l n)
  | skip _ ih => exact .skip ih

theorem Rare.lowered (h : Rare f u Φ p) (c) : Mostly (1 / 2 ^ 256) (Φ ·.1) (p.sim (low (M := M) f) c) := by
  induction h generalizing c with
  | now h =>
    refine (add_zero (1 / 2 ^ 256 : ℝ≥0∞)) ▸ Mostly.bind (Φ := fun o => o.1.length = 32 ∧ o.1 ≠ u) (fun σ g s => ?_)
      fun o x => .of_all (Wit.lowered f (h _ x.1 x.2) _)
    classical
    refine le_trans ?_ (pr_bytes 32 u)
    simp only [low, Comp.run_map, Comp.run_coin, PMF.map_comp, pr_eq_ex]
    rw [ex_map]
    exact ex_mono _ fun r hr => by by_cases e : r = u <;> simp [mem_bytes.1 hr, e]
  | skip _ ih =>
    exact (zero_add (1 / 2 ^ 256 : ℝ≥0∞)) ▸ Mostly.bind (Φ := fun o => o.1.length = 32)
      (.of_all (.map (.coin fun _ h => mem_bytes.1 h))) fun o x => ih _ x _

end Sylvanite.Pw.Account.Wit
