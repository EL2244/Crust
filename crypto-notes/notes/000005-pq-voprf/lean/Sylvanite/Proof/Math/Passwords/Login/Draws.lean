import Sylvanite.Proof.Math.Passwords.Login.PlayInv
import Sylvanite.Proof.Math.Passwords.BridgeCostBase
import Sylvanite.Proof.Math.Passwords.Rom
import Sylvanite.Spec.Passwords.World
/-! In a run against the random oracle, collisions of digests are rare. -/
open ENNReal
namespace Sylvanite.Pw.Draws
open Final Recover Sylvanite.Comp Privacy
variable {α : Type}

abbrev DQ := Bytes ⊕ ℕ
abbrev DR : DQ → Type := SumR H fun _ => Bytes
/-- The oracle's table. -/
abbrev Z := Log Bytes H

noncomputable def g : ∀ q : DQ, Z → PMF (DR q × Z)
  | .inl s, z => match z.get s with
    | some r => PMF.pure (r, z)
    | none => (unif H s).map fun r => (r, ⟨s, r⟩ :: z)
  | .inr n, z => (bytes n).map fun r => (r, z)

noncomputable def down : ∀ q : DQ, Comp Bytes H (DR q)
  | .inl s => Comp.ask (R := H) s
  | .inr n => Comp.coin (bytes n)

theorem out_down (c : Comp DQ DR α) (z : Z) : out (unif H) (c.subst down) z = (c.run g z).map Prod.fst := by
  induction c generalizing z with
  | pure a => simp [out, PMF.pure_map]
  | sample p k ih => simp only [out] at ih ⊢; simp [PMF.map_bind, ih]
  | query q k ih =>
    simp only [out] at ih ⊢
    rcases q with s | n
    · cases e : z.get s with
      | some r => simp [down, g, e, ro_of_some _ e, ih]
      | none =>
        simp only [subst_query, down, run_bind, run_ask, g, e, ro_of_none _ e, run_query, PMF.bind_map, PMF.map_bind, Function.comp_def]
        exact congrArg _ (funext fun r => ih r (⟨s, r⟩ :: z))
    · simp only [subst_query, down, run_bind, run_coin, g, run_query, PMF.bind_map, PMF.map_bind, Function.comp_def]
      exact congrArg _ (funext fun r => ih r z)

def fit : ∀ q : DQ, DR q → Prop
  | .inl _, _ => True
  | .inr n, r => r.length = n
def w₁ : DQ → ℕ := Sum.elim (fun _ => 1) fun _ => 0

def Clash (L : Log Bytes H) : Prop := ∃ e ∈ L, ∃ e' ∈ L, e.1 ≠ e'.1 ∧ first num(digestBytes) e.2 = first num(digestBytes) e'.2

open Classical in
noncomputable def one (p : Prop) : ℝ≥0∞ := if p then 1 else 0

noncomputable def clash (L : Log Bytes H) (t : ℕ) : ℝ≥0∞ := one (Clash L) + t * (L.length + t) * (1 / 2 ^ num(digestBits))

theorem clash_step (L : Log Bytes H) (s t) : Ex (unif H s) (fun r => clash (⟨s, r⟩ :: L) t) ≤ clash L (t + 1) := by
  have : Ex (unif H s) (fun r => one (Clash (⟨s, r⟩ :: L))) ≤ one (Clash L) + L.length * (1 / 2 ^ num(digestBits)) := by
    by_cases h : Clash L
    · exact (ex_le_of_le _ fun _ _ => by simp only [one, h, if_true]; split_ifs <;> simp).trans le_self_add
    · have k := pr_list (lam := 1 / 2 ^ num(digestBits)) (PMF.uniformOfFintype Block)
        (fun (e : Σ q, H q) (r : Block) => first num(digestBytes) r = first num(digestBytes) e.2) L fun e _ => pr_first48 (first num(digestBytes) e.2)
      refine le_trans ?_ (k.trans le_add_self)
      rw [pr_eq_ex]
      refine ex_mono _ fun r _ => ?_
      unfold one
      split_ifs with h1 h2
      any_goals simp
      obtain ⟨e, he, e', he', hn, hr⟩ := h1
      rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
      exacts [hn rfl, h2 ⟨_, he', hr⟩, h2 ⟨_, he, hr.symm⟩, h ⟨_, he, _, he', hn, hr⟩]
  simp only [clash, ex_add, ex_const, List.length_cons]
  refine (add_le_add_left this _).trans ?_
  rw [add_assoc, ← add_mul]
  gcongr
  push_cast
  rw [show ((t : ℝ≥0∞) + 1) * (L.length + (t + 1)) = L.length + t * (L.length + 1 + t) + (t + 1) by ring]
  exact le_self_add

theorem clash_mono (z) {t t'} (ht : t ≤ t') : clash z t ≤ clash z t' := by unfold clash; gcongr

theorem run_clash {c : Comp DQ DR α} {t P} (h : SP w₁ fit P c t) (z : Z) :
    Ex (c.run g z) (fun o => clash o.2 0) ≤ clash z t := by
  induction c generalizing t z with
  | pure a => rw [run_pure, ex_pure]; exact clash_mono _ (Nat.zero_le _)
  | sample p k ih => rw [run_sample, ex_bind]; exact ex_le_of_le _ fun b hb => ih b (h b hb) z
  | query q k ih =>
    rw [run_query, ex_bind]
    rcases q with s | n
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h.1
      refine (ex_mono _ fun o _ => ih o.1 (h.2 _ trivial) o.2).trans ?_
      simp only [w₁, Sum.elim_inl, Nat.add_sub_cancel, g]
      split
      · rw [ex_pure]; exact clash_mono _ (Nat.le_succ _)
      · simp only [ex_map]; exact clash_step ..
    · simp only [g, ex_map]
      exact ex_le_of_le _ fun b hb => ih b (h.2 _ (mem_bytes.1 hb)) _

theorem pr_bad {c : Comp DQ DR α} {t P} (h : SP w₁ fit P c t) :
    Pr (c.run g []) (fun o => Clash o.2) ≤ t ^ 2 / 2 ^ num(digestBits) := by
  rw [pr_eq_ex]
  refine (ex_mono _ fun o _ => ?_).trans ((run_clash h _).trans_eq ?_)
  · split_ifs with h
    exacts [by simp [clash, one, h], zero_le]
  · simp only [clash, one, Clash]
    simp [div_eq_mul_inv, sq, mul_comm]

/-- The answer to a hash query is recorded in `z`; a random string has the length asked. -/
def Kept (z : Z) : ∀ q : DQ, DR q → Prop
  | .inl s, r => z.get s = some r
  | .inr n, r => r.length = n

theorem g_step {q z o} (ho : o ∈ (g q z).support) : Kept o.2 q o.1 ∧ z.Le o.2 := by
  rcases q with s | n
  · simp only [g] at ho
    split at ho
    · rename_i r e
      cases (PMF.mem_support_pure_iff ..).1 ho
      exact ⟨e, fun _ _ h => h⟩
    · rename_i e
      obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
      exact ⟨Log.get_cons_self .., Log.Le.cons e r⟩
  · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    exact ⟨mem_bytes.1 hr, fun _ _ h => h⟩

theorem run_le (c : Comp DQ DR α) {z o} (ho : o ∈ (c.run g z).support) : z.Le o.2 := by
  induction c generalizing z with
  | pure a => cases (PMF.mem_support_pure_iff ..).1 ho; exact fun _ _ h => h
  | sample p k ih => obtain ⟨b, -, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho; exact ih b ho
  | query q k ih =>
    obtain ⟨x, hx, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    exact fun _ _ h => ih _ ho _ _ ((g_step hx).2 _ _ h)

/-- Every answer of the run is recorded in its last state. -/
theorem run_kept {c : Comp DQ DR α} {z o Φ} (ho : o ∈ (c.run g z).support) (h : Always (Kept o.2) Φ c) : Φ o.1 := by
  induction h generalizing z with
  | pure a h => cases (PMF.mem_support_pure_iff ..).1 ho; exact h
  | sample p k _ ih => obtain ⟨b, hb, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho; exact ih b hb ho
  | query q k _ ih =>
    obtain ⟨x, hx, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    refine ih _ ?_ ho
    rcases q with s | n
    exacts [run_le _ ho _ _ (g_step hx).1, (g_step hx).1]
end Sylvanite.Pw.Draws
