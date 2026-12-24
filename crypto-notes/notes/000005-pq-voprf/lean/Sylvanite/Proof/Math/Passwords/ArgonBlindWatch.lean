import Sylvanite.Proof.Math.Passwords.ArgonDefs
import Sylvanite.Proof.Math.Passwords.HardenStrayLogic
/-! A new value of the second function rarely meets a string that was named before. -/
open ENNReal
namespace Sylvanite
namespace Comp.Along
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α σ τ : Type}

theorem sim_free {Tr : ∀ q, σ → R q → σ → Prop} {Tr' : ∀ q, σ → R' q → σ → Prop} {h : ∀ q, τ → Comp Q' R' (R q × τ)}
    (hh : ∀ q t s, Along Tr' (fun o s' => Tr q s o.1 s') (h q t) s) {Φ : α → σ → Prop} {c : Comp Q R α} {t s}
    (hc : Along Tr Φ c s) : Along Tr' (fun o s' => Φ o.1 s') (c.sim h t) s := by
  induction c generalizing t s with
  | pure a => exact hc
  | query q k ih => exact (hh q t s).bind fun o s' e => ih _ (hc _ _ e)
  | sample p k ih => exact fun b e => ih b (hc b e)

theorem sim_keep {Tr' : ∀ q, σ → R' q → σ → Prop} {h : ∀ q, τ → Comp Q' R' (R q × τ)} (I : τ → σ → Prop)
    (hh : ∀ q t s, I t s → Along Tr' (fun o s' => I o.2 s') (h q t) s) (c : Comp Q R α) {t s} (hs : I t s) :
    Along Tr' (fun o s' => I o.2 s') (c.sim h t) s := by
  induction c generalizing t s with
  | pure a => exact hs
  | query q k ih => exact (hh q t s hs).bind fun o s' e => ih _ e
  | sample p k ih => exact fun b _ => ih b hs

theorem subst_tr {Tr : ∀ q, σ → R q → σ → Prop} {Tr' : ∀ q, σ → R' q → σ → Prop} {g : ∀ q, Comp Q' R' (R q)}
    (hg : ∀ q s, Along Tr' (Tr q s) (g q) s) {Φ : α → σ → Prop} {c : Comp Q R α} {s}
    (hc : Along Tr Φ c s) : Along Tr' Φ (c.subst g) s := by
  induction c generalizing s with
  | pure a => exact hc
  | query q k ih => exact (hg q s).bind fun o s' e => ih _ (hc _ _ e)
  | sample p k ih => exact fun b e => ih b (hc b e)

theorem run_view {Tr : ∀ q, σ → R q → σ → Prop} {Φ : α → σ → Prop} {c : Comp Q R α} (h : ∀ q, τ → PMF (R q × τ))
    (v : τ → σ) (hv : ∀ q t, ∀ o ∈ (h q t).support, Tr q (v t) o.1 (v o.2)) {t} (hc : Along Tr Φ c (v t)) :
    ∀ o ∈ (c.run h t).support, Φ o.1 (v o.2) := by
  induction c generalizing t with
  | pure a => intro o ho; simp at ho; subst ho; exact hc
  | query q k ih =>
    intro o ho
    simp only [run_query, PMF.mem_support_bind_iff] at ho
    obtain ⟨x, hx, ho⟩ := ho
    exact ih _ (hc _ _ (hv _ _ _ hx)) o ho
  | sample p k ih =>
    intro o ho
    simp only [run_sample, PMF.mem_support_bind_iff] at ho
    obtain ⟨x, hx, ho⟩ := ho
    exact ih _ (hc _ hx) o ho
end Comp.Along

namespace Pw.Raid.Argon.Watching
open Harden Final Final.Uc Final.Model Sylvanite.Comp Privacy
variable [Channel]
variable {O : Type} [Fintype O] [Nonempty O] (ob : O → Bytes)

/-- The strings named so far, the values read, and whether a new value met a named string. -/
structure Watch (O : Type) where
  V : List Bytes
  F : Triple → Option O
  hit : Prop

def Watch.name (w : Watch O) (a : Arg) : Watch O := { w with V := a.2.2 :: w.V }
/-- A read of the second function. -/
def TrF (t : Triple) (w : Watch O) (y : O) (w' : Watch O) : Prop :=
  (w.F t = some y ∧ w' = w) ∨
    (w.F t = none ∧ w' = ⟨ob y :: w.V, Function.update w.F t (some y), w.hit ∨ ob y ∈ w.V⟩)

variable {Q P β : Type} {R : Q → Type} {M : Model Q R} {RP : P → Type}

def TrC : ∀ q : (M.E ⊕ Q) ⊕ (Arg ⊕ (Triple ⊕ P)), Watch O → SumR (SumR M.RE R) (CR O RP) q → Watch O → Prop
  | .inr (.inl a), w, _, w' => w' = w.name a
  | .inr (.inr (.inl t)), w, y, w' => TrF ob t w y w'
  | _, w, _, w' => w' = w

def wC : (M.E ⊕ Q) ⊕ (Arg ⊕ (Triple ⊕ P)) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) fun _ => 0))

variable [DecidableEq P] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]

abbrev WS (O : Type) (RP : P → Type) := (List Bytes × Prop) × Log (Arg ⊕ (Triple ⊕ P)) (CR O RP)
def upd : ∀ g : Arg ⊕ (Triple ⊕ P), CR O RP g → WS O RP → List Bytes × Prop
  | .inl a, _, s => (a.2.2 :: s.1.1, s.1.2)
  | .inr (.inl t), y, s => if (s.2.get (.inr (.inl t))).isSome then s.1 else (ob y :: s.1.1, s.1.2 ∨ ob y ∈ s.1.1)
  | _, _, s => s.1
noncomputable def watching (g : Arg ⊕ (Triple ⊕ P)) (s : WS O RP) : PMF (CR O RP g × WS O RP) :=
  (ro (unif (CR O RP)) g s.2).map fun o => (o.1, upd ob g o.1 s, o.2)
def view (s : M.σ × WS O RP) : Watch O := ⟨s.2.1.1, fun t => s.2.2.get (.inr (.inl t)), s.2.1.2⟩

theorem watching_tr (q) (s : M.σ × WS O RP) : ∀ o ∈ (prodH M.step (watching ob) q s).support,
    TrC ob q (view s) o.1 (view o.2) := by
  intro o ho
  rcases q with q | g
  · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    rfl
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  have other : ∀ t, (.inr (.inl t) : Arg ⊕ (Triple ⊕ P)) ≠ g → z.2.get (.inr (.inl t)) = s.2.2.get (.inr (.inl t)) :=
    fun t ne => by
      rcases mem_support_ro _ hz with ⟨-, e⟩ | ⟨-, -, e⟩ <;> rw [e]
      exact Log.get_cons_ne ne ..
  rcases g with a | t | p
  · simp only [TrC, view, upd, Watch.name, Watch.mk.injEq, true_and, and_true]
    exact funext fun t => other t nofun
  · rcases mem_support_ro _ hz with ⟨h, e⟩ | ⟨h, -, e⟩
    · exact .inl ⟨h, by simp [view, upd, h, e]⟩
    · refine .inr ⟨h, ?_⟩
      simp only [view, upd, h, Option.isSome_none, Bool.false_eq_true, if_false, Watch.mk.injEq, true_and, and_true]
      funext t'
      by_cases c : t' = t
      · subst c; rw [e]; simp
      · rw [Function.update_of_ne c]; exact other t' (by simpa using c)
  · simp only [TrC, view, upd, Watch.mk.injEq, true_and, and_true]
    exact funext fun t => other t nofun

theorem hit_le {lam : ℝ≥0∞} (reg : ∀ k, Pr (PMF.uniformOfFintype O) (ob · = k) ≤ lam)
    {d : M.Adv (Arg ⊕ (Triple ⊕ P)) (CR O RP) β} {n : ℕ} (hd : SCost wC d n) {E : β → Prop}
    (h : Along (TrC ob) (fun a w => E a → w.hit) d ⟨[], fun _ => none, False⟩) :
    Pr (runP M d) E ≤ n * (n * lam) := by
  rw [runP_eq_runH, runH, Pr_map, pr_bind_ex]
  refine ex_le_of_le _ fun m _ => ?_
  have e := run_map_state' (h := prodH M.step (watching ob)) (h' := prodH M.step (ro (unif (CR O RP))))
    (fun s : M.σ × WS O RP => (s.1, s.2.2)) (by
      rintro (q | g) s <;> simp [prodH, watching, PMF.map_comp, Function.comp_def]) d (m, ([], False), [])
  rw [← e, Pr_map, Pr_map]
  refine (Pr_mono _ fun o ho a => Along.run_view (prodH M.step (watching ob)) view (watching_tr ob)
    (t := (m, ([], False), [])) h o ho a).trans ?_
  rw [← Comp.run_prune]
  refine run_hazard (w := wC) (v := wC) (fun k (s : M.σ × WS O RP) => s.2.1.1.length + k ≤ n) (fun s => s.2.1.2)
    ?_ ?_ hd.prune hd.prune _ (by simp) (by simp)
  · rintro (q | g) k s hs - o ho <;> obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    · exact .inr (by simpa [wC] using hs)
    · obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
      refine .inr ?_
      rcases g with a | t | p <;> simp only [upd, wC, Sum.elim_inl, Sum.elim_inr] at hs ⊢
      · simp; omega
      · split_ifs
        · omega
        · simp; omega
      · omega
  · rintro (q | a | t | p) k s hs hb <;> simp only [prodH, watching, Pr_map, upd]
    · exact (pr_eq_zero fun _ _ => hb).trans_le zero_le
    · exact (pr_eq_zero fun _ _ => hb).trans_le zero_le
    · cases g : s.2.2.get (.inr (.inl t)) with
      | some y => exact (pr_eq_zero fun _ _ => by simpa using hb).trans_le zero_le
      | none =>
        rw [ro_of_none _ g, Pr_map]
        simp only [Option.isSome_none, Bool.false_eq_true, if_false, hb, false_or, wC, Sum.elim_inl, Sum.elim_inr,
          Nat.cast_one, one_mul] at hs ⊢
        have : ∀ l : List Bytes, Pr (PMF.uniformOfFintype O) (ob · ∈ l) ≤ l.length * lam := fun l => by
          induction l with
          | nil => exact (pr_eq_zero (by simp)).trans_le zero_le
          | cons a l ih =>
            simp only [List.mem_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
            exact (Pr_or ..).trans ((add_le_add (reg a) ih).trans_eq (add_comm ..))
        exact (this _).trans (by gcongr; omega)
    · exact (pr_eq_zero fun _ _ => hb).trans_le zero_le

end Pw.Raid.Argon.Watching
end Sylvanite
