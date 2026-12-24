import Sylvanite.Spec.Math.Passwords.BridgeCostBase
import Sylvanite.Proof.Math.Passwords.Bridge
import Sylvanite.Proof.Math.Uc.Defs
/-!
Costs on the paths that can happen. `Comp.Cost` also counts coins of probability zero; `prune` removes them.
-/
open ENNReal
namespace Sylvanite
namespace Comp
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β σ : Type}

abbrev SCost (w : Q → ℕ) (c : Comp Q R α) (n : ℕ) : Prop := SP w (fun _ _ => True) (fun _ => True) c n

namespace SP
variable {w : Q → ℕ} {fit : ∀ q, R q → Prop} {P P' : α → Prop} {c : Comp Q R α} {n m : ℕ}

theorem mono (h : SP w fit P c n) (hP : ∀ a, P a → P' a) (le : n ≤ m := by omega) : SP w fit P' c m := by
  induction c generalizing n m with
  | pure a => exact hP a h
  | query q k ih => exact ⟨h.1.trans le, fun r e => ih r (h.2 r e) (by omega)⟩
  | sample p k ih => exact fun b e => ih b (h b e) le

theorem bind {T : β → Prop} {f : α → Comp Q R β} (h : SP w fit P c m) (hf : ∀ a, P a → SP w fit T (f a) (n - m))
    (le : m ≤ n := by omega) : SP w fit T (c >>= f) n := by
  induction c generalizing n m with
  | pure a => exact (hf a h).mono (fun _ => id) (by omega)
  | query q k ih =>
    have := h.1
    exact ⟨h.1.trans le, fun r e => ih r (h.2 r e) (fun a p => (hf a p).mono (fun _ => id) (by omega)) (by omega)⟩
  | sample p k ih => exact fun b e => ih b (h b e) hf le

theorem map {T : β → Prop} {f : α → β} (h : SP w fit P c m) (hf : ∀ a, P a → T (f a)) (le : m ≤ n := by omega) :
    SP w fit T (f <$> c) n := h.bind hf le
theorem pure' {a : α} (h : P a) : SP w fit P (Pure.pure a) n := h
theorem ask (q : Q) : SP w fit (fit q) (ask q) (w q) := ⟨le_rfl, fun _ e => e⟩
theorem coin (p : PMF α) : SP w fit (· ∈ p.support) (coin p : Comp Q R α) 0 := fun _ e => e
theorem ite {p : Prop} [Decidable p] {a b : Comp Q R α} (h : p → SP w fit P a n) (h' : ¬ p → SP w fit P b n) :
    SP w fit P (if p then a else b) n := by split_ifs with e; exacts [h e, h' e]
theorem of_cost (h : Cost w c n) : SP w fit (fun _ => True) c n := by
  induction h with
  | pure => trivial
  | query q k n _ ih => exact ⟨by omega, fun r _ => by simpa using ih r⟩
  | sample p k n _ ih => exact fun b _ => ih b
theorem and (h : SP w fit P c n) {v : Q → ℕ} (h' : SP v fit P' c m) : SP w fit (fun a => P a ∧ P' a) c n := by
  induction c generalizing n m with
  | pure a => exact ⟨h, h'⟩
  | query q k ih => exact ⟨h.1, fun r e => ih r (h.2 r e) (h'.2 r e)⟩
  | sample p k ih => exact fun b e => ih b (h b e) (h' b e)
theorem of_bis (h : Bis (fun a b => a = b ∧ P a) c c) : SP (fun _ => 0) fit P c 0 := by
  suffices ∀ {c c' : Comp Q R α}, Bis (fun a b => a = b ∧ P a) c c' → SP (fun _ => 0) fit P c 0 from this h
  intro c c' h
  induction h with
  | pure h => exact h.2
  | query q _ ih => exact ⟨le_rfl, fun r _ => ih r⟩
  | sample p _ ih => exact fun b _ => ih b
theorem mono_weight {v : Q → ℕ} (hv : ∀ q, v q ≤ w q) (h : SP w fit P c n) : SP v fit P c n := by
  induction c generalizing n with
  | pure a => exact h
  | query q k ih => exact ⟨(hv q).trans h.1, fun r e => (ih r (h.2 r e)).mono (fun _ => id) (by have := hv q; omega)⟩
  | sample p k ih => exact fun b e => ih b (h b e)
theorem mapM {ι} {f : ι → Comp Q R α} (l : List ι) (h : ∀ i ∈ l, SP w fit P (f i) m) :
    SP w fit (fun o => o.length = l.length ∧ ∀ x ∈ o, P x) (l.mapM f) (m * l.length) := by
  induction l with
  | nil => exact pure' (by simp)
  | cons i l ih =>
    rw [List.mapM_cons, List.length_cons, Nat.mul_succ]
    exact (h i (.head _)).bind fun a pa => (ih fun j e => h j (.tail _ e)).bind fun o po =>
      pure' ⟨by simp [po.1], by simpa [pa] using po.2⟩

variable {w' : Q' → ℕ} {fit' : ∀ q, R' q → Prop} {h : ∀ q, σ → Comp Q' R' (R q × σ)}

theorem sim (J : σ → Prop) (hh : ∀ q s, J s → SP w' fit' (fun o => fit q o.1 ∧ J o.2) (h q s) (w q))
    (hc : SP w fit P c n) {s} (hs : J s) : SP w' fit' (fun o => P o.1 ∧ J o.2) (c.sim h s) n := by
  induction c generalizing n s with
  | pure a => exact ⟨hc, hs⟩
  | query q k ih => exact (hh q s hs).bind (fun o e => ih _ (hc.2 _ e.1) e.2) hc.1
  | sample p k ih => exact fun b e => ih b (hc b e) hs

/-- The invariant may depend on what is left of a second budget. -/
theorem sim_idx {u : Q → ℕ} (I : ℕ → σ → Prop) (hh : ∀ q m s, I (u q + m) s → SP w' fit' (fun o => I m o.2) (h q s) (w q))
    (hc : Cost w c n) (hu : Cost u c m) {s} (hs : I m s) : SP w' fit' (fun o => ∃ m, I m o.2) (c.sim h s) n := by
  induction hc generalizing m s with
  | pure a => exact ⟨m, hs⟩
  | query q k n _ ih =>
    have := hu.of_query
    exact (hh q (m - u q) s (by rwa [Nat.add_sub_cancel' this.1])).bind fun o e => by simpa using ih _ (this.2 _) e
  | sample p k n _ ih => exact fun b _ => ih b (hu.of_sample b) hs

theorem subst {g : ∀ q, Comp Q' R' (R q)} (hg : ∀ q, SP w' fit' (fit q) (g q) (w q)) (hc : SP w fit P c n) :
    SP w' fit' P (c.subst g) n := by
  induction c generalizing n with
  | pure a => exact hc
  | query q k ih => exact (hg q).bind (fun o e => ih _ (hc.2 _ e)) hc.1
  | sample p k ih => exact fun b e => ih b (hc b e)
end SP

theorem SP.prune {w : Q → ℕ} {P} {c : Comp Q R α} {n} (h : SP w (fun _ _ => True) P c n) : Cost w c.prune n := by
  induction c generalizing n with
  | pure a => exact .pure ..
  | query q k ih => exact Cost.query' (fun r => ih r (h.2 r trivial)) (by have := h.1; omega)
  | sample p k ih => exact .sample _ _ _ fun b => ih _ (h _ (inSupport p b).2)

@[simp] theorem run_prune (h : ∀ q, σ → PMF (R q × σ)) (c : Comp Q R α) (s : σ) : c.prune.run h s = c.run h s := by
  induction c generalizing s with
  | pure a => rfl
  | query q k ih => simp only [prune, run_query, ih]
  | sample p k ih =>
    simp only [prune, run_sample, ih]
    exact bind_congr_support _ fun b e => by simp [inSupport, e]

theorem run_sim_prune {τ} (h : ∀ q, σ → Comp Q' R' (R q × σ)) (g : ∀ q, τ → PMF (R' q × τ)) (c : Comp Q R α) (s t) :
    (c.prune.sim h s).run g t = (c.sim h s).run g t := by rw [run_sim, run_sim, run_prune]

theorem run_subst_prune {τ} (h : ∀ q, Comp Q' R' (R q)) (g : ∀ q, τ → PMF (R' q × τ)) (c : Comp Q R α) (t) :
    (c.prune.subst h).run g t = (c.subst h).run g t := by rw [run_subst, run_subst, run_prune]
end Comp

namespace Final
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {M : Model Q R} {α σ : Type}
theorem Model.run_sim_prune (h : ∀ q, σ → M.Prog (R' q × σ)) (c : Comp Q' R' α) (s) :
    M.run (c.prune.sim h s) = M.run (c.sim h s) := by simp only [Model.run, Comp.run_sim_prune]
theorem Uc.ucAdv_prune {O Leak free} (S : Scheme Q R Leak) {W : Uc.World Q R O} (X : Uc.Simulator M W Leak) (v lim)
    (Z : Uc.Env M free Leak Bool) : Uc.ucAdv S X v lim Z.prune = Uc.ucAdv S X v lim Z := by
  simp only [Uc.ucAdv, Uc.real, Uc.ideal, Model.run_map', Model.serve, Model.run_sim_prune]
end Final
end Sylvanite
