import Common.Tools.GaussTheta
import MoulinUnaided.Proof.Box.NatTakes
import MoulinUnaided.Proof.Names.Loose
import MoulinUnaided.Statement.OnEngine
open _root_.Common Moulin.Engine Moulin.Proof Moulin.Sampler
noncomputable section
namespace MoulinUnaided.Join
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Layout
open scoped ENNReal
open Moulin.Engine (Low prior)
variable {G : Box.Setup} {β γ : Type} (a : Account (eng G)) (u : Secrets)

def looseOf (u : Secrets) : WideInputs G := (named a u 0 0 ⟨0, 0⟩).loose
theorem mean_prior (F : Secrets → ℝ≥0∞) : avg prior F = avg (unif ModP) fun ω => avg (each 1301 fun _ => gauss sW) fun w =>
    avg (unif (Fin 127 → Low → Fq)) fun v => F (ω.1, ω.2, v, w) := by
  simp only [prior, mean_bind', mean_pure']
  rw [mean_unif_prod]
  refine congrArg _ (funext fun x => (mean_unif_prod _).trans (congrArg _ (funext fun y => mean_comm _ _ _)))
theorem mem_prior (u : Secrets) : u ∈ prior.support := by
  have hg (z : ℤ) : z ∈ (gauss sW).support := by
    have h1 : ((weights 13 0).map fun k : ℕ => (k : ℝ) ^ 2).sum = (((weights 13 0).map (· ^ 2)).sum : ℕ) := by
      simp [Nat.cast_list_sum, List.map_map, Function.comp_def]
    have hs : sW ≠ 0 := by
      unfold sW spread
      rw [h1]
      exact mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (by decide)))
    rw [PMF.mem_support_iff, Gauss.gauss_apply hs, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact div_pos (Gauss.rho_pos _ _) (Gauss.theta_pos' hs _)
  refine (PMF.mem_support_bind_iff ..).2 ⟨u.1, mem_support_unif _, (PMF.mem_support_bind_iff ..).2
    ⟨(u.2.1, u.2.2.1), mem_support_unif _, (PMF.mem_support_bind_iff ..).2 ⟨u.2.2.2, ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
  rw [PMF.mem_support_iff, each_at]
  exact prod_ne_zero_iff.2 fun i _ => hg _
theorem looseOf_put (ω : ModP) (v w) : looseOf a (ω.1, ω.2, v, w) =
    ⟨update (looseOf a u).wide a.h (upMv w), update (looseOf a u).high a.h fun e => upMv (v e)⟩ := by
  refine congrArg₂ WideInputs.mk (funext fun j => ?_) (funext fun j => ?_) <;> by_cases hj : j = a.h
  · subst hj; rw [update_self, Account.loose, if_pos rfl]
  · rw [update_of_ne hj, Account.loose, if_neg (by simpa using hj)]
    show _ = upMv (a.loose u (some j)).2.2
    rw [Account.loose, if_neg (by simpa using hj)]
  · subst hj; rw [update_self, Account.loose, if_pos rfl]
  · rw [update_of_ne hj, Account.loose, if_neg (by simpa using hj)]
    show _ = fun e => upMv ((a.loose u (some j)).2.1 e)
    rw [Account.loose, if_neg (by simpa using hj)]
theorem sum_high {V : Type} [AddCommMonoid V] {t : ℕ} (ht : t ≤ 128) (f : ℕ → V) :
    ∑ e : Fin 127 with e.val + 1 < t, f e = ∑ e ∈ range (t - 1), f e := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun e => if e + 1 < t then f e else 0), ← sum_filter]
  exact sum_congr (Finset.ext fun e => by simp only [mem_filter, mem_range]; omega) fun _ _ => rfl
variable {a}
theorem at_eq (hG : G.Ok) {ρ} (hρ : a.t.to = some ρ) (u : Secrets) (j i : Box.Party G) :
    (looseOf a u).at (G.t ρ) j (some i) = upMv (a.dealt u (some j) (some i)).2 := by
  have e (l : Low) : ∑ e : Fin 127 with e.val + 1 < G.t ρ, Box.node Fq (some i) ^ (e.val + 1) * (a.loose u (some j)).2.1 e l =
      ∑ e ∈ range (G.t ρ - 1), Box.node Fq (some i) ^ (e + 1) * Moulin.Engine.nth (a.loose u (some j)).2.1 e l := by
    rw [← sum_high (hG.small ρ)]
    exact sum_congr rfl fun e _ => by rw [Moulin.Engine.nth, dif_pos e.2]
  rw [Account.dealt, hρ]
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
  · refine Eq.trans ?_ (congrArg (_ + ·) (e _))
    simp only [WideInputs.«at», Prod.fst_add, Pi.add_apply, Prod.fst_sum, Finset.sum_apply]
    rfl
  · refine Eq.trans ?_ (congrArg (_ + ·) (e _))
    simp only [WideInputs.«at», Prod.snd_add, Pi.add_apply, Prod.snd_sum, Finset.sum_apply]
    rfl
def upHom : (Low → Fq) →+ Mv Fq := .mk' upMv fun _ _ => rfl
theorem heldQ_eq (hG : G.Ok) {ρ} (hρ : a.t.to = some ρ) (hub : a.lo none = 0) (u u' : Secrets) (rid x) (i : Box.Party G) :
    (named a u ρ rid x).heldQ a.t.old (looseOf a u') i = upMv (a.holds u' i).2 := by
  have h0 : (a.dealt u' none (some i)).2 = 0 := by
    rw [Account.dealt, hρ]
    funext l
    simp only [Option.elim_some, Account.loose, reduceCtorEq, if_false, hub, Moulin.Engine.nth]
    simp
  rw [Account.holds, sum_insert (by simp), sum_image fun _ _ _ _ h => Option.some.inj h, Prod.snd_add, Prod.snd_add, h0, zero_add,
    Prod.snd_sum]
  refine Eq.trans ?_ ((map_add upHom _ _).trans (congrArg (· + _) (map_sum upHom _ _))).symm
  exact congrArg (· + _) (sum_congr rfl fun j _ => at_eq hG hρ u' j i)
theorem name_eq {u u' : Secrets} (h : u.1 = u'.1) : a.name u = a.name u' := funext fun f => by rw [Account.name, Account.name, h]
theorem dealt_fst {u u' : Secrets} (h : u.1 = u'.1) (h' : u.2.1 = u'.2.1) (o i) : (a.dealt u o i).1 = (a.dealt u' o i).1 := by
  have e : (a.loose u o).1 = (a.loose u' o).1 := by unfold Account.loose; split_ifs; exacts [h', rfl]
  unfold Account.dealt
  cases a.t.to with
  | none => simp only [Option.elim_none]
  | some ρ => simp only [Option.elim_some, name_eq h, e]
theorem dealt_snd {u u' : Secrets} (h : u.2.2 = u'.2.2) (o i) : (a.dealt u o i).2 = (a.dealt u' o i).2 := by
  have e : (a.loose u o).2 = (a.loose u' o).2 := by unfold Account.loose; split_ifs; exacts [h, rfl]
  unfold Account.dealt
  cases a.t.to with
  | none => simp only [Option.elim_none]
  | some ρ => simp only [Option.elim_some, e]
theorem holds_fst {u u' : Secrets} (h : u.1 = u'.1) (h' : u.2.1 = u'.2.1) (i) : (a.holds u i).1 = (a.holds u' i).1 := by
  simp only [Account.holds, Prod.fst_add, Prod.fst_sum, dealt_fst h h']
theorem keeps_iff (u' : Secrets) : a.Agrees u u' ↔ a.Agrees u (put u (u'.1, u'.2.1)) ∧ ∀ ρ ∈ a.t.to, ∀ c ∈ G.on ρ ∩ G.C,
    (a.dealt u' (some a.h) (some c)).2 = (a.dealt u (some a.h) (some c)).2 := by
  obtain ⟨z, hz, h1, h2, h3⟩ : ∃ z, put u (u'.1, u'.2.1) = z ∧ z.1 = u'.1 ∧ z.2.1 = u'.2.1 ∧ z.2.2 = u.2.2 := ⟨_, rfl, rfl, rfl, rfl⟩
  have e1 (i g) : Moulin.Engine.said g (a.holds z i) = Moulin.Engine.said g (a.holds u' i) := by
    unfold Moulin.Engine.said; rw [holds_fst h1 h2]
  rw [hz]
  simp only [Account.Agrees, Moulin.Engine.Says, e1, Prod.ext_iff, dealt_snd h3, dealt_fst h1 h2, h1, and_true, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h => ⟨fun ρ hρ => ⟨(h ρ hρ).1, fun c hc => ((h ρ hρ).2 c hc).1⟩,
    fun ρ hρ c hc => ((h ρ hρ).2 c hc).2⟩, fun h ρ hρ => ⟨(h.1 ρ hρ).1, fun c hc => ⟨(h.1 ρ hρ).2 c hc, h.2 ρ hρ c hc⟩⟩⟩)
theorem keeps_put (ω : ModP) (y) : a.Agrees u (ω.1, ω.2, y) ↔ a.Agrees u (put u ω) ∧ ∀ ρ ∈ a.t.to, ∀ c ∈ G.on ρ ∩ G.C,
    (a.dealt (ω.1, ω.2, y) (some a.h) (some c)).2 = (a.dealt u (some a.h) (some c)).2 := keeps_iff u _
theorem entry_modP {u u' : Secrets} (h : u.1 = u'.1) (h' : u.2.1 = u'.2.1) (out : Results) :
    madeOf (a.entry u out) = madeOf (a.entry u' out) ∧ reshareOf (a.entry u out) = reshareOf (a.entry u' out) ∧
      ∀ nb, batchOf nb (a.entry u out) = batchOf nb (a.entry u' out) := by
  refine ⟨?_, ?_, fun nb => funext fun j => ?_⟩
  · simp only [madeOf, Account.entry, holds_fst h h', name_eq h]
  · simp only [reshareOf, Account.entry, holds_fst h h', name_eq h]
  · simp only [batchOf, Account.entry, name_eq h]
variable {u} (hk : a.Agrees u u)
include hk
theorem mean_again (F : Secrets → ℝ≥0∞) : avg (unif ModP) (fun ω => if a.Agrees u (put u ω) then F (put u ω) else 0) =
    avg (unif ModP) (fun ω => if a.Agrees u (put u ω) then 1 else 0) * avg (again a u) F := by
  rw [again, mean_map, mul_comm]
  exact (mean_pick (p := fun ω => a.Agrees u (put u ω)) (d := (u.1, u.2.1)) hk _).symm
theorem batch_law (ht : a.t.to = none) (Φ : Secrets → β) (hΦ : ∀ (ω : ModP) y, Φ (ω.1, ω.2, y) = Φ (put u ω)) :
    (Common.given prior (a.Agrees u)).map Φ = (again a u).map Φ := by
  refine given_law ⟨u, hk, mem_prior u⟩ _ (c := avg (unif ModP) fun ω => if a.Agrees u (put u ω) then 1 else 0) fun F => ?_
  rw [mean_prior, mean_map, ← mean_again hk]
  simp only [keeps_put, ht, Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, and_true, hΦ, mean_const]
theorem keying_law (hG : G.Ok) {ρ} (hρ : a.t.to = some ρ) (Φ : Secrets → β) (hΦ : ∀ (ω : ModP) y, Φ (ω.1, ω.2, y) = Φ (put u ω)) :
    (Common.given prior (a.Agrees u)).map (fun u' => (Φ u', looseOf a u')) =
      ((again a u).map Φ).bind fun b => ((looseOf a u).redraw a.h ρ).map fun x => (b, x) := by
  obtain ⟨c, hc⟩ := redraw_mean hG (looseOf a u) a.h ρ
  refine given_law ⟨u, hk, mem_prior u⟩ _ (c := (avg (unif ModP) fun ω => if a.Agrees u (put u ω) then 1 else 0) * c) fun F => ?_
  rw [mean_prior, mean_bind, mean_map, mul_assoc, ← mean_mul, ← mean_again hk]
  refine congrArg _ (funext fun ω => ?_)
  by_cases h : a.Agrees u (put u ω)
  · rw [if_pos h, mean_map, ← hc]
    refine congrArg _ (funext fun w => congrArg _ (funext fun v => ?_))
    have e : a.Agrees u (ω.1, ω.2, v, w) ↔ ∀ i ∈ G.on ρ ∩ G.C, (looseOf a (ω.1, ω.2, v, w)).at (G.t ρ) a.h i =
        (looseOf a u).at (G.t ρ) a.h i := by
      rw [keeps_put, and_iff_right h, hρ]
      simp only [Option.mem_def, Option.some.injEq, forall_eq']
      exact forall₂_congr fun i _ => by rw [at_eq hG hρ, at_eq hG hρ]; exact (mvEquiv Fq).injective.eq_iff.symm
    rw [← looseOf_put a u ω, hΦ]
    exact if_congr e rfl rfl
  · simp only [keeps_put, h, false_and, if_false, mean_const]
end MoulinUnaided.Join
