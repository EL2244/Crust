import Gyre.Async.Proof.Keys.LuckMulGame
import Gyre.Async.Proof.Keys.LuckTop
import Gyre.Async.Proof.Keys.Stage
import Gyre.Async.Proof.Signing.Luck
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω : Ω I} {a : Foe L} {n : ℕ}

namespace Luck
open Gyre.Async.Base.Luck
open Gyre.Async.Game (Lies field degree thetaIn zetaIn roundsIn sidOf inField Low sixQ share_theta_in share_first_in share_zeta_in div_le_six)
open Common (mean ind mean_le mean_mono mean_congr mean_add mean_comm mean_const mean_unif_prod)
open scoped ENNReal
theorem took_member {σ : State ℕ (V L)} {c : Ctx Fq (V L) ℕ} (hσ : c.From .none σ) {s st j k ds pf xs} (h : σ.Had (.took s st j k ds pf xs)) :
    k ∈ s.members ∧ σ.Joined s := by
  have hj : ∃ sh, σ.Had (.joined s k sh) := by
    induction hσ with
    | refl h0 => exact h.elim fun x hx => by simp [h0.1] at hx
    | tail _ hs ih =>
      obtain ⟨act, hs⟩ := hs
      rcases Rows.took_origin hs h with h | ⟨i, x, sh, _, _, hx, hl, -⟩
      · exact (ih h).imp fun _ => Basic.had_step hs
      · exact ⟨sh, Basic.had_step hs ⟨x, List.mem_of_getElem? hx, (Basic.live_some hl).2⟩⟩
  obtain ⟨sh, x, hx, hj⟩ := hj
  obtain ⟨hp, hl, -⟩ := (Basic.loc_reachF c σ hσ x hx).1 _ hj
  refine ⟨List.mem_filter.2 ⟨?_, by simp [hl]⟩, k, sh, x, hx, hj⟩
  simp only [positionIn, Option.ite_none_right_eq_some, Option.some.injEq] at hp
  obtain ⟨hp, rfl⟩ := hp
  have := List.idxOf_lt_length_iff.2 hp
  simp only [Sid.positions, List.mem_range'_1, Sid.n, Committee.n]
  omega
theorem ins (hE : E.Fit) (n : ℕ) : Ins ⟨E, ω.υ, ω.ς, ω.π⟩ ω.H ω.τ (realAt E ω a n).st := by
  have hin := inside (ω := ω) (a := a) hE n
  have hG : (E.c ω).Good := (Env.good hE).1
  refine ⟨hG, hin.reach, lies_inField _ _, fun s hs => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := (E.c ω).always_joinedOk hG _ hin.reach s hs
  obtain ⟨j, sh, x, hx, hj⟩ := hs
  have ht := ((Basic.loc_reachF _ _ (from_of_reachable hin.reach) x hx).1 _ hj).2.2.1
  exact ⟨ranges_of h1 h2 (Basic.openOk_spec h3).2.2 (degree_le _).2 hE.ok.2.1,
    hin.committee s.committee ⟨x, hx, ht⟩⟩
theorem luck_cases (hE : E.Fit) (h : ¬ (E.c ω).NoLuck (realAt E ω a n).st) : let U : EnvU L := ⟨E, ω.υ, ω.ς, ω.π⟩
    1 ≤ (creader (clsD U ω.H) U ω.H).val ω.τ a State.init n + (creader (clsG U ω.H) U ω.H).val ω.τ a State.init n +
      (creader (clsK U ω.H) U ω.H).val ω.τ a State.init n +
      (readerM ⟨E, 0, ω.ς, ω.π⟩ ω.H ω.τ E.p.eps).val ω.υ a State.init n := by
  intro U
  have hI : Ins U ω.H ω.τ (realAt E ω a n).st := ins hE n
  have one : ∀ C : Cls L, C.ev (E.c ω) (realAt E ω a n).st → (creader C U ω.H).val ω.τ a State.init n = 1 :=
    fun C hC => if_pos ⟨hI, hC⟩
  by_cases h1 : (clsD U ω.H).ev (E.c ω) (realAt E ω a n).st
  · rw [one _ h1]
    exact le_add_right (le_add_right le_self_add)
  by_cases h2 : (clsG U ω.H).ev (E.c ω) (realAt E ω a n).st
  · rw [one _ h2]
    exact le_add_right (le_add_right le_add_self)
  by_cases h3 : (clsK U ω.H).ev (E.c ω) (realAt E ω a n).st
  · rw [one _ h3]
    exact le_add_right le_add_self
  by_cases h4 : evM ⟨E, 0, ω.ς, ω.π⟩ ω.H ω.τ E.p.eps ω.υ (realAt E ω a n).st
  · exact le_add_left (le_of_eq (if_pos h4).symm)
  refine (h (Rows.noLuck_of_off hI.good hI.reach ⟨fun s b sts he d hd hl => h1 ⟨s, b, sts, he, d, hd, hl⟩,
    fun dg he hl => h2 ⟨dg, he, hl⟩, fun s st j pf he hl => h3 ⟨s, st, j, pf, he, hl⟩,
    fun s st j k ds pf xs he hj hl => ?_⟩)).elim
  obtain ⟨hk, hs⟩ := took_member hI.reach he
  obtain ⟨hR, hr⟩ := hI.sizes s hs
  have hm := (Basic.openOk_spec ((E.c ω).always_joinedOk hI.good _ hI.run s hs).2.2.1).2.2.2
  refine h4 ⟨s, st, j, k, ds, pf, xs, he, hk, hR, lies_inField _ _, ⟨?_, hI.low hs⟩, fun hp => ?_, hl⟩
  · exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 28 (hm.trans (Nat.le_self_pow two_ne_zero _))).trans
      (Nat.le_mul_of_pos_right _ (Luck.choose_one ..)))).trans hr
  · exact absurd (hp j List.mem_cons_self) (Bool.eq_false_iff.1 hj)
theorem cand_eq (U U' : EnvU L) (H) : cand (clsD U H) = cand (clsD U' H) ∧ cand (clsG U H) = cand (clsG U' H) ∧
    cand (clsK U H) = cand (clsK U' H) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext x σ σ' <;> simp only [cand, clsD, clsG, clsK]
variable [Fintype L]
omit [Fintype L] in
theorem inField_table {X : Type} (sid : X → Sid ℕ (V L)) (S : Finset X) (τ : X → V L) {x} (hx : x ∈ S) :
    inField sid (table S fun x => τ x) x = inField sid τ x := inField_congr sid (dif_pos hx)
theorem luck_at (hE : E.Fit) (hp : Plain a) (hS : Covers E I a) {N : ℕ} (hN : a.Calls (fun _ => true) N) (n : ℕ)
    (f₂ : I.F → Common.Out) (f₃ : I.R → Fin (2 ^ 256)) (f₄ : I.P → V L) :
    mean (unif (I.S → V L)) (fun f => mean (unif (I.M → V L)) fun g =>
      ind (¬ (cx ⟨E, inField (·.s) (table I.M g), bytes I.R f₃, table I.P f₄⟩ I.H (inField sidOf (table I.S f))).NoLuck
        (stage (reshare ⟨E, inField (·.s) (table I.M g), bytes I.R f₃, table I.P f₄⟩ I.H (inField sidOf (table I.S f)))
          a State.init n).st)) ≤ (90 * 6 * N * E.p.eps : ℕ) / sixQ := by
  set H := I.H
  let U (υ : Ub L) : EnvU L := ⟨E, inField (·.s) υ, bytes I.R f₃, table I.P f₄⟩
  let all {X : Type} (cd : Call₂ (V L) → State ℕ (V L) → State ℕ (V L) → List X) : Finset X :=
    Finset.univ.biUnion fun z : (I.S → V L) × (I.M → V L) =>
      (seen cd (reshare (U (table I.M z.2)) H (inField sidOf (table I.S z.1))) a State.init N).toFinset
  let S := I.S ∪ (all (cand (clsD (U 0) H)) ∪ all (cand (clsG (U 0) H)) ∪ all (cand (clsK (U 0) H)))
  let M := I.M ∪ all (candM E.p.toSetup)
  have hc (τ : Tb L) (υ : Ub L) := hS (inField sidOf τ) (inField sidOf (table I.S fun x => τ x)) (inField (·.s) υ)
    (inField (·.s) (table I.M fun x => υ x)) (bytes I.R f₃) (bytes I.R f₃)
    (table I.P f₄) (table I.P f₄) (fun x hx => inField_table _ _ _ hx) (fun x hx => inField_table _ _ _ hx)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun x => (table I.R f₃ x).2) fun x => (table I.R f₃ x).2
  have hall : ∀ {X : Type} (cd : Call₂ (V L) → State ℕ (V L) → State ℕ (V L) → List X) τ υ,
      ∀ y ∈ seen cd (reshare (U υ) H (inField sidOf τ)) a State.init N, y ∈ all cd := fun cd τ υ y hy => by
    refine Finset.mem_biUnion.2 ⟨(fun x => τ x, fun x => υ x), Finset.mem_univ _, List.mem_toFinset.2 ?_⟩
    have e : stage (reshare (U (table I.M fun x => υ x)) H (inField sidOf (table I.S fun x => τ x))) a State.init =
        stage (reshare (U υ) H (inField sidOf τ)) a State.init := funext fun j => (hc τ υ j).1
    simpa only [seen, e] using hy
  have hsub : I.S ⊆ S := Finset.subset_union_left
  have hsub' : I.M ⊆ M := Finset.subset_union_left
  have hD (υ : Ub L) := class_le (ε := (7 * E.p.eps : ℕ) / sixQ) (fitD (E := U υ) (H := H) hE) (fun _ => badD_drop) hp hN S
    (fun τ y hy => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (hall _ τ υ y (by rwa [(cand_eq _ (U 0) H).1] at hy))))) n
  have hG (υ : Ub L) := class_le (ε := (28 * E.p.eps : ℕ) / sixQ) (fitG (E := U υ) (H := H) hE) (fun _ => badG_drop) hp hN S
    (fun τ y hy => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (hall _ τ υ y (by rwa [(cand_eq _ (U 0) H).2.1] at hy))))) n
  have hK (υ : Ub L) := class_le (ε := (4 * E.p.eps : ℕ) / sixQ) (fitK (E := U υ) (H := H) hE) (fun _ => badK_drop) hp hN S
    (fun τ y hy => Finset.mem_union_right _ (Finset.mem_union_right _
      (hall _ τ υ y (by rwa [(cand_eq _ (U 0) H).2.2] at hy)))) n
  have hM (τ : Tb L) := classM_le (E := ⟨E, 0, bytes I.R f₃, table I.P f₄⟩) (H := H) (τ := inField sidOf τ) (e := E.p.eps) hp hN M
    (fun υ y hy => Finset.mem_union_right _ (hall _ τ υ y hy)) n
  have h1 := mean_le (unif (M → V L)) fun g _ =>
    add_le_add (add_le_add (hD (table M g)) (hG (table M g))) (hK (table M g))
  simp only [← mean_add] at h1
  rw [mean_comm] at h1
  have hsum := add_le_add h1 (mean_le (unif (S → V L)) fun f _ => hM (table S f))
  simp only [← mean_add] at hsum
  rw [← mean_restrict hsub]
  refine le_trans (mean_mono _ fun f _ => ?_) (hsum.trans ?_)
  · rw [← mean_restrict hsub']
    refine mean_mono _ fun g _ => ?_
    unfold ind
    split_ifs with h
    · exact zero_le
    · refine luck_cases (I := ⟨S, I.F, M, I.R, I.P, ∅, ∅, ∅, I.H⟩)
        (ω := ((f, f, f₂, g, f₃, f₄), 0, fun _ => (0, 0, 0), fun _ _ => false)) hE fun hn => h ?_
      have e : (table I.S fun x => f ⟨x, hsub x.2⟩) = table I.S fun x => table S f x :=
        congrArg _ (funext fun x => by simp only [table, dif_pos (hsub x.2)])
      have e' : (table I.M fun x => g ⟨x, hsub' x.2⟩) = table I.M fun x => table M g x :=
        congrArg _ (funext fun x => by simp only [table, dif_pos (hsub' x.2)])
      rw [e, e']
      exact (congrArg (fun g => Ctx.NoLuck _ (Cfg.st g)) (hc (table S f) (table M g) n).1).mpr
        ((hc (table S f) (table M g) n).2.2 hn)
  · simp only [div_eq_mul_inv, ← mul_assoc]
    rw [← add_mul, ← add_mul, ← add_mul]
    refine mul_le_mul_left ?_ _
    have : N * 30 * (7 * E.p.eps) + N * 1 * (28 * E.p.eps) + N * 29 * (4 * E.p.eps) + N * 31 * (6 * E.p.eps) ≤
        90 * 6 * N * E.p.eps := le_of_eq (by ring)
    exact_mod_cast this
end Luck

theorem luck_le [Fintype L] (hE : E.Fit) (hp : Plain a) (hS : Covers E I a) {q b : ℕ}
    (hq : a.Calls (fun x => !(x matches .old (.act _))) q) (hb : a.Calls (· matches .old (.act _)) b) (n : ℕ) :
    mass I (fun ω => ¬ (E.c ω).NoLuck (realAt E ω a n).st) ≤ (91 * (q + b) * E.p.eps : ℕ) / ((Common.q ^ 16 : ℕ) : ENNReal) := by
  refine le_trans ?_ (six_le (n := 90 * 6 * (q + b) * E.p.eps) (by
    rw [show 6 * (91 * (q + b) * E.p.eps) = 91 * 6 * (q + b) * E.p.eps by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))))
  have key := fun f₂ f₃ f₄ => Luck.luck_at hE hp hS (Luck.calls_add _ a q b hq hb) n f₂ f₃ f₄
  unfold mass
  rw [mean_unif_prod, mean_comm]
  refine mean_le _ fun t _ => ?_
  simp only [mean_unif_prod]
  rw [mean_comm]
  refine mean_le _ fun f' _ => ?_
  rw [mean_comm]
  refine mean_le _ fun f₂ _ => ?_
  refine le_trans (le_of_eq (mean_congr _ fun f _ => mean_comm ..)) ?_
  rw [mean_comm]
  refine mean_le _ fun f₃ _ => ?_
  refine le_trans (le_of_eq (mean_congr _ fun f _ => mean_comm ..)) ?_
  rw [mean_comm]
  exact mean_le _ fun f₄ _ => key f₂ f₃ f₄
end Gyre.Async.Coupling
