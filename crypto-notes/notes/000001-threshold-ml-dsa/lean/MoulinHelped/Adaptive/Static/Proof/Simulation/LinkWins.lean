-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.LinkWins`.
import Moulin.Proof.Signer.Whole.AlgRead
import Moulin.Proof.Signer.Whole.EndWin
import MoulinHelped.Adaptive.Static.Proof.Simulation.Lin
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkPlan
open Common Moulin.Proof.Box MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Finds Ora)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {s : State G} {γ : Gap G} {l : List KeyState} {k : KeyState}

theorem plain_P (r : Row) (x : Pair) {n : ℕ} (h : n < 2816) : (keyAndGram r x n).1 = (flat x n : ℤ) := by
  simp only [keyAndGram, cut, show n < 2944 by omega, h, if_true]; rfl
theorem flat_small {x : Pair} (h : InRange x) (n : ℕ) : |flat x n| ≤ 15 := by
  have h1 := size_le_iff_abs.1 h.1; have h2 := size_le_iff_abs.1 h.2
  unfold flat nth; split_ifs
  exacts [le_trans (h1 _) (by norm_num), le_trans (h2 _) (by norm_num), by norm_num]
theorem centred_modq {n : ℕ} {v : Vec n ℤ} (h : ∀ i, |v i| ≤ 15) : centred (modq v) = v := funext fun i => by
  have := abs_le.1 (h i)
  exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by unfold q; omega, by unfold q; push_cast; omega⟩
theorem less_rec {no : ℕ} {x} (e : s.stored[no]? = some x) :
    (s.less γ l).stored[no]? = some (x.1, x.2.1, x.2.2 - vanishing x.2.1.committee x.1 • boxKey l x.2.1.keyNo) := by
  rw [State.less, List.getElem?_map, e]; rfl
theorem pay_guess {o : Win} {of : ℕ} {pk T} (hk : l[of]? = some k) (hl : k.live = some (pk, T)) (hf : Finds pk.A T k.s) {x : Pair}
    (hx : Finds pk.A T x) (e : onBox G g (Sim.last o s) l = PMF.pure (⟨none, [(of, x)]⟩, l)) (y : PMF Bool) :
    y true ≤ simPay g o (s, l) := by
  have _ := hf
  refine (PMF.coe_le_one ..).trans_eq ((congrArg (avg · _) e).trans ((Up.mean_pure ..).trans ?_)).symm
  exact Up.verdict_guess ⟨(of, x), List.mem_singleton_self _, k, hk, (pk, T), hl, hx⟩

theorem plain_modq (r : Row) (k : Pair) (n : Fin (5 * 256)) : (keyAndGram r k n).2 = modq k.1 n := by
  have := n.2
  simp only [keyAndGram, cut, show n.val < 1280 from n.2, show n.val < 2816 by omega, if_true, flat, nth_fin]; rfl
theorem has_rec {w : World G} {ds p} (hG : G.Ok) (W : Well w g s ds) (J : Joined g w s ds p γ l) {x} (hx : x ∈ s.stored) :
    Has (G := G) g l x.2.1 := by
  obtain ⟨-, C, hC, m⟩ := pin_rec hG W hx
  obtain ⟨ρ, ht⟩ := m.make
  have h := J.hides C hC
  unfold Hides at h; rw [ht] at h
  exact h.has _ m

theorem wins : Wins := by
  rintro G g ⟨w, s, b⟩ ⟨w', s', l⟩ o hG ⟨ds, p₀, p, γ, e0, ⟨W, J, -, -⟩, e1, e2⟩
  dsimp only at W J e0 e1 e2 ⊢
  subst e0 e1 e2
  refine le_trans (b := fixed g (adversaryWins true o s) true) (by unfold lined; split; exacts [zero_le, le_rfl]) ?_
  have no_rec {n : ℕ} {f} (e : s.stored[n]? = none) : fixed g (s.stored[n]?.elim (pure false) f) true ≤ simPay g o (s.less γ l, l) := by
    rw [e]; simp [PMF.pure_apply]
  have share {n : ℕ} {x : Party G × KeyInfo × Vals} (e : s.stored[n]? = some x) : ∃ k : KeyState, l[x.2.1.keyNo]? = some k ∧ k.live = some (x.2.1.pk (g (.a x.2.1.rho)), x.2.1.t) ∧
      Finds (g (.a x.2.1.rho)) x.2.1.t k.s ∧ boxKey l x.2.1.keyNo = keyAndGram k.cls.row k.s ∧
      (vanishing x.2.1.committee x.1).1 ≠ 0 ∧ (vanishing x.2.1.committee x.1).2 ≠ 0 := by
    obtain ⟨k, hk, -, h1, h2⟩ := has_rec hG W J (List.mem_of_getElem? e)
    exact ⟨k, hk, h1, h2, by rw [boxKey, hk]; rfl, Z_unit hG (pin_rec hG W (List.mem_of_getElem? e)).1⟩
  cases o with
  | forged no m σ =>
    cases e : s.stored[no]? with
    | none => exact no_rec e
    | some x =>
      obtain ⟨k, hk, hl, -⟩ := share e
      have sg := (J.counted _ k hk).signed
      obtain ⟨_, _, _, _, live, t⟩ := k
      cases hl
      refine le_of_le_of_eq ?_ (Up.mean_pure (_, l) _).symm
      simp only [adversaryWins, e, Option.elim, verdict, less_rec e, Option.map, hk, forges, fixed_bind, fixed_call,
        PMF.pure_bind, fixed_pure, PMF.bind_bind]
      refine Up.bind_true_le _ fun ok => Up.bind_true_le _ fun mu => Up.pure_true_le fun z => ?_
      rw [decide_eq_true_eq] at z
      have nm : mu ∉ t.mus := fun hm => let ⟨y, hy, h1, h2, h3⟩ := sg mu hm; z.2 y hy h1 h2 h3
      rw [decide_eq_true (⟨z.1, nm⟩ : ok ∧ _), Bool.true_or]
  | key no x' =>
    cases e : s.stored[no]? with
    | none => exact no_rec e
    | some x =>
      obtain ⟨k, hk, hl, hf, -⟩ := share e
      by_cases z : Finds (g (.a x.2.1.rho)) x.2.1.t x'
      · exact pay_guess hk hl hf z (by simp only [Sim.last, less_rec e]; rfl) _
      · simp [adversaryWins, e, z, PMF.pure_apply, PMF.pure_map]
  | shareModP no y =>
    by_cases z : ∃ x ∈ s.stored[no]?, y = both fun k => (x.2.2 k).1
    · obtain ⟨x, e, rfl⟩ := z
      obtain ⟨k, hk, hl, hf, bk, u, -⟩ := share e
      refine pay_guess hk hl hf hf ?_ _
      have h (n) (hn : n < 2816) : ((vanishing x.2.1.committee x.1).1⁻¹ * (flat (both fun k => (x.2.2 k).1) n -
          ((x.2.2 - vanishing x.2.1.committee x.1 • boxKey l x.2.1.keyNo) n).1)).valMinAbs = flat k.s n := by
        have : flat (both fun k => (x.2.2 k).1) n = (x.2.2 n).1 := by
          unfold flat nth; split_ifs with a b
          exacts [rfl, congrArg (fun m => (x.2.2 m).1) (by show 1280 + (n - 1280) = n; omega), absurd (by omega) b]
        rw [this, bk]
        show (_ * (_ - (_ - (vanishing x.2.1.committee x.1).1 * _)) : Moulin.Fp).valMinAbs = _
        rw [sub_sub_cancel, inv_mul_cancel_left₀ u, plain_P _ _ hn, Up.Alg.valMinAbs_small (flat_small hf.1 n)]
      simp only [Sim.last, less_rec e, Option.map, Option.toList]
      rw [← both_flat k.s]
      exact congrArg (fun v => PMF.pure ((⟨none, [(x.2.1.keyNo, v)]⟩ : Box.Output), l))
        (Prod.ext (funext fun n => h n (by have := n.2; omega)) (funext fun n => h _ (by have := n.2; omega)))
    · simp only [adversaryWins, decide_eq_false z, fixed_pure]; simp [PMF.pure_apply]
  | shareModQ no y =>
    by_cases z : ∃ x ∈ s.stored[no]?, ∀ k, y k = (x.2.2 k).2
    · obtain ⟨x, e, hy⟩ := z
      obtain ⟨k, hk, hl, hf, bk, -, u⟩ := share e
      refine pay_guess hk hl hf hf ?_ _
      have h : (fun n => (vanishing x.2.1.committee x.1).2⁻¹ * (y n - ((x.2.2 - vanishing x.2.1.committee x.1 • boxKey l x.2.1.keyNo) n).2)) = modq k.s.1 :=
        funext fun n => by
          rw [hy, bk]
          show _ * (_ - (_ - (vanishing x.2.1.committee x.1).2 * _)) = _
          rw [sub_sub_cancel, inv_mul_cancel_left₀ u, plain_modq]
      simp only [Sim.last, less_rec e, Option.elim, onBox_map, onBox_boxed, fixed_call, PMF.pure_map, h]
      rw [← hf.2, Common.image, add_sub_cancel_left, centred_modq fun i => (size_le_iff_abs.1 hf.1.1 i).trans (by norm_num),
        centred_modq fun i => (size_le_iff_abs.1 hf.1.2 i).trans (by norm_num)]
    · simp only [adversaryWins, decide_eq_false z, fixed_pure]; simp [PMF.pure_apply]
end MoulinHelped.Adaptive
