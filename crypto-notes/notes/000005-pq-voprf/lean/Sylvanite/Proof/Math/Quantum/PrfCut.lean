import Sylvanite.Proof.Math.Quantum.PrfTot
import Sylvanite.Proof.Math.Quantum.PrfInv
/-! The sums of the veiling lemma are success probabilities of the experiments. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {M : Reg (Q S QR)} {α : Type}
  {K : Keys S u} {G : Syms S u} {Z : Outs S u} {η : Eta S u} [DecidableEq QR]
  [∀ q, Nonempty (RR q)] {H : ∀ q, R S RR q} {i : Fin u}

theorem tot_none {B X σ : Type} [Fintype B] {RX : X → Type} (h : ∀ x, σ → KProg B (RX x × σ))
    (c : Comp X RX α) (s ψ) : tot h (fun _ _ _ => 0) c s ψ = 0 := by
  simpa using tot_const_mul (h := h) 0 (fun _ _ _ => 0) c s ψ

/-- Weights that vanish once key `i` is corrupt are collected before. -/
theorem tot_cut {e : WX S u RR M → Veiled S u × CLog S u → Vec (CBas K M) → ℝ≥0∞}
    (he : ∀ x s ψ, (∀ l, x.cor = some l → i ∈ l) → e x s ψ = 0) (B : Adv S u RR M α)
    (s : St S u) (t ψ) :
    tot (hK K G Z η H) e (B.sim (wire K) s) t ψ ≤
      tot (hK K G Z η H) e ((cut i B).sim (wire K) s) t ψ := by
  induction B generalizing s t ψ with
  | pure a => exact le_rfl
  | sample p k ih => exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b s t ψ
  | query x k ih =>
    have step : tot (hK K G Z η H) e (Comp.sim (wire K) (.query x k) s) t ψ ≤
        tot (hK K G Z η H) e (Comp.sim (wire K) (.query x fun r => cut i (k r)) s) t ψ :=
      (tot_bind e (wire K x s) _ t ψ).trans_le <| le_of_le_of_eq
        (add_le_add le_rfl (wp_mono _ (fun o φ => ih _ _ _ _) _)) 
        (tot_bind e (wire K x s) (fun o => (cut i (k o.1)).sim (wire K) o.2) t ψ).symm
    rcases x with o | q | (_ | _ | j) <;> try exact step
    rw [cut]
    split_ifs with hj
    · subst hj
      exact (tot_safe (e' := fun _ _ _ => 0) (fun x T L ψ h => (he x _ ψ h).le)
        (safe_corrupt k s t.1) t.2 ψ).trans ((tot_none ..).trans_le zero_le)
    · exact step

theorem e1_cor (x : WX S u RR M) (s ψ) (h : ∀ l, x.cor = some l → i ∈ l) :
    e1 K G η i x s ψ = 0 := by
  refine Veil.nsq_proj_false (fun b ⟨⟨s, c⟩, hp, hh⟩ => ?_) ψ
  have hi : i ∈ s.cor := by
    rcases x with I | ⟨s', q⟩ | ⟨s', q⟩ | (g | _ | _ | _ | _ | _ | _) <;>
      simp only [Option.bind_some, WX.point, reduceCtorEq, Option.map_eq_some_iff,
        Option.some.injEq, Prod.mk.injEq] at hp
    · obtain ⟨_, -, rfl, -⟩ := hp; exact h _ rfl
    · obtain ⟨rfl, -⟩ := hp; exact h _ rfl
    · obtain ⟨rfl, -⟩ := hp; exact h _ rfl
  rcases c with (_ | _ | _ | _ | _ | _) | _ <;> try exact hh
  · obtain ⟨-, x, hx, hp, -⟩ := hh
    have := List.find?_some hx
    simp only [decide_eq_true_eq] at this
    exact hp.1 (this.1 ▸ hi)
  · exact hh.2.1 hi

theorem e2_cor (x : WX S u RR M) (s ψ) (h : ∀ l, x.cor = some l → i ∈ l) :
    e2 K G i x s ψ = 0 := by
  refine Veil.nsq_proj_false (fun b ⟨s, y, hx, hy, hp, _⟩ => ?_) ψ
  cases hx
  exact hp.1 (hy ▸ h _ rfl)

/-- The experiment's handler, with its two states side by side. -/
noncomputable def hE (K : Keys S u) (G : Syms S u) (Z : Outs S u) (η : Eta S u)
    (H : ∀ q, R S RR q) (i : Fin u) (x : WX S u RR M) (s : Veiled S u × CLog S u) :
    KProg (CBas K M) (WXR x × (Veiled S u × CLog S u)) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$>
    (exec K Z η (Function.update G i 0) i x s.1).sim (eK K H (G i)) s.2

theorem wp_hE (c : Comp (WX S u RR M) WXR α) (T L f) (ψ : Vec (CBas K M)) :
    wp (c.sim (hE K G Z η H i) (T, L)) f ψ =
      wp ((c.sim (exec K Z η (Function.update G i 0) i) T).sim (eK K H (G i)) L)
        (fun o => f (o.1.1, o.1.2, o.2)) ψ := by
  induction c generalizing T L ψ with
  | pure a => rfl
  | sample p k ih => exact tsum_congr fun b => congrArg _ (ih b T L ψ)
  | query x k ih => simp only [Comp.sim_query, Comp.sim_bind, wp_bind, hE, wp_map, ih]

theorem shown_update {s : St S u} (h : i ∉ s.cor) : Shown (Function.update G i 0) s = Shown G s := by
  funext g rt r v
  by_cases hg : g.1 ∈ s.cor
  · have : g.1 ≠ i := fun e => h (e ▸ hg)
    simp only [Shown, hg, if_true, Correct, Function.update_of_ne this]
  · simp only [Shown, hg, if_false]

theorem hK_eq_hE (x : WX S u RR M) (T L f ψ) (h : ∀ l, x.cor = some l → i ∉ l) :
    wp (hK K G Z η H x (T, L)) f ψ = wp (hE K G Z η H i x (T, L)) f ψ := by
  rcases x with I | ⟨s, q⟩ | ⟨s, q⟩ | (g | ⟨j, q⟩ | _ | _ | ⟨s, y, c⟩ | ⟨s, y⟩ | ⟨y, c⟩)
  · simp only [hK, hE, toVeil, exec, vcall, ecall, sim_ask, sim_map, Veil.idealK, Veil.ideal,
      Veil.gop, wp_map, eK]
  · simp only [hK, hE, toVeil, exec, vcall, ecall, sim_ask, sim_map, Veil.idealK, Veil.ideal,
      Veil.gop, wp_map, eK]
    rw [shown_update (s := s) (h _ rfl)]
  · simp only [hK, hE, toVeil, exec, shown_update (G := G) (s := s) (h _ rfl), sim_map, wp_map]
    rcases q with (_ | _ | ⟨kid, t, x⟩ | ⟨kid, t⟩ | ⟨kid, t, ct, y, c⟩ | ⟨kid, t, x, v⟩) | _
    · rfl
    · rfl
    · simp only [vask, eask]
      cases fixd K Z η (Shown G s) (.inl (.h1 kid t x)) <;> rfl
    · simp only [vask, eask]
      cases fixd K Z η (Shown G s) (.inl (.ht kid t)) <;> rfl
    · simp only [vask, eask]
      cases K.idx kid
      · rfl
      · simp only [Option.elim, vcall, ecall, sim_ask, sim_map, Veil.idealK, Veil.ideal,
          Veil.gop, wp_map, eK]
    · simp only [vask, eask, vcall, ecall, sim_ask, sim_map, Veil.idealK, Veil.ideal,
        Veil.gop, wp_map, eK, sim_bind, wp_bind]
      rfl
    · rfl
  · rfl
  · simp only [hK, hE, toVeil, exec]
    split_ifs with hj
    · subst hj; rfl
    · rw [Function.update_of_ne hj]; rfl
  · rfl
  · rfl
  · simp only [hK, hE, toVeil, exec, vcall, ecall, sim_ask, sim_map, Veil.idealK, Veil.ideal,
      Veil.gop, wp_map, eK]
  · simp only [hK, hE, toVeil, exec, vcall, sim_ask, sim_map, Veil.idealK, Veil.ideal, wp_map]
    rfl
  · simp only [hK, hE, toVeil, exec, vcall, sim_ask, Veil.idealK, Veil.ideal, wp_map]
    cases T.lookup y
    · rfl
    · simp only [ecall, sim_ask, sim_map, Veil.gop, wp_map, eK]
      rfl

theorem wp_syms {β : Type} (c : S.Sym β) (g L f) (ψ : Vec (CBas K M)) :
    wp ((syms K c).sim (eK K H g) L) f ψ = Ex (c.eval g) fun b => f (b, L) ψ := by
  induction c with
  | pure a => exact (ex_pure a fun b => f (b, L) ψ).symm
  | sample p k ih => rw [eval_sample, ex_bind]; exact tsum_congr fun b => congrArg _ (ih b)
  | query q k ih => exact ih _

/-- A sum over the calls, as runs up to a call. -/
theorem tot_upTo {e : WX S u RR M → Veiled S u × CLog S u → Vec (CBas K M) → ℝ≥0∞}
    (he : ∀ x s ψ, (∀ l, x.cor = some l → i ∈ l) → e x s ψ = 0) {w : WX S u RR M → ℕ}
    (hw : ∀ x s ψ, w x = 0 → e x s ψ = 0) (hT : ∀ x T T' L, e x (T, L) = e x (T', L))
    (B : Adv S u RR M α) {n : ℕ} (hc : (wired K (cut i B)).Cost w n) (ψ) :
    tot (hK K G Z η H) e (wired K B) ([], []) ψ ≤ ∑ k : Fin n,
      wp ((upTo K Z η G i w B k).sim (eK K H (G i)) [])
        (fun o φ => o.1.elim 0 fun x => e x ([], o.2) φ) ψ := by
  refine (tot_cut he B {} _ ψ).trans_eq ((tot_eq_stop _ hw hc _ ψ).trans ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [upTo, wired, wp_safe (Z := Z) (H := H) (fun x T L f ψ h => hK_eq_hE x T L f ψ h)
    ((safe_cut (K := K) B (s := {}) (by simp) []).stopAt w k), wp_hE, sim_map, wp_map]
  refine congrArg (wp _ · ψ) (funext₂ fun o φ => ?_)
  rcases o with ⟨⟨_ | x, T⟩, L⟩
  · rfl
  · exact congrFun (hT x _ _ _) φ

end Sylvanite.Suite.QPrf
