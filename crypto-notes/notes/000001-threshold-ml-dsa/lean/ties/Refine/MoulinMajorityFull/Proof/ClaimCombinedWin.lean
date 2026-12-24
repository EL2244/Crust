import Refine.MoulinMajorityFull.Proof.ClaimFedCombined
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWinGate
import MoulinMajority.Proof.PostPlan
open Common.Hop MoulinMajority MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α : Type}

theorem bind_true_mono {γ : Type} (μ : PMF γ) (f f' : γ → PMF Bool) (h : ∀ r, f r true ≤ f' r true) :
    (μ.bind f) true ≤ (μ.bind f') true := by
  rw [PMF.bind_apply, PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun r => by gcongr; exact h r

theorem bind_true_one {γ : Type} (p : PMF γ) (f : γ → PMF Bool) (h : ∀ a ∈ p.support, f a true = 1) :
    (p.bind f) true = 1 := by
  rw [PMF.bind_apply]
  calc ∑' a, p a * f a true = ∑' a, p a := tsum_congr fun a => by
        by_cases ha : a ∈ p.support
        · rw [h a ha, mul_one]
        · rw [(PMF.apply_eq_zero_iff p a).2 ha, zero_mul]
    _ = 1 := PMF.tsum_coe p

theorem map_or_true (μ : PMF Bool) (c : Bool) : μ true ≤ (μ.map fun b => b || c) true := by
  rw [PMF.map_apply]
  refine le_trans ?_ (ENNReal.le_tsum true)
  simp

theorem one_last_ge (k : Kit G) (gB : (z : (onBytes k (lost 0)).Z) → (onBytes k (lost 0)).V z)
    (o : LayerOutput G (End G)) (s : (onBytes k (lost 0)).σ) :
    fixed (ans1 gB) ((onBytes k (lost 0)).last o s) true ≤
      fixed (ans1 gB) ((OnBytes.game k 0).last o s) true := by
  unfold OnBytes.game
  dsimp only
  rw [fixed_fmap]
  exact map_or_true _ _

section
variable (k : Kit G) (out : End G → D G (Bool × Win))
    (Γ : Game (Party G → Bytes) (ByteMove.Reply (G := G)) (LayerOutput G (End G)))
    (l' : LayerOutput G (End G) → Γ.σ → Prog (Empty ⊕ Γ.Z) (Two Nothing Γ.V) Bool)
theorem gate_upd_host :
    ((approvalLayer k out).comp ({ Γ with last := l' } : Game _ _ _)).host = ((approvalLayer k out).comp Γ).host := by
  simp only [Layer.comp, inner_eq_innerOf]
theorem innerDist_upd {Z₀ : Type} {V₀ : Z₀ → Type} (g₀ : (z : Z₀) → V₀ z)
    (g : (z : ((approvalLayer k out).comp Γ).Z) → ((approvalLayer k out).comp Γ).V z) :
    innerDist ((approvalLayer k out).comp ({ Γ with last := l' } : Game _ _ _)) g₀ g =
      innerDist ((approvalLayer k out).comp Γ) g₀ g := by
  funext y s
  rcases y with y | z
  · show fixed (ans1 g) (((approvalLayer k out).comp ({ Γ with last := l' } : Game _ _ _)).host y s) =
      fixed (ans1 g) (((approvalLayer k out).comp Γ).host y s)
    rw [gate_upd_host]
    rfl
  · rfl
theorem innerDist_upd0 {Z₀ : Type} {V₀ : Z₀ → Type} (g₀ : (z : Z₀) → V₀ z) (g : (z : Γ.Z) → Γ.V z) :
    innerDist ({ Γ with last := l' } : Game _ _ _) g₀ g = innerDist Γ g₀ g := by
  funext y s; cases y <;> rfl
theorem comp_last_mono (L : Relay G α (End G)) (gL : (z : L.Z) → L.V z) (gg : (z : (approvalLayer k out).Z) → (approvalLayer k out).V z)
    (gΓ : (z : Γ.Z) → Γ.V z) (hl : ∀ o s, fixed (ans1 gΓ) (Γ.last o s) true ≤ fixed (ans1 gΓ) (l' o s) true)
    (a : α) (t : (L.comp ((approvalLayer k out).comp Γ)).σ) :
    fixed (ans1 (both gL (both gg gΓ))) ((L.comp ((approvalLayer k out).comp Γ)).last a t) true ≤
      fixed (ans1 (both gL (both gg gΓ)))
        ((L.comp ((approvalLayer k out).comp ({ Γ with last := l' } : Game _ _ _))).last a t) true := by
  erw [fixed_comp_last L ((approvalLayer k out).comp Γ) gL (both gg gΓ) a t.1 t.2,
    fixed_comp_last L ((approvalLayer k out).comp ({ Γ with last := l' } : Game _ _ _)) gL (both gg gΓ) a t.1 t.2]
  have hμ : lawWith (innerDist ((approvalLayer k out).comp ({ Γ with last := l' } : Game _ _ _)) gL (both gg gΓ))
      (L.last a t.1) t.2 = lawWith (innerDist ((approvalLayer k out).comp Γ) gL (both gg gΓ)) (L.last a t.1) t.2 :=
    congrArg (lawWith · (L.last a t.1) t.2) (innerDist_upd k out Γ l' gL (both gg gΓ))
  erw [hμ]
  refine bind_true_mono _ _ _ fun r => ?_
  erw [fixed_comp_last (approvalLayer k out) Γ gg gΓ r.1 r.2.1 r.2.2,
    fixed_comp_last (approvalLayer k out) ({ Γ with last := l' } : Game _ _ _) gg gΓ r.1 r.2.1 r.2.2]
  have hμ2 : lawWith (innerDist ({ Γ with last := l' } : Game _ _ _) gg gΓ) ((approvalLayer k out).last r.1 r.2.1) r.2.2 =
      lawWith (innerDist Γ gg gΓ) ((approvalLayer k out).last r.1 r.2.1) r.2.2 :=
    congrArg (lawWith · ((approvalLayer k out).last r.1 r.2.1) r.2.2) (innerDist_upd0 Γ l' gg gΓ)
  erw [hμ2]
  exact bind_true_mono _ _ _ fun (r' : LayerOutput G (End G) × Γ.σ) => hl r'.1 r'.2
end

theorem won_mono (k : Kit G) (N : ℕ) (fin : α → St G → Dn G (End G)) (out : End G → D G (Bool × Win))
    (X : Tables) (a : α) (t : Beside k N fin out (lost 0)) (h : (fedQ k N fin out (lost 0)).won X a t) :
    (besideFedCombined k (relayPlain k N fin) out).won X a t := by
  change fixed (tabOf k (relayPlain k N fin) out (lost 0) X)
    (raise ((beside k (relayPlain k N fin) out (lost 0)).last a t)) true = 1 at h
  show fixed (tabOf k (relayPlain k N fin) out (lost 0) X)
    (raise (lastCombined k (relayPlain k N fin) out a t)) true = 1
  rw [fixed_raise, tabOf_gB] at h ⊢
  refine le_antisymm (PMF.coe_le_one _ _) ?_
  rw [← h]
  exact comp_last_mono k out (onBytes k (lost 0)) (OnBytes.game k 0).last (relayPlain k N fin).layer
    (fun e => e.elim) (fun e => e.elim)
    (both (both (fun e => e.elim) (both (fun e => e.elim) fun z => X.ora z)) (both (fun f => X.fn f) (fun e => e.elim)))
    (fun o s => one_last_ge k _ o s) a t

theorem won_gateCombined (k : Kit G) (N : ℕ) (fin : α → St G → Dn G (End G)) (out : End G → D G (Bool × Win))
    (X : Tables) (a : α) (t : Beside k N fin out (lost 0)) (v : End G) (hfin : fin a t.1 = pure v) :
    (besideFedCombined k (relayPlain k N fin) out).won X a t ↔
      ((lawWith (innerDist (OnBytes.game k 0) (fun e => Empty.elim e) (gOn k (lost 0) X)) ((approvalLayer k out).last v t.2.1) t.2.2).bind
        fun r => fixed (ans1 (gOn k (lost 0) X)) ((OnBytes.game k 0).last r.1 r.2)) true = 1 := by
  show fixed (tabOf k (relayPlain k N fin) out (lost 0) X)
    (raise (lastCombined k (relayPlain k N fin) out a t)) true = 1 ↔ _
  rw [fixed_raise, tabOf_gB]
  erw [fixed_comp_last (relayPlain k N fin).layer ((approvalLayer k out).comp (OnBytes.game k 0)) (fun e => e.elim) _ a t.1 t.2]
  show ((lawWith _ (fin a t.1) t.2).bind _) true = 1 ↔ _
  rw [hfin]
  show ((PMF.pure (v, t.2)).bind _) true = 1 ↔ _
  erw [PMF.pure_bind]
  rw [show ((approvalLayer k out).comp (OnBytes.game k 0)).last (v, t.2).1 (v, t.2).2 =
    ((approvalLayer k out).comp (OnBytes.game k 0)).last v (t.2.1, t.2.2) from rfl]
  erw [fixed_comp_last (approvalLayer k out) (OnBytes.game k 0) (fun e => e.elim) (gOn k (lost 0) X) v t.2.1 t.2.2]
  exact Iff.rfl

theorem won_of_unmatched (k : Kit G) (N : ℕ) (fin : α → St G → Dn G (End G)) (out : End G → D G (Bool × Win))
    (X : Tables) (a : α) (t : Beside k N fin out (lost 0)) (v : End G) (hfin : fin a t.1 = pure v)
    (hout : Law.Calls (fun y : ByteMove G => !y.isOra) (out v t.2.1) 0)
    (htest : ByteMove.Unequal t.2.2.1.1 t.2.2.2.1 ∨
      ¬ ByteMove.Matches t.2.2.1.1 (t.2.2.1.2.2.2.stored.map fun y => (y.1, y.2.1))) :
    (besideFedCombined k (relayPlain k N fin) out).won X a t := by
  rw [won_gateCombined k N fin out X a t v hfin]
  rw [show (approvalLayer k out).last v t.2.1 = ((fun r => ((v, r.1.getD (false, .shareModQ 0 0), r.2) : LayerOutput G (End G))) <$>
    out v t.2.1).via fun y => .ask (.inl y) .ret from rfl]
  erw [distWith_inner_calls (OnBytes.game k 0) (fun e => Empty.elim e) (gOn k (lost 0) X) (realAns X) (fun y => y.isOra) t.2.2
    (fun y hy => onBytes_oracle k (lost 0) X y hy t.2.2) _ (calls_map0 _ _ hout)]
  rw [PMF.bind_map]
  refine bind_true_one _ _ fun told _ => ?_
  show fixed (ans1 (gOn k (lost 0) X)) ((OnBytes.game k 0).last told t.2.2) true = 1
  unfold OnBytes.game
  dsimp only
  rw [fixed_fmap]
  have hd : decide (ByteMove.Unequal t.2.2.1.1 t.2.2.2.1 ∨
      ¬ ByteMove.Matches t.2.2.1.1 (t.2.2.1.2.2.2.stored.map fun y => (y.1, y.2.1))) = true := decide_eq_true htest
  simp only [hd, Bool.or_true]
  rw [show (fun _ : Bool => true) = Function.const Bool true from rfl, PMF.map_const, PMF.pure_apply, if_pos rfl]

end Refine.MoulinMajorityFull
