import Block.Engine.Proof.Lawful
import Block.Engine.Proof.Witness.Honest
/-! # A relayed session enters its outputs into the later game -/
noncomputable section
namespace MoulinBlock.Engine.Witness
open Common Finset Classical Function MoulinBlock.Engine

/-- A relayed session reaches each event that holds after the outputs enter. -/
theorem relayed {G : Setup} {F : Face G} {U : Upper F} {base coins takes} {ρ : Rules G} {t : Task G} {n} (v : F.W)
    (hG : G.Ok) (ht : t.Ok) (hn : G.n ≤ ρ.nb) (hd : Disjoint (t.old ∪ t.new) G.C) (hU : IdealRules 0 U base coins takes ρ.lay)
    (hF : (ρ.lay t).Fits t) (hP : Plain t (ρ.lay t) n) (hL : Lives t (ρ.lay t)) (hR : 0 < G.R)
    {E : U.σ → Prop} (keep : ∀ w c, E w → E (coins w c)) {y} (hy : y ∈ (distM 0 U.init).support)
    (hE : ∀ e : Outputs G, e.t = t → ∀ r ∈ (distM 0 (U.enter v e y.2)).support, E r.2) :
    0 < chance 0 ρ U (fun _ _ => relays t (ρ.lay t) (n + 7) v) fun _ w => E w := by
  obtain ⟨z, σ, hz⟩ := hL
  obtain ⟨s, hs, τ', c, hD, hτ, hf, rfl, hg⟩ := reaches G t (ρ.lay t) n 0 z σ hG ht hF hP
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (hz _ 0 (fun j => (τ' j).x) hD rfl rfl hf)
  obtain ⟨a, hk, -, -, -, ha⟩ := calm_holds ownR sums_hold G _ ⟨τ', c, 0⟩ hD (fun j _ => rangedOf G j _ _ (hτ j)) out ho hg
  obtain ⟨e, he, go⟩ := enters G F 0 U base coins takes ρ s t n 0 (fun j => if j ∈ t.old ∪ t.new then some (a j) else none) a out
    hG ht hR hn hd hU hF hP (by
      rw [lifts, PMF.mem_support_bind_iff]
      refine ⟨τ', by rw [lawD_eq]; exact (mem_support_family _).2 fun j => lawD_eq false (taped j _) ▸ hτ j, ?_⟩
      rw [PMF.mem_support_bind_iff]
      exact ⟨c, PMF.mem_support_uniformOfFintype c, (congrArg (_ ∈ PMF.support ·) hk).mpr ((PMF.mem_support_pure_iff _ _).2 rfl)⟩)
    (fun j hj => if_pos hj) fun j hj => (ha j hj).1
  obtain ⟨r, hr⟩ := (distM 0 (U.enter v e y.2)).support_nonempty
  obtain ⟨x, l, hx⟩ := go v y.2 r.1 r.2 (by rw [hU.init y hy]; exact hR) hr
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [← PMF.mem_support_iff, lawM_bind, PMF.mem_support_bind_iff]
  refine ⟨s, (congrArg (s ∈ PMF.support ·) (lawM_string (G := G) 0)).mpr hs, ?_⟩
  rw [lawM_bind, PMF.mem_support_bind_iff]
  refine ⟨((r.1, x), coins r.2 l), ?_, by simp [distM, keep _ l (hE e he.1 r hr)]⟩
  rw [Upper.play, lawM_bind, PMF.mem_support_bind_iff]
  exact ⟨y, hy, hx⟩
/-- The functionality meets the engine's rules, with the list of tosses beside the state. -/
theorem ruled {G : Setup} {α : Type} (K : Engine.Rest G α) (lay) : IdealRules 0 (K.after lay).upper (·.1.2)
    (fun w c => ((w.1.1, c), w.2)) (fun t w => K.takes t w.1.1) lay := by
  have st {β : Type} := K.law_step (β := β) lay
  refine ⟨fun w c => ⟨rfl, fun _ => rfl, rfl, fun _ => .rfl⟩, fun r hr => K.law_init _ r (st _ _ ▸ hr), ?_,
    fun v e w c => (st _ _).trans ((K.law_coins (K.handOver_coins v e w.1 c) _).trans (congrArg _ (st _ _)).symm),
    fun v e w => ⟨fun h => (st _ _).trans (K.law_no w.1 w.2 v e h), fun h r hr => K.law_some w.1 w.2 v e h r (st _ _ ▸ hr)⟩,
    fun ρ v w => (K.law_call lay (.inr (none, .toss ρ v)) w.1 w.2).trans (K.law_coin lay w.1 w.2 ρ v),
    fun v a u out w h1 h2 h3 h4 h5 h6 => (K.law_call lay (.inr (some v, .final a u out)) w.1 w.2).trans
      ((K.law_gate lay w.1 w.2 v a u out ⟨h1, h2, h3, h4, h5, h6⟩).trans
        (congrArg _ (funext fun u' => (st (K.handOver v (a.entry u' out) w.1) w.2).symm))),
    fun v a u out w h => (K.law_call lay (.inr (some v, .final a u out)) w.1 w.2).trans (K.law_refused lay w.1 w.2 v a u out h),
    fun v w e e' h1 h2 h3 h4 => congrArg ((K.after lay).step · w.2) (K.handOver_congr w.1 v h1 (honestPart_congr h1 h2 h3 h4))⟩
  rintro (x | x) w c h
  · exact (st _ _).trans ((K.law_coins (K.outer_coins lay w.1 x c) _).trans (congrArg _ (st _ _)).symm)
  · exact absurd h (by simp)
end MoulinBlock.Engine.Witness
