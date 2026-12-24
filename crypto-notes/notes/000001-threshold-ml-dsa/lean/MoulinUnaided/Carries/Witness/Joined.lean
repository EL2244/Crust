import MoulinUnaided.Carries.Proof.Honest.Calm
import MoulinUnaided.Carries.Proof.Honest.Copy
import MoulinUnaided.Carries.Proof.Honest.Enter
import MoulinUnaided.Carries.Proof.Honest.Own
import MoulinUnaided.Carries.Proof.Honest.SmallReach
import MoulinUnaided.Witness.Joined
/-! # An honest key generation passes through both halves

The chances below are shown to be positive and no more, on a path that does not test the carry. `JoinedPath` goes on to a signature. -/
noncomputable section
namespace MoulinUnaided.Joined.Witness
open Common Common.Threshold Moulin Finset Classical Function
open MoulinUnaided.Layout (kindOf placing)
open MoulinUnaided.Engine.Witness Moulin.Engine

/-- **An honest key generation on the engine hands each party its part.** A coordinator that relays all messages makes the
session pass, and each party of the committee may then fetch what the engine gave it. -/
def HandsC : Prop := ∀ (Q : Caps) (Z : Members) C R n ρ (v : Entry), Z.Ok C → 0 < R → Z.n ≤ n → let t : Job Z C R := ⟨.make ρ⟩
  t.Ok → Disjoint (Z.com ρ).parties C →
  0 < Engine.chanceC 0 (rules n) (after Q Z C R).upper (fun _ _ => relaysC t (layout t) 21 v) fun _ w => let b := w.1.1.1.shared.1.1
    (b.drawn v.sid).isSome ∧ ∀ i ∈ (Z.com ρ).parties, (b.may (· ∈ C) i v.sid (.keygen (Z.com ρ)) false).isSome

variable {Z : Members} {C : Finset ℕ} {R : ℕ}
attribute [local irreducible] layout handed
/-- A relayed session reaches each event that holds after the outputs enter. -/
theorem relayedC {G : Engine.Setup} {F : Face G} {U : Upper F} {base coins takes} {ρ : Rules G} {t : Engine.Task G} {n} (v : F.W)
    (hG : G.Ok) (ht : t.Ok) (hn : G.n ≤ ρ.nb) (hd : Disjoint (t.old ∪ t.new) G.C) (hU : IdealRules 0 U base coins takes ρ.lay)
    (hF : (ρ.lay t).Fits t) (hP : Engine.Witness.Plain t (ρ.lay t) n) (hL : Engine.Witness.Lives t (ρ.lay t)) (hR : 0 < G.R)
    {E : U.σ → Prop} (keep : ∀ w c, E w → E (coins w c)) {y} (hy : y ∈ (distM 0 U.init).support)
    (hE : ∀ e : Outputs G, e.t = t → ∀ r ∈ (distM 0 (U.enter v e y.2)).support, E r.2) :
    0 < Engine.chanceC 0 ρ U (fun _ _ => relaysC t (ρ.lay t) (n + 7) v) fun _ w => E w := by
  obtain ⟨z, hz⟩ := hL
  obtain ⟨s, hs, τ', c, hD, hτ, hf, hg⟩ := reachesC G t (ρ.lay t) n 0 z hG ht hF hP
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (hz _ 0 (fun j => (τ' j).x) hD rfl rfl hf)
  obtain ⟨a, hk, -, -, -, ha⟩ := calm_holdsC ownRC sums_hold G _ ⟨τ', c, 0⟩ hD (fun j _ => rangedOf G j _ (hτ j)) out ho hg
  obtain ⟨e, he, go⟩ := entersC G F 0 U base coins takes ρ s t n 0 (fun j => if j ∈ t.old ∪ t.new then some (a j) else none) a out
    hG ht hR hn hd hU hF hP (by
      rw [liftsC, PMF.mem_support_bind_iff]
      refine ⟨τ', by rw [lawD_eq]; exact (mem_support_family _).2 fun j => lawD_eq false (taped j) ▸ hτ j, ?_⟩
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
variable (Q : Caps) (C) (c : Committee τ) (sid : ℕ)
variable {Q C c sid}
theorem handsC : HandsC := by
  intro Q Z C R n ρ v ok hR hn t ht hd
  let K := rest Q Z C R
  have fit : Fit (· ∈ C) (Z.com ρ) := (ok.2 ρ).resolve_right fun h =>
    absurd (h.2.1.trans ((ht.1 ρ rfl).trans_eq (card_eq_zero.2 (image_eq_empty.1 h.1)))) (by omega)
  refine relayedC (U := (K.after layout).upper) (ρ := rules n) (n := 14) v (setup_ok ok) ht hn (disjoint_left.2 fun j hj c =>
      disjoint_left.1 hd (mem_image_of_mem _ (by simpa [t, Engine.Task.old, Engine.Task.new, Engine.Task.to, Engine.Setup.on] using hj))
        (mem_filter.1 c).2) (ruled K layout) (rules_ok n t ht) (programs ht).1 (programs ht).2 hR (E := fun w => Ready C (Z.com ρ) v.sid w.1.1.1.shared.1.1)
    (fun _ _ => id)
    (((K.law_step layout _ _).trans (K.law_pure _ _)).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl) fun e he r hr => ?_
  have et : taskOf v.key (Engine.honestPart e).t = .keygen (Z.com ρ) := congrArg (taskOf v.key) he
  have rd := ready (Q := Q) (sid := v.sid) fit hd ⟨0, 0, 0, 0, 0, 0, 0⟩
  rw [← et] at rd
  have h1 := (K.law_step layout (K.handOver v e _) _).symm.trans (rfl : _ = distM 0 ((K.after layout).upper.enter v e _)) ▸ hr
  have h2 (w : K.St) (h : Takes Q C w.1.1.shared.1.1 v.sid (taskOf v.key e.t)) : K.handOver v e w =
      sample (handed v (Engine.honestPart e)) >>= fun f => pure (some (), ({ w.1.1 with shared := (({ w.1.1.shared.1.1.name Q (· ∈ C) v.sid
        (taskOf v.key e.t) ⟨0, 0, 0, 0, 0, 0, 0⟩ with drawn := update w.1.1.shared.1.1.drawn v.sid f }, 0), w.1.1.shared.2) },
          update w.1.2 v.sid (Live e.t (Layout.unlisted e.told))), w.2) :=
    (if_pos trivial).trans (congrArg _ (if_pos h))
  rw [h2 _ rd.1] at h1
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
  obtain ⟨f, -, hf⟩ := (PMF.mem_support_bind_iff ..).1 hy
  cases (PMF.mem_support_pure_iff ..).1 hf
  exact rd.2 f
end MoulinUnaided.Joined.Witness
