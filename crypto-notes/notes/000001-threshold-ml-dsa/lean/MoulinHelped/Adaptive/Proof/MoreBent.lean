import MoulinHelped.Adaptive.Proof.MoreDefs
import MoulinHelped.Adaptive.Proof.PatchTailDefs
/-! # Points that move by a polynomial with no value at the secrets stay sound -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {d : Transcript G} {x x' : Bool → Party G → Vals} {c : Bool → ℕ → Vals}

theorem curve_less (f : ℕ) (m : ℕ × ℕ) (c c' : ℕ → Vals) (e : ℕ) : curve f (fun k => c' k - cut m (c k)) e = curve f c' e - cut m (curve f c e) := by
  simp only [curve, smul_sub, sum_sub_distrib, ← cutL_apply, map_sum, map_smul]
theorem curve_minus (f : ℕ) (c c' : ℕ → Vals) (e : ℕ) : curve f (fun k => c' k - c k) e = curve f c' e - curve f c e := by
  simp only [curve, smul_sub, sum_sub_distrib]
section
variable [Bad]
theorem through_bend (hG : G.Ok) {u : Finset (Party G)} {ρ f : ℕ} (hu : u ⊆ G.members ρ) (hf : f + 1 ≤ #u) {v v' : Party G → Vals} {c : ℕ → Vals}
    (e : ∀ i ∈ u, v' i = v i + curve f c (G.point i)) (p : ℕ) : through G.point u v' p = through G.point u v p + curve f c p := by
  rw [through_congr' _ e, through_add_fn, through_on hG hu hf (fun _ _ => rfl)]
theorem soundOn_bend (hG : G.Ok) (ht : d.task.Ok) (hn : d.task.receivers = ∅) {Q : Plan} (zero : ∀ b, curve d.task.f (c b) 0 = 0)
    (e : ∀ b, ∀ i ∈ d.task.dealtTo b, i ∉ G.corrupt → x' b i = x b i + curve d.task.f (c b) (G.point i)) (h : Q.SoundOn d x') : Q.SoundOn d x := by
  have key (b) : through G.point (d.task.core b) (x' b) 0 = through G.point (d.task.core b) (x b) 0 := by
    rw [through_bend hG ((core_sub _ b).trans (sdiff_subset.trans ((seats_subset_old hn b).trans (old_subset ht))))
      (by rw [core_card hG ht, degree_of ht b (.inr hn)]; exact .inr hn) (fun i hi => have m := mem_sdiff.1 (core_sub _ b hi); e b i (List.mem_toFinset.1 m.1) m.2),
      zero, add_zero]
  refine ⟨fun b => ?_, by simpa only [key] using h.2⟩
  obtain ⟨c', hc⟩ := h.1 b
  exact ⟨fun k => c' k - c b k, fun i hi hC => by rw [curve_minus, ← hc i hi hC, e b i hi hC, add_sub_cancel_right]⟩
theorem packed_bend (ht : Packed.Ok d.task)
    (zero : ∀ b s, s = 0 ∨ b = false ∧ s < d.task.slots → curve (Packed.degree d.task b) (c b) (Packed.slotAt s) = 0)
    (e : ∀ b, ∀ i ∈ Packed.dealtTo d.task b, i ∉ G.corrupt → x' b i = x b i + curve (Packed.degree d.task b) (c b) (G.point i))
    (h : Packed.Sound d x') : Packed.Sound d x := by
  have key (b s) (hs : s = 0 ∨ b = false ∧ s < d.task.slots) : through G.point (Packed.core d.task b) (x' b) (Packed.slotAt s) =
      through G.point (Packed.core d.task b) (x b) (Packed.slotAt s) := by
    have k := Packed.core_facts ht b
    rw [through_bend ht.setup (k.1.trans (sdiff_subset.trans ((Packed.seats_sub b).trans (old_subset ht.task)))) k.2.ge
      (fun i hi => have m := mem_sdiff.1 (k.1 hi); e b i (List.mem_toFinset.1 m.1) m.2), zero b s hs, add_zero]
  have vals : Packed.values d.task x' = Packed.values d.task x := by
    funext b m
    have a := key true 0 (.inl rfl)
    have a' := key false (m % d.task.slots) (.inr ⟨rfl, Nat.mod_lt _ (Nat.pos_of_ne_zero ht.packed)⟩)
    simp only [Packed.values, a']
    exact if_congr Iff.rfl (congrArg (fun v : Vals => (v m).1) a) rfl
  refine ⟨fun b => ?_, vals ▸ h.2⟩
  obtain ⟨c', hc⟩ := h.1 b
  exact ⟨fun k => c' k - cut (Packed.place d.task b 11, (Packed.count d.task b).2 - 16) (c b k), fun i hi hC => by
    rw [curve_less, ← hc i hi hC, e b i hi hC]; simp only [← cutL_apply, map_add, add_sub_cancel_right]⟩
end
/-- The draws before a bend are sound if those after it are. -/
theorem sound_bent {X : Scene G} {u u' : Coins G} (due : Patch.Due D j X) (bent : Patch.Bent D X u u')
    (h : @Scene.Sound (Bad.of D) G X (u'.T, u'.dith)) : @Scene.Sound (Bad.of D) G X (u.T, u.dith) := by
  let _ := Bad.of D
  choose c _ zero e using bent
  refine ⟨fun h0 hn => ?_, fun hk => ?_⟩
  · simp only [if_pos h0] at zero e
    exact soundOn_bend due.okD due.ok hn (fun b => zero b 0 (.inl rfl)) (fun b i hi hC => e b i hi (by simpa using hC)) (h.1 h0 hn)
  · simp only [if_neg hk] at zero e
    exact packed_bend ⟨due.okD, due.ok, hk⟩ zero (fun b i hi hC => e b i hi (by simpa using hC)) (h.2 hk)
end MoulinHelped.Adaptive.More
