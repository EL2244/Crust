import ExactSeeds.SlotBatch.Proof.RedrawDigit
/-! # The written draw has the conditional distribution -/
noncomputable section
namespace ExactSeeds.SlotBatch.Proof.Batch
open Classical Finset ExactSeeds.Lines ExactSeeds.SlotBatch.Batch
open Common hiding shown law
open LowerBounds.Exact (law law_bind law_pure)
open ExactSeeds.Proof.Batch (Scaled scaled_given scaled_point scaled_unif_point scaled_lines scaled_sub scaled_uses withTop_eq
  shown_range withShown_eq nonce_back digit_iff)
open scoped BigOperators ENNReal
variable {N : ℕ} {G : Program N} (s : Start G) (ξ : Residues)

/-- The value from which the rounding lines of attempt `a` are subtracted. -/
def roundTo (y : ℕ → Fq) (a : ℕ) : Vec 6 Fq := fun k => 4190208 - 16 * s.A.app (modq (nonceAt s (openedBy s ξ) y a)) k
/-- The value from which the drawn residues of gate `g` are subtracted. -/
def drawnTo (g : ℕ) : Vec 6 Fq := fun k =>
  ∑ e, ((Function.update (s.known.summand g k) (s.known.lacks g k) (ξ.hidden g k) (some e)).val : Fq)

/-- Residues open the same and make the same parts exactly if each family fits, one after the other. -/
theorem event_iff (hG : G.Sound) (y x d ζ μ γ) :
    (openedBy s ⟨y, x, d, ζ, μ, γ⟩, partsBy s ⟨y, x, d, ζ, μ, γ⟩) = (openedBy s ξ, partsBy s ξ) ↔
      (∀ l < G.lines s.r, NonceOn s ξ l (y l)) ∧
      (fun a => if a < s.r.attempts.length then roundTo s ξ y a - x a else 0) = (openedBy s ξ).diff ∧
      (∀ u, ∀ l < G.digits s.r u, DigitOn s ξ y u l (d u l)) ∧
      (fun g => if g < s.r.gates then drawnTo s ξ g - μ g else 0) = (openedBy s ξ).sum ∧ γ = ξ.hidden := by
  have diff (a : topOf G s.r y = topOf G s.r ξ.nonce) :
      (fun a => if a < s.r.attempts.length then roundTo s ξ y a - x a else 0) = diffBy s y x := by
    unfold roundTo diffBy
    rw [nonceAt_eq (o := openedBy s ξ) a]
    rfl
  have parts := parts_iff (G := G) (openedBy s ξ) s.r (partOf G s.r y id) (partOf G s.r ξ.nonce id) γ ξ.hidden
  rw [Prod.mk.injEq]
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b, c, e, f⟩ => ?_⟩
  · rw [partsBy, a] at b
    replace b := parts.1 b
    obtain ⟨b, rfl⟩ := b
    have top := congrArg Opened.top a
    exact ⟨(nonce_event s ξ hG y).1 ⟨top, b⟩, (diff top).trans (congrArg Opened.diff a),
      (digit_event s ξ top d).1 ⟨congrArg Opened.digit a, congrArg Opened.theta a⟩, congrArg Opened.sum a, rfl⟩
  · obtain ⟨top, a⟩ := (nonce_event s ξ hG y).2 a
    obtain ⟨c, c'⟩ := (digit_event s ξ top d).2 c
    subst f
    have o : openedBy s ⟨y, x, d, ζ, μ, ξ.hidden⟩ = openedBy s ξ :=
      (Opened.mk.injEq ..).mpr ⟨top, (diff top).symm.trans b, c, c', e⟩
    exact ⟨o, by rw [partsBy, o]; exact parts.2 ⟨a, rfl⟩⟩

theorem scaled_draw (hG : G.Sound) : ∃ c, Scaled (draw G s.r) (fun ξ' => (openedBy s ξ', partsBy s ξ') = (openedBy s ξ, partsBy s ξ))
    c (law (drawAtSpoil s (openedBy s ξ) (partsBy s ξ))) := by
  choose c₁ h₁ using scaled_nonce s ξ hG
  choose c₂ h₂ using scaled_digit s ξ
  obtain ⟨c₃, h₃⟩ := scaled_uses (α := Fp) (G.digits s.r) c₂
  let o := openedBy s ξ
  refine ⟨(∏ l : Fin (G.lines s.r), c₁ l) * (many s.r.attempts.length (unif (Vec 6 Fq)) 0 o.diff * (c₃ *
    (many s.r.gates (unif (Vec 6 Fq)) 0 o.sum * many s.r.gates (unif Gate) 0 ξ.hidden))), fun g => ?_⟩
  simp only [draw_eq, mean_bind, mean_pure, event_iff s ξ hG, ind_and, mul_assoc (ind _), mean_mul, drawAtSpoil, law_bind,
    law_pure]
  refine (scaled_lines h₁).step fun y => ?_
  refine ((scaled_sub _ _ _).step (F' := fun x => mean _ fun d => mean _ fun ζ => g ⟨y, x, d, ζ, _, _⟩) fun x => ?_).trans
    (congrArg _ (mean_pure ..))
  refine Eq.trans ?_ (((h₃ _ _ (fun u l hl => h₂ u l hl y) _).trans (congrArg _ (mean_mul ..))).trans (mul_assoc ..).symm)
  refine congrArg _ (funext fun d => congrArg _ ?_)
  rw [← mean_mul]
  refine congrArg _ (funext fun ζ => ?_)
  refine ((scaled_sub _ _ _).step (F' := fun μ => g ⟨y, x, _, ζ, μ, ξ.hidden⟩) fun μ => ?_).trans (congrArg _ (mean_pure ..))
  exact (scaled_point _ _ _).trans (congrArg _ (mean_pure ..))
/-- Openings and parts that the simulator can hold are those of some residues. -/
theorem exists_residues (hG : G.Sound) {o : Opened} (ho : o ∈ (openings G s.r).support) {k f g ζ}
    (h : (k, f, g, ζ) ∈ (ideal G s.r).support) :
    ∃ ξ ∈ (draw G s.r).support, openedBy s ξ = o ∧ partsBy s ξ = o.parts G s.r k f g := by
  have : (o, o.parts G s.r k f g, ζ) ∈ ((draw G s.r).map fun ξ => (openedBy s ξ, partsBy s ξ, ξ.mask)).support := by
    rw [plain_law hG]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨o, ho, (PMF.mem_support_bind_iff _ _ _).2
      ⟨_, h, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
  obtain ⟨ξ, a, e⟩ := (PMF.mem_support_map_iff _ _ _).1 this
  exact ⟨ξ, a, congrArg (·.1) e, congrArg (·.2.1) e⟩
end ExactSeeds.SlotBatch.Proof.Batch

namespace ExactSeeds.SlotBatch.Proof
open Common ExactSeeds.SlotBatch.Batch Batch
theorem written : Written := fun _ _ s hG _ ho _ _ _ _ h => by
  obtain ⟨ξ, a, rfl, e⟩ := exists_residues s hG ho h
  obtain ⟨c, hc⟩ := scaled_draw s ξ hG
  rw [← e, redraw_eq hG, hc.given_eq a rfl]
end ExactSeeds.SlotBatch.Proof

namespace ExactSeeds.SlotBatch.Proof.Batch
open Classical Common ExactSeeds.SlotBatch.Batch
variable {N : ℕ} {G : Program N} {Δ : Dealing G}
/-- Both rules draw the same coins on values that can occur. -/
theorem coins_eq (hG : G.Sound) {z : Note Δ} {o : Opened} {m : Made} (ho : o ∈ (openings G z.r).support)
    (hk : m.kept ∈ (many z.r.kept (nonce 3) 0).support) (hf : m.fresh ∈ (many z.r.fresh (nonce 2) 0).support)
    (hg : m.gates ∈ (many z.r.gates (unif Gate) 0).support) : Δ.written.coins (z, o) m = Δ.rule.coins (z, o) m := by
  refine bind_congr_support (ideal G z.r) fun ⟨k, f, g, ζ⟩ hv => ?_
  simp only [ideal_eq, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hv
  obtain ⟨_, a, _, b, _, -, _, c, rfl, rfl, rfl, rfl⟩ := hv
  have e {k f} (a : k ∈ (many z.r.kept (nonce 3) 0).support) (b : f ∈ (many z.r.fresh (nonce 2) 0).support) :=
    SlotBatch.Proof.written _ G (z.start m.nonces) hG o ho k f m.gates ζ (by
      simp only [ideal_eq, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      exact ⟨_, a, _, b, _, hg, _, c, rfl⟩)
  refine congrArg (· >>= _) ?_
  split_ifs
  exacts [e hk hf, e a b]
end ExactSeeds.SlotBatch.Proof.Batch
