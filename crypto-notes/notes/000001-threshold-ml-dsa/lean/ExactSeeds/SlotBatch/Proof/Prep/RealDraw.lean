import ExactSeeds.SlotBatch.Proof.Prep.RealAlike
/-! # A batch that goes on fixes the residues, with the distribution that the openings leave -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof.Sim
open Classical Finset Function ExactSeeds.SlotBatch.Proof.Batch
open Batch hiding pick
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (known pick User Adv Both Hash user adversary func)
open scoped BigOperators ENNReal

variable {N : ℕ} {B : Batch.Program N} {Δ : Dealing B}
theorem draw_core (hB : B.Sound) {Q E : Type} {R : Q → Type} (g : (x : Q) → E → PMF (R x × E)) (e : E) {z : Note Δ} {o : Opened}
    (ho : o ∈ (openings B z.r).support) (h : Held Δ.rule) (named : ℕ → Vec 6 ℤ) (ψ : Held Δ.rule × E → ℝ≥0∞)
    (Φ : Residues → Δ.Rest → ℝ≥0∞)
    (good : ∀ k f g (ξ : Residues) κ ζ, openedBy (z.start (heldParts h z.r)) { ξ with mask := ζ } = o →
      ((∀ F, z.Has F) → partsBy (z.start (heldParts h z.r)) { ξ with mask := ζ } = o.parts B z.r k f g) →
      ψ (put B.slots z.A h z.b z.r k f named g (z, ⟨k, f, noncesOf h z.b z.r k f, g⟩, { ξ with mask := 0 }, κ) ζ, e) =
        Φ { ξ with mask := ζ } κ) :
    mean (lawWith g ((trueValues (Q := Q) (R := R) N Δ.rule B.slots z.A 0).go z.b z.r (z, o) named h) e) ψ =
      mean (after (z.start (heldParts h z.r)) o) fun w => mean (Δ.rest z.r) (Φ w.2) := by
  let s := z.start (heldParts h z.r)
  let K := many z.r.kept (nonce 3) 0; let F := many z.r.fresh (nonce 2) 0
  let H := many z.r.gates (unif Gate) 0; let M := LowerBounds.Exact.law (masks B.slots z.r)
  let Ψ (p : Parts) (k f g ζ) := mean (redraw B s o p) fun ξ => mean (Δ.rest z.r) fun κ =>
    ψ (put B.slots z.A h z.b z.r k f named g (z, ⟨k, f, noncesOf h z.b z.r k f, g⟩, { ξ with mask := 0 }, κ) ζ, e)
  trans mean K fun k => mean F fun f => mean H fun g => mean K fun k' => mean F fun f' => mean M fun ζ =>
      Ψ (if ∀ F, z.Has F then o.parts B z.r k f g else o.parts B z.r k' f' g) k f g ζ
  · refine (congrArg (fun p => mean (lawWith g p e) ψ) (true_go ..)).trans ?_
    simp only [lawWith_several, lawWith_masks, lawWith_sample_seq, mean_bind, mean_lawWith_pure]
    refine congrArg (mean K) (funext fun k => congrArg (mean F) (funext fun f => congrArg (mean H) (funext fun g => ?_)))
    have c : z.start (noncesOf h z.b z.r k f) = s := by simp only [s, Note.start, carried_nonces]
    refine (mean_coins ..).trans ?_
    rw [c]
    refine congrArg _ (funext fun k' => congrArg _ (funext fun f' => ?_))
    exact (congrArg _ (funext fun ξ => mean_comm ..)).trans (mean_comm ..)
  trans mean (ideal B z.r) fun v => mean K fun k' => mean F fun f' => Ψ (o.parts B z.r v.1 v.2.1 v.2.2.1)
    (if ∀ F, z.Has F then v.1 else k') (if ∀ F, z.Has F then v.2.1 else f') v.2.2.1 v.2.2.2
  · simp only [ideal_eq, mean_bind, mean_pure]
    by_cases d : ∀ F, z.Has F
    · simp only [if_pos d, mean_const]; rfl
    · simp only [if_neg d]
      simp only [mean_comm (LowerBounds.Exact.law (masks B.slots z.r)) K, mean_comm (LowerBounds.Exact.law (masks B.slots z.r)) F,
        mean_comm (many z.r.gates (unif Gate) 0) K, mean_comm (many z.r.gates (unif Gate) 0) F, mean_comm H K, mean_comm H F]
      exact swap_pairs ..
  · simp only [after, mean_bind', mean_pure']
    refine mean_congr _ fun v hv => ?_
    refine Eq.trans (congrArg _ (funext fun k' => ?_)) (mean_const K _)
    refine Eq.trans (congrArg _ (funext fun f' => ?_)) (mean_const F _)
    refine mean_congr _ fun ξ hξ => congrArg _ (funext fun κ => ?_)
    have m : (o.parts B z.r v.1 v.2.1 v.2.2.1, { ξ with mask := v.2.2.2 }) ∈ (after s o).support := by
      simp only [after, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff]
      exact ⟨v, hv, ξ, hξ, rfl⟩
    obtain ⟨a, b⟩ := after_fits ExactSeeds.SlotBatch.Proof.batchLaw hB s ho m
    exact good _ _ _ ξ κ _ a fun d => by rw [if_pos d, if_pos d]; exact b
theorem handed_ext {x y : Handed} (a : x.kept = y.kept) (b : x.fresh = y.fresh) (c : x.w1 = y.w1) (d : x.slot = y.slot)
    (e : x.gate = y.gate) (f : x.scaled = y.scaled) : x = y := by cases x; cases y; congr
/-- With true ties, the wires of the functionality are those of the circuits, where they give output. -/
theorem cut_eq (hB : B.Sound) {z : Note Δ} {o : Opened} (zb : z.b = 0) (seen : z.seen = o.upTo z.Has) (fit : Fit z o)
    (d : ∀ F, z.Has F) (h : Held Δ.rule) {k f g} {ξ : Residues} (κ : Δ.Rest) (a : openedBy (z.start (heldParts h z.r)) ξ = o)
    (b : partsBy (z.start (heldParts h z.r)) ξ = o.parts B z.r k f g) :
    (held z.A (put B.slots z.A h z.b z.r k f (Δ.known z.pieces).named g
      (z, ⟨k, f, noncesOf h z.b z.r k f, g⟩, { ξ with mask := 0 }, κ) ξ.mask)).cut B z.r z.Gives =
      (computed (z.run (heldParts h z.r) ξ κ)).cut B z.r z.Gives := by
  obtain ⟨t, op⟩ := run_done hB seen fit κ a d
  generalize hx : z.run (heldParts h z.r) ξ κ = x at t op
  have H := ExactSeeds.SlotBatch.Proof.hands N B x hB t
  have gives {P i} (c : z.Gives P i) : x.opened.Gives B x.b x.r P i := by rw [op, ← hx]; exact c.2
  have fills {P i} (c : z.Gives P i) : o.Fills B z.r P i := by have := c.2.1; rwa [seen, upTo_all _ d] at this
  have ek {i} (c : z.Gives .kept i) : k i = x.kept i := by
    have := congrFun (congrArg Prod.fst b) i
    simp only [partsBy, Opened.parts, a, show (z.start (heldParts h z.r)).r = z.r from rfl, if_pos (fills c)] at this
    rw [kept_eq hB (t _), ← hx]; exact (Option.some.inj this).symm
  have ef {i} (c : z.Gives .fresh i) : f i = x.fresh i := by
    have := congrFun (congrArg (·.2.1) b) i
    simp only [partsBy, Opened.parts, a, show (z.start (heldParts h z.r)).r = z.r from rfl, if_pos (fills c)] at this
    rw [fresh_eq hB (t _), ← hx]; exact (Option.some.inj this).symm
  have mk : mixed z .kept x.kept k = k := funext fun i => by unfold mixed; split_ifs with c; exacts [(ek c).symm, rfl]
  have mf : mixed z .fresh x.fresh f = f := funext fun i => by unfold mixed; split_ifs with c; exacts [(ef c).symm, rfl]
  have en {a} (c : z.Gives .low a) : noncesOf h z.b z.r k f a = x.nonce a := by
    have := nonce_mixed (h := h) (ξ := ξ) (κ := κ) k f c
    rwa [hx, mk, mf] at this
  have er : z.run (noncesOf h z.b z.r k f) ξ κ = x := by rw [← hx, Note.run, Note.run, Note.start, Note.start, carried_nonces]
  have xA : x.A = z.A := hx ▸ rfl
  have xξ : x.ξ = ξ := hx ▸ rfl
  have here0 {α : Type} (new : ℕ → α) (old) (i) : here z.b new old (0, i) = new i := if_pos zb.symm
  refine handed_ext (funext fun i => if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl)
    (funext fun i => if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl) (funext fun i => if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl)
    (funext fun i => funext fun P => funext fun j => if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl)
    (funext fun i => if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl) (funext fun i => if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl)
  · exact (congrArg modq ((here0 ..).trans (ek c))).trans (funext fun t => ((H.1 i (gives c)).2 t).1.symm)
  · exact (congrArg modq ((here0 ..).trans (ef c))).trans (funext fun t => ((H.2.1 i (gives c)).2 t).1.symm)
  · show tops (z.A.app (modq _)) = x.w1 i
    rw [(H.2.2.1 i (gives c)).2.2, xA, ← en c, noncesOf, if_pos (show i < z.r.attempts.length from c.2.1.1), zb]; rfl
  · refine (congrFun (congrFun (here0 ..) P) j).trans (Eq.symm ?_)
    show x.slot P i j = _
    have e := c.1
    cases P
    · rw [((H.2.2.1 _ (gives e)).1 j c.2).2, ← en e, xA, xξ]
      conv_lhs => enter [6, 2, 2]; rw [← er]
      generalize noncesOf h z.b z.r k f = m
      simp only [slotsOf, Dealing.rule]
      generalize z.A.app (modq (m i)) = w
      have : univ.filter (fun t => (spotsW w t).1 ≠ .far) = univ.filter fun t => kindW (w t) ≠ .far :=
        filter_congr fun _ _ => by simp only [spotsW]
      rw [this]
      rfl
    · rw [((H.1 _ (gives e)).1 j c.2).2, ← ek e, xξ]
      conv_lhs => enter [6, 2, 2]; rw [← er]
      rfl
    · rw [((H.2.1 _ (gives e)).1 j c.2).2, ← ef e, xξ]
      conv_lhs => enter [6, 2, 2]; rw [← er]
      rfl
  · show modq (here z.b (fun i p => ((g i p).val : ℤ) + (Δ.known z.pieces).named i p) h.gate (0, i)) = x.gate i
    rw [here0]
    funext p
    rw [gate_eq x (hx ▸ c), xξ, show g = ξ.hidden from (congrArg (·.2.2) b).symm, ← hx]; rfl
  · have lt : i < z.r.attempts.length := c.2.1.1
    funext p
    show 4190208 - 16 * z.A.app (modq _) p = x.diff i p + x.ξ.round i p
    rw [Run.diff, if_pos (hx ▸ lt), sub_add_cancel, (H.2.2.1 i (gives c)).2.1, xA, ← en c, noncesOf, if_pos lt, zb]; rfl
end ExactSeeds.SlotBatch.Prep.Proof.Sim
