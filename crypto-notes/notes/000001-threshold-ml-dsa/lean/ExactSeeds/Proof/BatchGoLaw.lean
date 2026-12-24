import ExactSeeds.Proof.BatchPut
import ExactSeeds.Proof.BatchDraw
/-! # The wires of a batch that goes on have the distribution that the functionality gives -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Function ExactSeeds.Protocol ExactSeeds.Batch
open Common hiding law
open LowerBounds.Exact (law)
open scoped ENNReal

variable {N : ℕ} {G : Program N} {Δ : Dealing G}
/-- The wires after a batch with the note `z`, from its parts, summands, residues, rest and masks. -/
def leaves (z : Note Δ) (h : Held Δ.rule) (k : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ) (g : ℕ → Gate) (ξ : Residues) (κ : Δ.Rest)
    (ζ : ℕ → PerSlot Fp) : Held Δ.rule := put G.slots z.A h z.b z.r k f (Δ.known z.pieces).named g
  (z, ⟨k, f, noncesOf h z.b z.r k f, g⟩, { ξ with mask := 0 }, κ) ζ
theorem run_done (hG : G.Sound) {z : Note Δ} {o : Opened} (seen : z.seen = o.upTo z.Has) (fit : Fit z o) {y : ℕ → Vec 5 ℤ}
    {ξ : Residues} (κ : Δ.Rest) (e : openedBy (z.start y) ξ = o) (d : ∀ F, z.Has F) :
    (∀ F, (z.run y ξ κ).True F) ∧ (z.run y ξ κ).opened = z.seen := by
  have t (F) := run_true hG fit κ e F (d F)
  exact ⟨t, by rw [opened_eq hG t, seen, upTo_all _ d]; exact e⟩
theorem after_far (s : Start G) {o : Opened} {y : Parts × Residues} (hy : y ∈ (after s o).support) {i : ℕ}
    (hi : s.r.gates ≤ i) : y.1.2.2 i = 0 := by
  simp only [after, ideal_eq, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at hy
  obtain ⟨v, ⟨k, -, f, -, g, hg, ζ, -, rfl⟩, ξ, -, rfl⟩ := hy
  exact many_support hg hi

theorem swap_pairs {α β γ δ : Type} (p : PMF α) (q : PMF β) (p' : PMF γ) (q' : PMF δ) (g : α → β → γ → δ → ℝ≥0∞) :
    (mean p fun a => mean q fun b => mean p' fun c => mean q' fun d => g a b c d) =
      mean p' fun c => mean q' fun d => mean p fun a => mean q fun b => g a b c d := by
  have this (a : α) : (mean q fun b => mean p' fun c => mean q' fun d => g a b c d) =
      mean p' fun c => mean q' fun d => mean q fun b => g a b c d := by
    rw [mean_comm]; exact congrArg _ (funext fun c => mean_comm ..)
  simp only [this]
  rw [mean_comm]; exact congrArg _ (funext fun c => mean_comm ..)
theorem mean_coins (z : Note Δ) (o : Opened) (m : Made) (φ : Note Δ × Made × Residues × Δ.Rest → ℝ≥0∞) :
    mean (Δ.rule.coins (z, o) m) φ =
    mean (many z.r.kept (nonce 3) 0) fun k => mean (many z.r.fresh (nonce 2) 0) fun f => mean (redraw G (z.start m.nonces) o
      (if ∀ F, z.Has F then o.parts G z.r m.kept m.fresh m.gates else o.parts G z.r k f m.gates)) fun ξ =>
      mean (Δ.rest z.r) fun κ => φ (z, m, { ξ with mask := 0 }, κ) := by
  refine (mean_bind' (β := Note Δ × Made × Residues × Δ.Rest) (ideal G z.r) _ φ).trans ?_
  simp only [ideal_eq, mean_bind', mean_bind, mean_pure', mean_pure, mean_const]
theorem go_law (batch : BatchLaw) (hG : G.Sound) {z : Note Δ} {o : Opened} (m : o ∈ (openings G z.r).support)
    (seen : z.seen = o.upTo z.Has) (fit : Fit z o) (h : Held Δ.rule) (Φ : Held Δ.rule → ℝ≥0∞) :
    (mean (after (z.start (heldParts h z.r)) o) fun y => mean (Δ.rest z.r) fun κ =>
      mean (many z.r.kept (nonce 3) 0) fun k' => mean (many z.r.fresh (nonce 2) 0) fun f' =>
        Φ (leaves z h (mixed z .kept (z.run (heldParts h z.r) y.2 κ).kept k')
          (mixed z .fresh (z.run (heldParts h z.r) y.2 κ).fresh f') y.2.hidden y.2 κ y.2.mask)) =
    mean (many z.r.kept (nonce 3) 0) fun k => mean (many z.r.fresh (nonce 2) 0) fun f => mean (many z.r.gates (unif Gate) 0) fun g =>
      mean (Δ.rule.coins (z, o) ⟨k, f, noncesOf h z.b z.r k f, g⟩) fun ω => mean (law (masks G.slots z.r)) fun ζ =>
        Φ (put G.slots z.A h z.b z.r k f (Δ.known z.pieces).named g ω ζ) := by
  let s := z.start (heldParts h z.r)
  let Ψ (p : Parts) (k f g ζ) := mean (redraw G s o p) fun ξ => mean (Δ.rest z.r) fun κ => Φ (leaves z h k f g ξ κ ζ)
  let K := many z.r.kept (nonce 3) 0; let F := many z.r.fresh (nonce 2) 0
  let H := many z.r.gates (unif Gate) 0; let M := law (masks G.slots z.r)
  let pick {α : Type} (p : ℕ → Option α) (v : ℕ → α) (i : ℕ) : α := if ∀ F, z.Has F then (p i).getD (v i) else v i
  trans mean K fun k => mean F fun f => mean H fun g => mean M fun ζ => mean K fun k' => mean F fun f' =>
      Ψ (o.parts G z.r k f g) (pick (o.parts G z.r k f g).1 k') (pick (o.parts G z.r k f g).2.1 f') g ζ
  · refine (mean_congr (after s o) (g' := fun y => mean (Δ.rest z.r) fun κ => mean K fun k' => mean F fun f' =>
      Φ (leaves z h (pick y.1.1 k') (pick y.1.2.1 f') y.1.2.2 y.2 κ y.2.mask)) fun y hy => ?_).trans ?_
    · obtain ⟨a, b⟩ := after_fits batch hG s m hy
      refine congrArg _ (funext fun κ => congrArg _ (funext fun k' => congrArg _ (funext fun f' => ?_)))
      rw [← b]
      by_cases d : ∀ F, z.Has F
      · have t := (run_done hG seen fit κ a d).1
        have gives (P i) (hP : P ≠ .low) : z.Gives P i ↔ (openedBy s y.2).Fills G s.r P i := by
          rw [Note.Gives, seen, upTo_all _ d, a]
          exact ⟨fun c => c.2.1, fun c => ⟨d, c, fun e => (hP e).elim⟩⟩
        congr 2 <;> funext i
        · simp only [mixed, pick, if_pos d, partsBy, Opened.parts, gives .kept i nofun, kept_eq hG (t _)]
          split_ifs <;> rfl
        · simp only [mixed, pick, if_pos d, partsBy, Opened.parts, gives .fresh i nofun, fresh_eq hG (t _)]
          split_ifs <;> rfl
      · congr 2 <;> funext i <;> simp only [mixed, pick, if_neg d] <;> exact if_neg fun c => d c.1
    · simp only [after, ideal_eq, mean_bind', mean_bind, mean_pure', mean_pure]
      refine congrArg _ (funext fun k => congrArg _ (funext fun f => congrArg _ (funext fun g => congrArg _ (funext fun ζ => ?_))))
      simp only [mean_comm (Δ.rest z.r) K, mean_comm (Δ.rest z.r) F]
      rw [mean_comm]
      exact congrArg _ (funext fun k' => mean_comm ..)
  symm
  trans mean K fun k => mean F fun f => mean H fun g => mean K fun k' => mean F fun f' => mean M fun ζ =>
      Ψ (if ∀ F, z.Has F then o.parts G z.r k f g else o.parts G z.r k' f' g) k f g ζ
  · refine congrArg (mean K) (funext fun k => congrArg (mean F) (funext fun f => congrArg (mean H) (funext fun g => ?_)))
    have c : z.start (noncesOf h z.b z.r k f) = s := by simp only [s, Note.start, carried_nonces]
    refine (mean_coins ..).trans ?_
    rw [c]
    refine congrArg _ (funext fun k' => congrArg _ (funext fun f' => ?_))
    exact (congrArg _ (funext fun ξ => mean_comm ..)).trans (mean_comm ..)
  symm
  by_cases d : ∀ F, z.Has F
  · simp only [if_pos d, mean_const]
    let Θ (k f) := mean H fun g => mean M fun ζ => Ψ (o.parts G z.r k f g) k f g ζ
    have e (k k' : ℕ → Vec 3 ℤ) (f f' : ℕ → Vec 2 ℤ) (g) : o.parts G z.r k f g = o.parts G z.r (fun i => if o.Fills G z.r .kept i then k i else k' i)
        (fun i => if o.Fills G z.r .fresh i then f i else f' i) g := by
      unfold Opened.parts
      congr 2 <;> funext i <;> exact if_ctx_congr Iff.rfl (fun c => congrArg _ (if_pos c).symm) fun _ => rfl
    have p {α : Type} (c : ℕ → Prop) (v v' : ℕ → α) :
        pick (fun i => if c i then some (v i) else none) v' = fun i => if c i then v i else v' i := by
      funext i; simp only [pick, if_pos d]; split_ifs <;> rfl
    rw [← mean_many_merge _ _ _ (o.Fills G z.r .kept) fun k => mean F (Θ k)]
    refine congrArg _ (funext fun k => ?_)
    refine Eq.trans ?_ (congrArg (mean K) (funext fun k' => mean_many_merge _ _ _ (o.Fills G z.r .fresh) (Θ _)))
    rw [mean_comm K F]
    refine congrArg _ (funext fun f => ?_)
    simp only [mean_comm M K, mean_comm M F, mean_comm H K, mean_comm H F]
    refine congrArg _ (funext fun k' => congrArg _ (funext fun f' => congrArg _ (funext fun g => congrArg _ (funext fun ζ => ?_))))
    rw [← e, ← p _ k k', ← p _ f f']; rfl
  · have p {α : Type} (v : ℕ → Option α) (v' : ℕ → α) : pick v v' = v' := funext fun i => if_neg d
    simp only [if_neg d, p]
    simp only [mean_comm M K, mean_comm M F, mean_comm H K, mean_comm H F]
    exact swap_pairs ..
end ExactSeeds.Proof.Batch
