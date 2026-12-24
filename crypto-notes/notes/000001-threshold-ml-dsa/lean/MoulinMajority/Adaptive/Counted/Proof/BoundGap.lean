import Cost.Proof.Gyre.Signer
/-! # Advantages of programs whose distributions lie within a gap -/
noncomputable section
namespace MoulinMajority.Counted.Below
open Common Cost Cost.Gyre
open Cost.Data (code)
open scoped ENNReal
variable {Q Q' β σ : Type} {R : Q → Type} {R' : Q' → Type} [∀ z, Data (R z)] {ρ : ℕ} {e : ℝ} (he : 0 ≤ e)

/-- The distributions of p and p' lie within e of each other, beside each host whose replies have at most ρ bits. -/
def Near (ρ : ℕ) (e : ℝ≥0∞) (p p' : Prog Q R β) : Prop := ∀ (σ : Type) (h : (z : Q) → σ → PMF (R z × σ)) s,
  (∀ z s, ∀ r ∈ (h z s).support, (code r.1).size ≤ ρ) → ∀ U, (lawWith h p s).toOuterMeasure U ≤ (lawWith h p' s).toOuterMeasure U + e
theorem Near.served {e} {p p' : Prog Q R β} (u : Near ρ e p p') {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (short : ∀ x s, Leaves (fun r => (code r.1).size ≤ ρ) (h x s)) (s : σ) : Gap e (p.serve h s) (p'.serve h s) := fun τ g t φ hφ => by
  rw [Common.lawWith_serve, Common.lawWith_serve, avg_map, avg_map]
  refine avg_near (u _ _ _ fun x y r hr => ?_) fun _ => hφ _
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_leaves (short x y.1) _ a ha
theorem out_short (o : Out) : (code o).size ≤ 2 ^ 14 := (Small.out (α := Out) o).trans (by decide +kernel)
theorem Near.gap {e} {p p' : P β} (u : Near (2 ^ 14) e p p') : Gap e p p' := fun _ _ _ _ hφ => avg_near (u _ _ _ fun _ _ _ _ => out_short _) hφ
include he
theorem nma_le {B B' : Ladder.KeyOnly .rom} (h : ∀ i, Near (R := fun _ => Out) (2 ^ 14) (.ofReal e) (B i) (B' i)) :
    World.rom.nma65 true B ≤ World.rom.nma65 true B' + e :=
  have (Γ : SigScheme _ _) (B B' : Γ.PK → P (Bytes × Γ.Sig)) (h : ∀ i, Gap (.ofReal e) (B i) (B' i)) :
    Γ.nma World.rom.env B ≤ Γ.nma World.rom.env B' + e := Gap.pr he (Gap.right Γ.keygen fun k => (h k.1).left fun y => Γ.verify k.1 y.1 y.2) _
  this _ _ _ fun i => (h i).gap
theorem euf_le {L} {B B' : LowBits.Forger .rom (Bytes × Sig)}
    (h : ∀ i, Near (R := Two (fun _ => Out) fun _ => Option Sig) (2 ^ 16) (.ofReal e) (B i) (B' i)) :
    World.rom.euf65 false L B ≤ World.rom.euf65 false L B' + e :=
  have (Γ : SigScheme _ _) (B B' : Γ.Forger _) (h : ∀ k : Γ.PK × Γ.SK, Gap (.ofReal e) ((B k.1).serve (Γ.oracle k.2) []) ((B' k.1).serve (Γ.oracle k.2) [])) :
    Γ.euf World.rom.env B ≤ Γ.euf World.rom.env B' + e := Gap.pr he (Gap.right _ fun k => (h k).left _) _
  this _ _ _ fun k => (h k.1).served (fun
    | .inl _, _ => fun o => (out_short o).trans (by norm_num)
    | .inr m, _ => Cost.Ladder.leaves_bind (fun _ u => u) (sign_short _ L _ _ m)) _
theorem mlwe_le {D D' : World.rom.Distinguisher (Vec 6 Fq)} (h : ∀ a t, Near (R := fun _ => Out) (2 ^ 14) (.ofReal e) (D a t) (D' a t)) :
    World.rom.mlwe65 D ≤ World.rom.mlwe65 D' + 2 * e := by
  have a := Gap.pr he (Gap.right World.rom.matrix fun a => Gap.right (sample Stock.key) fun s => (h a (image a.2 s)).gap) World.rom.env
  have b := Gap.pr he (Gap.right World.rom.matrix fun a => Gap.right (sample (unif _)) fun t => (h a t).gap.symm) World.rom.env
  have (a b : ℝ) : a + e - (b - e) = a - b + 2 * e := by ring
  exact (sub_le_sub a (sub_le_iff_le_add.2 b)).trans_eq (this _ _)
theorem stmsis_le {B B' : Rho × Mat → Vec 6 Fq → P World.Target} (h : ∀ a t, Near (R := fun _ => Out) (2 ^ 14) (.ofReal e) (B a t) (B' a t)) :
    World.rom.stmsis65 B ≤ World.rom.stmsis65 B' + e :=
  Gap.pr he (Gap.right _ fun a => Gap.right _ fun t => (h a t).gap.left _) _
end MoulinMajority.Counted.Below
