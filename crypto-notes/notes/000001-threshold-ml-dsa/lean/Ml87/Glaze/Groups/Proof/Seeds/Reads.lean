import Ml87.Glaze.Centred.Game.Proof.Seeded.Hidden
import Ml87.Glaze.Groups.Statement.Seeds
/-! # Reading the oracles of the deal, and Load -/
noncomputable section
namespace Glaze.Game.Joined.Groups.Sown
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian JointTest Classical Function Seeding
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {α β ι Y : Type} {T : Tab (Ora₄.Ans (ρ := ρ))}

theorem mean_new (z : Ora₄ ρ) (h : T z = none) (φ) :
    mean (lawWith (ro Ora₄.law) (ora z) T) φ = mean z.law fun v => φ (v, update T z (some v)) := by
  rw [ora, lawWith_call, ro_none _ h, mean_map]
theorem read_call {z : Ora₄ ρ} {v} (h : T z = some v) : lawWith (ro Ora₄.law) (ora z) T = .pure (v, T) := by
  rw [ora, lawWith_call, ro_some _ h]
/-- `T'` keeps the values of `T`. -/
def Keeps (T T' : Tab (Ora₄.Ans (ρ := ρ))) : Prop := ∀ z v, T z = some v → T' z = some v
theorem keeps_run (p : Drawing ρ α) {r} (hr : r ∈ (lawWith (ro Ora₄.law) p T).support) : Keeps T r.2 := fun z v e =>
  lawWith_inv (Inv := fun T => T z = some v) (fun x s h r hr => by
    obtain ⟨a, b⟩ := mem_ro _ hr
    rw [a]; by_cases c : z = x
    · subst c; rw [update_self, b v h]
    · rwa [update_of_ne c]) p e r hr
theorem holds_call (z : Ora₄ ρ) {r} (hr : r ∈ (lawWith (ro Ora₄.law) (ora z) T).support) : r.2 z = some r.1 := by
  rw [ora, lawWith_call] at hr; rw [(mem_ro _ hr).1, update_self]
theorem holds_every [Fintype ι] {f : ι → Drawing ρ β} (Q : ι → β → Tab (Ora₄.Ans (ρ := ρ)) → Prop)
    (mono : ∀ i b T T', Keeps T T' → Q i b T → Q i b T') (h : ∀ i T, ∀ r ∈ (lawWith (ro Ora₄.law) (f i) T).support, Q i r.1 r.2)
    {r} (hr : r ∈ (lawWith (ro Ora₄.law) (every f) T).support) (i : ι) : Q i (r.1 i) r.2 := by
  have all (n) (e : Fin n → ι) (T) : ∀ r ∈ (lawWith (ro Ora₄.law) (each n fun k => f (e k)) T).support, ∀ k, Q (e k) (r.1 k) r.2 := by
    induction n generalizing T with
    | zero => exact fun _ _ k => k.elim0
    | succ n ih =>
      intro r hr k
      obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
      rw [mem_lawWith_pure.1 hr]
      cases k using Fin.cases with
      | zero => have k := keeps_run _ hy; exact mono _ _ _ _ k (h _ _ x hx)
      | succ k => exact ih (fun k => e k.succ) _ y hy k
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
  simpa using all _ _ T x hx (Fintype.equivFin ι i)
/-- Two loops agree from tables that keep the values of `T₀`, if their rounds do. -/
theorem every_congr [Fintype ι] {f g : ι → Drawing ρ β} {T₀ : Tab (Ora₄.Ans (ρ := ρ))}
    (h : ∀ i T, Keeps T₀ T → lawWith (ro Ora₄.law) (f i) T = lawWith (ro Ora₄.law) (g i) T) :
    lawWith (ro Ora₄.law) (every f) T₀ = lawWith (ro Ora₄.law) (every g) T₀ := by
  have all (n) (e : Fin n → ι) (T) (k : Keeps T₀ T) :
      lawWith (ro Ora₄.law) (each n fun j => f (e j)) T = lawWith (ro Ora₄.law) (each n fun j => g (e j)) T := by
    induction n generalizing T with
    | zero => rfl
    | succ n ih =>
      refine ext_mean fun φ => ?_
      simp only [each_succ, mean_lawWith_seq, h _ T k]
      refine mean_congr _ fun r hr => ?_
      rw [ih (fun j => e j.succ) r.2 fun z v a => keeps_run _ hr z v (k z v a)]
  rw [every, every, lawWith_map, lawWith_map, all _ _ _ fun _ _ => id]
theorem law_every [Fintype ι] {f : ι → Drawing ρ β} (place : Ora₄ ρ → Option ι) {L : ι → PMF Y} {g : ι → Y → β} {c : ι → Y → Tab Ora₄.Ans}
    (h : ∀ i T, (∀ z, place z = some i → T z = none) → lawWith (ro Ora₄.law) (f i) T =
      (L i).map fun y => (g i y, atop (place · = some i) (c i y) T))
    (T : Tab Ora₄.Ans) (hT : ∀ z, place z ≠ none → T z = none) (φ) : mean (lawWith (ro Ora₄.law) (every f) T) φ =
      mean (indep L) fun y => φ (fun i => g i (y i), fun z => (place z).elim (T z) fun i => c i (y i) z) := by
  let e := Fintype.equivFin ι
  have apart (j k z) (a : place z = some (e.symm j)) (b : place z = some (e.symm k)) : j = k :=
    e.symm.injective (Option.some.inj (a.symm.trans b))
  rw [every, mean_lawWith_map, law_each (P := fun k z => place z = some (e.symm k)) apart (fun k => h _) T
    fun k z a => hT z (by simp [a]), indep, mean_map, mean_map]
  refine congrArg _ (funext fun y => congrArg φ (Prod.ext (funext fun i => by simp [e]) (funext fun z => ?_)))
  rcases a : place z with _ | i
  · simp [laid, a]
  · simp only [laid_of apart _ _ (show place z = some (e.symm (e i)) by simp [a]), Equiv.symm_apply_apply]
    rw [a]; rfl

/-- The table holds the root and the copy of `x` under the seeds `l`. -/
def Copied (l : SeedList ρ) (x : Copy ρ) (v : Pair) (T : Tab (Ora₄.Ans (ρ := ρ))) : Prop :=
  ∃ k, T (.root x.window (under l x.window)) = some k ∧ T (.copy x k) = some v
theorem holds_copied (l : SeedList ρ) (x : Copy ρ) (T) : ∀ r ∈ (lawWith (ro Ora₄.law) (copied l x) T).support, Copied l x r.1 r.2 := by
  intro r hr
  obtain ⟨k, hk, hr⟩ := mem_lawWith_seq.1 hr
  exact ⟨k.1, keeps_run _ hr _ _ (holds_call _ hk), holds_call _ hr⟩
theorem holds_copies (l : SeedList ρ) {r} (hr : r ∈ (lawWith (ro Ora₄.law) (every (copied l)) T).support) (x) : Copied l x (r.1 x) r.2 :=
  holds_every (Copied l) (fun _ _ _ _ k ⟨a, b, c⟩ => ⟨a, k _ _ b, k _ _ c⟩) (holds_copied l) hr x
theorem under_handed (s : SeedTable ρ) {i : Party ρ} {G : Finset (Party ρ)} (h : i ∈ G) :
    under (handed s i) G = under (entire s) G := funext fun H => by
  simp only [under, handed]
  by_cases c : #G = 1
  · obtain ⟨j, rfl⟩ := card_eq_one.1 c
    obtain rfl := mem_singleton.1 h
    by_cases e : H = {i} <;> simp [e]
  · by_cases e : #H = ρ.h ∧ G ⊆ H
    · simp [c, e, e.2 h]
    · simp only [if_neg c, if_neg e]
theorem of_random {p : Drawing ρ α} {a : α} (h : a ∈ ((Env.random Ora₄.law).law p).support) :
    ∃ T, (a, T) ∈ (lawWith (ro Ora₄.law) p fun _ => none).support := by
  rw [Env.law_random, lazy_eq_lawWith, PMF.mem_support_map_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r.2, hr⟩
theorem _root_.Glaze.Game.Joined.loads : Loads := by
  intro ρ _ i x hi r hr
  obtain ⟨T, hr⟩ := of_random hr
  obtain ⟨d, hd, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨v, hv, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨rfl, -⟩ := Prod.mk.inj (mem_lawWith_pure.1 hr)
  obtain ⟨m, -, hd⟩ := mem_lawWith_seq.1 hd
  obtain ⟨y, -, hd⟩ := mem_lawWith_seq.1 hd
  obtain ⟨n, hn, hd⟩ := mem_lawWith_seq.1 hd
  obtain ⟨ψ, hψ, hd⟩ := mem_lawWith_seq.1 hd
  obtain rfl := mem_lawWith_pure.1 hd
  obtain ⟨k, a, b⟩ := holds_copies _ hn x
  have kp := keeps_run _ hψ
  rw [copied, under_handed _ hi, lawWith_seq, read_call (kp _ _ a), PMF.pure_bind, read_call (kp _ _ b), PMF.mem_support_pure_iff] at hv
  rw [hv]

end Glaze.Game.Joined.Groups.Sown
