import LargeTables.Proof.Join.Mid.Defs
import LargeTables.Proof.Join.Values
import MoulinCores.Proof.Engine.LawCores

/-! # Tools for the laws of a first pass: an exchange of hidden values, and refilled outputs -/
noncomputable section
namespace LargeTables
open Common Finset Function Classical SeedEngine
open scoped ENNReal

/-- A uniform element stays uniform if the part that rd reads is written anew. -/
theorem mean_exchange {D W : Type} [AddCommGroup D] [Fintype D] [AddCommGroup W] [Fintype W] (rd : D →+ W) (wr : W →+ D)
    (h₁ : ∀ u, rd (wr (rd u)) = rd u) (h₂ : ∀ r, wr (rd (wr r)) = wr r) (c : W) (g : D → ℝ≥0∞) :
    mean (unif D) g = mean (unif D) fun u => mean (unif W) fun r => g (u + wr (r - c - rd u)) := by
  have inv : Involutive fun z : D × W => (z.1 + wr (z.2 - rd z.1), z.2 - rd (wr z.2) + rd z.1) := fun z => by
    simp only [map_add, map_sub, h₁, h₂, Prod.ext_iff]; constructor <;> abel
  calc mean (unif D) g = mean (unif (D × W)) fun z => g z.1 := by rw [mean_unif_prod]; simp only [mean_const]
    _ = mean (unif (D × W)) fun z => g (z.1 + wr (z.2 - rd z.1)) := (mean_unif_equiv inv.toPerm fun z => g z.1).symm
    _ = _ := by
      rw [mean_unif_prod]
      exact congrArg _ (funext fun u => (mean_unif_equiv (Equiv.subRight c) fun r => g (u + wr (r - rd u))).symm)

theorem each_unif {β γ : Type} [Fintype β] [Nonempty β] {n : ℕ} {μ : Fin n → PMF γ} (g : Fin n → β → γ) (h : ∀ i, μ i = (unif β).map (g i)) :
    each n μ = (unif (Fin n → β)).map fun w i => g i (w i) := by
  rw [show μ = fun i => (unif β).map (g i) from funext h, unif_pi]
  exact Ladder.each_map n (fun _ => unif _) g

namespace Setting.Program
variable {G : Setting} (P : G.Program)
/-- The wire takes a piece. -/
def Hides (ρ : G.Rg) (x : G.Wire ρ) : Prop := P.role ρ x = .drawn ∨ ∃ r, P.role ρ x = .kept r
theorem start_add (C' given priv shift) (u δ : G.Vals) (h : ∀ ρ x, ¬ P.Hides ρ x → δ.1 ρ x = 0) :
    P.start C' given priv (u + δ) shift = P.start C' given priv u shift + δ := by
  refine Prod.ext (funext fun ρ => funext fun x => ?_) (by simp only [start, Prod.snd_add]; abel)
  have := h ρ x
  simp only [start, Prod.fst_add, Pi.add_apply, Hides] at this ⊢
  split <;> simp_all <;> abel
/-- The hidden values that rd reads may be drawn anew. -/
theorem start_exchange {W : Type} [AddCommGroup W] [Fintype W] (rd : G.Vals →+ W) (wr : W →+ G.Vals)
    (mem : ∀ r ρ x, (wr r).1 ρ x ∈ (P.shape ρ x).domain) (off : ∀ r ρ x, ¬ P.Hides ρ x → (wr r).1 ρ x = 0)
    (only : ∀ δ : G.Vals, (∀ ρ x, P.Hides ρ x → δ.1 ρ x = 0) → δ.2 = 0 → rd δ = 0)
    (h₁ : ∀ u, rd (wr (rd u)) = rd u) (h₂ : ∀ r, wr (rd (wr r)) = wr r) (C' given priv shift) (g : G.Vals → ℝ≥0∞) :
    mean P.pieces (fun u => g (P.start C' given priv u shift)) = mean P.pieces fun u => mean (unif W) fun r =>
      g (P.start C' given priv u shift + wr (r - rd (P.start C' given priv u shift))) := by
  let D := ((ρ : G.Rg) → (x : G.Wire ρ) → (P.shape ρ x).domain) × ((ρ : G.Rg) → G.Lift ρ → G.σ → (G.kind G.bit).Lane → G.V G.bit)
  let co : D →+ G.Vals := .mk' (fun z => (fun ρ x => z.1 ρ x, z.2)) fun _ _ => rfl
  have law (φ : G.Vals → ℝ≥0∞) : mean P.pieces φ = mean (unif D) fun z => φ (co z) := by
    rw [mean_unif_prod]; simp only [pieces, mean_bind', mean_pure']; rfl
  let wr' : W →+ D := .mk' (fun r => (fun ρ x => ⟨(wr r).1 ρ x, mem r ρ x⟩, (wr r).2)) fun a b =>
    Prod.ext (funext fun ρ => funext fun x => Subtype.ext (congrArg (fun v : G.Vals => v.1 ρ x) (map_add wr a b))) (congrArg (fun v : G.Vals => v.2) (map_add wr a b))
  have back (r : W) : co (wr' r) = wr r := rfl
  have reads (u : G.Vals) : rd (P.start C' given priv u shift) = rd (P.start C' given priv 0 shift) + rd u := by
    rw [← map_add, ← sub_eq_zero, ← map_sub]
    refine only _ (fun ρ x hx => ?_) (by simp only [start, Prod.snd_add, Prod.snd_sub, Prod.snd_zero]; abel)
    rcases hx with e | ⟨r, e⟩ <;> simp [start, e] <;> abel
  have inj : Injective co := fun a b e => Prod.ext (funext fun ρ => funext fun x => Subtype.ext (congrFun (congrFun (congrArg Prod.fst e) ρ) x))
    (congrArg (fun v : G.Vals => v.2) e)
  rw [law, law, mean_exchange (rd.comp co) wr' (fun u => h₁ _) (fun r => inj (h₂ r)) (rd (P.start C' given priv 0 shift))]
  refine congrArg _ (funext fun z => congrArg _ (funext fun r => ?_))
  rw [map_add, back, P.start_add _ _ _ _ _ _ (off _), reads (co z), sub_sub]; rfl
theorem mem_pieces {u : G.Vals} (h : u ∈ P.pieces.support) (ρ x) : u.1 ρ x ∈ (P.shape ρ x).domain := by
  obtain ⟨m, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨b, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
  exact (m ρ x).2
/-- A start stays a start if elements of the domains are added on wires that take a piece. -/
theorem Begins.add {P : G.Program} {w δ : G.Vals} (hw : P.Begins w) (mem : ∀ ρ x, δ.1 ρ x ∈ (P.shape ρ x).domain) (off : ∀ ρ x, ¬ P.Hides ρ x → δ.1 ρ x = 0) :
    P.Begins (w + δ) :=
  ⟨fun ρ x h => add_mem (hw.1 ρ x h) (mem ρ x), fun ρ x y e => by
    have := off ρ x (by simp [Hides, e]); simp only [Prod.fst_add, Pi.add_apply, this, add_zero]; exact hw.2 ρ x y e⟩
end Setting.Program

namespace Run.Over
open Setting Frame
variable {p : Profile} {F : Frame p} {C' : Finset p.Party}
theorem outs_setMade (f : F.setting.Func) (g : F.Dg) (o : p.Party → F.setting.Outs) (j) : (setMade f g o).outs j g = o j := by
  simp [setMade, Func.outs]
theorem point_made {P : F.setting.Program} {ρ x} (hx : P.output ρ x) (w y) (j : p.Party) :
    point (P.outs C' w y j) ρ x = (F.kind ρ).fill (P.shape ρ x).used C' (w.1 ρ x) (y ρ x) j := by
  simp [point, Program.outs, hx]
/-- The slots of an output, in the slots that it uses. -/
theorem slotsAt_made (ok : F.Ok) (hC : #C' = p.f) {P : F.setting.Program} {ρ x} (hx : P.output ρ x) (f g w y) {a} (ha : a ∈ (P.shape ρ x).used) :
    slotsAt (setMade f g (P.outs C' w y)) g ρ x a = w.1 ρ x a := by
  obtain ⟨m', e, h'⟩ := Ring.has_fill (k := (F.kind ρ).toRing) (P.shape ρ x).used C' (w.1 ρ x) (y ρ x) univ
  have hd : #C' + #(P.shape ρ x).used - 1 < #(univ : Finset p.Party) := by
    have := ok.engine.holders; have := card_le_univ (P.shape ρ x).used
    simp only [Setting.f'] at *; rw [card_univ]; omega
  simp only [slotsAt, outs_setMade, point_made hx]
  exact (h'.extend subset_rfl hd a).trans (e a ha)
/-- Refilled outputs are the outputs of any values that have the new slots. -/
theorem refill_made {P : F.setting.Program} (f g) (w w' : F.setting.Vals) (y) (new : (ρ : Rg) → (x : F.Wires ρ) → Option (F.σ → (F.kind ρ).P))
    (h : ∀ ρ x, P.output ρ x → ∀ a ∈ (P.shape ρ x).used, w'.1 ρ x a = (new ρ x).getD (w.1 ρ x) a) :
    refill C' (setMade f g (P.outs C' w y)) g new = P.outs C' w' y := by
  funext j ρ x
  by_cases hx : P.output ρ x
  · simp only [refill, outs_setMade, point_made hx]
    simp only [Program.outs, hx, if_true, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    have := h ρ x hx
    cases e : new ρ x with
    | none => rw [e] at this; exact congrFun (Ring.fill_congr (fun a ha => (this a ha).symm) fun _ _ => rfl) j
    | some m => rw [e] at this; exact congrFun (Ring.fill_congr (fun a ha => (this a ha).symm) fun l hl => Ring.fill_mem _ _ _ hl) j
  · simp [refill, outs_setMade, Program.outs, hx]
section Named
variable {ρ : Rg} {ι β : Type} {use : ι → Prop} {at' : ι → F.setting.Pos ρ}
theorem named_at (v : ι → β) (inj : ∀ i i', use i → use i' → at' i = at' i' → i = i') {i} (hi : use i) : named use at' v (at' i) = some (v i) := by
  have h : ∃ i', use i' ∧ at' i' = at' i := ⟨i, hi, rfl⟩
  rw [named, dif_pos h, inj _ _ h.choose_spec.1 hi h.choose_spec.2]
theorem named_off (v : ι → β) {a} (h : ∀ i, use i → at' i ≠ a) : named use at' v a = none := dif_neg fun ⟨i, hi, e⟩ => h i hi e
theorem named_congr {v v' : ι → β} (h : ∀ i, use i → v i = v' i) (a) : named use at' v a = named use at' v' a := by
  unfold named; split_ifs with e; exacts [congrArg _ (h _ e.choose_spec.1), rfl]
theorem mixed_congr {v v' : ι → F.setting.V ρ} {old old' : F.σ → (F.kind ρ).P} (h : ∀ i, use i → v i = v' i) {z}
    (ho : ∀ b, (∀ i, use i → at' i ≠ (z, b)) → (F.kind ρ).out (old z) b = (F.kind ρ).out (old' z) b) : mixed use at' v old z = mixed use at' v' old' z := by
  refine congrArg _ (funext fun b => ?_)
  rw [named_congr h]
  by_cases e : ∃ i, use i ∧ at' i = (z, b)
  · simp [named, e]
  · rw [named_off _ fun i hi e' => e ⟨i, hi, e'⟩]; exact ho b fun i hi e' => e ⟨i, hi, e'⟩
theorem out_mixed (v : ι → F.setting.V ρ) (old z b) : (F.kind ρ).out (mixed use at' v old z) b = (named use at' v (z, b)).getD ((F.kind ρ).out (old z) b) := by
  rw [mixed, Ring.out_inn]
end Named
theorem lane_inj (ρ : Rg) (h : ρ ≠ .res) : Injective fun b => F.lane b ρ := by
  cases ρ
  exacts [fun _ _ e => e, F.downS.lane.symm.injective, F.downL.lane.symm.injective, absurd rfl h]
theorem pos_inj (ρ : Rg) (h : ρ ≠ .res) : Injective (pos (F := F) ρ) := fun _ _ e =>
  Prod.ext (congrArg (fun z : F.setting.Pos ρ => z.1) e) (lane_inj ρ h (congrArg (fun z : F.setting.Pos ρ => z.2) e))
/-- Values over bits, read as bits. -/
def bitEquiv (F : Frame p) : F.setting.V .bit ≃ MoulinCores.Circuits.Bit :=
  (ZMod.ringEquivCongr F.downS.size.2.2).toEquiv
theorem bitEquiv_apply (a : F.setting.V .bit) : bitEquiv F a = (a.val : MoulinCores.Circuits.Bit) := by
  rw [← ZMod.natCast_zmod_val (bitEquiv F a)]; exact congrArg _ (ZMod.ringEquivCongr_val _ _)
end Run.Over
end LargeTables
