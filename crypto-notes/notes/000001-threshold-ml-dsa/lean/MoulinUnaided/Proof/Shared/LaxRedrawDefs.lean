import Moulin.Proof.Engine.RedrawDefs
import MoulinUnaided.Whole.Commit.Relaxed
open _root_.Common Common.Coin Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw.Lax
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {β γ σ : Type}

section
variable (ρ : Rules G) (i : ℕ) (u u' : Secrets) (H : Bytes → Out) (U : Upper F) (clean : U.σ → U.σ) (takes : Moulin.Engine.Task G → U.σ → Prop)
structure Ctx : Prop where
  (ok : G.Ok) (rules : ρ.Ok) (law : Maj.Unfair H U clean takes ρ.lay)
  coin : ∀ r v v' w, Maj.cleaned H clean ((F.box none (.toss r v)).serve U.answer w) =
    Maj.cleaned H clean ((F.box none (.toss r v')).serve U.answer (clean w))
def Same (clean : σ → σ) (z z' : σ) : Prop := clean z' = clean z
def Sim (y y' : World G × U.σ) : Prop := Linked ρ i u u' y.1 y'.1 ∧ Same clean y.2 y'.2
def Onward (r r' : β × World G × U.σ) : Prop :=
  r.1 = r'.1 ∧ Sim ρ i u u' U clean r.2 r'.2 ∨ Lost ρ i u u' r.2.1 ∧ Lost ρ i u' u r'.2.1
end
def wash (clean : σ → σ) (r : β × σ) : β × σ := (r.1, clean r.2)
theorem joint_of_map_eq {β' : Type} {p : PMF β} {p' : PMF β'} {f : β → γ} {f' : β' → γ} (h : p.map f = p'.map f') :
    Joint p p' fun b b' => f b = f' b' := fun φ φ' k => by
  let ψ (c : γ) : ℝ≥0∞ := if e : ∃ b' ∈ p'.support, f' b' = c then φ' e.choose else 0
  have back (b) (hb : b ∈ p.support) : ∃ b' ∈ p'.support, f' b' = f b :=
    (PMF.mem_support_map_iff _ _ _).1 (h ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨b, hb, rfl⟩)
  have forth (b') (hb : b' ∈ p'.support) : ∃ b ∈ p.support, f b = f' b' :=
    (PMF.mem_support_map_iff _ _ _).1 (h ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨b', hb, rfl⟩)
  have left (b) (hb : b ∈ p.support) : φ b = ψ (f b) := by
    have e := back b hb
    simp only [ψ, dif_pos e]
    exact k b hb _ e.choose_spec.1 e.choose_spec.2.symm
  have right (b') (hb : b' ∈ p'.support) : φ' b' = ψ (f' b') := by
    obtain ⟨b, hb₀, e⟩ := forth b' hb
    rw [← k b hb₀ b' hb e, left b hb₀, e]
  rw [mean_congr p left, mean_congr p' right, ← mean_map, ← mean_map, h]
theorem joint_of_wash {clean : σ → σ} {p p' : PMF (β × σ)} (h : p.map (wash clean) = p'.map (wash clean)) :
    Joint p p' fun r r' => r.1 = r'.1 ∧ Same clean r.2 r'.2 :=
  (joint_of_map_eq h).mono fun _ _ _ _ e => ⟨(Prod.ext_iff.1 e).1, (Prod.ext_iff.1 e).2.symm⟩

variable {ρ : Rules G} {H : Bytes → Out} {U : Upper F} {clean : U.σ → U.σ} {takes : Moulin.Engine.Task G → U.σ → Prop}
variable (H U clean) in
def Tame (p : Mid F β) : Prop := ∀ z, (lawU H U p z).map (wash clean) = (lawU H U p (clean z)).map (wash clean)
theorem Tame.joint {p : Mid F β} (h : Tame H U clean p) {z z' : U.σ} (hz : Same clean z z') :
    Joint (lawU H U p z) (lawU H U p z') fun r r' => r.1 = r'.1 ∧ Same clean r.2 r'.2 :=
  joint_of_wash (by rw [h z, h z', hz])
theorem Tame.bind {p : Mid F β} {f : β → Mid F γ} (hp : Tame H U clean p) (hf : ∀ b, Tame H U clean (f b)) :
    Tame H U clean (p >>= f) := fun z => by
  have key (z : U.σ) : (lawU H U (p >>= f) z).map (wash clean) =
      ((lawU H U p z).map (wash clean)).bind fun r => (lawU H U (f r.1) r.2).map (wash clean) := by
    rw [lawU_bind, PMF.map_bind, PMF.bind_map]
    exact congrArg _ (funext fun r => hf r.1 r.2)
  rw [key, key, hp z]
variable (C : Ctx ρ H U clean takes)
include C
theorem Tame.pure (b : β) : Tame H U clean (Pure.pure b) := fun z => by
  rw [lawU_pure, lawU_pure, PMF.pure_map, PMF.pure_map, wash, wash, (C.law.same z).1]
theorem Tame.map {p : Mid F β} (hp : Tame H U clean p) (f : β → γ) : Tame H U clean (f <$> p) :=
  hp.bind fun _ => .pure C _
theorem tame_draw (exact : Bool) (l : Moulin.Engine.Dist) : Tame H U clean (Coin.call (Top.draw exact l)) := fun z => by
  rw [lawU_draw, lawU_draw, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun _ => Prod.ext rfl (C.law.same z).1.symm)
theorem tame_advance (exact : Bool) (p : PartyProg G β) : Tame H U clean (advance exact p) := by
  induction p with
  | ret a => exact .pure C _
  | coin n k ih =>
    intro z
    rw [advance, lawU_coin, lawU_coin, PMF.map_bind, PMF.map_bind]
    exact congrArg _ (funext fun i => ih i z)
  | ask x k ih => cases x with
    | draw l => exact (tame_draw C exact l).bind ih
    | send m => exact .pure C _
theorem tame_settle (μ : Mode F) (w : World G) (c : ℕ) (a : Run G) (p : Steps G (Kept G)) :
    Tame H U clean (w.settle μ c a p) := by
  rw [settle_eq]; exact (tame_advance C _ _).map C _
theorem tame_base {x : F.Q} (hx : F.outer x) : Tame H U clean (Coin.call (Top.base x)) := fun z => by
  rw [lawU_base, lawU_base]; exact C.law.outer x z hx
theorem enters_wash (v : F.W) (e : Option (Outputs G)) (z : U.σ) :
    (enters H U v e z).map (wash clean) = (enters H U v e (clean z)).map (wash clean) := by
  cases e with
  | none => exact Tame.pure C none z
  | some e => exact C.law.enter v e z
theorem enters_joint (v : F.W) (e : Option (Outputs G)) {z z' : U.σ} (hz : Same clean z z') :
    Joint (enters H U v e z) (enters H U v e z') fun r r' => r.1 = r'.1 ∧ Same clean r.2 r'.2 :=
  joint_of_wash (by rw [enters_wash C v e z, enters_wash C v e z', hz])
theorem coin_wash (r : ℕ) (v v' : Points G) {z z' : U.σ} (hz : Same clean z z') :
    (lawU H U (inTop F (F.box none (.toss r v))) z).map (wash clean) =
      (lawU H U (inTop F (F.box none (.toss r v'))) z').map (wash clean) := by
  rw [lawU_inTop, lawU_inTop]
  exact (C.coin r v v z).trans (((congrArg (fun s => Maj.cleaned H clean ((F.box none (.toss r v)).serve U.answer s))
    hz.symm)).trans (C.coin r v' v z').symm)
theorem tame_four (μ : Mode F) (w : World G) (d : Digest G) : Tame H U clean (w.four μ d) := by
  unfold World.four
  split
  · exact .pure C _
  · exact Tame.map C (fun z => coin_wash C _ _ _ (C.law.same z).1) _
end MoulinUnaided.Engine.Shared.Redraw.Lax
