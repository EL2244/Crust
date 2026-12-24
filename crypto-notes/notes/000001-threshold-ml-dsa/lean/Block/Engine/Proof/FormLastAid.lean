import Block.Engine.Proof.FormAlg
import Block.Engine.Proof.FormCalcQuiet
import Block.Engine.Proof.FormMidAid
import Moulin.Proof.Engine.FormLastAid
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine
export Moulin.Engine (Hiding.answers_eq Hiding.noises_eq Hiding.tau_congr)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (j : Party G)

attribute [local irreducible] poly co onCo family elt hidden Scene.exchange Scene.finish opening Scene.map Scene.Ξ Scene.weigh
  cut pos challenge koOwn ko crL cross res shares view keyed ow lanes const own Hidden.times drawGa drawGm secrets flat
theorem closing_congr (D : Scene G) (c : Coins G) (m : Field G → O) {k k' : Fin 1 → O} (h : ∀ r, Cong QK (k r) (k' r))
    (cl : Fin 36 → O) (z : Part G → O) (ze : Relation G → O) (pr : Fin 3 → Fin 256 → ℤ) (kept : Kept G) :
    closing D j c m k cl z ze pr kept = closing D j c m k' cl z ze pr kept := by
  have : tau (D.map z + ze - challenge c.2.2 • D.b (fields m k cl)) = tau (D.map z + ze - challenge c.2.2 • D.b (fields m k' cl)) :=
    tau_congr fun l => (Cong.refl _ _).sub ((Cong.refl _ _).mul (by
      cases l with
      | ko r => exact h r
      | _ => exact Cong.refl _ _))
  unfold closing
  simp only [this]
variable (a : Draws G) (m : Field G → O) (R : Slot G → O) (t : Mid G) (c : Coins G)
def claims (v : Fin 36 → O) : Field G → O | .line (.cl c) => v c | _ => 0
def ending (cuL : Fin 3 → Fin 8 → ℤ) (cu : Fin 2 → O) (gl : Fin 24 → ℤ) (v : Fin 36 → O) : Steps G (Kept G) := do
  let D := t.D; let γ := challenge c.2.2; let x := a.sec j
  let gb ← .lift (drawList 2 1 (.wide 3 0))
  let gc ← .lift (drawList 44 16 (.wide 3 0))
  let zk ← a.k.times 0 γ
  let ga ← .lift (drawList 2 1 (.wide 15 881438214802))
  let zl := γ • t.g + (-γ • cross R a.b + ga) + cu
  closing D j c m (ko D R t.g) (claim (claims (G := G) v) (const D R m t.g t.ym (lanes D R (shares D x)
    (crL D R a.n + gl - crL D R (res D x)) cuL))) (answers j ((fun i : Fin 2 => γ * nth a.b i) + gb) (γ • a.c + gc) zk zl)
    (noises j (γ • a.c + gc) zk zl) t.pr t.kept
def afterCubes (cuL : Fin 3 → Fin 8 → ℤ) (cu : Fin 2 → O) : Steps G (Kept G) := do
  let u : Field G → O ← .lift flat
  let gl : Fin 24 → ℤ ← .lift (family fun _ => draw (claimMask t.D.L.block))
  ending j a m R t c cuL cu gl fun i => u (.line (.cl i))
theorem lastC_cubes (blk : Bool) : Alike (lastC j blk a m R t c) (do
    let cuL ← .lift drawCu
    guard (∀ l d, Inner (9 * 2 ^ 152) (claimMargin blk) (cuL l d))
    let cu ← .lift drawCube
    guard (∀ i, ∀ n < 16384, Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (cu i) n))
    afterCubes j a m R t c cuL cu) := by
  unfold lastC afterCubes ending
  dsimp only
  refine (Alike.refl _).bind fun cuL => .trans ((Alike.refl _).bind fun cu => ?_) (Alike.swap (quiet_guard _) _ _).symm
  refine .trans (.of_eq (guard_and (by unfold Accepts; exact Iff.rfl) _))
    ((Alike.refl _).bind fun _ => (Alike.refl _).bind fun _ => (Alike.refl _).bind fun u => ?_)
  refine (ints_bind _ _ _ _ _ _).trans ((Alike.refl _).bind fun gl => .of_eq ?_)
  simp only [hintOn_bind]
  rfl
theorem rest_eq (h : Read t.D j a m R) (hl : Lanes t.D) (cu : Fin 3 → Fin 8 → ℤ) (cb : Fin 2 → O) :
    let D := t.D; let γ := challenge c.2.2; let x := a.sec j
    Alike (do
      let ga ← .lift (drawGa D.L.block); let u ← .lift drawGm
      let zk ← a.k.times 0 γ
      let r ← .lift (secrets j (.wide 3 0))
      let g ← .lift (drawList 2 1 (.wide 15 881438214802))
      let zl := γ • (t.g - own x) + g + cb
      closing D j c m (koOwn D x t.g) (clOwn D x t.g t.ym (masks cu ga u)) (withLk zl (coverW zk (r.1 + γ • x.w)))
        (withKo zl (coverE zk (r.2 + γ • x.e))) t.pr t.kept)
    (afterCubes j a m R (t.hinted j a R) c (cu + fun (l : Fin 3) (d : Fin 8) => co (D.weigh l d (ow D x) 0) 0)
      (cb - fun i => γ * own x i)) := by
  intro D γ x
  unfold afterCubes
  dsimp only
  refine .trans ?_ (Alike.swap (quiet_lift (.family fun _ => .draw _)) _ _)
  refine (Alike.law (.family fun _ => .draw _) quiet_drawGa _ ga_law _).symm.trans ((Alike.refl _).bind fun gl => ?_)
  refine .trans ((Alike.refl _).bind fun u => ?_) (Alike.laws quiet_drawGm quiet_flat _ _ (claim_law (fun i =>
    D.Ξ i (six t.ym) (view D x) (x.w .sk) fun r => keyed x t.g (.lk r)) fun i => In_Ξ D i _ _ _ _) _)
  unfold ending
  dsimp only
  refine .trans ((Alike.refl _).bind fun zk => Alike.same_law (quiet_secrets j _) (.bind (quiet_drawList ..) fun _ =>
    .bind (quiet_drawList ..) fun _ => .bind (quiet_drawCover _) fun _ => .pure _) (secrets_law j _) _) ?_
  simp only [lift_bind, lift_pure, bind_assoc, pure_bind]
  refine (Alike.swap (quiet_times _ _ _) _ _).trans ((Alike.refl _).bind fun gb => ?_)
  refine (Alike.swap (quiet_times _ _ _) _ _).trans ((Alike.refl _).bind fun gc => (Alike.refl _).bind fun zk => ?_)
  refine .trans ((Alike.refl _).bind fun gk => (Alike.refl _).bind fun g => .of_eq ?_) (Alike.drop (quiet_drawCover _) _)
  have hz : γ • (t.g - own x) + g + cb =
      γ • (cross R a.b + t.g) + (-γ • cross R a.b + g) + (cb - fun i => γ * own x i) := by
    funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [closing_congr j D c m (ko_eq h t.g), claim_eq h hl t.g t.ym cu gl u (claims _) fun _ => rfl, hz]
  exact congrArg₂ (fun z ze => closing _ j c m _ _ (withLk _ z) (withKo _ ze) _ _) (answers_eq j γ a.b a.c gc gb gk zk)
    (noises_eq j γ a.c gc gk zk)
end MoulinBlock.Engine.Hiding
