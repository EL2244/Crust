import Frm.AdExt
import Frm.AdPlainSch
import Frm.LssParity
namespace Frm.Ad.Ext
open Classical Lean.Grind Arith Frm.Lss
open Frm.Mod (smul)
open Frm.Key (Maps HP.All)
variable {K F I X O : Type} [Field K] [Field F] [FinT I]

/-- A basis of the field F over K, indexed by I: un maps coordinates to elements, and c r is the matrix of multiplication by r. -/
structure Basis (K F I : Type) [Field K] [Field F] [FinT I] where
  un : (I → K) → F
  c : F → I → I → K
  i0 : I
  add : ∀ a b, un (fun k => a k + b k) = un a + un b
  inj : ∀ a b, un a = un b → a = b
  mul : ∀ r v, un (fun k => ksum (univ I) fun j => c r k j * v j) = r * un v
variable (B : Basis K F I)
noncomputable def unit (j : I) : I → K := fun k => if k = j then 1 else 0
theorem col (r : F) (j : I) : B.un (B.c r · j) = r * B.un (unit j) := by
  rw [← B.mul]; congr 1; funext k
  exact ((ksum_one nodup_univ (mem_univ j) fun l _ n => by simp only [unit, n, if_false]; grind).trans (by simp only [unit, if_true]; grind)).symm
theorem un_zero : B.un (fun _ => 0) = 0 := by
  have := B.add (fun _ => 0) fun _ => 0; simp only [show (0 : K) + 0 = 0 by grind] at this; grind
theorem c_add (r s : F) (k j) : B.c (r + s) k j = B.c r k j + B.c s k j :=
  congrFun (B.inj (B.c (r + s) · j) (fun k => B.c r k j + B.c s k j) (by rw [B.add, col, col, col]; grind)) k
theorem c_mul (r s : F) (k j) : B.c (r * s) k j = ksum (univ I) fun l => B.c r k l * B.c s l j :=
  congrFun (B.inj (B.c (r * s) · j) (fun k => ksum (univ I) fun l => B.c r k l * B.c s l j) (by rw [B.mul, col, col]; grind)) k
theorem c_one (k j) : B.c 1 k j = unit j k := congrFun (B.inj (B.c 1 · j) _ (by rw [col]; grind)) k
theorem c_zero (k j) : B.c 0 k j = 0 := congrFun (B.inj (B.c 0 · j) (fun _ => 0) (by rw [col, un_zero]; grind)) k
theorem msum_one [Mod K X] {ι : Type} {l : List ι} (hn : l.Nodup) {b} (hb : b ∈ l) {f : ι → X} (h : ∀ c, c ≠ b → f c = 0) :
    msum K l f = f b := by
  induction l with
  | nil => cases hb
  | cons a l ih =>
    rw [msum_cons]
    rcases List.mem_cons.1 hb with rfl | m
    · rw [msum_congr (g := fun _ => 0) fun c hc => h c fun e => (List.nodup_cons.1 hn).1 (e ▸ hc), msum_zero, Key.add_zero K]
    · rw [h a fun e => (List.nodup_cons.1 hn).1 (e ▸ m), Mod.zero_add (K := K), ih (List.nodup_cons.1 hn).2 m]

/-- X with scalars extended to F: one element of X for each element of the basis. -/
def Over (_ : Basis K F I) (X : Type) : Type := I → X
variable [Mod K X] [Mod K O]
instance : Mod F (Over B X) where
  add a b k := a k + b k
  zero _ := 0
  smul r x k := msum K (univ I) fun j => smul (B.c r k j) (x j)
  add_comm a b := funext fun k => Mod.add_comm (K := K) (a k) (b k)
  add_assoc a b c := funext fun k => Mod.add_assoc (K := K) (a k) (b k) (c k)
  zero_add a := funext fun k => Mod.zero_add (K := K) (a k)
  smul_add r a b := funext fun k => (msum_congr fun j _ => Mod.smul_add _ (a j) (b j)).trans (msum_add _ _ _)
  add_smul r s a := funext fun k => (msum_congr fun j _ => by rw [c_add, Mod.add_smul]).trans (msum_add _ _ _)
  mul_smul r s a := funext fun k => by
    simp only [c_mul, ksum_smul, smul_msum, Mod.mul_smul]; exact msum_swap _ _ _
  one_smul a := funext fun k => (msum_one nodup_univ (mem_univ k) fun j n => by
    rw [c_one, unit, if_neg (Ne.symm n), Mod.zero_smul]).trans (by rw [c_one, unit, if_pos rfl, Mod.one_smul])
  zero_smul a := funext fun k => (msum_congr fun j _ => by rw [c_zero, Mod.zero_smul]).trans (msum_zero _)
noncomputable def emb (K : Type) [Field K] {F : Type} [Field F] (B : Basis K F I) [Mod K X] (x : X) : Over B X :=
  fun k => if k = B.i0 then x else 0
/-- A value is put in the first coordinate, and a map acts on each coordinate. -/
noncomputable def Basis.lift (X O : Type) [Mod K X] [Mod K O] : Lift X (Over B X) O (Over B O) :=
  ⟨emb K B, emb K B, (· B.i0), fun φ v k => φ (v · k), fun _ => if_pos rfl⟩
theorem all_mono {HX HY α : Type} {p q : α → Prop} (k : ∀ a, p a → q a) : ∀ t : HP HX HY α, HP.All p t → HP.All q t
  | .ret a, h => k a h
  | .ask _ c, h => fun y => all_mono k (c y) (h y)
variable {Pt Pb In Sl HX HY : Type} {Γ : Prg Pt Pb In Sl X O HX HY}
theorem lin_extends (h : Maps Γ (Lin K)) : Maps Γ (B.lift X O).Extends := fun a p m vs =>
  all_mono (fun _ k φ e v => funext fun j => by
    show φ (fun g => if j = B.i0 then v g else 0) = if j = B.i0 then φ v else 0
    split
    · rfl
    · exact Lin.zero (k φ e)) _ (h a p m vs)

end Frm.Ad.Ext
