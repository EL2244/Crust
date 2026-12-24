import Frm.AdSumAlg
namespace Frm.Ad.Sum
open Lean.Grind
variable {Pt L N X O M : Type} [IntModule N] [IntModule X] [IntModule O] [IntModule M]

def tot (W : List Pt) (f : Pt → M) : M := W.foldr (fun j a => f j + a) 0
theorem tot_add (W : List Pt) (f g : Pt → M) : tot W (fun j => f j + g j) = tot W f + tot W g := by
  unfold tot; induction W with
  | nil => simp only [List.foldr]; grind
  | cons j W ih => simp only [List.foldr]; rw [ih]; grind
theorem tot_sub (W : List Pt) (f g : Pt → M) : tot W (fun j => f j - g j) = tot W f - tot W g := by
  unfold tot; induction W with
  | nil => simp only [List.foldr]; grind
  | cons j W ih => simp only [List.foldr]; rw [ih]; grind
theorem tot_swap (W V : List Pt) (Q : Pt → Pt → M) : tot W (fun i => tot V (Q i)) = tot V fun j => tot W fun i => Q i j := by
  induction W with
  | nil =>
    show (0 : M) = tot V fun _ => 0
    unfold tot; induction V with
    | nil => rfl
    | cons j V ih => simp only [List.foldr]; rw [← ih]; grind
  | cons i W ih =>
    show tot V (Q i) + tot W (fun i => tot V (Q i)) = tot V fun j => Q i j + tot W fun i => Q i j
    rw [ih, tot_add]
theorem tot_net (W : List Pt) (Q : Pt → Pt → M) : tot W (net W Q) = 0 := by
  have : net W Q = fun i => tot W (Q i) - tot W fun j => Q j i := funext fun i => net_split W Q i
  rw [this, tot_sub, tot_swap W W Q]; grind
/-- **Completeness.** The messages of W l add up to the value. -/
theorem complete (P : Par Pt L N X O) (ω : U Pt L N O) (x : X) (l : L) : tot (P.W l) (fun i => msg P ω x i l) = P.φ l x := by
  simp only [msg]; rw [tot_add, tot_net]
  have := P.recover l ω.1 x
  show (P.W l).foldr (fun i a => P.ψ l i (P.sh ω.1 i + P.base i x) + a) 0 + 0 = _
  rw [this]; grind

instance : IntModule (Pt → X) where
  zero := fun _ => 0
  add a b := fun i => a i + b i
  neg a := fun i => -a i
  sub a b := fun i => a i - b i
  add_zero a := funext fun i => AddCommMonoid.add_zero (a i)
  add_comm a b := funext fun i => AddCommMonoid.add_comm (a i) (b i)
  add_assoc a b c := funext fun i => AddCommMonoid.add_assoc (a i) (b i) (c i)
  neg_add_cancel a := funext fun i => AddCommGroup.neg_add_cancel (a i)
  sub_eq_add_neg a b := funext fun i => AddCommGroup.sub_eq_add_neg (a i) (b i)
  nsmul := ⟨fun n a i => n • a i⟩
  zsmul := ⟨fun n a i => n • a i⟩
  zero_zsmul a := funext fun i => IntModule.zero_zsmul (a i)
  one_zsmul a := funext fun i => IntModule.one_zsmul (a i)
  add_zsmul n m a := funext fun i => IntModule.add_zsmul n m (a i)
  zsmul_natCast_eq_nsmul n a := funext fun i => IntModule.zsmul_natCast_eq_nsmul n (a i)

@[reducible] def ofMod (K M : Type) [CommRing K] [Mod K M] : IntModule M where
  zero := 0
  add := (· + ·)
  neg a := Mod.smul (-1 : K) a
  sub a b := a + Mod.smul (-1 : K) b
  add_zero a := (Mod.add_comm (K := K) a 0).trans (Mod.zero_add (K := K) a)
  add_comm := Mod.add_comm (K := K)
  add_assoc := Mod.add_assoc (K := K)
  neg_add_cancel a := by
    have := Mod.add_smul (-1 : K) 1 a
    rw [Mod.one_smul, show (-1 : K) + 1 = 0 by grind, Mod.zero_smul] at this
    exact this.symm
  sub_eq_add_neg _ _ := rfl
  nsmul := ⟨fun n a => Mod.smul (Ring.intCast.intCast (n : Int) : K) a⟩
  zsmul := ⟨fun n a => Mod.smul (Ring.intCast.intCast n : K) a⟩
  zero_zsmul a := by
    show Mod.smul (Ring.intCast.intCast 0 : K) a = 0
    rw [show (Ring.intCast.intCast 0 : K) = 0 from Ring.intCast_zero, Mod.zero_smul]
  one_zsmul a := by
    show Mod.smul (Ring.intCast.intCast 1 : K) a = a
    rw [show (Ring.intCast.intCast 1 : K) = 1 from Ring.intCast_one, Mod.one_smul]
  add_zsmul n m a := by
    show Mod.smul (Ring.intCast.intCast (n + m) : K) a = Mod.smul (Ring.intCast.intCast n : K) a + Mod.smul (Ring.intCast.intCast m : K) a
    rw [show (Ring.intCast.intCast (n + m) : K) = Ring.intCast.intCast n + Ring.intCast.intCast m from Ring.intCast_add n m, Mod.add_smul]
  zsmul_natCast_eq_nsmul _ _ := rfl

end Frm.Ad.Sum
