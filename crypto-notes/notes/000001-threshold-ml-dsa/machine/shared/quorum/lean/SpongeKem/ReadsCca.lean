import SpongeKem.ReadsCcaB
import SpongeKem.ReadsTop
/-! The adversaries for one challenge read 250 points more for each call and each key. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Classical E2E E2E.RO E2E.AK E2E.AK.Cca E2E.AO Spec
open Lang (Oracle)
open Perm (Reads toQ ofA toO ofO encAt mlkemAt KemAt OpenAt)

theorem via_drive {Q A C B α τ : Type} (b : α) (f : τ → Q → Prog C B (A × τ)) (T : Prog Q A α) :
    ∀ t, (T.via f t).map Prod.fst = drive (fun _ => False) b id f T t := by
  induction T with
  | ret x => exact fun _ => rfl
  | coin d k ih => exact fun t => congrArg _ (funext fun y => ih y t)
  | ask q k ih => intro t; rw [via, drive, if_neg id, Orc.bind_map']; exact congrArg _ (funext fun y => ih y.1 y.2)
variable {L : Kem1} {k r c v u t : Nat}
theorem play_drive (e x y) (T : Prog (OQ L) (OA L) Unit) :
    ∀ s, Cca.play k r u t e x y T s = drive (Cca.Names y) true (fun _ => false) (serve k r u t e x) T s := by
  induction T with
  | ret x => exact fun _ => rfl
  | coin d f ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask q f ih => intro s; simp only [Cca.play, drive, ih]
section
variable {Z : Oracle → AO.Alt L} {S : Dist Bytes} {gen : Oracle → Bytes → L.EK × L.DK} (hZ : ∀ O, (Z O).gen = S.map (gen O))
  (hg : ∀ z, Short (gen · z)) (he : ∀ e m, Short fun O => (Z O).enc e m) (hd : ∀ d c, Short fun O => (Z O).dec d c)
include hZ hg he hd
theorem fixed_one {D} (hD : Reads (fun O => tKQ (Z O)) (fun O => bKA (Z O)) v D) (hn : ∀ O, (D O).Budget (fun | .ek _ => 0 | _ => 1) c) (e x y) :
    Reads (fun _ => id) (fun _ => id) (v + 250 * (c + k)) fun O => (ccaOf (Z O).kem.toKem k r (D O) u t e x y : CP L Bool) := by
  simp only [ccaOf, via_drive true]
  exact (driven (h := fun _ => False) hD hn (fun O q => ⟨.rfl, by cases q <;> rfl⟩) (fun O _ a => stepH_eq (hZ O) a y)
    (φ := fun s => 250 * (k - s.nk)) (stepH_rd S hg he hd y) (t := {}) fun _ => rfl).mono (by dsimp only; omega)
theorem corruptible_one {D} (hD : Reads (fun O => tOQ (Z O)) (fun O => bOA (Z O)) v D) (hn : ∀ O, (D O).Budget OQ.isUse c) (e x y) :
    Reads (fun _ => id) (fun _ => id) (v + 250 * (c + k)) fun O => (ccaA (K := (Z O).kem) k r (D O) u t e x y : CP L Bool) := by
  simp only [ccaA, play_drive]
  exact (driven (h := Cca.Names y) hD hn (fun O q => by cases q <;> exact ⟨.rfl, rfl⟩) (fun O _ a => stepC_eq (hZ O) a)
    (φ := fun s => 250 * (k - s.k.1.nk)) (stepC_rd S hg he hd) (t := {}) fun _ => rfl).mono (by dsimp only; omega)
end
section
attribute [local irreducible] KemO.keyGen KemO.encaps KemO.decaps Kem.Ora.keyGen Kem.Ora.encaps Kem.Ora.decaps key32
theorem gen_short (z) : Short (Kem.Ora.keyGen · z) := ⟨_, Kem.Ora.keyGen_budget z, (Kem.Ora.keyGen_gives · z)⟩
theorem enc_short (e m) : Short (encAt · e m) := ⟨(KemO.encaps e (bytesOf m)).map fun r => (r.2, key32 r.1),
  Orc.budget_map (Kem.Ora.encaps_budget ..) _, fun O => Gives.map (Kem.Ora.encaps_gives O e (bytesOf m)) fun r => (r.2, key32 r.1)⟩
theorem dec_short (d x) : Short fun O => key32 (Kem.Ora.decaps O d x) := ⟨(KemO.decaps d x).map key32,
  (Orc.budget_map (Kem.Ora.decaps_budget ..) _).mono (by decide), fun O => Gives.map (Kem.Ora.decaps_gives O d x) key32⟩
end
theorem ccaOf_reads {D : KemAt} (hD : Reads toQ ofA v D) (hn : ∀ O, (D O).Budget (fun | .ek _ => 0 | _ => 1) c) (e x : Bytes) (y) :
    Reads (fun _ => id) (fun _ => id) (v + 250 * (c + k)) fun O => (ccaOf (mlkemAt O).toKem k r (D O) u t e x y : Prog Bytes AK.Ky Bool) := by
  rw [show toQ = fun O => tKQ (K := K) (Cast.alt real (tabled O)) from funext fun _ => funext fun q => by cases q <;> rfl,
    show ofA = fun O => bKA (K := K) (Cast.alt real (tabled O)) from funext fun _ => funext fun q => by cases q <;> rfl] at hD
  exact fixed_one (L := K) (Z := fun O => Cast.alt real (tabled O)) (fun _ => rfl) gen_short enc_short dec_short hD
    (fun O => cheaper (fun q => by cases q <;> exact Nat.le_refl _) (hn O)) e x y
theorem ccaA_reads {D : OpenAt} (hD : Reads toO ofO v D) (hn : ∀ O, (D O).Budget OQ.isUse c) (e x : Bytes) (y) :
    Reads (fun _ => id) (fun _ => id) (v + 250 * (c + k)) fun O => (ccaA (K := mlkemAt O) k r (D O) u t e x y : Prog Bytes AK.Ky Bool) := by
  rw [show toO = fun O => tOQ (K := K) (Cast.alt real (tabled O)) from funext fun _ => funext fun q => by cases q <;> rfl,
    show ofO = fun O => bOA (K := K) (Cast.alt real (tabled O)) from funext fun _ => funext fun q => by cases q <;> rfl] at hD
  exact corruptible_one (L := K) (Z := fun O => Cast.alt real (tabled O)) (fun _ => rfl) gen_short enc_short dec_short hD hn e x y
end Threshold.Moulin.Ora
