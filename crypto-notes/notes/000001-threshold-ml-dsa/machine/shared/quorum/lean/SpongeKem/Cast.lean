import SpongeKem.Def
import SpongeJoin.Box
import SpongeKem.CastGame
import SpongeKem.CastBox
import Model.SG.HopA
import Model.AG.Upper
import Model.AX.Fair
import Model.SK.Dec
/-! From the store over Pt to the store of the model, at the types of ML-KEM over O. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX Fields MM Spec Classical Orc
open E2E.AK hiding under
open Perm (mlkemAt tables)
open E2E.AO Cast

namespace Cast
/-- The functions of b on the types of a. -/
abbrev alt (a b : KOps) : Alt a.kem := ⟨b.gen, b.enc, b.dec⟩
section
variable (a b : KOps) {α : Type}
theorem tCmd_eq (q : RCmd a.kem) : tCmd (alt a b) q = cCmd b q := by
  cases q with
  | ro c => rcases c with _ | ⟨_, c⟩ <;> first | rfl | (cases c <;> rfl)
  | _ => rfl
theorem bAns_eq (x : RAns b.kem) : bAns (alt a b) x = cAns a x := by cases x <;> rfl
theorem tS_eq (B : Prog (RCmd a.kem) (RAns a.kem) α) : tS (alt a b) B = cAdv b B := by
  induction B with
  | ret x => rfl
  | coin d k ih => exact congrArg _ (funext ih)
  | ask q k ih => rw [tS, tCmd_eq]; exact congrArg _ (funext fun x => (ih _).trans (congrArg (cAdv b <| k ·) (bAns_eq a b x)))
theorem tR_eq (B : Prog (RCmdA a.kem) (RAnsA a.kem) α) : tR (alt a b) B = cAdvA b B := by
  have e : ∀ x, bAnsA (alt a b) x = cAnsA a x := fun x => by cases x <;> first | exact congrArg _ (bAns_eq ..) | rfl
  induction B with
  | ret x => rfl
  | coin d k ih => exact congrArg _ (funext ih)
  | ask q k ih =>
    rw [tR_ask, show tCA (alt a b) q = cCmdA b q by cases q <;> first | exact congrArg _ (tCmd_eq ..) | rfl]
    exact congrArg _ (funext fun x => (ih _).trans (congrArg (cAdvA b <| k ·) (e x)))
end
theorem suits (O : Tbl) : @Suits (kit O) (alt real (tabled O)) := ⟨rfl, rfl, rfl⟩
theorem run_up {L : Kem1} (cd nk cm) {α : Type} (T : BP L α) (g : α → Rat) (s) :
    ((AX.up T).run (boxRA L cd nk cm).step s).E (fun r => g r.1) = (T.run (boxSys L cd nk cm).step s).E fun r => g r.1 := by
  induction T generalizing s with
  | ret x => rfl
  | coin d k ih => simp only [AX.up, Prog.run, E_bind]; exact E_congr _ fun b => ih b s
  | ask q k ih =>
    simp only [AX.up, Prog.run, E_bind]
    exact (E_map (fun r : BA L × (boxSys L cd nk cm).σ => (BAA.a r.1, r.2)) ((boxSys L cd nk cm).step s q) _).trans (E_congr _ fun r => ih r.1 r.2)
theorem out_up {L : Kem1} (cd nk cm) (T : BP L Bool) : ((AX.up T).out (boxRA L cd nk cm)).Pr id = (T.out (boxSys L cd nk cm)).Pr id := by
  simp only [Dist.Pr, out, E_map, E_bind, id]
  refine (E_pure ..).trans ((run_up cd nk cm T ind _).trans (Eq.symm ?_))
  exact (E_map (fun s : RO.KSt L.toKem => (({} : BSt L), s)) (.pure {}) _).trans (E_pure ..)
theorem fixed_like {L : Kem1} (Z : Alt L) (U cap np g E) (B : Prog (RCmd L) (RAns L) Out) :
    tp Z (rprog U cap np false (Borne U) (fun _ => B) (rforged (SG.Spent U g)) E) =
      rprog U cap np false (Borne U) (fun _ => tS Z B) (rforged (SG.Spent U g)) E :=
  viaS_like B (fun o s => tp_ite (c := Borne U s) (forged_tW (exc := SG.Spent U g) (exc' := SG.Spent U g) E o s Iff.rfl).symm rfl) {}
theorem corruptible_like {L : Kem1} (Z : Alt L) (U cap np g E) (B : Prog (RCmdA L) (RAnsA L) Out) :
    tA Z (rprogA U cap np false BorneA (fun _ => B) (SG.fewA g rforgedA) E) =
      rprogA U cap np false BorneA (fun _ => tR Z B) (SG.fewA g rforgedA) E :=
  game_like Z U cap np false BorneA BorneA _ _ _ _ E (fun _ _ => Iff.rfl) fun o V s =>
    (tp_ite (Z := Z) (c := SG.Few g s) (b := .ret false) (forged_tW (exc := RSigned V) (exc' := RSigned V) E o s Iff.rfl).symm rfl).symm
variable [Kit] (cd : Codec) (U : Setup) (cap : Caps) (np nk cm g : Nat) (E : Env) {h r m a : Nat}
theorem up_via {α : Type} (T : BP K α) (b : BK) : (AX.up T).via (boxPA cd nk cm) b = T.via (boxP cd nk cm) b := by
  induction T generalizing b with
  | ret a => rfl
  | coin d k ih => simp only [AX.up, via, ih]
  | ask q k ih => simp only [AX.up, via, boxPA, Orc.map_bind', ih]
variable {Z : Alt K} (hZ : Suits Z)
include hZ
theorem hit_le (T : AP K Bool) (n : Nat) (hT : T.Budget (BQA.cost BQ.isCall 1) n) :
    runP (T.via (boxPA cd nk cm) ({}, {})) hit ≤ ((tA Z T).out (boxRA Z.kem cd nk cm)).Pr id + (n : Rat) ^ 2 / 2 ^ 512 := by
  have e : ∀ x y : Bool, ind (x || y) ≤ ind x + ind y := by decide +kernel
  refine Rat.le_trans (E_mono _ fun r => e _ _) (Rat.le_trans (le_of_eq' (E_add ..)) ?_)
  exact Rat.le_trans (Rat.add_le_add_left.2 (coll_le hZ cd nk cm T n hT)) (Rat.add_le_add_right.2 (le_of_eq' (unbox hZ cd nk cm T ind)))
theorem fixed_le (B : RC Out) (w : RWithin (fun _ => B) h r m a) :
    runP ((rprog U cap np false (Borne U) (fun _ => B) (rforged (SG.Spent U g)) E).via (boxP cd nk cm) ({}, {})) hit ≤
      ((rprog U cap np false (Borne U) (fun _ => tS Z B) (rforged (SG.Spent U g)) E).out (boxSys Z.kem cd nk cm)).Pr id +
        ((r + 2 ^ 15 * m : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  have k := hit_le cd nk cm hZ _ _ (AG.up_bud ((hopFair K cd U cap np false (Borne U) _ (fun _ => B) (rforged (SG.Spent U g))
    (SK.onlyH_forged _)).2 E r m a (w E).2.1 (w E).2.2.1 (w E).2.2.2).2.2.1)
  rwa [up_via, tA_up, out_up, fixed_like] at k
theorem corruptible_le (B : RCA Out) (w : WithinA (fun _ => B) h r m a) :
    runP ((rprogA U cap np false BorneA (fun _ => B) (SG.fewA g rforgedA) E).via (boxPA cd nk cm) ({}, {})) hit ≤
      ((rprogA U cap np false BorneA (fun _ => tR Z B) (SG.fewA g rforgedA) E).out (boxRA Z.kem cd nk cm)).Pr id +
        ((r + 2 ^ 15 * m : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  rw [← corruptible_like]
  exact hit_le cd nk cm hZ _ _ (hopCountA K U cap np false BorneA _ (fun _ => B) _ E r m
    (SG.onlyH_fewA fun E o U s => SK.onlyH_forged (RSigned U) E o s) (w E).2.1 (w E).2.2.1).2.1
end Cast

variable (cd : Codec) (U : Setup) (cap : Caps) (np nk cm g : Nat) (E : Env) (O : Tbl) {h r m a : Nat}
theorem cast_le (B : RC Out) (w : RWithin (fun _ => B) h r m a) :
    runP ((rprog U cap np false (Borne U) (fun _ => B) (rforged (SG.Spent U g)) E).via (@boxP (kit O) cd nk cm) ({}, {})) hit ≤
      ((rprog U cap np false (Borne U) (fun _ => conv O B) (rforged (SG.Spent U g)) E).out (boxSys (mlkemAt O) cd nk cm)).Pr id +
        ((r + 2 ^ 15 * m : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  have k := @fixed_le (kit O) cd U cap np nk cm g E h r m a _ (suits O) B w
  rw [show tS (K := K) (alt real (tabled O)) B = _ from tS_eq real (tabled O) B] at k
  exact k
theorem cast_leA (B : RCA Out) (w : WithinA (fun _ => B) h r m a) :
    runP ((rprogA U cap np false BorneA (fun _ => B) (SG.fewA g rforgedA) E).via (@boxPA (kit O) cd nk cm) ({}, {})) hit ≤
      ((rprogA U cap np false BorneA (fun _ => convA O B) (SG.fewA g rforgedA) E).out (boxRA (mlkemAt O) cd nk cm)).Pr id +
        ((r + 2 ^ 15 * m : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  have k := @corruptible_le (kit O) cd U cap np nk cm g E h r m a _ (suits O) B w
  rw [show tR (K := K) (alt real (tabled O)) B = _ from tR_eq real (tabled O) B] at k
  exact k
end Threshold.Moulin.Ora
