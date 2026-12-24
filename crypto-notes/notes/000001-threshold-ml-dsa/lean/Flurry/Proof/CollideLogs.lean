import Flurry.Proof.CollideTrail
import Common.MLDSA
import Common.Basic
import Common.Prog
import Common.Oracle
/-! # The parties' code with a log is fine: counts of calls, and a log that follows them -/
noncomputable section
open Common
namespace Flurry.Clash
open Classical Finset Function
variable {G : Setting} {α : Type} (A : Mat)

def midLog (K : Mid G) : Log G := K.log
theorem fine_H (x : GIn G) : Fine (midLog (G := G)) 1 ((logged A).callG x).run :=
  fine_call (.inr (.g x)) (fun v K => (some v, (mark x v).elim K ((logged A).note (.inl x) · K))) fun v K l hl => by
    cases e : mark x v with
    | none => exact hl.cons _
    | some d => exact hl.note (.inl x) v e
theorem fine_fips (y : Bytes) : Fine (midLog (G := G)) 1 ((logged A).callH y) :=
  fine_call (.inl y) (fun o K => (o, (logged A).note (.inr y) (head o) K)) fun o _ _ hl => hl.note (.inr y) o rfl
theorem fine_pads (S st sd d) : Fine (midLog (G := G)) G.N ((logged A).pads S st sd d).run :=
  a_each fun _ => a_ite _ (a_bind (b := 0) (fine_H A _) fun _ => a_bind (a_test _) fun _ => a_pure _)
    ((a_pure _).mono (Nat.zero_le _))
theorem fine_turns (k : Key G) : Fine (midLog (G := G)) 1 ((logged A).turns k).run := a_map _ (fine_H A _)
theorem fine_spins (ct : Request G) : Fine (midLog (G := G)) 1 ((logged A).spins ct).run := a_map _ (fine_H A _)
theorem fine_mu (pk msg : Bytes) : Fine (midLog (G := G)) 2 (muOf (logged A).callH pk msg) :=
  st_bind (fine_fips A _) fun _ => st_bind (b := 0) (fine_fips A _) fun _ => st_pure _
theorem fine_recompute (pk msg sg) : Fine (midLog (G := G)) 3 (recompute (logged A).callH pk msg sg) :=
  st_bind (st_bind (fine_fips A _) fun _ => st_bind (b := 0) (fine_fips A _) fun _ => st_pure _) fun _ =>
    st_bind (b := 0) (fine_fips A _) fun _ => st_pure _
theorem fine_reading (W : Forgery G → Prop → Read → Mem G → Mid G → α) (rho f) : Fine (midLog (G := G)) 7 (reading (logged A) A W rho f) :=
  st_bind (st_bind (fine_recompute A _ _ _) fun _ => st_bind (b := 0) (fine_fips A _) fun _ => st_pure _) fun _ =>
    st_bind (b := 0) (fine_recompute A _ _ _) fun _ => st_pure _
theorem fine_key (m : Mem G) (i j x) : Fine (midLog (G := G)) 1 (withKey m i j x).run :=
  a_bind (f := fun K : Mid G => up (own (.g (.pair (pairKey m K.pair i j) x)))) a_get fun _ => a_own _
theorem fine_shut (m : Mem G) (st x v) : Fine (midLog (G := G)) 1 (shut m st x v).run :=
  ⟨fun _ _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ hl sd o => hl.note (.inl (.commit st sd)) o rfl⟩
theorem fine_share (m : Mem G) (κ k r g sum) : Fine (midLog (G := G)) (G.N + 1) (shareBy withKey m κ k r g sum).run :=
  a_bind (a_each fun _ => a_ite _ (fine_key ..) ((a_pure _).mono (Nat.zero_le _))) fun _ =>
    a_bind (a := 0) (a_modify _ fun _ => rfl) fun _ => fine_key ..
theorem fine_offer (m : Mem G) (grp i) : Fine (midLog (G := G)) (1 + G.N) ((logged A).offer m grp i).run :=
  by
  refine Fine.mono (k := 0 + (1 + (G.N + 0))) ?_ (by omega)
  simp only [logs]
  exact a_bind (a_sample _) fun _ => a_bind (fine_shut ..) fun _ =>
    a_bind (a_each fun _ => fine_key ..) fun _ => a_pure _
theorem fine_open (m : Mem G) (o k) : Fine (midLog (G := G)) 0 ((logged A).open m o k).run := a_bind a_get fun _ => a_pure _
theorem fine_enter (m : Mem G) (κ k r g sum v) : Fine (midLog (G := G)) (G.N + 1) ((logged A).enter m κ k r g sum v).run :=
  a_bind (b := 0) (fine_share ..) fun _ => a_bind (a_test _) fun _ => a_sample _
theorem fine_commit (m : Mem G) (k) : Fine (midLog (G := G)) 1 ((logged A).commit m k).run :=
  a_bind (a := 0) (a_sample _) fun _ => fine_shut ..
theorem fine_reveal (m : Mem G) (τ k a ct) : Fine (midLog (G := G)) 0 ((logged A).reveal m τ k a ct).run := a_bind a_get fun _ => a_pure _
theorem fine_answer (m : Mem G) (τ k a ct g c β) : Fine (midLog (G := G)) G.N ((logged A).answer m τ k a ct g c β).run :=
  a_bind (b := 0) (a_each fun _ => a_ite _ (fine_key ..) ((a_pure _).mono (Nat.zero_le _))) fun _ =>
    a_bind a_get fun _ => a_pure _
theorem fine_take (m : Mem G) (k j x tag) : Fine (midLog (G := G)) 1 ((logged A).take m k j x tag).run :=
  a_bind (b := 0) (fine_key ..) fun _ => a_pure _
/-- One request makes at most 2 N + 8 calls, and logs only what it calls. -/
theorem fine_step (rho : Rho) (x : Call G) (hx : x.isHash = false) :
    Fine (snd midLog) (2 * G.N + 8) (step (logged A) rho A x).run := by
  cases x with
  | g => cases hx
  | h => cases hx
  | name i p => exact (a_bind a_mem fun _ => a_put _).mono (by omega)
  | peek => exact a_mem.mono (by omega)
  | offer grp i =>
    exact (a_bind a_mem fun _ => a_bind (a_test _) fun _ => a_bind (a_sec (fine_offer ..)) fun _ =>
      a_bind (a_put _) fun _ => a_pure _).mono (by omega)
  | «open» o e sum =>
    exact (a_bind a_mem fun _ => a_bind (a_need _) fun _ => a_bind (a_test _) fun _ => a_bind (a_sec (fine_H ..)) fun _ =>
      a_bind (a_sec (fine_open ..)) fun _ => a_bind (a_put _) fun _ => a_pure _).mono (by omega)
  | finish κ sp sum =>
    refine (a_bind a_mem fun _ => a_bind (b := 2 * G.N + 2) (a_need _) fun k => ?_).mono (by omega)
    cases k.done with
    | none =>
      exact (a_bind (a_sec (fine_pads ..)) fun _ => a_bind (a_sec (fine_turns ..)) fun _ =>
        a_bind (a_sec (fine_share ..)) fun _ => a_bind (a_put _) fun _ => a_pure _).mono (by omega)
    | some d => exact (a_pure _).mono (by omega)
  | agree κ j =>
    exact (a_bind a_mem fun _ => a_bind (a_need _) fun _ => a_bind (a_test _) fun _ =>
      a_bind (a_sec (fine_key ..)) fun _ => a_bind (a_put _) fun _ => a_pure _).mono (by omega)
  | vouch κ =>
    exact (a_bind a_mem fun _ => a_bind (a_need _) fun _ => a_bind (a_need _) fun _ => a_bind (a_test _) fun _ =>
      a_put _).mono (by omega)
  | check κ tag =>
    exact (a_bind a_mem fun _ => a_bind (a_need _) fun _ => a_bind (a_need _) fun _ => a_bind (a_test _) fun _ =>
      a_bind (a_sec (a_each fun _ => a_ite _ (fine_take ..) ((a_pure _).mono (Nat.zero_le _)))) fun _ =>
      a_bind (a_test _) fun _ => a_put _).mono (by omega)
  | commit κ =>
    exact (a_bind a_mem fun _ => a_bind (a_need _) fun _ => a_bind (a_sec (fine_commit ..)) fun _ =>
      a_bind (a_put _) fun _ => a_pure _).mono (by omega)
  | reveal κ τ salt S L sum msg =>
    exact (a_bind a_mem fun _ => a_bind (a_need _) fun _ => a_bind (a_need _) fun _ => a_bind (a_need _) fun _ =>
      a_bind (a_test _) fun _ => a_bind (a_sec (a_lift (fine_mu ..))) fun _ => a_bind (a_sec (fine_reveal ..)) fun _ =>
      a_bind (a_put _) fun _ => a_pure _).mono (by omega)
  | answer τ sd =>
    exact (a_bind a_mem fun _ => a_bind (a_need _) fun _ => a_bind (a_need _) fun _ => a_bind (a_need _) fun _ =>
      a_bind (a_put _) fun _ => a_bind (a_sec (fine_pads ..)) fun _ => a_bind (a_sec (fine_spins ..)) fun _ =>
      a_bind (a_sec (a_lift (fine_fips ..))) fun _ => a_bind (a_sec (a_lift (fine_fips ..))) fun _ =>
      a_bind (a_sec (fine_H ..)) fun _ => a_bind (a_sec (fine_answer ..)) fun _ => a_bind (a_put _) fun _ =>
      a_pure _).mono (by omega)
  | enter grp i r ds sum v =>
    exact (a_bind a_mem fun _ => a_bind (a_test _) fun _ => a_bind (a_sec (fine_turns ..)) fun _ =>
      a_bind (a_sec (fine_enter ..)) fun _ => a_bind (a_put _) fun _ => a_pure _).mono (by omega)
  | give κ j nu γ =>
    exact (a_bind a_mem fun _ => a_bind (a_need _) fun _ => a_bind (a_test _) fun _ =>
      a_bind (a_sec (fine_key ..)) fun _ => a_bind (a_put _) fun _ => a_pure _).mono (by omega)
  | take κ J γ tag =>
    exact (a_bind a_mem fun _ => a_bind (a_need _) fun _ => a_bind (a_need _) fun _ =>
      a_bind (a_sec (a_each fun _ => a_ite _ (fine_take ..) ((a_pure _).mono (Nat.zero_le _)))) fun _ =>
      a_bind (a_put _) fun _ => a_pure _).mono (by omega)
end Flurry.Clash
