import SpongeKem.PointTop
import SpongeKem.TimeRoute
import SpongeKem.TimeLike
import Model.AC.Top
import Model.AC.Main
/-! From the game over Pt to ideal channels, behind the clock. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX E2E.AC Fields MM Spec Classical Orc
open E2E.AK hiding under
open Perm (mlkemAt tables)
open Perm (SpreadAt advOpenAt)
open E2E.AO Cast

variable (C : E2E.RO.Clock)
noncomputable def valT {L : Kem1} (U : Setup) (cap : Caps) (np : Nat) {α : Type} (fin : EndA L α) (S : Sys (BQA L) (BAA L)) (E : Env)
    (B : Prog (CCmdA L) (RAnsA L) α) : Rat := ((rprogA U cap np false (fun _ _ => True) (timedA C fun _ => B) (calmOrA C fin) E).out S).Pr id
theorem timed_like {L : Kem1} (Z : Alt L) (U cap np g E) (B : Prog (CCmdA L) (RAnsA L) Out) :
    tA Z (rprogA U cap np false (fun _ _ => True) (timedA C fun _ => B) (calmOrA C (SG.fewA g rforgedA)) E) =
      rprogA U cap np false (fun _ _ => True) (timedA C fun _ => tClk Z B) (calmOrA C (SG.fewA g rforgedA)) E := by
  rw [show (timedA C fun _ => tClk Z B) = fun E => tR Z (timedA C (fun _ => B) E) from funext fun _ => (tR_clk ..).symm]
  exact game_like Z U cap np false _ _ _ _ _ _ E (fun _ _ => Iff.rfl) fun o V s =>
    (tp_ite (Z := Z) (c := CalmA C V o.2.1 ∨ BorneA V s) (b := .ret false) (tp_ite (Z := Z) (c := SG.Few g s) (b := .ret false)
      (forged_tW (exc := RSigned V) (exc' := RSigned V) E o.1 s Iff.rfl).symm rfl) rfl).symm
theorem clocked_like {L : Kem1} (Z : Alt L) {α : Type} (B : CAdvA L α) (E : Env) :
    clockedA C (fun _ => tClk Z (B E)) E = tR Z (clockedA C B E) := by
  unfold clockedA timedA; rw [tR_map, tR_clk]
/-- Commands above the clock, at the types of ML-KEM over O. -/
noncomputable def convT (O : Tbl) (B : CCA Out) : Prog (CCmdA (mlkemAt O)) (RAnsA (mlkemAt O)) Out := tClk (K := K) (alt real (tabled O)) B
theorem clocked_conv (O : Tbl) (B : CAdvA K Out) (E : Env) : clockedA C (fun _ => convT O (B E)) E = convA O (clockedA C B E) :=
  (clocked_like C (L := K) (alt real (tabled O)) B E).trans (tR_eq real (tabled O) _)
variable {h r u a : Nat}
theorem convT_within (O : Tbl) {B : CCA Out} (w : CWithinA (fun _ => B) h r u a) : CWithinA (fun _ => convT O B) h r u a :=
  within_tClk (K := K) (Z := alt real (tabled O)) w
theorem timed_le [Kit] {Z : Alt K} (hZ : Suits Z) (cd U cap np nk cm g E) (B : CCA Out) (w : CWithinA (fun _ => B) h r u a) :
    runP ((rprogA U cap np false (fun _ _ => True) (timedA C fun _ => B) (calmOrA C (SG.fewA g rforgedA)) E).via (boxPA cd nk cm) ({}, {})) hit ≤
      valT C U cap np (SG.fewA g rforgedA) (boxRA Z.kem cd nk cm) E (tClk Z B) + ((r + 2 ^ 15 * u : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  have b := (hopTimed K C _ _ _ _ _ _ w).1 E
  rw [valT, ← timed_like]
  exact hit_le cd nk cm hZ _ _ (hopCountA K U cap np false _ _ _ _ E r u (onlyH_calm C (onlyH_few g)) b.2.1 b.2.2.1).2.1
theorem cast_leT (O : Tbl) (cd U cap np nk cm g E) (B : CCA Out) (w : CWithinA (fun _ => B) h r u a) :
    runP ((rprogA U cap np false (fun _ _ => True) (timedA C fun _ => B) (calmOrA C (SG.fewA g rforgedA)) E).via
      (@boxPA (kit O) cd nk cm) ({}, {})) hit ≤
      valT C U cap np (SG.fewA g rforgedA) (boxRA (mlkemAt O) cd nk cm) E (convT O B) + ((r + 2 ^ 15 * u : Nat) : Rat) ^ 2 / 2 ^ 512 :=
  @timed_le C h r u a (kit O) _ (suits O) cd U cap np nk cm g E B w
theorem calm_verifies (g : Nat) (E : Env) (o : Out × CS) (V : Setup) (s : RWorld K) :
    Verifies E o.1 (calmOrA C (SG.fewA g rforgedA) E o V s) := by
  unfold calmOrA; split
  · exact few_verifies ..
  · exact .inl rfl

variable {U : Setup} {cap : Caps} {c : Caps2} {m : Nat} {γ ε : Rat} (hC : 0 < C.per) (hm : 0 < m ∧ SG.Stays U m) (hp : c.np ≤ 2 ^ 120)
include hC hm hp
attribute [local irreducible] envLaw rctrlA boxRA boxX kemProgA AL.vaultSysA AG.wonN clkA in
theorem pointT {L : Kem1} (cd : Codec) {δ : Rat} (G : L.toKem.Good δ γ) {E : Env} (hE : envLaw.Supp E) (B : Prog (CCmdA L) (RAnsA L) Out)
    (w : CWithinA (fun _ => B) h r u a) : let cap' := { cap with kg := cap.kg / m }
    valT C U cap c.np (SG.fewA cap.kg rforgedA) (boxRA L cd c.nk c.cm) E B ≤
      valJ (wide U cap') cap' E (AG.simP L cd U cap' c.np c.nk c.cm false (clockedA C fun _ => B) E) +
        (advOpen L c.nk c.cm (kemProgA cd (bareA U cap c.np E (clockedA C (fun _ => B) E))) + roLossA c γ r u) := by
  intro cap'
  have H := AG.hopsU L
  have hf := onlyH_few (K := L) cap.kg
  have hf' := onlyH_calm C (AG.onlyH_cut hf)
  have x := (hopTimed L C _ (fun _ => haltC B) h r u a fun E =>
    ⟨haltC_bud (w E).1, haltC_bud (w E).2.1, haltC_bud (w E).2.2.1, haltC_bud (w E).2.2.2⟩).1 E
  have n := H.count U cap c.np false (fun _ _ => True) _ _ _ E r u hf' x.2.1 x.2.2.1
  have b := H.bud cd (rprogA U cap c.np false (fun _ _ => True) (timedA C fun _ => haltC B) (calmOrA C (orCutA (SG.fewA cap.kg rforgedA))) E)
  have one := AG.arU (H.fair cd U cap c.np c.nk c.cm false _ _ _ _ E (onlyH_calm C hf))
    (H.names cd δ γ G c.nk c.cm _ _ _ _ (cuts_timedA C U cap c.np false (fun _ => B) hf E) n.2.1 n.2.2.1)
    (H.box cd δ γ G c.nk c.cm _ _ _ _ ((b _).2.1 n.1) ((b _).1 n.2.1).2.1 ((b _).1 n.2.1).1) (AG.fairX_le ..)
    (H.early cd c.nk c.cm _ _ ((b _).2.1 n.1)) Rat.le_refl
  rw [AG.onL_eq] at one
  refine arQ one ?_ ?_
  · unfold bareA rprogA clockedA timedA
    rw [AG.advOpen_eq, AG.advOpen_eq, halt_eq, Prog.map, Prog.map, SC.via_bind, SK.N.bind_assoc']
    exact AG.drop_end cd c.nk c.cm _ (fun r => by split; exact AG.up_bud (hf' ..); trivial) {} [] {}
  refine at_one (v := valT C U cap c.np _ (boxLE L cd c.nk c.cm))
    (v' := fun E X => valJ (wide U cap') cap' E (AG.simP L cd U cap' c.np c.nk c.cm false (clockedA C fun _ => X) E)) hE (fun _ => out_zero ..)
    (fun _ => out_zero ..) ?_
  have k := (AG.hopsA L).ref cd U cap' c.np c.nk c.cm false hp .one (clockedA C (only E B))
  rw [forged_one] at k
  refine Rat.le_trans (hopCalm L cd U cap c.np c.nk c.cm false C _ (only E (haltC B)) _ hC)
    (Rat.le_trans (H.nocut cd U cap c.np c.nk c.cm false _ (clockedA C (only E B)) _ _ hp fun E' => ?_)
      (Rat.le_trans (SG.fewerA cd hp hm.1 hm.2 _ _) (Rat.le_trans k (le_of_eq' ?_))))
  rotate_left
  · unfold AL.succUFA AL.playA valJ AL.progA AG.simP AR.simR AR.simBy AR.simRun; rfl
  unfold clockedA timedA only; split
  · exact halt_eq C B _ ▸ AG.stops_stopA _
  · exact .coin _ fun b => b.elim
attribute [local irreducible] envLaw tblLaw tables rprogA boxRA boxPA runP convA convT routedT AG.simP kemProgA advOpen valJ valT clockedA timedA
theorem model_leT (hγ : SpreadAt γ ε) (G : Env → Tbl → PP Bool) (B : Tbl → CAdvA K Out) (mix : ∀ E τ j, B (mixJ τ j) E = B τ E)
    (w : ∀ O, CWithinA (B O) h r u a) (hG : ∀ E τ Ω, envLaw.Supp E → Fed E τ → (under Ω (G E τ)).E ind ≤
      (under Ω ((rprogA U cap c.np false (fun _ _ => True) (timedA C fun _ => B τ E) (calmOrA C (SG.fewA cap.kg rforgedA)) E).via
        (@boxPA (kit (kor τ Ω)) codec c.nk c.cm) ({}, {}))).E hit) :
    let cap' := { cap with kg := cap.kg / m }; let X := fun E O => convA O (clockedA C (fun E => routedT O (B O E)) E)
    (mean goodPads fun E τ => runP (G E τ) ind) ≤ AL.succUFA .one (wide U cap') cap' false (fun E => .coin (tblLaw padLaw E) fun O =>
        AG.simP (mlkemAt O) codec U cap' c.np c.nk c.cm false (X · O) E) +
      advOpenAt c.nk c.cm (fun O => kemProgA codec (.coin envLaw fun E => bareA U cap c.np (envOf O E) (X (envOf O E) O))) +
      (roLossA c γ r u + ((r + 2 ^ 15 * u : Nat) : Rat) ^ 2 / 2 ^ 512) + (meets c.nk (h + 2 ^ 9 * (u + 1)) + 1 / 2 ^ 279) + ε := by
  intro cap' X
  have v := fun E O => routedT_within O (B := B O E) fun _ => w O E
  have k := mean_chain (G := fun E τ => runP (G E τ) ind) (β := 1) (meets_nn ..) (sq_nn _) (roLossA_nn hγ.1 c r u) ⟨by decide, by decide⟩
    (fun E τ hE hτ => by
      have x := route_leT codec U cap c.np c.nk c.cm E τ (G E τ) C _ (calm_verifies C _ E) (B τ E) (w τ E).1 (w τ E).2.2.1 fun Ω => hG E τ Ω hE hτ
      simpa only [mix] using x)
    (fun E O => cast_leT C O codec U cap c.np c.nk c.cm cap.kg E _ (v E O))
    (fun E O hE b => (kem_good (of_decide_eq_false b)).elim fun _ g => pointT C hC hm hp codec g hE _ (convT_within O (v E O)))
    (fun _ _ => by unfold valT; exact (pr_test ..).2) (fun _ _ => by unfold valJ; exact (pr_test ..).1)
    (fun _ _ => by rw [Rat.sub_self]; unfold advOpen; exact (pr_test ..).1) hγ.2
  have e := fun E O => clocked_conv C O (fun E => routedT O (B O E)) E
  rw [valJ_coin]
  rw [Rat.one_mul] at k
  refine Rat.le_trans k (le_of_eq' (Eq.symm ?_))
  congr 4
  · exact E_congr _ fun E => E_congr _ fun O => congrArg _ ((simA_at ..).trans (by rw [simA_at (A := clockedA C _), e]))
  · exact E_congr _ fun O => (open_coin ..).trans (E_congr _ fun E => by rw [e])
end Threshold.Moulin.Ora
