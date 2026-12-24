import SpongeKem.Def
import Model.SG.Hop
import Model.SG.HopA
import Model.AG.Main
/-! The hops of the library, for one E. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX Classical
open E2E.AK hiding under

theorem delta_le {α : Type} {d : Dist α} {x : α} (hx : d.Supp x) {f g : α → Rat} (hf : ∀ y, y ≠ x → f y = 0) (hg : ∀ y, y ≠ x → g y = 0)
    (h : d.E f ≤ d.E g) : f x ≤ g x := byContradiction fun c => by
  have z := d.eq_zero_of_E_le_zero (f := fun y => f y - g y) (fun y => by
    by_cases e : y = x
    · subst e; grind
    · rw [hf y e, hg y e]; decide +kernel) (by rw [E_sub]; grind) x hx
  grind
/-- B at E₀, and no adversary elsewhere. -/
noncomputable def only {C R α : Type} (E₀ : Env) (B : Prog C R α) (E : Env) : Prog C R α := if E = E₀ then B else Prog.fail
theorem at_one {C R α β : Type} {E₀ : Env} (hE : envLaw.Supp E₀) {v : Env → Prog C R α → Rat} {v' : Env → Prog C R β → Rat}
    (hv : ∀ E, v E Prog.fail = 0) (hv' : ∀ E, v' E Prog.fail = 0) {B B'}
    (h : (envLaw.E fun E => v E (only E₀ B E)) ≤ envLaw.E fun E => v' E (only E₀ B' E)) : v E₀ B ≤ v' E₀ B' := by
  have k := delta_le hE (fun y e => by rw [only, if_neg e, hv]) (fun y e => by rw [only, if_neg e, hv']) h
  rwa [only, only, if_pos rfl, if_pos rfl] at k
theorem out_zero {Q A : Type} (k : Empty → Prog Q A Bool) (S : Sys Q A) : ((Prog.coin Dist.zero k).out S).Pr id = 0 :=
  (PG.out_coin ..).trans (E_zero_dist _)
theorem pr_test {α : Type} (d : Dist α) (p : α → Bool) : 0 ≤ d.Pr p ∧ d.Pr p ≤ 1 := ⟨E_test_nonneg _ (test_ind p), E_test_le_one _ (test_ind p)⟩

variable {K : Kem1} (cd : Codec) (U : Setup)
/-- The values of the games at E: over a store, and over ideal channels. -/
noncomputable def valS (cap : Caps) (np : Nat) {α : Type} (fin : Env → α → RWorld K → BP K Bool) (S : Sys (BQ K) (BA K)) (E : Env)
    (B : Prog (RCmd K) (RAns K) α) : Rat := ((rprog U cap np false (Borne U) (fun _ => B) fin E).out S).Pr id
noncomputable def valI (cap : Caps) (E : Env) (X : Prog E2E.Cmd E2E.Ans Out) : Rat :=
  ((prog U cap false (fun _ => X) (forged (Signed U)) E).out (vaultSys E eng cap.run)).Pr id
noncomputable def gapAt (nk cm : Nat) (T : BP K Bool) : Rat :=
  (T.out (fair cd (boxISys K cd nk cm false true))).Pr id - (T.out (fair cd (boxISys K cd nk cm false false))).Pr id
theorem kemGap_eq (T : Env → BP K Bool) (nk cm : Nat) : kemGap cd T nk cm = envLaw.E fun E => gapAt cd nk cm (T E) := by
  rw [kemGap, ← play_kem, ← play_kem]; exact (E_sub ..).symm
theorem gapAt_ge (nk cm : Nat) (T : BP K Bool) : 1 - 2 ≤ gapAt cd nk cm T := by
  have a := (pr_test (T.out (fair cd (boxISys K cd nk cm false true))) id).1
  have b := (pr_test (T.out (fair cd (boxISys K cd nk cm false false))) id).2
  unfold gapAt; grind
theorem valI_coin (cap : Caps) {β : Type} (d : Env → Dist β) (X : Env → β → Prog E2E.Cmd E2E.Ans Out) :
    succUF U cap false (Signed U) (fun E => .coin (d E) (X E)) = envLaw.E fun E => (d E).E fun b => valI U cap E (X E b) := by
  unfold succUF play valI prog Dist.Pr
  simp only [via, Prog.bind, PG.out_coin]
theorem arP {a b c d e e' f i x y w : Rat} (h1 : a ≤ b) (h2 : b ≤ c + x) (h3 : d + w ≤ e + y) (h4 : e ≤ e') (h5 : e' ≤ f + w) (h6 : f ≤ i) :
    a ≤ i + (c - d + (x + y)) := by grind

noncomputable def valR (cap : Caps) (np : Nat) {α : Type} (fin : EndA K α) (S : Sys (BQA K) (BAA K)) (E : Env)
    (B : Prog (RCmdA K) (RAnsA K) α) : Rat := ((rprogA U cap np false BorneA (fun _ => B) fin E).out S).Pr id
noncomputable def valJ (cap : Caps) (E : Env) (X : Prog AL.CmdA AL.AnsA Out) : Rat :=
  ((AL.progA U cap false (fun _ => X) (AL.forgedA .one) E).out (AL.vaultSysA .one E AD.engA cap.run)).Pr id
/-- The play without its end, as the adversary against the KEM runs it. -/
noncomputable def bareA (cap : Caps) (np : Nat) {α : Type} (E : Env) (B : Prog (RCmdA K) (RAnsA K) α) : AP K Bool :=
  ((stopA B).via (rctrlA cap E np false) { U := U }).map fun _ => false
theorem valJ_coin (cap : Caps) {β : Type} (d : Env → Dist β) (X : Env → β → Prog AL.CmdA AL.AnsA Out) :
    AL.succUFA .one U cap false (fun E => .coin (d E) (X E)) = envLaw.E fun E => (d E).E fun b => valJ U cap E (X E b) := by
  unfold AL.succUFA AL.playA valJ AL.progA Dist.Pr
  simp only [via, Prog.bind, PG.out_coin]
theorem open_coin (nk cm : Nat) (T : Env → AP K Bool) :
    advOpen K nk cm (kemProgA cd (.coin envLaw T)) = envLaw.E fun E => advOpen K nk cm (kemProgA cd (T E)) := by
  simp only [AG.advOpen_eq, AG.wonN_coin]
theorem forged_one : rforgedN (K := K) .one = rforgedA := by funext E o U s; exact rforgedN_one ..
theorem onlyH_few (g : Nat) : OnlyHA (SG.fewA (K := K) g rforgedA) := SG.onlyH_fewA fun E o U s => SK.onlyH_forged _ E o s
theorem arQ {a f i k k' x : Rat} (h1 : a ≤ f + k + x) (h2 : k ≤ k') (h3 : f ≤ i) : a ≤ i + (k' + x) := by grind

variable (cap : Caps) {m : Nat} (c : Caps2) {δ γ : Rat} (G : K.toKem.Good δ γ) (hm : 0 < m ∧ SG.Stays U m) (hp : c.np ≤ 2 ^ 120)
  {E : Env} (hE : envLaw.Supp E) {qH qR qM qA : Nat}
include G hm hp hE
attribute [local irreducible] envLaw rctrl boxSys boxISys boxESys fair vaultSys in
theorem point (B : Prog (RCmd K) (RAns K) Out) (w : RWithin (fun _ => B) qH qR qM qA) : let cap' := { cap with kg := cap.kg / m }
    valS U cap c.np (rforged (SG.Spent U cap.kg)) (boxSys K cd c.nk c.cm) E B ≤
      valI (wide U cap') cap' E (simP K cd U cap' c.np c.nk c.cm false (fun _ => B) E) +
        (gapAt cd c.nk c.cm (rprog U cap c.np false (Borne U) (fun _ => B) (rforged (SG.Spent U cap.kg)) E) + roLoss c γ qR qM qA) := by
  intro cap'
  have H := hops2 K
  have hf := SK.onlyH_forged (K := K) (SG.Spent U cap.kg)
  have z : ∀ {α : Type} (fin : Env → α → RWorld K → BP K Bool) S E, valS U cap c.np fin S E Prog.fail = 0 := fun _ _ _ => out_zero ..
  have n := (hopFair K cd U cap c.np false (Borne U) _ (fun _ => B) _ hf).2 E qR qM qA (w E).2.1 (w E).2.2.1 (w E).2.2.2
  have n' := (hopFair K cd U cap c.np false (Borne U) _ (fun _ => RO.stop RCmd.isHear B) _ (SK.T.onlyH_orCut hf)).2 E qR qM qA
    (w.stop E).2.1 (w.stop E).2.2.1 (w.stop E).2.2.2
  refine arP (at_one hE (z _ _) (z _ _) ((hopFair K cd U cap c.np false (Borne U) _ (only E B) _ hf).1 c.nk c.cm))
    (H.draw cd δ γ G c.nk c.cm _ _ _ n.2.2.2 n.2.2.1)
    (H.box cd δ γ G c.nk c.cm _ _ _ _ _ (SK.T.cuts_borne U cap c.np false (fun _ => B) hf E) n.1 n.2.1 n.2.2.1) (SK.fair_le ..)
    (H.early cd c.nk c.cm _ _ n'.1) ?_
  refine at_one (v := valS U cap c.np _ _) (v' := fun E X => valI (wide U cap') cap' E (simP K cd U cap' c.np c.nk c.cm false (fun _ => X) E))
    hE (z _ _) (fun _ => out_zero ..) ?_
  refine Rat.le_trans (H.nocut cd U cap c.np c.nk c.cm false _ (only E B) (only E (RO.stop RCmd.isHear B)) _ hp fun E' => ?_)
    (Rat.le_trans (SG.S.fewer K cd U cap cap' _ _ _ m false _ hp hm rfl) ((H.ref cd U cap' c.np c.nk c.cm false hp).1 _))
  unfold only; split
  · exact SK.T.stops_stop B
  · exact .coin _ fun b => b.elim
attribute [local irreducible] envLaw rctrlA boxRA boxX kemProgA AL.vaultSysA AG.wonN in
theorem pointA (B : Prog (RCmdA K) (RAnsA K) Out) (w : WithinA (fun _ => B) qH qR qM qA) : let cap' := { cap with kg := cap.kg / m }
    valR U cap c.np (SG.fewA cap.kg rforgedA) (boxRA K cd c.nk c.cm) E B ≤
      valJ (wide U cap') cap' E (AG.simP K cd U cap' c.np c.nk c.cm false (fun _ => B) E) +
        (advOpen K c.nk c.cm (kemProgA cd (bareA U cap c.np E B)) + roLossA c γ qR qM) := by
  intro cap'
  have H := AG.hopsU K
  have hf := onlyH_few (K := K) cap.kg
  have n := H.count U cap c.np false BorneA _ (fun _ => stopA B) _ E qR qM (AG.onlyH_cut hf) (AG.stopA_bud (w E).2.1) (AG.stopA_bud (w E).2.2.1)
  have b := H.bud cd (rprogA U cap c.np false BorneA (fun _ => stopA B) (orCutA (SG.fewA cap.kg rforgedA)) E)
  have one := AG.arU (H.fair cd U cap c.np c.nk c.cm false BorneA _ (fun _ => B) _ E hf)
    (H.names cd δ γ G c.nk c.cm _ _ _ _ (H.cuts U cap c.np false _ (fun _ => B) _ E hf) n.2.1 n.2.2.1)
    (H.box cd δ γ G c.nk c.cm _ _ _ _ ((b _).2.1 n.1) ((b _).1 n.2.1).2.1 ((b _).1 n.2.1).1) (AG.fairX_le ..)
    (H.early cd c.nk c.cm _ _ ((b _).2.1 n.1)) Rat.le_refl
  rw [AG.onL_eq] at one
  refine arQ one ?_ ?_
  · rw [AG.advOpen_eq, AG.advOpen_eq]
    exact AG.drop_end cd c.nk c.cm _ (fun r => by split; exact AG.up_bud (AG.onlyH_cut hf ..); trivial) {} [] {}
  refine at_one (v := valR U cap c.np _ (boxLE K cd c.nk c.cm))
    (v' := fun E X => valJ (wide U cap') cap' E (AG.simP K cd U cap' c.np c.nk c.cm false (fun _ => X) E)) hE (fun _ => out_zero ..)
    (fun _ => out_zero ..) ?_
  have r := (AG.hopsA K).ref cd U cap' c.np c.nk c.cm false hp .one (only E B)
  rw [forged_one] at r
  refine Rat.le_trans (H.nocut cd U cap c.np c.nk c.cm false _ (only E B) (only E (stopA B)) _ hp fun E' => ?_)
    (Rat.le_trans (SG.fewerA cd hp hm.1 hm.2 _ _) (Rat.le_trans r (le_of_eq' ?_)))
  rotate_left
  · unfold AL.succUFA AL.playA valJ AL.progA AG.simP AR.simR AR.simBy AR.simRun; rfl
  unfold only; split
  · exact AG.stops_stopA B
  · exact .coin _ fun b => b.elim
end Threshold.Moulin.Ora
