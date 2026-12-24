import Sylvanite.Proof.Math.Quantum.SimLink
import Sylvanite.Proof.Math.Quantum.Partial
/-! The value of game R4 is the mean of the game on strings. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf.TS
open Quantum Suite Suite.QPrf Seeding Bridge Function Model Scheme
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {E : (C.suite N).cl.Thin} {M : Reg Bytes} {α : Type}
  {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
  {Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F} {hT : Tags T}
  {d : (C.suite N).ServerKey}
  {mk : Comp (Q₂ C N) (R₂ C N) (Made C N)}

/-- Three independent tables make one random function on strings. -/
theorem out_strings {β γ : Type} (p : Comp (Q₂ C N) (R₂ C N) γ) {g' : γ → ℝ≥0∞} (hg' : ∀ a, g' a ≤ 1)
    (c : Comp Bytes (RB Bytes Block) β) {g : β → ℝ≥0∞} (hg : ∀ a, g a ≤ 1)
    {v : (∀ q, R₂ C N q) → (∀ q, (C.suite N).cl.R q) → ℝ≥0∞}
    (h₁ : ∀ H, Mean (v H) (Ex (p.eval H) g'))
    (h₂ : ∀ H Hc, Mean (fun Hr => Ex (c.eval (strOf T Hc H Hr)) g) (v H Hc)) :
    Ex (Sylvanite.out (unif _) p []) g' = Ex (Sylvanite.out (unif _) c []) g := by
  rw [← (intoZ C N).out_up p, ← T.β.toLocal_law _ c, ← Local.out_inner]
  have e := ((clZ C N).drop_law _ (T.β.toLocal.inner c [])).symm.trans (Local.out_inner ..).symm
  refine Eq.trans (b := Ex (Sylvanite.out (unif _) ((clZ C N).drop.inner (T.β.toLocal.inner c []) [])
    []) g) ?_ (congrArg (Ex · g) (by convert e.symm))
  refine (mean_out _ hg' _).unique ((mean_out _ hg _).congr fun H => ?_)
  rw [Into.eval_up]
  refine ((clZ C N).drop.mean_inner _ hg [] _).unique ((h₁ _).congr fun Hc => ?_)
  rw [drop_clZ]
  exact (h₂ _ Hc).unique ((T.β.toLocal.mean_inner c hg [] (zOf Hc _)).congr fun Hr => by
    simp only [Log.overlay_nil])

theorem eval_via₂ {β : Type} (c : Comp (Q₂ C N) (R₂ C N) β) (Hc H Hr) :
    (c.subst (via₂ T.β.read)).eval (strOf T Hc H Hr) = c.eval H :=
  eval_subst_of _ _ _ (by rintro (q | q | q) <;> exact T.β.eval_read_toLocal ..) c

/-- The outputs are fixed. -/
def fixOut (Z : Outs (C.suite N) u) : ∀ y : Out C N u, Comp Bytes (RB Bytes Block) (OutR N u y)
  | .inl b => ask b
  | .inr p => pure (some (Z p))

variable (T E ρ Pt hT d) in
open Classical in
/-- The game on the full database, as a classical program on strings. -/
noncomputable def progM (ks : List (Made C N)) (c : FProg C N u M α) (W : α → Prop)
    (Z : Outs (C.suite N) u) : Comp Bytes (RB Bytes Block) Bool :=
  (fun o => o.any fun a => a.1.any fun r => decide (W r.1)) <$>
    (den ask (CProg.run ((runM T E ρ Pt hT d ks c {}).simE compileM []))).subst (fixOut Z)

theorem ex_progM (ks) (c : FProg C N u M α) (W Z O) :
    Ex ((progM T E ρ Pt hT d ks c W Z).eval O) (fun b => if b then 1 else 0) =
      valM T E ρ Pt hT d ks c W Z O := by
  rw [progM, eval_map, ex_map, eval_subst_of (H := outAt O Z) O _ (by rintro (b | p) <;> simp [fixOut, joinH]),
    valM, ← Quantum.ex_dense (hash := ask) (Answers.of fun q t => by simp)]
  rw [eval_eq_run, ex_map]
  refine ex_congr _ fun o _ => ?_
  rcases o with _ | ⟨_ | r, L⟩
  · rfl
  · rfl
  · classical exact if_congr decide_eq_true_iff rfl rfl

theorem valM_le_one (ks) (c : FProg C N u M α) (W Z O) : valM T E ρ Pt hT d ks c W Z O ≤ 1 := by
  rw [← ex_progM]; exact ex_le_of_le _ fun _ _ => by split_ifs <;> simp

section
variable {QR : Type} {S : Suite} {RR : QR → Type} [DecidableEq QR] {M : Reg (Q S QR)}
  (X : Points (R1 S u) (Grp S u) S.P.F) (K : Keys S u) (G : Syms S u) (Z : Outs S u)
  (H : ∀ q, R S RR q)

/-- The calls of game R4 as Kraus programs. -/
noncomputable abbrev kGame := kcomp (gstep (M := M) K G Z H) (kcomp X.ideal coX)

theorem sub_kGame (x s) : Sub (kGame (M := M) X K G Z H x s) :=
  sub_kcomp _ (sub_kcomp _ coX_sub) x s

theorem idealVal_eq (B : Suite.QPrf.Adv S u RR M α) (g) : X.idealVal (gateProg K G Z H B) g =
    wp (B.sim (kGame X K G Z H) (({}, [], []), [], [])) (Quantum.out fun o => g o.1) (start _ _) := by
  rw [← wp_kcomp, ← wp_kcomp, Points.idealVal, gateProg, sim_map, wp_sim_map]
  rfl
end

variable (d Pt mk) in
/-- Keys from `mk` with their symbols. -/
noncomputable def parOf : Par C N u := ⟨d, Pt, fun ks => symsOf (sks u d ks), fun _ => mk⟩

open Classical in
theorem mean_valM (hs : Single T.β E) (h₁ : Singles T) {dl cm}
    (hX : (E.qext _ _ _ : QExtractor C N u).Sound (C.suite N).RelCl dl cm) (A : RestS T M α)
    (W : α → Prop) (ks Z H) : ∃ v : _ → ℝ≥0∞, (∀ Hc, v Hc ≤ 1) ∧ Mean v
      (at4 T (E.qext _ _ _) (parOf Pt d mk) (fun m => T.hat (A m)) ks
        (fun r => if (E.qext _ _ _ : QExtractor C N u).ok r.2 ∧ W r.1 then 1 else 0) Z H) ∧
      ∀ Hc, Mean (fun Hr => valM T E T.β.read Pt hT d ks (advF T d A ks (secs u ks)) W Z
        (strOf T Hc H Hr)) (v Hc) := by
  have le : ∀ {β B} [Fintype B] (p : β → Prop) [DecidablePred p] a (φ : Vec B),
      Quantum.out (fun o => if p o then (1 : ℝ≥0∞) else 0) a φ ≤ nsq φ := fun p _ a φ => by
    by_cases h : p a <;> simp [Quantum.out, h]
  let κ := kGame (M := E.reg (R₂ C N) (regF T M)) Pt (keysOf (sks u d ks)) (symsOf (sks u d ks)) Z H
  have hκ : ∀ x s, Sub (κ x s) := sub_kGame _ _ _ _ _
  have m := E.mean_qext hκ (le fun o => o.1.2.2 ∧ W o.1.1) (ctxOf (pubs (u := u) d ks))
    (preB T d (fun m => T.hat (A m)) ks (secs u ks)) ([], true) [] (({}, [], []), [], []) (start _ _)
  have f := fun Hc => mean_front T d (κ := kcomp (E.stepAt Hc (ctxOf (pubs (u := u) d ks))) κ)
    (sub_kcomp _ hκ) (le fun o => o.2.1.2 ∧ W o.1) A [] ks (secs u ks)
    (([], true), ({}, [], []), [], []) (start _ _)
  have l := fun Hc => (f Hc).congr fun Hr => show _ = valM T E T.β.read Pt hT d ks
      (advF T d A ks (secs u ks)) W Z (strOf T Hc H Hr) by
    rw [← link_eq hs h₁, idealVal_eq, Log.overlay_nil, ← wp_kcomp]; rfl
  refine ⟨_, fun Hc => (l Hc).le_const fun _ => valM_le_one .., ?_, l⟩
  have e : at4 T (E.qext _ _ _) (parOf Pt d mk) (fun m => T.hat (A m)) ks
      (fun r => if (E.qext _ _ _ : QExtractor C N u).ok r.2 ∧ W r.1 then 1 else 0) Z H =
      Pt.idealVal (gateProg (keysOf (sks u d ks)) (symsOf (sks u d ks)) Z H
        (advB T (E.qext _ _ _) d (fun m => T.hat (A m)) ks (secs u ks)))
      (fun r => if (E.qext _ _ _ : QExtractor C N u).ok r.2 ∧ W r.1 then 1 else 0) := by
    rw [ideal_eq_run4]; unfold at4; congr
  rw [e, idealVal_eq, advB_eq T d hX]
  exact m.congr fun Hc => by
    rw [Log.overlay_nil]
    refine Eq.trans ?_ (wp_kcomp _ κ _ _ _ _ _); rfl

open Classical in
theorem mean_gameM (hs : Single T.β E) (h₁ : Singles T) {dl cm}
    (hX : (E.qext _ _ _ : QExtractor C N u).Sound (C.suite N).RelCl dl cm) (A : RestS T M α)
    (W : α → Prop) : Mean (gameOf T E T.β.read Pt hT d mk A W)
      (Ex ((iter mk u).run (ro (unif (R₂ C N))) []) fun o => if Distinct u o.1 ∧ failed u o.1 = [] then
        val4 T (E.qext _ _ _) (parOf Pt d mk) (fun m => T.hat (A m)) o.1
          (fun r => if (E.qext _ _ _ : QExtractor C N u).ok r.2 ∧ W r.1 then 1 else 0) o.2 else 0) := by
  have hg : ∀ b : Bool, (if b then 1 else 0 : ℝ≥0∞) ≤ 1 := fun b => by split_ifs <;> simp
  choose v v₁ v₂ v₃ using mean_valM (Pt := Pt) (hT := hT) (d := d) (mk := mk) hs h₁ hX A W
  let c := (iter mk u).subst (via₂ T.β.read) >>= fun ks => if Distinct u ks ∧ failed u ks = [] then
    coin (PMF.uniformOfFintype _) >>= progM T E T.β.read Pt hT d ks (advF T d A ks (secs u ks)) W
    else pure false
  let p := iter mk u >>= fun ks => if Distinct u ks ∧ failed u ks = [] then
    (fun o => o.2.2.ok && decide ((E.qext _ _ _ : QExtractor C N u).ok o.1.2 ∧ W o.1.1)) <$>
      prog4 T (E.qext _ _ _) (parOf Pt d mk) (fun m => T.hat (A m)) ks else pure false
  have b : ∀ (x : Bool) (y : Prop) [Decidable y], (if (x && decide y) = true then 1 else 0 : ℝ≥0∞) =
      if x = true then (if y then 1 else 0) else 0 := fun x y _ => by
    cases x <;> by_cases y <;> simp [*]
  have ec : ∀ O, Ex (c.eval O) (fun b => if b then 1 else 0) = gameOf T E T.β.read Pt hT d mk A W O :=
    fun O => by
      rw [eval_bind, ex_bind, gameOf]
      refine ex_congr _ fun ks _ => ?_
      split_ifs
      · simp only [eval_bind, eval_coin, ex_bind, ex_progM]
      · exact (ex_pure ..).trans rfl
  have e := out_strings (T := T) p hg c hg (v := fun H Hc => Ex ((iter mk u).eval H) fun ks =>
    if Distinct u ks ∧ failed u ks = [] then Ex (PMF.uniformOfFintype _) fun Z => v ks Z H Hc else 0)
    (fun H => by
      rw [eval_bind, ex_bind]
      refine Mean.ex _ (fun ks Hc => ?_) fun ks => ?_
      · split_ifs; exacts [ex_le_of_le _ fun _ _ => v₁ .., zero_le]
      split_ifs
      · rw [eval_map, ex_map]
        simp only [b]
        exact (eval_prog4 ks (fun r => if (E.qext _ _ _ : QExtractor C N u).ok r.2 ∧ W r.1 then 1 else 0)
          H).symm ▸ Mean.ex _ (fun _ _ => v₁ ..) fun Z => v₂ ..
      · erw [ex_pure]; exact Mean.const 0)
    (fun H Hc => by
      simp only [ec, gameOf, eval_via₂]
      refine Mean.ex _ (fun ks Hr => ?_) fun ks => ?_
      · split_ifs; exacts [ex_le_of_le _ fun _ _ => valM_le_one .., zero_le]
      split_ifs
      · exact Mean.ex _ (fun _ _ => valM_le_one ..) fun Z => v₃ ..
      · exact Mean.const 0)
  have m := (mean_out c hg []).congr fun O => (ec _).trans (by rw [Log.overlay_nil])
  rw [← e] at m
  convert m using 1
  rw [Sylvanite.out, ex_map, run_bind, ex_bind]
  refine ex_congr _ fun o _ => ?_
  split_ifs
  · simp only [val4, Sylvanite.out, run_map, ex_map, b]
  · erw [run_pure, ex_pure]; rfl

end Sylvanite.Final.QPrf.TS
