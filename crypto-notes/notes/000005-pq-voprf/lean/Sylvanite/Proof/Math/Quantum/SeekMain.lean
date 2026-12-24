import Sylvanite.Proof.Math.Quantum.SeekFront
import Sylvanite.Proof.Math.Quantum.KeyStepDefs
/-! The search on strings has the law of the typed search. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Seeding Bridge Function Sylvanite.Cost Model
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  {M : Reg Bytes} {α : Type} (d : (C.suite N).ServerKey) {E : (C.suite N).cl.Thin} {DT : Finset E.T}
  (hD : (carve T.β E).Dom M DT)

/-- A program on strings, with its registers, as a classical program. -/
noncomputable def denS (c : SProg E Block M Bool) : SymStr (C.suite N) Bool :=
  den (fun q => ask (R := SumR (RB Bytes Block) fun _ => (C.suite N).P.F) (.inl q))
    ((carve T.β E).ops hD c).run

section Fixed
variable (G : (C.suite N).SymQ → (C.suite N).P.F) (Hc : ∀ q, (C.suite N).cl.R q) (H : ∀ q, R₂ C N q)
  (Hr : ∀ q, T.β.SideR q)

theorem read_strOf (q) : (liftR (T.β.read q)).subst (atR (RX := fun _ : E.T => E.D) (strOf T Hc H Hr)) =
    .pure (zOf Hc H q) := by
  rw [read_at]
  have := (eval_of_val (T.β.val_read (strOf T Hc H Hr) q)).symm.trans (T.β.eval_read_toLocal _ _ q)
  exact congrArg _ ((PMF.mem_support_pure_iff _ _).1 (this ▸ (PMF.mem_support_pure_iff _ _).2 rfl))

variable {T} {O : Bytes → Block} {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
  {F : ∀ q, (C.seeding N).R q}
  (hρ : ∀ q, (liftR (ρ q)).subst (atR (RX := fun _ : E.T => E.D) O) = .pure (F q))

include hρ in
theorem wp_rdS (q L f ψ) : wp ((rdS E ρ q).sim (krausS T.β E hD O G) (L, ())) f ψ =
    f ((intoZ C N).pull F q, L, ()) ψ := by
  rw [rdS, Carve.wp_reads]
  rcases q with q | q | q <;> erw [hρ] <;> rfl

include hρ in
theorem wp_server {β} (c : SM (C.suite N) (RR C N) β) (L f ψ) :
    wp ((c.subst fun | .inl q => rdS E ρ q | .inr q => TProg.call (.inr q)).sim
      (krausS T.β E hD O G) (L, ())) f ψ =
    Ex (c.eval (joinH ((intoZ C N).pull F) G)) fun a => f (a, L, ()) ψ := by
  induction c with
  | pure a => exact (ex_pure a fun a => f (a, L, ()) ψ).symm
  | sample p k ih => exact (ex_congr _ fun b _ => ih b).trans (ex_bind ..).symm
  | query x k ih =>
    rw [subst_query, eval_query]
    erw [wp_sim_bind]
    rcases x with q | q
    · exact (wp_rdS hD G hρ ..).trans (ih _)
    · simp only [TProg.call, sim_ask, Carve.kraus, wp_map, wp_coin, ex_pure]; exact ih _

include hρ in
theorem val_amongS (J : Maker C N) (B : List (Made C N) → Fin (u + 1) → SProg E Block M Bool) (k) :
    (carve T.β E).val hD O G (amongS T d J (rdS E ρ) B k) = Ex ((J.first k).eval ((intoZ C N).pull F)) fun l =>
      Ex (PMF.uniformOfFintype (Fin (u + 1))) fun n => Ex ((iter J.mk u).eval ((intoZ C N).pull F))
        fun ks => (carve T.β E).val hD O G (B (ks.insertIdx n (l, (blank T d k).2)) n) := by
  have h : ∀ {β} (c : Comp (Q₂ C N) (R₂ C N) β) L f ψ,
      wp ((c.subst (rdS E ρ)).sim (krausS T.β E hD O G) (L, ())) f ψ =
        Ex (c.eval ((intoZ C N).pull F)) fun a => f (a, L, ()) ψ := fun c L f ψ => by
    induction c with
    | pure a => exact (ex_pure a fun a => f (a, L, ()) ψ).symm
    | sample p k ih => exact (ex_congr _ fun b _ => ih b).trans (ex_bind ..).symm
    | query x k ih =>
      rw [subst_query, eval_query]
      erw [wp_sim_bind]
      exact (wp_rdS hD G hρ ..).trans (ih _)
  refine ((wp_sim_bind _ ((J.first k).subst (rdS E ρ)) _ ..).trans (h ..)).trans
    (ex_congr _ fun l _ => ex_congr _ fun n _ => ?_)
  exact (wp_sim_bind _ ((iter J.mk u).subst (rdS E ρ)) _ ..).trans (h ..)

variable (T) (ks : List (Made C N)) (n : Fin u)

/-- The server under fixed functions. -/
noncomputable def srvAt (y : Q₂ C N ⊕ PQ (C.suite N) u) (s : WSt (C.suite N) u) :=
  (symSrv (RR := RR C N) (keysOf (sks u d ks)) (symsOf (sks u d ks)) n y s).eval (joinH H G)

/-- The extractor on the tree, over typed queries. -/
noncomputable abbrev kV := killed (E.step (M := regF T M) (ctxOf fun j => (sks u d ks j).pub))
  (E.carve.kraus (dom_F T hD) (joinH Hc H) fun y => srvAt d G H ks n (.inr y))

/-- A typed query when all but the inner values are fixed. -/
noncomputable def zAt : ∀ q : (C.seeding N).Q, Comp E.T (fun _ => E.D) ((C.seeding N).R q)
  | .inl (.inr (.inl q)) => E.at Hc q
  | q => .pure (zOf Hc H q)

theorem kV_typed (q L s f ψ) : wp ((typedV T q).sim (kV T d hD G Hc H ks n) ((), L, s)) f ψ =
    wp ((zAt Hc H q).sim cread L) (fun o => f (o.1, (), o.2, s)) ψ := by
  rcases q with (q | q | q) | q
  · rfl
  · simp only [typedV, vcall, sim_ask, wp_killed_step, ProofSys.Thin.step, wp_sim_map, Carve.wp_reads]
    rw [E.read_at Hc fun _ => rfl]; rfl
  · rfl
  · rfl

theorem readS_zAt (q) : (readS T.β E T.β.read (.inr q)).subst (atR (strOf T Hc H Hr)) = zAt Hc H q := by
  have h := read_strOf (E := E) T Hc H Hr
  rcases q with (q | q | q) | q
  exacts [h _, E.read_at Hc (fun q => h (.inl (.inr (.inl q)))) q, h _, h _]

theorem readS_strOf (hs : Single T.β E) (ρ b) : (readS T.β E ρ (.inl b)).subst (atR (strOf T Hc H Hr)) =
    (T.β.dec b).elim (.pure (Hr (.inr b))) fun x =>
      (fun r => (T.β.split x.1).symm (r, Hr (.inl x.1)) x.2) <$> zAt Hc H x.1 := by
  change (((carve T.β E).src b).elim (pure (strOf T Hc H Hr b)) fun t => (fun d =>
    (carve T.β E).put b d (strOf T Hc H Hr b)) <$> ask (Q := E.T ⊕ Bytes)
      (R := SumR (fun _ => E.D) (RB Bytes Block)) (.inl t)).subst _ = _
  simp only [toLocal, carve, strOf]
  cases hd : T.β.dec b with
  | none => rfl
  | some x =>
    obtain ⟨(q | q | q) | q, i⟩ := x
    · rfl
    · simp only [Option.elim_some, zAt, ProofSys.Thin.at]
      cases e : E.src q with
      | none => rfl
      | some t =>
        have := hs q t e
        have h : ∀ r, (fun _ => (T.β.split (.inl (.inr (.inl q)))).symm
            (r, Hr (.inl (.inl (.inr (.inl q))))) i) =
            (T.β.split _).symm (r, Hr (.inl (.inl (.inr (.inl q))))) := fun r =>
          funext fun j => by rw [Subsingleton.elim i j]
        simp only [Option.elim_some, h, Equiv.apply_symm_apply]
        rfl
    · rfl
    · rfl

theorem mixed_queryF (hs : Single T.β E) (q : Query (RB Bytes Block) M) :
    (E.carve.mixed (dom_F T hD) (queryF T Hr q)).q (joinH Hc H) =
      ((carve T.β E).mixed hD q).q (strOf T Hc H Hr) := by
  simp only [Carve.mixed]
  congr 1
  · funext w
    change Option.bind (Option.bind (Option.bind (Option.bind (q.at' w) _) _) _) _ = _
    cases q.at' w with
    | none => rfl
    | some b =>
      simp only [Option.bind_some, Local.inr, toLocal, carve]
      cases T.β.dec b with
      | none => rfl
      | some x => obtain ⟨(q | q | q) | q, i⟩ := x <;> rfl
  · funext G'
    rw [join_strOf T hs]
    refine congrArg q.σ (apart_congr T ?_ _)
    rintro ((q | q | q) | q) <;> rfl

theorem pull_zOf : (intoZ C N).pull (zOf Hc H) = H := by
  funext q; rcases q with q | q | q <;> rfl

theorem seek_step (hs : Single T.β E) (x s f ψ) :
    wp ((lowerAt T Hr x).sim (kV T d hD G Hc H ks n) s) (fun o => f (o.1, o.2.2.2, o.2.2.1, ())) ψ =
      wp (killed (seekStep T d E T.β.read ks n) (krausS T.β E hD (strOf T Hc H Hr) G) x
        (s.2.2, s.2.1, ())) f ψ := by
  obtain ⟨⟨⟩, L, s⟩ := s
  have h := read_strOf (E := E) T Hc H Hr
  rw [wp_killed_step]
  rcases x with ((I | q) | b | q) | v | y
  · rfl
  · simp only [lowerAt, vcall, sim_ask, wp_killed_step, ProofSys.Thin.step, seekStep, wp_sim_map,
      TProg.call, Carve.kraus, wp_map, wp_apply]
    erw [mixed_queryF T hD Hc H Hr hs]; rfl
  · simp only [seekStep, wp_sim_map, Carve.wp_reads, readS_strOf T Hc H Hr hs, lowerAt]
    cases T.β.dec b with
    | none => rfl
    | some x =>
      refine (wp_sim_map ..).trans ((kV_typed ..).trans ?_)
      exact Eq.symm (wp_sim_map ..)
  · simp only [seekStep, wp_sim_map, Carve.wp_reads, lowerAt]
    erw [readS_zAt]
    exact kV_typed ..
  · simp only [lowerAt, vcall, sim_ask, wp_killed_step, ProofSys.Thin.step, seekStep, wp_sim_map]
    rw [E.wp_check Hc (fun _ => rfl)]
    erw [E.wp_check Hc fun q => h (.inl (.inr (.inl q)))]
    refine congrArg (wp _ · ψ) (funext fun o => funext fun φ => ?_)
    split_ifs
    · refine congrArg (wp _ · φ) (funext fun o => funext fun φ => ?_)
      refine congrArg (wp _ · φ) (funext fun W => funext fun φ => ?_)
      cases E.fin _ _ W <;> rfl
    · rfl
  · simp only [lowerAt, vcall, sim_ask, wp_killed_step, ProofSys.Thin.step, seekStep, wp_sim_map,
      TProg.call, Carve.kraus, wp_map, wp_coin]
    erw [wp_server hD G h, pull_zOf]; rfl

open Classical in
theorem eval_witExp {M' : Reg (Q₂ C N)} (B : Suite.QPrf.Adv (C.suite N) u (RR C N) M' α) (W : α → Prop) :
    Ex (evalAt ((witExp (keysOf (sks u d ks)) (symsOf (sks u d ks)) n B W).with G) H)
      (fun b => if b then 1 else 0) =
    Ex ((den (fun q => ask (R := SumR (R₂ C N) (PR (C.suite N) u)) (.inl q)) B).run
      (srvAt d G H ks n) ([], none)) fun o => if W o.1 then 1 else 0 := by
  have e : (witExp (keysOf (sks u d ks)) (symsOf (sks u d ks)) n B W).with G =
      (fun o => decide (W o.1)) <$> B.sim (onCalls fun q s => (symSrv (keysOf (sks u d ks))
        (symsOf (sks u d ks)) n q s).subst (ansY G)) ([], none) := by
    rw [Exp.with, witExp, subst_map, subst_sim]
    congr 2; funext x s
    rcases x with o | q
    · rfl
    · simp only [onCalls, liftR, subst_subst]; congr 1; funext y; cases y <;> rfl
  have e' : ∀ {β} (c : SM (C.suite N) (RR C N) β), (c.subst (ansY G)).eval H = c.eval (joinH H G) :=
    fun c => eval_subst_of _ _ _ (by rintro (q | q) <;> rfl) c
  rw [e, ← eval_den, Local.den_map, eval_map, eval_den, evalAt_onCalls,
    run_den (H := fun _ => H) fun q s => by
      rw [run_ask]; exact (eval_map ..).trans (PMF.pure_map ..)]
  simp only [ex_map, e', decide_eq_true_eq]
  rfl

theorem sub_kV (x s) : Sub (kV T d hD G Hc H ks n x s) := sub_killed _ (Carve.sub_kraus _ _ _ _) _ _

theorem out_if_le {B β : Type} [Fintype B] (p : β → Prop) [DecidablePred p] (o : β) (φ : Vec B) :
    Quantum.out (fun o => if p o then 1 else 0) o φ ≤ nsq φ :=
  mul_le_of_le_one_left' (by dsimp only; split_ifs <;> simp)

theorem val_le_one (O) (c : SProg E Block M Bool) : (carve T.β E).val hD O G c ≤ 1 :=
  (wp_mono _ (out_if_le fun o : Bool × _ => o.1 = true) _).trans
    ((wp_nsq_le (Sub.sim (Carve.sub_kraus _ _ _ _) c _) _).trans nsq_start.le)

open Classical in
/-- The value of the typed experiment on the tree. -/
noncomputable def valV (c : VP T u M α) (W : α → Prop) : ℝ≥0∞ :=
  wp (c.sim (kV T d hD G Hc H ks n) ((), [], [], none))
    (Quantum.out fun o => if W o.1 then 1 else 0) (start _ _)

theorem valV_le (c : VP T u M α) (W) : valV T d hD G Hc H ks n c W ≤ 1 := by
  classical
  exact (wp_mono _ (out_if_le fun o : α × _ => W o.1) _).trans
    ((wp_nsq_le (Sub.sim (sub_kV T d hD G Hc H ks n) c _) _).trans nsq_start.le)

theorem mean_valV {X : QExtractor C N u} (hE : E.Implements X) (c : VP T u M α) (W) :
    Mean (fun Hc => valV T d hD G Hc H ks n c W)
      (Ex (evalAt ((witExp (keysOf (sks u d ks)) (symsOf (sks u d ks)) n
        (c.sim (X.step (ctxOf fun j => (sks u d ks j).pub)) X.init)
        fun r => X.ok r.2 ∧ W r.1).with G) H) fun b => if b then 1 else 0) := by
  classical
  erw [eval_witExp]
  have m := hE (ctxOf fun j => (sks u d ks j).pub) (regF T M) DT (dom_F T hD) H (srvAt d G H ks n)
    (fun q s => (eval_map ..).trans (PMF.pure_map ..)) c ([], none)
    (fun o => if W o.1 then 1 else 0) (fun _ => by split_ifs <;> simp)
  refine (ex_congr _ fun o _ => ?_ : _ = _) ▸ m
  by_cases h : X.ok o.1.2 = true <;> simp [h]

open Classical in
theorem mean_strings (hs : Single T.β E) (A : RestS T M α) (W : α → Prop) (sec L) :
    Mean (fun Hr => (carve T.β E).val hD (strOf T Hc H (Log.overlay L Hr)) G
      ((·.elim false fun o => decide (W o.1)) <$>
        (advF T d A ks sec).simE (seekStep T d E T.β.read ks n) ([], none)))
      (valV T d hD G Hc H ks n (preB T d (fun m => T.hatFrom L (A m)) ks sec) W) := by
  refine (mean_front T d (sub_kV T d hD G Hc H ks n) (out_if_le fun o : α × _ => W o.1)
    A L ks sec _ _).congr fun Hr => ?_
  rw [sim_subst, Carve.val, wp_sim_map]
  refine (wp_sim_state (fun s : Unit × _ × _ => (s.2.2, s.2.1, ())) _ _
    (seek_step T d hD G Hc H _ ks n hs) _ _
    (Quantum.out fun o => if W o.1 then 1 else 0) _).trans ?_
  rw [← wp_killed]
  refine congrArg (wp _ · _) (funext fun o => funext fun φ => ?_)
  rcases o with ⟨_ | a, t⟩ <;> simp [Quantum.out]

end Fixed

/-- The typed search for the maker `J`; for `Maker.plain` it is `seeker`. -/
noncomputable abbrev seekerG (J : Maker C N) (X : QExtractor C N (u + 1))
    (A : Fin (u + 1) → Rest (T.regI M) α) (W : α → Prop) :=
  J.after T d (winFam d (fun n ks => advB T X d (A n) ks (update (secs (u + 1) ks) n []))
    fun r => X.ok r.2 ∧ W r.1)

theorem seek_matches (J : Maker C N) (hs : Single T.β E) {X : QExtractor C N (u + 1)}
    (hE : E.Implements X) {dl cm}
    (hX : X.Sound (C.suite N).RelCl dl cm) (A : Fin (u + 1) → RestS T M α) (W : α → Prop) (G L) :
    Matches (Z := C.seeding N) G (seekerG T d J X (fun n m => T.hatFrom L (A n m)) W)
      (ownTab T.β G (fun k => denS T hD (seekG T d E T.β.read J A W k)) L) := by
  classical
  let v := fun H Hc ks (n : Fin (u + 1)) => if Distinct (u + 1) ks ∧ ks.length = u + 1 then
    valV T d hD G Hc H ks n
      (preB T d (fun m => T.hatFrom L (A n m)) ks (update (secs (u + 1) ks) n [])) W else 0
  have hv : ∀ H Hc ks n, v H Hc ks n ≤ 1 := fun H Hc ks n => by
    simp only [v]; split_ifs; exacts [valV_le .., zero_le]
  refine family_matches T d J _ G _ L (fun k H Hc => Ex ((J.first k).eval H) fun l =>
    Ex (PMF.uniformOfFintype (Fin (u + 1))) fun n =>
    Ex ((iter J.mk u).eval H) fun ks => v H Hc (ks.insertIdx n (l, (blank T d k).2)) n)
    (fun k H => ?_) fun k H Hc => ?_
  · erw [Maker.evalAt_among]
    simp only [ex_bind]
    refine Mean.ex _ (fun _ _ => ex_le_of_le _ fun _ _ => ex_le_of_le _ fun _ _ => hv ..) fun l =>
      Mean.ex _ (fun _ _ => ex_le_of_le _ fun _ _ => hv ..) fun n =>
      Mean.ex _ (fun _ _ => hv ..) fun ks => ?_
    generalize ks.insertIdx n (l, (blank T d k).2) = ks
    rcases winFam_cases (d := d) (fun n ks => advB T X d (fun m => T.hatFrom L (A n m)) ks
      (update (secs (u + 1) ks) n [])) (fun r => X.ok r.2 ∧ W r.1) ks n with ⟨h, e⟩ | ⟨h, e⟩
    · simp only [v, if_pos h]
      erw [e, advB_eq T d hX]
      exact mean_valV T d hD G H ks n hE _ W
    · simp only [v, if_neg h]
      erw [e, ← eval_den]
      exact (Mean.const _).congr fun _ => (ex_pure false fun b => if b then 1 else 0).trans (by simp)
  · have h := fun Hr => read_strOf (E := E) T Hc H Hr
    refine Mean.congr ?_ fun Hr => ((Carve.ex_ops _ hD G _ _).trans
      (val_amongS d hD G (h (Log.overlay L Hr)) J _ k)).symm
    simp only [pull_zOf]
    refine Mean.ex _ (fun _ _ => ex_le_of_le _ fun _ _ => ex_le_of_le _ fun _ _ => val_le_one ..) fun l =>
      Mean.ex _ (fun _ _ => ex_le_of_le _ fun _ _ => val_le_one ..) fun n =>
      Mean.ex _ (fun _ _ => val_le_one ..) fun ks => ?_
    simp only [v]
    split_ifs
    · exact mean_strings T d hD G Hc H _ n hs ..
    · exact (Mean.const 0).congr fun _ => by simp [Carve.val, Quantum.out]

/-- **The search on two lists is the typed search**, when `ρ` gives the value of reading in full. -/
theorem seek_realizesG (J : Maker C N) (hs : Single T.β E) {X : QExtractor C N (u + 1)}
    (hE : E.Implements X) {dl cm}
    (hX : X.Sound (C.suite N).RelCl dl cm) {ρ Y c pub} {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]
    (κ₁ : (carve T.β E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂) {A : Fin (u + 1) → RestS T M α}
    {B : Log _ T.β.SideR → Fin (u + 1) → Rest (T.regI M) α}
    (hA : ∀ L n m, B L n m = T.hatFrom L (A n m)) (W : α → Prop) {V : ℕ}
    (h : ∀ k, (seekG T d E ρ J A W k).Cost wQuery V)
    {ok : (C.suite N).Pub → Prop} (hp : ∀ a mat, (pub a mat).Ends fun o => ∀ k, o = some k → ok k)
    (hr : ∀ k, ok k → ∀ O G, (carve T.β E).val (Carve.dom_dom _ M) O G (seekG T d E ρ J A W k) =
      (carve T.β E).val (Carve.dom_dom _ M) O G (seekG T d E T.β.read J A W k)) :
    (T.thin ρ E Y c pub).Realizes (fun L => seekerG T d J X (B L) W)
      fun k L => Algo.den ((carve T.β E).algo (Carve.dom_dom _ M) κ₁ κ₂ (2 * V + 1) (2 * V + 1)
        (seekG T d E ρ J A W k) L) := by
  refine ⟨fun k => denS T (Carve.dom_dom _ M) (seekG T d E T.β.read J A W k), fun G L => ?_,
    ok, hp, fun k hk L G => (Carve.eval_algo _ _ _ _ (h k) L G).trans (out_congr_eval fun H =>
      ext_of_ex ((Carve.ex_ops ..).trans ((hr k hk _ G).trans (Carve.ex_ops ..).symm)))⟩
  have m := seek_matches T d (Carve.dom_dom _ M) J hs hE hX A W G L
  rw [← show B L = _ from funext fun n => funext (hA L n)] at m
  exact m

theorem seek_realizes (hs : Single T.β E) {X : QExtractor C N (u + 1)} (hE : E.Implements X) {dl cm}
    (hX : X.Sound (C.suite N).RelCl dl cm) {ρ Y c pub} {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]
    (κ₁ : (carve T.β E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂)
    (D : Fin (u + 1) → (T.qmodel M).Adv Srv (Srv.Ans ℕ) α) (W : α → Prop) {V : ℕ}
    {A : Fin (u + 1) → RestS T M α}
    (hA : A = fun n => T.sch.slimRest T.lst T.sim (echo T.W T.Good) (D n))
    (h : ∀ k, (seekS T d E ρ A W k).Cost wQuery V)
    {ok : (C.suite N).Pub → Prop} (hp : ∀ a mat, (pub a mat).Ends fun o => ∀ k, o = some k → ok k)
    (hr : ∀ k, ok k → ∀ O G, (carve T.β E).val (Carve.dom_dom _ M) O G (seekS T d E ρ A W k) =
      (carve T.β E).val (Carve.dom_dom _ M) O G (seekS T d E T.β.read A W k)) :
    (T.thin ρ E Y c pub).Realizes (fun L => seeker T X d (fun n => T.restFrom L (D n)) W)
      fun k L => Algo.den ((carve T.β E).algo (Carve.dom_dom _ M) κ₁ κ₂ (2 * V + 1) (2 * V + 1)
        (seekS T d E ρ A W k) L) :=
  seek_realizesG T d (.plain T) hs hE hX κ₁ κ₂ (B := fun L n => T.restFrom L (D n))
    (fun L n m => hA ▸ T.slimRest_hatFrom L (D n) m) W h hp hr

end Sylvanite.Final.QPrf
