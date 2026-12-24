import Sylvanite.Proof.Math.Leak.ClientNear
import Sylvanite.Proof.Math.Leak.PlusHyp
import Sylvanite.Proof.Math.Leak.PlusCoins
/-! Blind with its leakage is close to the simulator's, from one attempt of the suite whose prover
hands out what it shows. -/
open ENNReal
namespace Sylvanite.Leak
open Suite Seeding Seeds Final Privacy Words
open Sylvanite.Comp hiding pure bind
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows)

abbrev Selector (P : Params) := Fin P.nChk → Option (Fin P.nMain)

/-- Up to distance `ε`, the tape of an attempt gives ideal secrets, and coins with their pattern of law `D`. -/
def BlindLaw (D : PMF (Words × N.CCl)) (ε : ℝ≥0∞) : Prop :=
  ∀ h (xs : Selector P → P.Slot → Option P.F), Close ε
    ((PMF.uniformOfFintype (C.seeding N).BT).map fun t => (C.sel (t (.inl ())),
      C.enc N h (xs (C.sel (t (.inl ())))) t,
      L.coinsCl (t (.inr (.inr (.inr (.inr (.inr (.inr ()))))))).word, (C.seeding N).prover t))
    ((C.suite N).Dsel.bind fun sel => ((C.suite N).encCoins h (xs sel)).bind fun c =>
      D.map fun r => (sel, c, r.1, some r.2))

def ctShown (ct : P.Ct) : Words :=
  [[0], flat3 fun γ a i => (ct.cu γ a i).val, flat3 fun γ a i => (ct.cv γ a i).val]

variable (ck : (C.suite N).ClientKey) (tag : C.hashes.Tag) (h : Fin P.e → P.F)

open Classical in
/-- `attempt` after its secrets and coins. -/
noncomputable def afterCoins (oc : Option (C.suite N).Enc) (pat : Words) (or : Option N.CCl) :
    Comp N.cl.Q N.cl.R (Words × Option ((C.suite N).Request × (C.suite N).Enc)) := do
  let some c := oc | pure ([[1]], none)
  let ct := c.ct ck.K
  let l := ctShown ct ++ pat
  let some r := or | pure (l, none)
  let o ← L.proveCl ⟨ck.kid, tag, h, ct⟩ ck.K c.wit c.mask r
  let some π := o.2 | pure (l ++ o.1, none)
  let short := c.wit.Short ck.K h ct
  pure (l ++ o.1 ++ bit short, if short then some (⟨ct, π⟩, c) else none)

variable (s : Sampler (Words × Option N.CCl)) (D : PMF N.CCl) {β β' : Type}

/-- What an attempt shows and returns, from the result of an attempt in the other suite. -/
noncomputable def dec (f : β' → β) : Option ((C.suite (Proofs.plus L s D)).Request × β') →
    Words × Option ((C.suite N).Request × β)
  | none => ([[1]], none)
  | some r => (ctShown r.1.ct ++ r.1.π.1 ++ if r.1.π.2.isSome then [[1]] else [],
      r.1.π.2.map fun π => (⟨r.1.ct, π⟩, f r.2))

open Classical in
/-- An attempt in the other suite that keeps `g` of its secrets. -/
noncomputable def plusAfter (g : (C.suite N).Enc → β) : Option (C.suite N).Enc →
    Comp N.cl.Q N.cl.R (Option ((C.suite (Proofs.plus L s D)).Request × β))
  | none => pure none
  | some c => coin (Proofs.plusCoins s D) >>= fun r =>
    L.proveCl ⟨ck.kid, tag, h, c.ct ck.K⟩ ck.K c.wit c.mask r.2 >>= fun o =>
      pure (if c.wit.Short ck.K h (c.ct ck.K) then some (⟨c.ct ck.K, r.1 ++ o.1, o.2⟩, g c) else none)

variable {L h s D} {ε ε₂ : ℝ≥0∞}

theorem tape_RC (law : BlindLaw L (Proofs.plusCoins s D) ε) (hS : (C.suite N).ShortWhp ε₂)
    (hh : ∀ b, Neg.nsq (P.short (h b)) ≤ P.Fh2) (xs : Selector P → P.Slot → Option P.F)
    (g : Selector P → P.Ct → (C.suite N).Enc → β) :
    RC (ε + ε₂)
      (coin (PMF.uniformOfFintype (C.seeding N).BT) >>= fun t =>
        Prod.map id (Option.map fun o => (o.1, g (C.sel (t (.inl ()))) o.1.ct o.2)) <$>
          attempt L ck tag h (xs (C.sel (t (.inl ())))) t)
      (coin (C.suite N).Dsel >>= fun sel => coin ((C.suite N).encCoins h (xs sel)) >>= fun c =>
        dec L s D id <$> plusAfter L ck tag h s D (fun c => g sel (c.ct ck.K) c) c) := by
  classical
  intro σ H u
  have := (law h xs).bind_same fun y =>
    (Prod.map id (Option.map fun o => (o.1, g y.1 o.1.ct o.2)) <$>
      afterCoins L ck tag h y.2.1 y.2.2.1 y.2.2.2).run H u
  erw [PMF.bind_map] at this
  refine Close.trans this ?_
  simp only [coin_bind, run_sample, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine Close.bind_left fun sel _ => ?_
  refine (Close.bind_of_bad (ε := 0) _ (hS ck.K h (xs sel) hh) fun oc hoc => Close.of_eq ?_).mono
    (zero_add _).le
  cases oc with
  | none => exact PMF.bind_const ..
  | some c =>
    have hs : c.wit.Short ck.K h (c.ct ck.K) := by by_contra hn; exact hoc ⟨c, rfl, hn⟩
    simp only [plusAfter, afterCoins, hs, if_true, _root_.map_bind, coin_bind]
    refine congrArg _ (funext fun r => congrArg (run H · u) ?_)
    refine Eq.trans ?_ (bind_assoc' ..).symm
    refine congrArg (L.proveCl _ _ _ _ _ >>= ·) (funext fun o => ?_)
    rcases o with ⟨l, _ | π⟩ <;> simp [dec, bit] <;> rfl

theorem ite_map {Q R} {A B γ : Type} {p : Prop} {i j : Decidable p} {a : A} {b : B}
    {f : Option A → γ} {g : Option B → γ} (h₁ : f (some a) = g (some b)) (h₀ : f none = g none) :
    f <$> (@ite _ p i (pure (some a)) (pure none) : Comp Q R _) =
      g <$> pure (@ite _ p j (some b) none) := by
  split_ifs
  exacts [congrArg Comp.pure h₁, congrArg Comp.pure h₀]

theorem blindFrom_plus (k xs z) :
    (C.suite (Proofs.plus L s D)).blindFrom k xs z = (C.suite N).blindFrom k xs z := by
  funext j; unfold blindFrom; cases xs j <;> rfl

/-- The state of a client, in the suite itself. -/
noncomputable def ofState (st : (C.suite (Proofs.plus L s D)).ClientState) : (C.suite N).ClientState :=
  ⟨st.kid, st.tag, st.inputs, st.ct, st.sel, st.blind⟩

theorem run_blindPlus (inputs x) {σ} (H : ∀ q, σ → PMF (N.cl.R q × σ)) (u) :
    (dec L s D ofState <$>
      (C.suite (Proofs.plus L s D)).blindAttempt ⟨ck.kid, ck.K⟩ tag inputs h x).run H u =
    (coin (C.suite N).Dsel >>= fun sel =>
      coin ((C.suite N).encCoins h ((C.suite N).slotX x sel)) >>= fun c =>
        dec L s D id <$> plusAfter L ck tag h s D (fun c => (⟨ck.kid, tag, inputs, c.ct ck.K, sel,
          (C.suite N).blindOf ((C.suite N).slotX x sel) (P.slots c.w)⟩ : (C.suite N).ClientState))
          c).run H u := by
  classical
  refine congrArg (PMF.bind _) (funext fun sel => ?_)
  refine ((congrArg (PMF.bind · _) (encCoins_withCl (S := C.suite N) h
    ((C.suite N).slotX x sel))).trans (PMF.bind_map ..)).trans ?_
  refine congrArg (PMF.bind _) (funext fun oc => congrArg (run H · u) ?_)
  cases oc with
  | none => rfl
  | some c =>
    refine congrArg (Comp.sample _) (funext fun r => ?_)
    let p := L.proveCl ⟨ck.kid, tag, h, c.ct ck.K⟩ ck.K c.wit c.mask r.2
    refine (bind_assoc' ((fun o => some (r.1 ++ o.1, o.2)) <$> p) _ _).trans
      ((bind_assoc' p _ _).trans (Eq.trans ?_ (bind_assoc' p _ _).symm))
    refine congrArg (p >>= ·) (funext fun o => ?_)
    refine ite_map (f := dec L s D ofState) (g := dec L s D id) ?_ rfl
    exact congrArg (fun b => dec L s D id (some (_, (⟨_, _, _, _, _, b⟩ : (C.suite N).ClientState))))
      (blindOf_withCl (S := C.suite N) ..)

theorem run_dummyPlus {σ} (H : ∀ q, σ → PMF (N.cl.R q × σ)) (u) :
    (dec L s D id <$>
      (C.suite (Proofs.plus L s D)).dummyAttempt ⟨ck.kid, ck.K⟩ tag h).run H u =
    (coin (C.suite N).Dsel >>= fun _ =>
      coin ((C.suite N).encCoins h fun _ => none) >>= fun c =>
        dec L s D id <$> plusAfter L ck tag h s D (fun c => P.slots c.w) c).run H u := by
  classical
  refine Eq.trans ?_ (PMF.bind_const ..).symm
  refine ((congrArg (PMF.bind · _) (encCoins_withCl (S := C.suite N) h fun _ => none)).trans
    (PMF.bind_map ..)).trans ?_
  refine congrArg (PMF.bind _) (funext fun oc => congrArg (run H · u) ?_)
  cases oc with
  | none => rfl
  | some c =>
    refine congrArg (Comp.sample _) (funext fun r => ?_)
    let p := L.proveCl ⟨ck.kid, tag, h, c.ct ck.K⟩ ck.K c.wit c.mask r.2
    refine (bind_assoc' ((fun o => some (r.1 ++ o.1, o.2)) <$> p) _ _).trans
      ((bind_assoc' p _ _).trans (Eq.trans ?_ (bind_assoc' p _ _).symm))
    refine congrArg (p >>= ·) (funext fun o => ?_)
    exact ite_map (f := dec L s D id) (g := dec L s D id) rfl rfl

theorem sessionNear {Good} {𝒩 : Near N.cl.Q N.cl.R} {δ : ℕ → ℝ≥0∞} {cp : ℕ}
    (hA : AttemptNear (C.suite (Proofs.plus L s D)) Good 𝒩 δ)
    (law : BlindLaw L (Proofs.plusCoins s D) ε) (hS : (C.suite N).ShortWhp ε₂) (hL : L.Ok)
    (hp : ∀ st K w y r, (N.proveCl st K w y r).QBound cp) :
    SessionNear L Good 𝒩 fun T => P.blindTries * (δ (T + P.blindTries * cp) + 2 * (ε + ε₂)) := by
  intro T ck tag inputs h x w hw hg hh hx
  have a := Near.map (hA (T + P.blindTries * cp) ⟨ck.kid, ck.K⟩ tag inputs h x w hw hg hh hx)
    (dec L s D ofState)
  have r₁ := (tape_RC ck tag law hS hh ((C.suite N).slotX x) fun sel ct c =>
    (⟨ck.kid, tag, inputs, ct, sel, (C.suite N).blindOf ((C.suite N).slotX x sel)
      (P.slots c.w)⟩ : (C.suite N).ClientState)).trans
    (RC.of_eq (ε := 0) fun _ H u => (run_blindPlus ck tag inputs x H u).symm)
  have r₂ := (tape_RC ck tag law hS hh (fun _ _ => none) fun _ _ c => P.slots c.w).trans
    (RC.of_eq (ε := 0) fun _ H u => (run_dummyPlus ck tag H u).symm)
  rw [add_zero] at r₁ r₂
  let f := fun (sel : Selector P) (r : (C.suite N).Request × (P.Slot → P.F)) =>
    (r.1, (C.suite N).rebuild ck tag inputs (P.tagKey w.key h) x r.1.ct r.2 sel)
  have r₃ := (r₂.symm.bind (δ := 0) fun o => RC.refl
    (coin (C.suite N).Dsel >>= fun sel => pure (o.1, o.2.map (f sel))))
  rw [add_zero] at r₃
  have q {α} (xs : (C.seeding N).BT → _) (g : (C.seeding N).BT → _ → α) :
      (coin (PMF.uniformOfFintype (C.seeding N).BT) >>= fun t =>
        g t <$> attempt L ck tag h (xs t) t).QBound cp :=
    .sample _ _ _ fun t => (cost_attempt hL hp).map _
  have one := 𝒩.trans (𝒩.trans (𝒩.ofRC r₁) (𝒩.trans a (Near.of_eq (ε := 0) ?_))) (𝒩.ofRC r₃)
  · have := Near.retry (q _ _) (q _ _) one P.blindTries (TL := T) (TK := T) le_rfl (by omega)
    refine 𝒩.mono (Near.wr (Near.wl ?_ this) ?_) (le_of_eq (by ring)) le_rfl le_rfl
    · unfold realTries
      rw [← piPMF_uniform]
      exact firstL_retryL _ _ _
    · unfold dummyTries
      rw [← piPMF_uniform]
      exact ((firstL_retryL _ _ _).symm.bind (δ := 0) fun _ => RC.refl _).mono (add_zero _).le
  · refine (bind_assoc' ..).trans (Eq.trans ?_ (bind_assoc' ..).symm)
    refine congrArg (_ >>= ·) (funext fun o => congrArg (Comp.sample _) (funext fun sel => ?_))
    rcases o with _ | ⟨⟨ct, l, _ | π⟩, z⟩
    iterate 2 rfl
    exact congrArg (fun b => Comp.pure (_, some (_, (⟨_, _, _, _, _, b⟩ : (C.suite N).ClientState))))
      (blindFrom_plus ..)

/-! ### The law of the tape -/

open Classical Nizk in
theorem blind_gen' {X : Type} [Fintype X] [Nonempty X] (S : Suite) {Y C : Type} (fs : X → _)
    (fw : X → _) (fβ : _ → (_ → X) → _)
    (fr : X → _) (fy : X → Y) (fm : Y → X → S.cl.Mask) (fc : X → C)
    (hs : S.Dsel = (U X).map fs) (hw : S.Dw = piPMF fun _ => (U X).map fw)
    (hβ : ∀ μ, S.Dβ μ = (U (Fin S.P.G × S.P.Blk → X)).map (fβ μ))
    (hr : S.Dr = piPMF fun _ => (U X).map fr) (he : S.De = piPMF fun _ => (U X).map fr)
    (hm : S.Dmask = ((U X).map fy).bind fun y => (U X).map (fm y)) (h) (xs : _ → _) :
    ((U (Consts.BlindId S.P → X)).map fun t => (fs (t (.inl ())),
      (if ∃ j, S.P.slots (fun γ => fw (t (.inr (.inl γ)))) j = 0 then none else some
        { w := fun γ => fw (t (.inr (.inl γ)))
          β := fβ (fun b j => S.P.mult h b * S.muOf (xs (fs (t (.inl ()))))
            (S.P.slots fun γ => fw (t (.inr (.inl γ)))) j) fun γb => t (.inr (.inr (.inl γb)))
          r := fun γ => fr (t (.inr (.inr (.inr (.inl γ)))))
          e₀ := fun γ => fr (t (.inr (.inr (.inr (.inr (.inl γ))))))
          mask := fm (fy (t (.inr (.inr (.inr (.inr (.inr (.inl 0))))))))
            (t (.inr (.inr (.inr (.inr (.inr (.inl 1))))))) } : Option S.Enc),
      fc (t (.inr (.inr (.inr (.inr (.inr (.inr ()))))))))) =
      S.Dsel.bind fun sel => (S.encCoins h (xs sel)).bind fun c =>
        ((U X).map fc).map fun r => (sel, c, r) := by
  simp only [PMF.map, Function.comp_def, bindU_sum, bindU_unit, bindU_succ, Sum.elim_inl,
    Sum.elim_inr, hs, Suite.encCoins, Bind.bind, PMF.bind_bind, PMF.pure_bind, Fin.cons_zero,
    Fin.cons_one, PMF.bind_const]
  refine congrArg _ (funext fun s₀ => ?_)
  rw [hw, bind_piPMF]
  refine congrArg _ (funext fun w => ?_)
  split_ifs
  · simp only [PMF.bind_const, Pure.pure, PMF.pure_bind]
  · simp only [hβ, hr, he, hm, bind_piPMF, PMF.bind_bind, PMF.bind_map, Function.comp_def,
      Pure.pure, PMF.pure_bind]

open Classical in
theorem tape_law {γ : Type} (fc : Strm C.B → γ) (h) (xs : Selector P → P.Slot → Option P.F) :
    ((PMF.uniformOfFintype (C.seeding N).BT).map fun t => (C.sel (t (.inl ())),
      C.enc N h (xs (C.sel (t (.inl ())))) t, fc (t (.inr (.inr (.inr (.inr (.inr (.inr ()))))))))) =
    (C.suite N).Dsel.bind fun sel => ((C.suite N).encCoins h (xs sel)).bind fun c =>
      (Strm.law C.B fc).map fun r => (sel, c, r) :=
  blind_gen' (C.suite N) C.sel (C.gaussV C.ladW P.m) C.beta (C.gaussV C.ladR P.n)
    (C.gaussL C.ladY0 C.J0) (fun y s => N.clMask y (C.gaussL C.ladY1 C.J1 s)) fc rfl rfl
    (fun _ => rfl) rfl rfl rfl h xs

open Nizk Consts
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}

theorem blindLaw (hc : c.Ok) {n} (hL : C.Long (c.nCoins * 256) n) :
    BlindLaw (shows C.hashes c k) (C.coinsPlus c k) (c.nCoins * (2 ^ 256)⁻¹) := fun h xs => by
  have e := tape_law (N := proofs C.hashes c k) (fun s => ((C.patCl c k).run s.word).1) h xs
  simp only [run_patCl] at e
  refine (Close.of_eq (ε := 0) e).trans (Close.bind_left fun sel _ => Close.bind_left fun x _ => ?_)
    |>.mono (zero_add _).le
  have := (patCl_close (C := C) (k := k) hc).map fun r => (sel, x, r)
  have e' := run_patCl_law (k := k) hL
  simp only [run_patCl] at e'
  refine (((Close.of_eq (ε := 0) (congrArg _ e')).trans this).trans (Close.of_eq (ε := 0) ?_)).mono
    (by simp)
  refine (PMF.map_bind ..).trans (Eq.trans ?_ (PMF.map_bind ..).symm)
  exact congrArg _ (funext fun l => (PMF.map_comp ..).trans (PMF.map_comp (l, ·) (C.coinsCl c k)
    fun r => (sel, x, r.1, some r.2)).symm)

theorem sessionNear_shows {Good} {𝒩 : Near (proofs C.hashes c k).cl.Q (proofs C.hashes c k).cl.R}
    {δ : ℕ → ℝ≥0∞} (hc : c.Ok) {n} (hL : C.Long (c.nCoins * 256) n)
    (hA : AttemptNear (C.fullPlus c k) Good 𝒩 δ) (hS : (C.full c k).ShortWhp ε₂) :
    SessionNear (shows C.hashes c k) Good 𝒩 fun T => P.blindTries *
      (δ (T + P.blindTries * c.cp) + 2 * (c.nCoins * (2 ^ 256)⁻¹ + ε₂)) :=
  sessionNear hA (blindLaw hc hL) hS (shows_ok ..) fun st _ _ _ r => qbound_prove _ st _ r

end Sylvanite.Leak
