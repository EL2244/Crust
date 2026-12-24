import Sylvanite.Proof.Math.Leak.ClientAttempt
import Sylvanite.Proof.Math.Leak.ClientRom
import Sylvanite.Proof.Math.Protocol.Client.Tries
/-! The expected number of attempts in place of the cap, for Blind with its leakage. -/
open ENNReal
namespace Sylvanite.Leak
open Suite Seeding Seeds Final Privacy Words
open Sylvanite.Comp hiding pure bind

section
variable {Q : Type} {R : Q → Type} {α β : Type}

/-- What follows a failure of `d` counts with weight at most `f`. -/
def Near.Rare (𝒩 : Near Q R) (d : Comp Q R (Words × Option β)) (m T : ℕ) (f : ℝ≥0∞) : Prop :=
  ∀ {γ : Type} {ε : ℝ≥0∞} {TL TK : ℕ} {g g' : Words × Option β → Comp Q R γ}, TL ≤ T →
    (∀ o, o.2 ≠ none → g o = g' o) → (∀ o, o.2 = none → 𝒩.rel ε (TL + m) TK (g o) (g' o)) →
    𝒩.rel (min f 1 * ε) TL TK (d >>= g) (d >>= g')

theorem Near.rare_rom [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
    {d : Comp Q R (Words × Option β)} {m T f} (hd : d.QBound m)
    (hf : ∀ L : Log Q R, L.length ≤ T → Pr (d.run (ro (unif R)) L) (fun o => o.1.2 = none) ≤ f) :
    (Near.rom Q R).Rare d m T f := by
  classical
  intro γ ε TL TK g g' hT e h L hL D hD
  rw [bind_assoc', bind_assoc', run_bind, run_bind, PMF.map_bind, PMF.map_bind]
  refine (Close.bind_left_ex _ (fun o => (if o.1.2 = none then 1 else 0) * ε) fun o ho => ?_).mono ?_
  · split_ifs with c
    · rw [one_mul]
      refine h o.1 c o.2 ?_ D hD
      obtain ⟨E, e, hE⟩ := Comp.run_ro_log hd ho
      rw [e, List.length_append]; omega
    · rw [e o.1 c]; exact Close.refl _ _
  · rw [ex_mul_const]
    gcongr
    have : (Ex (d.run (ro (unif R)) L) fun o => if o.1.2 = none then 1 else 0) =
        Pr (d.run (ro (unif R)) L) fun o => o.1.2 = none := by
      rw [pr_eq_ex]; congr 1; funext a; congr
    exact this ▸ le_min (hf L (hL.trans hT)) (Pr_le_one _ _)

theorem Near.retry_geo {𝒩 : Near Q R} {γ : Type} {c : Comp Q R (Words × Option α)}
    {d : Comp Q R (Words × Option β)} {p : PMF γ} {f : γ → β → α} {δ φ : ℝ≥0∞} {m T : ℕ}
    (hc : c.QBound m)
    (h : 𝒩.rel δ T T c (d >>= fun o => coin p >>= fun s => pure (o.1, o.2.map (f s))))
    (hr : 𝒩.Rare d m T φ) (n : ℕ) {TL TK : ℕ} (h₁ : TL + n * m ≤ T) (h₂ : n * m + TK ≤ T) :
    𝒩.rel (geo φ n * δ) TL TK (retryL c n)
      (retryL d n >>= fun o => coin p >>= fun s => pure (o.1, o.2.map (f s))) := by
  induction n generalizing TL with
  | zero => exact 𝒩.ofRC ((RC.symm (RC.coin_drop _ _)).mono (zero_le))
  | succ n ih =>
    rw [add_mul, one_mul] at h₁ h₂
    have a := 𝒩.mono h le_rfl (TL' := TL) (TK' := n * m + TK) (by omega) (by omega)
    simp only [retryL, bind_assoc']
    refine 𝒩.mono (𝒩.trans (𝒩.left a fun ⟨l, o⟩ => ?_) (δ := min φ 1 * (geo φ n * δ)) ?_)
      (le_of_eq (by rw [geo_succ]; ring)) le_rfl le_rfl
    · cases o
      · exact (retryL_qbound hc n).map _
      · exact .pure _ _
    simp only [bind_assoc']
    refine hr (by omega) ?_ ?_
    · rintro ⟨l, _ | r⟩ e
      exacts [(e rfl).elim, rfl]
    rintro ⟨l, _⟩ ⟨⟩
    refine Near.wl (RC.coin_drop _ _) ?_
    refine Near.wr (Near.map (ih (TL := TL + m) (by omega) (by omega))
      fun r => ((r.1.1 + 1, l ++ r.1.2), r.2)) (RC.of_eq fun _ _ _ => congrArg (run _ · _) ?_)
    simp only [map_def, bind_assoc', pure_def, pure_bind']

end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows}
  {s : Sampler (Words × Option N.CCl)} {D : PMF N.CCl} {ε ε₂ : ℝ≥0∞}

variable (L) in
/-- One attempt of the simulator. -/
noncomputable abbrev dummyTry (ck : (C.suite N).ClientKey) (tag : C.hashes.Tag)
    (h : Fin P.e → P.F) :=
  coin (PMF.uniformOfFintype (C.seeding N).BT) >>= fun t =>
    Prod.map id (Option.map fun o => (o.1, P.slots o.2.w)) <$> attempt L ck tag h (fun _ => none) t

theorem sessionNear_geo {Good} {𝒩 : Near N.cl.Q N.cl.R} {δ φ : ℕ → ℝ≥0∞} {cp : ℕ}
    (hA : AttemptNear (C.suite (Proofs.plus L s D)) Good 𝒩 δ)
    (law : BlindLaw L (Proofs.plusCoins s D) ε) (hS : (C.suite N).ShortWhp ε₂) (hL : L.Ok)
    (hp : ∀ st K w y r, (N.proveCl st K w y r).QBound cp)
    (hR : ∀ T ck tag h, (∀ b, Neg.nsq (P.short (h b)) ≤ P.Fh2) →
      𝒩.Rare (dummyTry L ck tag h) cp T (φ T)) :
    SessionNear L Good 𝒩 fun T => geo (φ (T + P.blindTries * cp)) P.blindTries *
      (δ (T + P.blindTries * cp) + 2 * (ε + ε₂)) := by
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
  · have := Near.retry_geo (q _ _) one (hR _ ck tag h hh) P.blindTries (TL := T) (TK := T) le_rfl (by omega)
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

/-- Apart from what it shows, an attempt of the simulator is within `ε` of the dummy attempt. -/
theorem dummyTry_RC (law : BlindLaw L (Proofs.plusCoins s D) ε) (hL : L.Ok)
    (hD : ∀ st K w m, N.cl.prove st K w m = coin D >>= N.proveCl st K w m) (ck tag h) :
    RC ε (Prod.snd <$> dummyTry L ck tag h) ((C.suite N).dummyAttempt ck tag h) := by
  classical
  intro σ H u
  have := (law h fun _ _ => none).bind_same fun y =>
    ((fun o => o.2.map fun o => (o.1, P.slots o.2.w)) <$>
      afterCoins L ck tag h y.2.1 y.2.2.1 y.2.2.2).run H u
  erw [PMF.bind_map] at this
  refine (Close.of_eq (ε := 0) ?_).trans (this.trans (Close.of_eq (ε := 0) ?_)) |>.mono (by simp)
  · refine congrArg (PMF.bind _) (funext fun t => congrArg (run H · u) ?_)
    exact (bind_assoc' ..).trans (Functor.map_map _ Prod.snd (attempt L ck tag h (fun _ => none) t))
  rw [PMF.bind_bind]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, Proofs.plusCoins]
  refine (PMF.bind_const ..).trans (congrArg (PMF.bind _) (funext fun oc => ?_))
  cases oc with
  | none => exact (congrArg _ (funext fun _ => PMF.bind_const ..)).trans (PMF.bind_const ..)
  | some c =>
    have e : ∀ l r, (fun o => o.2.map fun o => (o.1, P.slots o.2.w)) <$>
        afterCoins L ck tag h (some c) l (some r) =
        N.proveCl ⟨ck.kid, tag, h, c.ct ck.K⟩ ck.K c.wit c.mask r >>= fun o => match o with
          | some π => if c.wit.Short ck.K h (c.ct ck.K) then
              pure (some (⟨c.ct ck.K, π⟩, P.slots c.w)) else pure none
          | none => pure none := fun l r => by
      refine map_bind_of (f := Prod.snd) (hL.cl ..) fun ⟨l, o⟩ => ?_
      cases o
      · rfl
      · dsimp only; split_ifs <;> rfl
    refine (congrArg _ (funext fun a : Words × Option N.CCl => congrArg _ (funext fun x =>
      congrArg (run H · u) (e a.1 x)))).trans ((PMF.bind_const ..).trans ?_)
    change _ = run H (N.cl.prove _ _ _ _ >>= _) u
    erw [hD, bind_assoc']
    refine congrArg (PMF.bind _) (funext fun r => congrArg (run H · u) ?_)
    congr 1; funext o; cases o <;> rfl

theorem rare_dummyTry (law : BlindLaw L (Proofs.plusCoins s D) ε) (hL : L.Ok) {cp}
    (hp : ∀ st K w y r, (N.proveCl st K w y r).QBound cp)
    (hD : ∀ st K w m, N.cl.prove st K w m = coin D >>= N.proveCl st K w m) (T ck tag h)
    (hh : ∀ b, Neg.nsq (P.short (h b)) ≤ P.Fh2) :
    (Near.rom N.cl.Q N.cl.R).Rare (dummyTry L ck tag h) cp T ((C.suite N).failMax T + ε) := by
  refine Near.rare_rom (.sample _ _ _ fun t => (cost_attempt hL hp).map _) fun Lg hLg => ?_
  have := (dummyTry_RC law hL hD ck tag h _ N.cl.ro Lg fun o => o.1 = none).1
  rw [run_map, Pr_map] at this
  exact this.trans (add_le_add (dummyFails_failMax T ck tag h hh Lg hLg) le_rfl)

open Nizk Consts
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}

theorem sessionNear_rom {Good} {δ : ℕ → ℝ≥0∞} (hc : c.Ok) {n} (hL : C.Long (c.nCoins * 256) n)
    (hA : AttemptNear (C.fullPlus c k) Good (Near.rom _ _) δ) (hS : (C.full c k).ShortWhp ε₂) :
    SessionNear (shows C.hashes c k) Good (Near.rom _ _) fun T =>
      geo ((C.full c k).failMax (T + P.blindTries * c.cp) + c.nCoins * (2 ^ 256)⁻¹) P.blindTries *
        (δ (T + P.blindTries * c.cp) + 2 * (c.nCoins * (2 ^ 256)⁻¹ + ε₂)) :=
  have hp := fun st _ _ _ r => qbound_prove _ st _ r
  sessionNear_geo (φ := fun T => (C.full c k).failMax T + c.nCoins * (2 ^ 256)⁻¹) hA
    (blindLaw hc hL) hS (shows_ok ..) hp
    (rare_dummyTry (blindLaw hc hL) (shows_ok ..) hp fun _ _ _ _ => rfl)

end Sylvanite.Leak
