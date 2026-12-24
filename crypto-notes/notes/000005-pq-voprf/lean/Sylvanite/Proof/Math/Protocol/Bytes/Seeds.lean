import Sylvanite.Proof.Math.Protocol.Bytes.SeedsGen
import Sylvanite.Proof.Math.Protocol.Bytes.Mid
import Sylvanite.Spec.Lemmas.Eqns.Spec.Protocol
import Sylvanite.Spec.Lemmas.Eqns.Spec.Seeded
/-! Coins derived from seeds may be replaced by ideal coins in the security games. -/
open ENNReal
namespace Sylvanite.Seeding
open Sylvanite.Comp hiding pure
open Privacy Suite Seeds
variable {S : Suite} (Z : Seeding S) {Dcl : PMF Z.CCl} {Dpk : PMF Z.CPk} {ε : ℝ≥0∞}

/-- The secret seed that a query starts from. -/
def seedOf : Z.XQ → Option Z.Sd
  | .kseed _ s => some s
  | .ktape s => some s
  | .hedge s .. => some s
  | .bseed _ s => some s
  | .btape s => some s
  | _ => none

/-- Counts the queries for seeds and tapes. -/
abbrev wSeed : Z.Q → ℕ := wS Z.seedOf

variable {Z}

theorem cost_lift_seed {α} (c : S.M α) : (Z.lift c).Cost Z.wSeed 0 :=
  Cost.subst (w := fun _ => 0) (fun q => by
    rcases q with (_ | _ | _ | _ | _ | _) | q
    case inl.kid =>
      exact (Cost.ask (w := Z.wSeed) (.inr (.kid1 _))).bind (m := 0) fun _ =>
        (Cost.ask (w := Z.wSeed) (.inr (.kid2 _))).bind (m := 0) fun _ =>
          Cost.ask (w := Z.wSeed) (.inr (.kid0 _ _))
    all_goals exact Cost.ask (w := Z.wSeed) (.inl _)) (Cost.zero c)

theorem cost_extra (q : Z.XQ) : (extra q).Cost Z.wSeed 1 :=
  (Cost.ask (w := Z.wSeed) (.inr q)).mono (by simp only [wS]; split <;> omega)

/-! ### One attempt -/

theorem keyAttempt_RC (hZ : Z.Faithful Dcl Dpk ε) :
    RC ε (coin (PMF.uniformOfFintype Z.KT) >>= Z.keyAttempt) S.keyAttempt := by
  classical
  intro σ h s
  let g : S.H.Seed × S.P.KeyCoins × S.pk.Mask × Option Z.CPk → S.M (Option S.ServerKey) :=
    fun x => do
      let some A := S.H.toA (← hash (.expA x.1)) | pure none
      if ¬ (S.cert x.2.1.wit ∧ x.2.1.K2) then pure none else
      let some r := x.2.2.2 | pure none
      let some π ← liftPk (Z.provePk ⟨x.1, x.2.1.pub A⟩ A x.2.1.wit x.2.2.1 r) | pure none
      let kid ← hash (.kid ⟨x.1, x.2.1.pub A⟩ π)
      pure (some ⟨⟨x.1, x.2.1.pub A⟩, π, kid, A, x.2.1⟩)
  have := hZ.key.bind_same fun x => (g x).run h s
  rw [PMF.bind_map] at this
  convert this using 1
  · rfl
  symm
  simp only [Suite.keyAttempt, coin_bind, run_sample, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, g, run_bind]
  congr 1; funext seed
  simp only [PMF.bind_comm _ (run h (hash (.expA seed)) s)]
  congr 1; funext o
  cases S.H.toA o.1 with
  | none => simp
  | some A =>
    simp only [run_sample]
    congr 1; funext c
    split_ifs
    · simp only [hZ.pk, liftPk, coin_bind, subst_sample, sample_bind, run_sample]; rfl
    · simp

theorem blindAttempt_RC (hZ : Z.Faithful Dcl Dpk ε) (ck tag inputs hh x) :
    RC ε (coin (PMF.uniformOfFintype Z.BT) >>= Z.blindAttempt ck tag inputs hh x)
      (S.blindAttempt ck tag inputs hh x) := by
  classical
  intro σ h s
  let g : (Fin S.P.nChk → Option (Fin S.P.nMain)) × Option S.Enc × Option Z.CCl →
      Comp S.cl.Q S.cl.R (Option (S.Request × S.ClientState)) :=
    fun y => do
      let some c := y.2.1 | pure none
      let some r := y.2.2 | pure none
      let some π ← Z.proveCl ⟨ck.kid, tag, hh, c.ct ck.K⟩ ck.K c.wit c.mask r | pure none
      if c.wit.Short ck.K hh (c.ct ck.K) then
        pure (some (⟨c.ct ck.K, π⟩, ⟨ck.kid, tag, inputs, c.ct ck.K, y.1,
          S.blindOf (S.slotX x y.1) (S.P.slots c.w)⟩))
      else pure none
  have := (hZ.blind hh x).bind_same fun y => (g y).run h s
  rw [PMF.bind_map] at this
  convert this using 1
  · rfl
  symm
  simp only [Suite.blindAttempt, coin_bind, run_sample, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, g]
  congr 1; funext sel
  congr 1; funext c
  cases c with
  | none => simp
  | some c => simp only [hZ.cl, coin_bind, sample_bind, run_sample]; rfl

theorem blindOn_RC (hZ : Z.Faithful Dcl Dpk ε) (ck tag inputs) :
    RC (S.P.blindTries * ε)
      (coin (piPMF fun _ : Fin S.P.blindTries => PMF.uniformOfFintype Z.BT) >>= fun ts =>
        Z.blindOn ck tag inputs (List.ofFn ts))
      (S.blindN ck tag inputs) := by
  unfold blindOn Suite.blindN
  refine ((RC.coin_comm _ _ _).trans (RC.right _ fun r => ?_)).mono (zero_add _).le
  cases S.H.toH r with
  | none => exact (RC.coin_drop _ _).mono zero_le
  | some hh =>
    refine ((RC.coin_comm _ _ _).trans (RC.right _ fun x => ?_)).mono (zero_add _).le
    split_ifs
    · exact (RC.coin_drop _ _).mono zero_le
    · exact (RC.firstSomeN (blindAttempt_RC hZ ck tag inputs hh x) _).subst _

/-! ### Tapes -/

local notation "CCz" => CC S.rom (Seeding.seedOf Z)

theorem fr_extra (q : Z.XQ) (s : Z.Sd) (hs : Z.seedOf q = some s) :
    Fr S.rom {q | Z.seedOf q = some s} (extra q) (unif Z.XR q) :=
  (Fr.ask q).mono (by rintro _ rfl; exact hs)

theorem tapes_CC {T : Type} [Fintype T] [Nonempty T] {n TL TK : ℕ} (x : Fin n → Z.Sd → Z.M Z.Sd)
    (e : Fin n → Z.Sd → Z.XQ) (he : ∀ s, Function.Injective (e · s))
    (hs : ∀ a s, Z.seedOf (e a s) = some s)
    (hx : ∀ a s, Fr S.rom {e a s} (x a s) (PMF.uniformOfFintype _))
    (y : Z.Sd → Z.M T) (hy1 : ∀ s, (y s).Cost Z.wSeed 1)
    (hy : ∀ s, Fr S.rom {q | Z.seedOf q = some s} (y s) (PMF.uniformOfFintype _)) :
    CCz (((n + 1) * (TL + (n + TK)) : ℕ) / Fintype.card Z.Sd) TL TK
      (coin (PMF.uniformOfFintype Z.Sd) >>= fun s => forFin (x · s) >>= fun σ =>
        forFin fun a => y (σ a))
      (coin (piPMF fun _ => PMF.uniformOfFintype T)) := by
  have h1 := (seed_CC (TL := TL) (TK := n + TK) fun s =>
    (Fr.forFin (he s) (hx · s)).mono (by rintro _ ⟨a, rfl⟩; exact hs a s)).left
      (f := fun σ => forFin fun a => y (σ a)) fun σ => (cost_forFin fun a => hy1 (σ a)).mono (by omega)
  have h2 : CCz 0 TL TK _ _ := CC.of_RC (RC.pi_forFin (PMF.uniformOfFintype Z.Sd) y n)
  have h3 := CC.forFin (TL := TL) (TK := TK) ((Cost.coin _ 0).bind hy1) n fun m hm =>
    (seed_CC hy).mono (δ := ((TL + (n + TK) : ℕ) : ℝ≥0∞) / Fintype.card Z.Sd) (by gcongr)
  rw [bind_assoc'] at h1
  refine ((h1.trans h2).trans h3).mono (le_of_eq ?_)
  rw [Nat.cast_mul, mul_div_assoc, Nat.cast_succ]; ring

theorem keyTapes_CC (TL TK : ℕ) :
    CCz (((S.P.keyTries + 1) * (TL + (S.P.keyTries + TK)) : ℕ) / Fintype.card Z.Sd) TL TK
      (coin (PMF.uniformOfFintype Z.Sd) >>= Z.keyTapes)
      (coin (piPMF fun _ => PMF.uniformOfFintype Z.KT)) := by
  have h1 : ∀ a s, Fr (α := Z.Sd) S.rom {XQ.kseed a s} (extra (.kseed a s))
    (PMF.uniformOfFintype Z.Sd) := fun a s => Fr.ask (XQ.kseed a s)
  have h2 : ∀ s, Fr (α := Z.KT) S.rom {q | Z.seedOf q = some s} (extra (.ktape s))
    (PMF.uniformOfFintype Z.KT) := fun s => fr_extra (.ktape s) s rfl
  have h3 : ∀ s, Function.Injective (XQ.kseed (Z := Z) · s) := fun _ _ _ e => (XQ.kseed.inj e).1
  have := tapes_CC (TL := TL) (TK := TK) (fun a s => extra (.kseed a s)) .kseed h3 (fun _ _ => rfl)
    h1 (fun s => extra (.ktape s)) (fun s => cost_extra (.ktape s)) h2
  convert this using 2
  funext s; rfl

theorem keyGen_CC (hZ : Z.Faithful Dcl Dpk ε) (TK : ℕ) :
    CCz (((S.P.keyTries + 1) * (S.P.keyTries + TK) : ℕ) / Fintype.card Z.Sd + S.P.keyTries * ε) 0 TK
      (coin (PMF.uniformOfFintype Z.Sd) >>= fun s => Option.map Prod.snd <$> Z.keyGen s)
      (Z.lift S.keyGen) := by
  let f := fun ts : Fin S.P.keyTries → Z.KT => Z.lift (firstSome Z.keyAttempt (List.ofFn ts))
  have h1 := (keyTapes_CC (Z := Z) 0 (0 + TK)).left (f := f) fun ts => cost_lift_seed _
  have h2 : CCz (S.P.keyTries * ε) 0 TK
      (coin (piPMF fun _ => PMF.uniformOfFintype Z.KT) >>= f) (Z.lift S.keyGen) :=
    CC.of_RC ((RC.firstSome (keyAttempt_RC hZ) S.P.keyTries).subst Z.base)
  rw [zero_add, zero_add, bind_assoc'] at h1
  have e : ∀ s, Option.map Prod.snd <$> Z.keyGen s = Z.keyTapes s >>= f := fun s => by
    rw [keyGen, map_bind]
    congr 1; funext ts
    simp only [f, lift, ← subst_map, firstSome_snd, List.ofFn_eq_map]
  rw [funext e]
  exact h1.trans h2

/-- The tapes that a hedged seed gives. -/
def hedgeTapes (g : Z.Sd) : Z.M (Fin S.P.blindTries → Z.BT) :=
  forFin (fun a => extra (.bseed a g)) >>= fun σ => forFin fun a => extra (.btape (σ a))

theorem cost_hedgeTapes (g : Z.Sd) : (hedgeTapes g).Cost Z.wSeed (2 * S.P.blindTries) :=
  (cost_forFin fun a => cost_extra (.bseed a g)).bind'
    (fun σ => cost_forFin fun a => cost_extra (.btape (σ a))) (by omega)

theorem hedgeTapes_CC (TL TK : ℕ) :
    CCz (((S.P.blindTries + 1) * (TL + (S.P.blindTries + TK)) : ℕ) / Fintype.card Z.Sd) TL TK
      (coin (PMF.uniformOfFintype Z.Sd) >>= hedgeTapes)
      (coin (piPMF fun _ => PMF.uniformOfFintype Z.BT)) := by
  have h1 : ∀ a s, Fr (α := Z.Sd) S.rom {XQ.bseed a s} (extra (.bseed a s))
    (PMF.uniformOfFintype Z.Sd) := fun a s => Fr.ask (XQ.bseed a s)
  have h2 : ∀ s, Fr (α := Z.BT) S.rom {q | Z.seedOf q = some s} (extra (.btape s))
    (PMF.uniformOfFintype Z.BT) := fun s => fr_extra (.btape s) s rfl
  have h3 : ∀ s, Function.Injective (XQ.bseed (Z := Z) · s) := fun _ _ _ e => (XQ.bseed.inj e).1
  have := tapes_CC (TL := TL) (TK := TK) (fun a s => extra (.bseed a s)) .bseed h3 (fun _ _ => rfl)
    h1 (fun s => extra (.btape s)) (fun s => cost_extra (.btape s)) h2
  convert this using 2
  funext s; rfl

theorem blindTapes_CC (TL TK : ℕ) (kid tag inputs) :
    CCz (((S.P.blindTries + 2) * (TL + (2 * S.P.blindTries + TK)) : ℕ) / Fintype.card Z.Sd) TL TK
      (coin (PMF.uniformOfFintype Z.Sd) >>= fun s => Z.blindTapes s kid tag inputs)
      (coin (piPMF fun _ => PMF.uniformOfFintype Z.BT)) := by
  have h0 := (seed_CC (h := S.rom) (seedOf := Z.seedOf) (TL := TL) (TK := 2 * S.P.blindTries + TK)
    (α := Z.Sd) (μ := PMF.uniformOfFintype Z.Sd) (F := fun s => extra (.hedge s kid tag inputs))
    fun s => fr_extra (.hedge s kid tag inputs) s rfl).left cost_hedgeTapes
  rw [bind_assoc'] at h0
  refine CC.mono (h0.trans (hedgeTapes_CC TL TK)) ?_
  rw [← ENNReal.add_div, ← Nat.cast_add]
  gcongr
  nlinarith

theorem blindN_CC (hZ : Z.Faithful Dcl Dpk ε) (TL TK : ℕ) (ck tag inputs) :
    CCz (((S.P.blindTries + 2) * (TL + (2 * S.P.blindTries + TK)) : ℕ) / Fintype.card Z.Sd
        + S.P.blindTries * ε) TL TK
      (coin (PMF.uniformOfFintype Z.Sd) >>= Z.blindN ck tag inputs)
      (Z.lift (S.blindN ck tag inputs)) := by
  let f := fun ts : Fin S.P.blindTries → Z.BT => Z.lift (Z.blindOn ck tag inputs (List.ofFn ts))
  have h1 := (blindTapes_CC (Z := Z) TL (0 + TK) ck.kid tag inputs).left (f := f)
    fun ts => cost_lift_seed _
  have h2 : CCz (S.P.blindTries * ε) TL TK
      (coin (piPMF fun _ => PMF.uniformOfFintype Z.BT) >>= f) (Z.lift (S.blindN ck tag inputs)) :=
    CC.of_RC ((blindOn_RC hZ ck tag inputs).subst Z.base)
  rw [zero_add, bind_assoc'] at h1
  exact h1.trans h2

/-! ### The games -/

/-- Counts an adversary's queries for seeds and tapes. -/
def wAdv {Q : Type} : Q ⊕ Z.XQ → ℕ := wS Z.seedOf

/-- **One-more unforgeability with a seeded KeyGen.** -/
theorem omu_seeded (hZ : Z.Faithful Dcl Dpk ε) {A : Z.OmuAdv} {T : ℕ}
    (hA : ∀ pk π, (A pk π).Cost wAdv T) :
    Z.omuAdv A ≤ Pr ((Z.midOmuGame A).run Z.rom Z.noLogs) (fun o => o.1 = true) +
      (((S.P.keyTries + 1) * (S.P.keyTries + T) : ℕ) / Fintype.card Z.Sd + S.P.keyTries * ε) := by
  classical
  let K : Option S.ServerKey → Z.M Bool := fun o => match o with
    | some sk => do
      let (fg, n) ← (A sk.pk sk.π).sim (Z.omuOracle sk) fun _ => 0
      if S.OneMore n fg then
        Z.lift (allC (fg.2.map fun io =>
          (fun o => decide (o = some io.2)) <$> S.direct sk fg.1 io.1))
      else pure false
    | none => pure false
  have hK : ∀ o, (K o).Cost Z.wSeed T := by
    rintro (_ | sk)
    · exact Cost.pure _ _
    refine (Cost.sim (fun q s => ?_) (hA _ _) _).bind (m := 0) fun o => ?_
    · rcases q with (q | _ | _) | q
      · exact (Cost.ask (w := Z.wSeed) (.inl q)).map _
      · exact cost_lift_seed _
      · exact cost_lift_seed _
      · exact (Cost.ask (w := Z.wSeed) (.inr q)).map _
    · dsimp only
      split
      exacts [cost_lift_seed _, Cost.pure _ _]
  have := (keyGen_CC hZ T _ K hK Z.noLogs le_rfl fun b => b = true).1
  rw [Pr_map, Pr_map] at this
  have e1 : Z.omuGame A = (coin (PMF.uniformOfFintype Z.Sd) >>= fun s =>
      Option.map Prod.snd <$> Z.keyGen s) >>= K := by
    simp only [omuGame, bind_assoc', map_def]
    congr 1; funext s; congr 1; funext o
    rcases o with _ | ⟨a, sk⟩ <;> rfl
  have e2 : Z.midOmuGame A = Z.lift S.keyGen >>= K := by
    simp only [midOmuGame]
    congr 1; funext o
    rcases o with _ | sk <;> rfl
  rw [omuAdv, e1, e2]; exact this

/-- Counts the sessions started. -/
def wStart : S.CQ ⊕ Z.XQ → ℕ
  | .inl q => q.wS
  | .inr _ => 0

/-- **Clients with seeded Blind.** `T` bounds the environment's queries for seeds and tapes. -/
theorem clients_seeded (hZ : Z.Faithful Dcl Dpk ε) {α : Type}
    {env : Comp (S.CQ ⊕ Z.XQ) (SumR S.CR Z.XR) α} {T qS : ℕ}
    (hT : env.Cost wAdv T) (hS : env.Cost wStart qS) :
    Close (qS * (((S.P.blindTries + 2) * (2 * (T + (2 * S.P.blindTries + 1) * qS)
        + 2 * S.P.blindTries) : ℕ) / Fintype.card Z.Sd + S.P.blindTries * ε))
      (Z.realClients env) (Z.midClients env) := by
  set B := T + (2 * S.P.blindTries + 1) * qS
  have mid0 : ∀ q s, (Z.midClientOracle q s).Cost Z.wSeed (wAdv q) := by
    rintro ((q | _ | ⟨i, r⟩) | q) s
    · exact (Cost.ask (w := Z.wSeed) (.inl q)).map _
    · refine (cost_lift_seed _).bind (m := 0) fun o => ?_
      cases o
      exacts [Cost.pure _ _, (cost_lift_seed _).bind (m := 0) fun _ => Cost.pure _ _]
    · simp only [midClientOracle, midClient, client]
      split
      exacts [(cost_lift_seed _).map _, Cost.pure _ _]
    · exact (Cost.ask (w := Z.wSeed) (.inr q)).map _
  have := replace (w := wStart) (u := Z.wSeed) (T := B) (γ := α) Z.rom Z.clientOracle
    (compose Z.midClientOracle Z.rom) (fun m x => wt Z.seedOf x.2.2 + m ≤ B)
    (δ := ((S.P.blindTries + 2) * (B + (2 * S.P.blindTries + B)) : ℕ) / Fintype.card Z.Sd
      + S.P.blindTries * ε) ?_ ?_ ?_ hS (hT.add (hS.smul (2 * S.P.blindTries + 1)))
    (fun o => .pure o.1) (fun _ => Cost.pure _ 0) le_rfl [] Z.noLogs (by simp [wt, B])
  · rw [show B + (2 * S.P.blindTries + B) = 2 * B + 2 * S.P.blindTries by ring] at this
    convert this using 1
    · simp [realClients, PMF.map, Function.comp_def]
    · simp [midClients, run_sim, PMF.map, Function.comp_def]
  · rintro ((q | ⟨pk, π, tag, inputs⟩ | ⟨i, r⟩) | q) s
    · exact (mid0 (.inl (.hash q)) s).mono (by simp)
    · refine (cost_lift_seed _).bind' (m := 2 * S.P.blindTries + 1) (fun o => ?_)
        (by simp [wStart, CQ.wS])
      cases o with
      | none => exact Cost.pure _ _
      | some ck =>
        refine (Cost.coin _ 0).bind' (m := 2 * S.P.blindTries + 1) (fun rnd => ?_) (by simp)
        refine Cost.bind (n := 2 * S.P.blindTries + 1) (m := 0)
          (Cost.bind (n := 2 * S.P.blindTries + 1) (m := 0) ?_ fun _ => cost_lift_seed _)
          fun _ => Cost.pure _ _
        exact (cost_extra _).bind' cost_hedgeTapes (by omega)
    · exact (mid0 (.inl (.finish i r)) s).mono (by simp)
    · exact (mid0 (.inr q) s).mono (by simp)
  · intro q m x hx o ho
    simp only [compose, PMF.support_map, Set.mem_image] at ho
    obtain ⟨o, ho, rfl⟩ := ho
    have := wt_run S.rom Z.seedOf (mid0 q x.1) x.2 o ho
    dsimp only at hx ⊢; omega
  · intro q m s t K hI hK
    have e : ((compose Z.midClientOracle Z.rom q (s, t)).bind fun o =>
        ((K (o.1, o.2.1)).run Z.rom o.2.2).map Prod.fst) =
        ((Z.midClientOracle q s >>= K).run Z.rom t).map Prod.fst := by
      simp [compose, PMF.bind_map, PMF.map_bind, Function.comp_def]
    rw [e]
    rcases q with (q | ⟨pk, π, tag, inputs⟩ | ⟨i, r⟩) | q
    case inl.start =>
      simp only [wStart, CQ.wS, Nat.cast_one, one_mul]
      refine CC.right (TL := B) (cost_lift_seed _) (fun o => ?_) _ K hK t (by dsimp only at hI; omega)
      cases o with
      | none => exact CC.of_RC (RC.refl _)
      | some ck =>
        have := (blindN_CC hZ B (0 + B) ck tag inputs).left
          (f := fun r => (pure ((r.1, r.2.map Prod.fst), s ++ [r.2.map Prod.snd]) :
            Z.M (_ × List (Option S.ClientState)))) fun _ => Cost.pure _ _
        rw [bind_assoc', zero_add] at this
        exact this
    all_goals exact Close.of_eq rfl

end Sylvanite.Seeding
