import Rep3.EndToEnd.OracleChecks
import Rep3.EndToEnd.SanityBound
/-! The bound of `FromOrdinaryNumbers` can fail, and its hypotheses can be met. -/
namespace Faest.Rep3.E2E
open Prog hiding pure bind
open BlackBox Scenario Sanity
open Thr.Once (all_then all_lift)
namespace Oracle
variable {S S' : Sig} {α β σ : Type}

/-- `p` makes no call, and its output satisfies `P`. -/
def Quiet (P : α → Prop) (p : Prog S α) : Prop := p.AtMost (fun _ => true) 0 ∧ All P p

theorem Quiet.simulate {P : α → Prop} {p : Prog S α} (a : Quiet P p) (h : Handler S S' σ) (s) :
    Quiet (fun r => P r.1 ∧ r.2 = s) (p.simulate h s) := by
  induction p with
  | pure x => exact ⟨trivial, a.2, rfl⟩
  | unif n k ih => exact ⟨fun i => (ih i ⟨a.1 i, a.2 i⟩).1, fun i => (ih i ⟨a.1 i, a.2 i⟩).2⟩
  | query q k => exact absurd ((atMost_query.1 a.1).1 rfl) (by decide)

theorem Quiet.bind {P : α → Prop} {Q : β → Prop} {p : Prog S α} {f : α → Prog S β} (a : Quiet P p) (b : ∀ x, P x → Quiet Q (f x)) :
    Quiet Q (p.bind f) := ⟨AtMost.bind_on (n := 0) (m := 0) a.1 a.2 fun x h => (b x h).1, a.2.bind fun x h => (b x h).2⟩

theorem Quiet.of {p : Prog S α} (h : p.AtMost (fun _ => true) 0) : Quiet (fun _ => True) p := ⟨h, all_of_forall (fun _ => trivial) _⟩

theorem zero {m} (H : Hash m) {p : Prog (RO m) Bool} (h : All (· = false) p) : probMixed H p = 0 :=
  prob_zero (((all_lift _ h).simulate _ _).bind fun _ e => e)

variable {C : Ctx} {N : Nat} [NeZero N]

def isReveal : PredQ C N → Bool | .reveal _ => true | _ => false

omit [NeZero N] in
theorem no_guesses (j root) {p : Prog (PredSig C N) Unit} (h : p.AtMost isReveal 0) (l) : All (· = []) (Pred.guessesBefore C j root p l) := by
  induction p generalizing l with
  | pure => rfl
  | unif n k ih => exact fun i => ih i (h i) l
  | query q k ih =>
    cases q with
    | ro => exact fun r => ih r ((atMost_query.1 h).2 r) l
    | guess => exact ih _ ((atMost_query.1 h).2 _) _
    | reveal => exact absurd ((atMost_query.1 h).1 rfl) (by decide)

def notRO {τ} : Single.SignerQ C τ → Bool | .ro _ => false | _ => true

theorem prp_zero {B : C.PreForger} (h : ∀ pk, (B pk).AtMost (fun _ => true) 0) (H strong j J) :
    C.advPRP 0 (Pred.distinguisher C H (predictor C N strong B) j J) ≤ 0 := by
  have play (pk) : (Single.play C (Fin N) strong B pk).AtMost notRO 0 :=
    AtMost.bind (n := 0) (m := 0) (fewer ((Quiet.of (h pk)).simulate _ _).1) fun _ =>
      AtMost.map (atMost_lift_zero (fun _ => (atMost_ask (S := Single.SignerSig C (Fin N)) (p := notRO) (.ro _))) _) _
  have pred (k pk pubs) : (predictor C N strong B k pk pubs).AtMost isReveal 0 := by
    refine AtMost.map (Thr.Count.sim1 (fun q s => ?_) (play pk) _) _
    have hash (q) : (guessingRO C (N := N) q).AtMost isReveal 0 := by
      unfold guessingRO; split
      · exact fun _ _ => trivial
      · exact fun _ => trivial
    have ro {α} (p : Prog C.O α) : (p.lift (S := C.O) (askRO C (N := N))).AtMost isReveal 0 := atMost_lift_zero (fun q => atMost_ask (S := PredSig C N) (p := isReveal) (.ro q)) p
    cases q with
    | ro q => exact (hash q).map _
    | pre => trivial
    | fin j mu =>
      refine AtMost.map (AtMost.bind (n := 1) (m := 0) (atMost_ask (S := PredSig C N) (p := isReveal) (.reveal j)) fun _ => ?_) _
      exact AtMost.bind (n := 0) (m := 0) (ro _) fun _ => AtMost.bind (n := 0) (m := 0) (fun _ => trivial) fun _ => (ro _).map _
  have none : All (· = false) (Pred.distinguisher C H (predictor C N strong B) j J) := by
    refine all_then fun kp => all_then fun pa => All.bind (P := (· = [])) ?_ fun _ e => by simp [e]
    exact all_lift _ (all_then fun _ => ((all_lift _ (no_guesses _ _ (pred ..) _)).simulate _ _).bind fun _ e => e)
  have real : C.prpReal (Pred.distinguisher C H (predictor C N strong B) j J) = 0 := prob_zero (all_then fun _ => all_lift _ none)
  have ideal : prpIdeal (Pred.distinguisher C H (predictor C N strong B) j J) = 0 := prob_zero ((none.simulate _ _).bind fun _ e => e)
  rw [Ctx.advPRP, real, ideal]; decide +kernel

theorem reject {dud : Signature C.P} (bad : C.grindOk dud.ch3 = false) (pk msg) (σ : Signature C.P) (e : σ.ch3 = dud.ch3) :
    All (· = false) (C.verifyBits' pk msg σ.toBits) := by
  simp only [Ctx.verifyBits', Signature.parse_toBits, Ctx.verify', bind_eq, pure_eq, e, bad]
  exact all_then fun _ => all_then fun _ => all_then fun _ => rfl

theorem cma_zero {B : C.PreForger} {dud : Signature C.P} (bad : C.grindOk dud.ch3 = false) (h : ∀ pk, Quiet (·.2 = dud.toBits) (B pk))
    (strong det) : All (· = false) (Checks.cmaGame C strong det (asCma C (BlackBox.forger C N strong B))) := by
  let Bad (x : Bits × Bits) : Prop := ∃ σ : Signature C.P, σ.ch3 = dud.ch3 ∧ x.2 = σ.toBits
  have out (pk signed) : All Bad (BlackBox.forger C N strong B pk signed) := by
    refine all_then fun T => All.bind (All.simulate (P := fun o : Single.Outcome C => o.σ = dud ∧ o.guesses = []) ?_ _ _) ?_
    · refine ((h pk).simulate _ _).2.bind fun r e => all_then fun _ => ?_
      simp [e.1, e.2, Signature.read_toBits]
    · rintro ⟨o, l⟩ ⟨e, g⟩
      simp only [conclude, show o.guesses = [] from g, List.find?_nil]
      refine all_then fun f => ?_
      cases source C _ _ _
      · exact ⟨_, congrArg _ e, rfl⟩
      · exact ⟨mask C _ (mask C _ o.σ), (congrArg Signature.ch3 e :), rfl⟩
  refine all_then fun kp => All.bind (All.simulate (P := Bad) (all_then fun _ => all_lift _ (out _ _)) _ _) ?_
  rintro ⟨⟨msg, _⟩, l⟩ ⟨σ, e, rfl⟩
  exact (reject bad _ _ σ e).bind fun _ e => by simp [e]

variable {D : Scenario}

theorem quiet_single {M A} {P} (h : ∀ pk sh, Quiet (·.2 = P) (D.oracleForger M A pk sh)) (pk) :
    Quiet (·.2 = P.headD []) (D.singleForger M A pk) := by
  refine (Quiet.of (Thr.Count.deal0 (trio D.C) 0)).bind fun share _ => ((((h pk _).simulate _ _).simulate _ _).simulate _ _).bind ?_
  rintro ⟨r, l⟩ ⟨⟨⟨e, -⟩, -⟩, rfl⟩
  exact ⟨trivial, by dsimp only at e; cases P <;> simp [e, Ctx.isFresh]⟩

def dud (C : Ctx) : Signature C.P := { Signature.read C.P [] with ch3 := -1 }

def signing (C : Ctx) (dealt : Dealt C) (v : View Bits) : Prog C.O (Bits × List Bits) :=
  if (outputs v 0).isSome && (outputs v 1).isSome then
    (C.sign' (Checks.total [0, 1] fun i => (trio C).weight [0, 1] i * (⟨slice (openedTo v i) 0 _⟩ : C.K)).val (dealt.elim ⟨0, 0⟩ (·.1)) [] 0).bind
      fun σ => .pure ([], (σ.map Signature.toBits).toList)
  else .pure ([], [(dud C).toBits])

/-- As `Sanity.careful`, but it gives up with a signature that no hash function makes valid. -/
def wary (C : Ctx) : OracleAdversary C := fun dealt =>
  (calling (runJob C (.presign ⟨none, 1, false, false, false⟩ []) [] (sweep ++ sweep))).bind fun v => hashing (signing C dealt v)

attribute [local irreducible] Ctx.sign' withHash

theorem wary_count (start) (c : (AndHash (Api D.C) D.C.P.M).Q → Bool) {n} (h1 : ∀ a b d, c (.inl (.join a b d)) = false)
    (h2 : ∀ a b d, c (.inl (.deliver a b d)) = false) (h3 : ∀ a b d, c (.inl (.send a b d)) = false)
    (h : ∀ k pk, AtMost (S := D.C.O) (fun q => c (.inr q)) (D.C.sign' k pk [] 0) n) : (wary D.C start).AtMost c n := by
  unfold wary
  generalize sweep ++ sweep = l
  refine ((atMost_calling.2 (runJob_free _ h1 h2 h3 _ _ _)).bind (m := n) fun v => atMost_hashing.2 ?_).mono (by omega)
  unfold signing; split
  · exact (h ..).map _
  · exact atMost_pure ..

attribute [local irreducible] wary in
theorem wary_bounded : (wary D.C).Bounded (fun _ => 2 ^ 32) 0 0 := fun start => by
  refine ⟨fun t r => ?_, ?_, ?_⟩ <;> refine wary_count start (Sum.elim _ _) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun k pk => ?_
  · have := (BlackBox.count_sign r k pk [] 0).mono (n' := 2 ^ 32) (by cases t <;> simp [Ctx.tg])
    generalize D.C.sign' k pk [] 0 = p, 2 ^ 32 = n at this ⊢
    exact this
  all_goals
    generalize D.C.sign' k pk [] 0 = p
    exact atMost_false p 0

theorem w_wary {κ o} (hF : Fine D.C) (hc : D.corrupt = none) (hq : 1 ≤ D.qp) (hh : D.helper = none)
    (hl : ∀ job pk, D.protocol job pk = leaky) (good : Good o) (strong) :
    W D κ (some o) (fixing D.H (wary D.C (D.told (some o)))) {} (fun _ => {}) fun out s _ =>
      D.wins (some o) strong out s = (withHash D.H (D.C.sign' o.k o.pk [] 0)).isSome := by
  have coin (dealt v) : NoCoin (signing D.C dealt v) := by
    unfold signing; split
    · exact (Fixed.noCoin_sign ..).bind fun _ => trivial
    · trivial
  simp only [wary, fixing_bind, fixing_calling, fixing_hashing _ (coin ..)]
  refine W.bind ((w_runJob hc (willing_presign (b := ⟨none, 1, false, false, false⟩) o [] (Nat.le_refl 1) hq hh) _ _
    ⟨⟨rfl, rfl⟩, hasKey_dealt hc, .inl rfl⟩ rfl).mono ?_)
  rintro _ s n ⟨⟨hq, hk, -⟩, -, fresh, u, hu, rfl, -⟩
  rw [hl] at hu
  have key := leaked_key hF good hu
  have got (i) : (outputs (shown u) i).isSome = true := by simp only [outputs, shown, (congrFun hu i).trans (leaky_status ..)]; rfl
  refine W.pure ?_
  simp only [signing, key, got, Bool.and_self, ite_true, Scenario.told, Option.map_some, Option.elim_some, withHash_bind]
  rw [show ∀ x : Bits × List Bits, withHash D.H (.pure x) = x from fun _ => by unfold withHash; rfl]
  cases h : withHash D.H (D.C.sign' o.k o.pk [] 0) with
  | none => simp [Scenario.wins]
  | some σ =>
    simp only [Ctx.sign', bind_eq, withHash_bind] at h
    exact wins_fresh hk hq.2 (by simp [hq.1]) (by simp [hq.1]) (hF.verify good.1 h)

theorem quiet_wary (pk sh) : Quiet (·.2 = [(dud D.C).toBits]) (D.oracleForger (mute D.C) (wary D.C) pk sh) := by
  refine (Quiet.of (Count.generated0 D ..)).bind fun o _ => ?_
  generalize (withhold D.helper o).leak D.corrupt = leak
  have mv (m s) : AtMost (S := D.Ideal) (fun _ => true) (D.simulatedMove (mute D.C) pk leak m s) 0 := by
    rw [Fixed.simulatedMove_eq]
    refine ((Count.record0 D _ _ _).bind (m := 0) fun I => AtMost.map ?_ _).mono (Nat.zero_le _)
    unfold Fixed.maybeRun simulatorOf
    cases I.stream <;> split <;> first | trivial | contradiction
  let busy : (AndHash (Api D.C) D.C.P.M).Q → Bool := Sum.elim (fun q => q.isRequest || q.isSign) fun _ => true
  have step (l s) : AtMost (S := D.Ideal) (fun _ => true) ((calling (runJob D.C (.presign ⟨none, 1, false, false, false⟩ []) [] l)).simulate
      (D.oracleSimulated (mute D.C) pk leak) s) 0 := by
    have h := (atMost_calling (c := busy) (p := runJob D.C (.presign ⟨none, 1, false, false, false⟩ []) [] l)).2
      (runJob_free _ (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) _ _ _)
    generalize calling _ = X at h
    induction X generalizing s with
    | pure => trivial
    | unif n k ih => exact fun i => ih i s (h i)
    | query q k ih =>
      have ⟨a, b⟩ := atMost_query.1 h
      refine AtMost.bind (n := 0) (m := 0) ?_ fun r => ih r.1 r.2 ((b r.1).mono (by split <;> omega))
      rcases q with (⟨_ | _, i, _⟩ | _ | _ | _ | _ | _) | _ <;> first | exact absurd (a rfl) (by decide) | exact mv .. | skip
      all_goals
        simp only [oracleSimulated, simulatedParties]
        split <;> first | exact (mv ..).map _ | trivial
  have ends (l s) : All (fun r => ∀ i, outputs r.1 i = none) ((calling (runJob D.C (.presign ⟨none, 1, false, false, false⟩ []) [] l)).simulate
      (D.oracleSimulated (mute D.C) pk leak) s) := by
    simp only [calling, runJob, bind_eq, lift_bind, simulate_bind]
    refine all_then fun _ => all_then fun _ => ?_
    rw [lift_ask, simulate_ask]
    exact move_mute _ _ _ _
  simp only [wary, simulate_bind, bind_eq, bind_assoc']
  exact Quiet.bind ⟨step .., ends ..⟩ fun r h => by simp only [signing, h]; exact ⟨trivial, rfl⟩

theorem thief_fixed (H) : fixed D (oracleThief D.C) H = Sanity.thief (world D H) := by
  have s (k pk) := fixing_hashing (S := Api D.C) (merge D.H H) (Fixed.noCoin_sign D.C k pk [] 0)
  funext _
  simp only [fixed, oracleThief, Sanity.thief, bind_eq, fixing_bind, fixing_calling, s]
  rfl

theorem wary_fixed (hD : D.Standard) (hT : D.C.TablesOK) (hc : D.corrupt = none) (hd : D.dealt = true) (hq : 1 ≤ D.qp) (hh : D.helper = none)
    (hl : ∀ job pk, D.protocol job pk = leaky) (strong) :
    D.advantage strong (fun start => fixing D.H (wary D.C start)) = D.advantage strong (thief D) := by
  rw [(leakyProtocolLoses D hD hT hc hd hq hh hl).2, playIsTheGame]
  simp only [prob_eq, play, Scenario.drawOwner, hd, ite_true, Group.deal, bind_eq, pure_eq, expect_bind, expect_pure]
  have const {α} {x : Prog Sig.empty α} {f : α → Rat} {c : Rat} (h : All (fun a => f a = c) x) : x.expect f = c :=
    (expect_congr_on h (f := f) (g := fun _ => c) fun _ e => e).trans (expect_const _ _)
  refine expect_congr_on Ctx.keyGen_valid fun key h => const (all_of_forall (fun ξ => const (all_of_forall (fun r => const ?_) _)) _)
  exact (W.all fun κ => w_wary (o := ⟨key.1, key.2, _⟩) (fine hD hT) hc hq hh hl ⟨h, ξ, r, rfl⟩ strong).mono fun r e => by rw [← e]

attribute [local irreducible] wary

theorem bound_wary (hD : D.Standard) (strong det) (N : Nat) [NeZero N] {η : Rat} (hη : 0 ≤ η) :
    D.ordinaryBound (mute D.C) strong det (wary D.C) N η 0 = (1 + η) * (1 / 2 ^ 63) := by
  have bad : D.C.grindOk (dud D.C).ch3 = false := by
    obtain ⟨s, T, b, e, -⟩ := hD
    rw [e]
    show ((-1 : BitVec s.params.lam).extractLsb' s.params.nD s.params.w == 0) = false
    clear e T; cases s <;> decide +kernel
  have ctr : advCtr D.counter η (D.oracleDistinguisher (mute D.C) strong (wary D.C)) = 0 := by
    have q : (D.oracleDistinguisher (mute D.C) strong (wary D.C)).AtMost (fun n : Nat => n != 0) 0 := by
      refine AtMost.map (quiet_simulate (fun m s => AtMost.map ?_ _) _ _) _
      unfold Scenario.record
      dsimp only
      split
      · split
        · trivial
        refine fun _ _ => ?_
        simp only [bind_eq, pure_eq, pure_bind']
        split
        · exact fun _ => trivial
        · trivial
      · trivial
    have nn : 0 ≤ ((D.oracleDistinguisher (mute D.C) strong (wary D.C)).lift (S := Streams) bits).prob :=
      expect_nonneg _ fun _ => by split <;> decide
    have := Rat.mul_nonneg hη nn
    rw [advCtr, Prog.prob, empty_streams _ q _ bits, ← Prog.prob, Rat.max_def]
    split <;> grind
  have exp : All (· = false) (D.prfDistinguisher (mute D.C) strong (wary D.C)) := by
    unfold prfDistinguisher Static.experiment Static.play
    refine All.bind (P := fun x : PK D.C.P × (Bits × List Bits) × (trio D.C).State => x.2.1.2 = [(dud D.C).toBits])
      (all_then fun _ => all_then fun _ => all_then fun _ => ((quiet_wary _ _).2.simulate _ _).bind fun _ h => h) ?_
    rintro ⟨pk, ⟨msg, σs⟩, s⟩ (rfl : σs = _)
    have := reject bad pk msg _ rfl
    simp only [mapList, Static.hashing, bind_eq, lift_bind, bind_assoc']
    generalize D.C.verifyBits' pk msg _ = p at this ⊢
    exact (all_lift _ this).bind fun _ e => by simp [e]
  have cma := zero D.H (cma_zero (N := N) (dud := dud D.C) bad (fun pk => by simpa only [List.headD_cons] using quiet_single quiet_wary pk)
    (B := D.singleForger (mute D.C) (wary D.C)) strong det)
  unfold ordinaryBound
  generalize D.prfDistinguisher (mute D.C) strong (wary D.C) = P at exp
  have real : probMixed D.H (Static.withPrf D.prf P) = 0 := zero _ ((exp.simulate _ _).bind fun _ h => h)
  have ideal : probMixed D.H (Static.withRandom P) = 0 := zero _ ((exp.simulate _ _).bind fun _ h => h)
  simp only [ctr, cma, real, ideal]
  grind

theorem wary_value (hD : D.Standard) (hT : D.C.TablesOK) (hc : D.corrupt = none) (hd : D.dealt = true) (hq : 1 ≤ D.qp) (hh : D.helper = none)
    (hl : ∀ job pk, D.protocol job pk = leaky) (strong) :
    D.oracleAdvantage strong (wary D.C) = D.oracleAdvantage strong (oracleThief D.C) :=
  (mean_advantage D strong _).eq (mean_advantage D strong _) fun H => by
    rw [thief_fixed]; exact wary_fixed (D := world D H) hD hT hc hd hq hh hl strong

end Oracle
open Oracle

theorem numbersHypotheses : NumbersHypotheses := fun D M h => by
  refine ⟨by unfold owed; split <;> omega, fun _ => .pure ([], []), fun _ => ⟨fun _ _ => trivial, trivial, trivial⟩, fun strong j J => ?_⟩
  exact prp_zero (fun pk => (quiet_single (M := M) (A := fun _ => .pure ([], [])) (P := []) (fun pk sh => (Quiet.of (Count.generated0 D ..)).bind fun _ _ => And.intro trivial rfl) pk).1) ..

theorem oracleLeakBeatsBound : OracleLeakBeatsBound := fun D hD => by
  refine ⟨wary D.C, wary_bounded, fun strong => ⟨fun det N _ η hη => ⟨fun j J => ?_, bound_wary hD strong det N hη⟩, fun hT hc hd hq hh hl => ?_⟩⟩
  · exact prp_zero (fun pk => (quiet_single quiet_wary pk).1) ..
  · rw [wary_value hD hT hc hd hq hh hl]
    exact ((oracleGameWinnable D hD hT hc hd hq hh hl).2 strong).2

end Faest.Rep3.E2E
