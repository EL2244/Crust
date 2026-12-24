import Sylvanite.Proof.Math.Protocol.Omu.Extract
import Sylvanite.Proof.Math.Protocol.Omu.Hard
import Sylvanite.Proof.Math.Protocol.Decrypt
/-! From the real game to a game with a simulated key proof and no key tests. -/
open ENNReal
namespace Sylvanite
open Sylvanite.Comp Privacy Params

theorem ex_comm_kg {α β} (p : PMF α) (q : PMF β) (f : α → β → ℝ≥0∞) :
    (Ex p fun a => Ex q (f a)) = Ex q fun b => Ex p fun a => f a b := by
  simp only [Ex, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_left_comm]

theorem ex_ite_eq_pr {α} (p : PMF α) (E : α → Prop) [DecidablePred E] :
    (Ex p fun a => if E a then 1 else 0) = Pr p E := by
  rw [pr_eq_ex]; congr 1; funext a; congr

namespace Suite
variable {S : Suite}

/-- Decryption without failure holds for every generated key. -/
def KeysDecrypt (S : Suite) : Prop :=
  ∀ sk : S.ServerKey, sk.pk.mat = sk.coins.pub sk.A → sk.coins.K2 → Decrypts sk

theorem keysDecrypt (hN : S.P.NoWrap) : S.KeysDecrypt := by
  rintro ⟨⟨seed, mat⟩, π, kid, M, c⟩ (rfl : mat = c.pub M) h2 h w ct hh hs
  exact decrypt_eq hN h2 hh hs

/-- The rest of the real game once the prover has returned. -/
noncomputable def afterProof (A : S.OmuAdv) (pk : PubKey S.H) (M : S.P.MatA) (c : S.P.KeyCoins) :
    Option S.pk.Proof → S.M Bool
  | none => Comp.pure false
  | some π => hash (.kid pk π) >>= fun kid => S.omuPlay A ⟨pk, π, kid, M, c⟩

/-- The same against the extracting server. -/
noncomputable def afterProofExt (A : S.OmuAdv) (ext : S.Ext) (pk : PubKey S.H) (M : S.P.MatA) :
    Option S.pk.Proof → S.Logs → S.Sym Bool
  | none, _ => Comp.pure false
  | some π, L => S.onLogs (hash (.kid pk π)) L >>= fun o => S.extPlay A ext ⟨pk, π, o.1, M⟩ o.2

/-- A win on which extraction never failed. -/
def Won (ext : S.Ext) (K : S.P.FullKey) (o : Bool × S.Logs) : Prop :=
  o.1 = true ∧ ¬ ExtBad ext K o.2.2.1

/-- The chance of such a win after KeyGen has returned. -/
noncomputable def wonAfter (A : S.OmuAdv) (ext : S.Ext) (o : Option S.ServerKey × S.Logs) : ℝ≥0∞ :=
  o.1.elim 0 fun sk => Pr ((S.omuPlay A sk).run S.rom o.2) (Won ext sk.full)

/-- The chance of winning once the simulator has its inputs. -/
noncomputable def simWin (C : S.Setup) (L : S.Logs) (pk : PubKey S.H) (M : S.P.MatA)
    (k : S.P.Blk → S.P.F) (raw : S.H.RA) (ρ : C.X.Chal) (z : C.X.Z) : ℝ≥0∞ :=
  Ex (C.X.sim pk M ρ z L.2.2) fun o =>
    Pr ((afterProofExt C.A C.ext pk M o.1 (⟨.expA pk.seed, raw⟩ :: L.1, L.2.1, o.2)).eval
      (symK k)) (· = true)

theorem simWin_le_one (C : S.Setup) (L pk M k raw ρ z) : simWin C L pk M k raw ρ z ≤ 1 :=
  ex_le_of_le _ fun _ _ => Pr_le_one _ _

theorem pr_playKey (C : S.Setup) (k M mat) :
    Pr (C.playKey k M mat) (· = true) = Ex (PMF.uniformOfFintype S.H.Seed) fun seed =>
      Ex C.X.Dchal fun ρ => Ex C.Z fun z => Ex C.DL fun L => Ex (C.resample M) fun raw =>
        simWin C L ⟨seed, mat⟩ M k raw ρ z := by
  simp only [Setup.playKey, Setup.play, eval_bind, eval_coin, pr_bind_ex]
  rw [ex_comm_kg]; congr 1; funext seed
  simp only [ex_comm_kg (C.resample M) C.X.Dchal, ex_comm_kg (C.resample M) C.Z]
  rw [ex_comm_kg]; congr 1; funext ρ
  rw [ex_comm_kg]; congr 1; funext z
  congr 1; funext L
  congr 1; funext raw
  unfold simWin
  congr 1; funext o
  obtain ⟨_ | π, L⟩ := o <;> rfl

section
variable {cp cv cp' cv' qH qE qV : ℕ} {ε δ : ℕ → ℝ≥0∞}

theorem afterProof_le (hK : S.KeysDecrypt) (hc : S.cl.Costs cp cv) (ext : S.Ext) (A : S.OmuAdv)
    (seed M) {c : S.P.KeyCoins} (h2 : c.K2) (oπ) (L : S.Logs) :
    Pr ((afterProof A ⟨seed, c.pub M⟩ M c oπ).run S.rom L) (Won ext ⟨c.pub M, M⟩)
      ≤ Pr ((afterProofExt A ext ⟨seed, c.pub M⟩ M oπ L).eval (symK c.k)) (· = true) := by
  cases oπ with
  | none => exact (pr_eq_zero (by simp [afterProof, Won])).le.trans zero_le
  | some π =>
    simp only [afterProof, afterProofExt, onLogs, run_bind, eval_bind, eval_coin, pr_bind_ex]
    exact ex_mono _ fun o _ =>
      omuPlay_le_of_good (sk := ⟨⟨seed, c.pub M⟩, π, o.1, M, c⟩) (hK _ rfl h2) hc ext A _

open Classical in
theorem zk_le {X : S.pk.Sim} (hz : X.ZK S.HonPk cp' δ) {A : S.OmuAdv} (hA : A.Bounded qH qE qV)
    (ext K) {T : ℕ} (hT : qH ≤ T) (pk M) (c : S.P.KeyCoins) (hc : S.HonPk pk M c.wit) (m)
    {L : S.Logs} (hL : L.2.2.length ≤ T) :
    Pr ((liftPk (S.pk.prove pk M c.wit m) >>= afterProof A pk M c).run S.rom L) (Won ext K)
      ≤ (Ex X.Dchal fun ρ => Ex (X.sim pk M ρ (X.proj pk M c.wit m ρ) L.2.2) fun o =>
        Pr ((afterProof A pk M c o.1).run S.rom (L.1, L.2.1, o.2)) (Won ext K)) + δ T := by
  have h := (hz.close pk M c.wit m hc T L.2.2 hL
    (fun π => (fun o => decide (o.1 = true ∧ ¬ ExtBad ext K o.2.2)) <$>
      (afterProof A pk M c π).sim outPk (L.1, L.2.1)) (fun π => by
      refine (qbound_outPk ?_ _).map _
      cases π with
      | none => exact Cost.pure _ _
      | some π =>
        exact (cost_hash (fun _ => rfl) _).bind' (fun _ => cost_omuPlay_pk hA _) (by omega))
    (· = true)).1
  have e : ∀ π t, Pr ((afterProof A pk M c π).run S.rom (L.1, L.2.1, t)) (Won ext K)
      = Pr (((afterProof A pk M c π).sim outPk (L.1, L.2.1)).run S.pk.ro t)
        fun o => o.1.1 = true ∧ ¬ ExtBad ext K o.1.2.2 := fun π t => by rw [run_outPk, Pr_map]; rfl
  simpa only [run_bind, run_liftPk, pr_bind_ex, ex_map, e, Pr_map, run_map, decide_eq_true_eq]
    using h

theorem ex_resample {c : S.P.MatA → PMF S.H.RA} (hc : S.ExpandsUniformly c)
    (f : S.H.RA → S.P.MatA → ℝ≥0∞) :
    (Ex (PMF.uniformOfFintype S.H.RA) fun r => (S.H.toA r).elim 0 (f r))
      ≤ Ex (PMF.uniformOfFintype S.P.MatA) fun M => Ex (c M) fun r => f r M := by
  simp only [Ex, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun r => ?_
  cases h : S.H.toA r with
  | none => simp
  | some M =>
    refine le_trans ?_ (ENNReal.le_tsum M)
    rw [← mul_assoc, Option.elim]
    gcongr
    exact hc r M h

theorem pr_seed_used (L : Log S.HQ S.HR) :
    Pr (PMF.uniformOfFintype S.H.Seed) (fun s => L.get (.expA s) ≠ none)
      ≤ L.length / Fintype.card S.H.Seed := by
  classical
  rw [Pr, PMF.toOuterMeasure_uniformOfFintype_apply]
  gcongr
  rw [← List.length_map (f := Sigma.fst), Fintype.card_eq_nat_card]
  refine le_trans ?_ (List.toFinset_card_le _)
  rw [← Fintype.card_coe, Fintype.card_eq_nat_card]
  refine Nat.card_le_card_of_injective (fun s => ⟨HQ.expA s.1, ?_⟩) fun s t h => ?_
  · have := s.2
    simp only [Set.mem_ofPred_eq, Ne, Log.get_eq_none, not_not] at this
    exact List.mem_toFinset.2 this
  · exact Subtype.ext (by simpa using h)

open Classical in
/-- One attempt, written out. -/
theorem ex_keyAttempt (A : S.OmuAdv) (ext : S.Ext) (L : S.Logs) :
    Ex (S.keyAttempt.run S.rom L) (wonAfter A ext)
    = Ex (PMF.uniformOfFintype S.H.Seed) fun seed =>
      Ex (ro (unif S.HR) (.expA seed) L.1) fun o => (S.H.toA o.1).elim 0 fun M =>
      Ex S.keyCoins fun c => if S.cert c.wit ∧ c.K2 then Ex S.DpkMask fun m =>
        Pr ((liftPk (S.pk.prove ⟨seed, c.pub M⟩ M c.wit m) >>=
          afterProof A ⟨seed, c.pub M⟩ M c).run S.rom (o.2, L.2)) (Won ext ⟨c.pub M, M⟩)
      else 0 := by
  simp only [keyAttempt, run_bind, run_coin, ex_bind, ex_map]
  congr 1; funext seed
  erw [run_hash_rom]
  rw [ex_map]
  congr 1; funext o
  cases S.H.toA o.1 with
  | none => simp [ex_pure, wonAfter]
  | some M =>
    simp only [run_bind, run_coin, ex_bind, ex_map, Option.elim]
    congr 1; funext c
    by_cases hc : S.cert c.wit ∧ c.K2
    · simp only [hc, run_bind, run_coin, ex_bind, ex_map, pr_bind_ex, and_self, not_true, if_true,
        if_false]
      congr 1; funext m
      congr 1; funext o
      obtain ⟨_ | π, L⟩ := o
      · simp [ex_pure, afterProof, wonAfter, Won]
      · simp only [afterProof, run_bind, ex_bind, pr_bind_ex, pure_def, run_pure, ex_pure]
        rfl
    · simp [hc, ex_pure, wonAfter]

open Classical in
/-- The simulated game from tables `L`, with the real projection and tested keys. -/
noncomputable def tested (C : S.Setup) (L : S.Logs) (seed : S.H.Seed) (raw : S.H.RA)
    (M : S.P.MatA) : ℝ≥0∞ :=
  Ex S.keyCoins fun c => if S.cert c.wit ∧ c.K2 then Ex S.DpkMask fun m => Ex C.X.Dchal fun ρ =>
    simWin C L ⟨seed, c.pub M⟩ M c.k raw ρ (C.X.proj ⟨seed, c.pub M⟩ M c.wit m ρ) else 0

open Classical in
theorem attempt_le_tested (hK : S.KeysDecrypt) (hc : S.cl.Costs cp cv) (C : S.Setup)
    (hA : C.A.Bounded qH qE qV) (hz : C.X.ZK S.HonPk cp' δ)
    (hr : S.ExpandsUniformly C.resample) {T₀ T : ℕ} {L : S.Logs} (hL : S.Leftover T₀ L)
    (h₀ : T₀ ≤ T) (hT : qH ≤ T) :
    Ex (S.keyAttempt.run S.rom L) (wonAfter C.A C.ext)
    ≤ (Ex (PMF.uniformOfFintype S.H.Seed) fun seed => Ex (PMF.uniformOfFintype S.P.MatA) fun M =>
        Ex (C.resample M) fun raw => tested C L seed raw M)
      + (δ T + T₀ / Fintype.card S.H.Seed) := by
  rw [ex_keyAttempt]
  calc _ ≤ Ex (PMF.uniformOfFintype S.H.Seed) fun seed =>
        (Ex (PMF.uniformOfFintype S.P.MatA) fun M => Ex (C.resample M) fun raw =>
          tested C L seed raw M) + δ T + if L.1.get (.expA seed) ≠ none then 1 else 0 := by
        refine ex_mono _ fun seed _ => ?_
        cases hs : L.1.get (.expA seed) with
        | some r =>
          rw [if_pos (by simp)]
          refine le_add_left (ex_le_of_le _ fun o _ => ?_)
          cases S.H.toA o.1 with
          | none => exact zero_le
          | some M =>
            refine ex_le_of_le _ fun c _ => ?_
            split
            exacts [ex_le_of_le _ fun _ _ => Pr_le_one _ _, zero_le]
        | none =>
          rw [ro_of_none _ hs, ex_map]
          refine le_add_right (le_trans (ex_le_add _ fun raw _ => ?_)
            (add_le_add_left (ex_resample hr (tested C L seed)) _))
          dsimp only
          cases S.H.toA raw with
          | none => exact zero_le
          | some M =>
            refine ex_le_add _ fun c _ => ?_
            split
            · rename_i h
              refine ex_le_add _ fun m _ => ?_
              refine (zk_le hz hA _ _ hT ⟨seed, c.pub M⟩ M c ⟨⟨rfl, rfl⟩, h.1⟩ m
                (L := (⟨.expA seed, raw⟩ :: L.1, L.2)) (hL.2.2.2.trans h₀)).trans ?_
              gcongr
              exact ex_mono _ fun ρ _ => ex_mono _ fun o _ =>
                afterProof_le hK hc _ _ seed M h.2 _ _
            · exact zero_le
    _ ≤ _ := by
        rw [ex_add, ex_add, ex_const, ex_ite_eq_pr, add_assoc]
        gcongr
        refine (pr_seed_used _).trans ?_
        gcongr
        exact hL.2.1

open Classical in
/-- One attempt from the tables that `C.DL` samples, followed by the game. -/
theorem attempt_le (hK : S.KeysDecrypt) (hc : S.cl.Costs cp cv) (C : S.Setup)
    (hA : C.A.Bounded qH qE qV)
    (hz : C.X.ZK S.HonPk cp' δ) {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : Monotone φ) (hp : S.PkHides C.X C.Z φ)
    (hr : S.ExpandsUniformly C.resample) {T₀ T : ℕ} (hL : ∀ L ∈ C.DL.support, S.Leftover T₀ L)
    (h₀ : T₀ ≤ T) (hT : qH ≤ T) :
    (Ex C.DL fun L => Ex (S.keyAttempt.run S.rom L) (wonAfter C.A C.ext))
    ≤ δ T + T₀ / Fintype.card S.H.Seed + φ (C.real true) := by
  let f : PubKey S.H × S.P.MatA × S.P.KeyCoins → C.X.Chal → C.X.Z → ℝ≥0∞ := fun k ρ z =>
    if k.1.mat = k.2.2.pub k.2.1 ∧ S.cert k.2.2.wit ∧ k.2.2.K2 then
      Ex C.DL fun L => Ex (C.resample k.2.1) fun raw => simWin C L k.1 k.2.1 k.2.2.k raw ρ z else 0
  let K : PMF (PubKey S.H × S.P.MatA × S.P.KeyCoins) :=
    (PMF.uniformOfFintype S.P.MatA).bind fun M => S.keyCoins.bind fun c =>
      (PMF.uniformOfFintype S.H.Seed).map fun seed => (⟨seed, c.pub M⟩, M, c)
  refine (ex_le_add _ fun L h => attempt_le_tested hK hc C hA hz hr (hL L h) h₀ hT).trans ?_
  rw [add_comm]
  gcongr
  calc _ ≤ Ex K fun k => Ex S.DpkMask fun m => Ex C.X.Dchal fun ρ =>
          f k ρ (C.X.proj k.1 k.2.1 k.2.2.wit m ρ) := by
        simp only [K, ex_bind, ex_map, tested, f, true_and]
        simp only [ex_comm_kg S.keyCoins (PMF.uniformOfFintype S.H.Seed)]
        rw [ex_comm_kg C.DL, ex_comm_kg (PMF.uniformOfFintype S.P.MatA)]
        refine ex_mono _ fun seed _ => ?_
        rw [ex_comm_kg]
        refine ex_mono _ fun M _ => ?_
        simp only [ex_comm_kg (C.resample M) S.keyCoins]
        rw [ex_comm_kg]
        refine ex_mono _ fun c _ => ?_
        split
        · simp only [ex_comm_kg (C.resample M) S.DpkMask, ex_comm_kg (C.resample M) C.X.Dchal]
          rw [ex_comm_kg]
          exact ex_mono _ fun m _ => (ex_comm_kg _ _ _).le
        · simp [ex_const]
    _ ≤ φ (Ex K fun k => Ex C.X.Dchal fun ρ => Ex C.Z fun z => f k ρ z) := by
        refine hp K f (fun k ρ z => ?_) fun k ρ z h => ?_
        · dsimp only [f]
          split
          exacts [ex_le_of_le _ fun _ _ => ex_le_of_le _ fun _ _ => simWin_le_one .., zero_le]
        · obtain ⟨⟨seed, mat⟩, M, c⟩ := k
          obtain ⟨(rfl : mat = c.pub M), h1, -⟩ := (ite_ne_right_iff.1 h).1
          exact ⟨⟨rfl, rfl⟩, h1⟩
    _ ≤ _ := by
        refine hφ ?_
        rw [← pr_true_eq, Setup.real]
        simp only [K, ex_bind, ex_map, pr_bind_ex, pr_playKey, f]
        refine ex_mono _ fun M _ => ex_mono _ fun c _ => ex_mono _ fun seed _ =>
          ex_mono _ fun ρ _ => ex_mono _ fun z _ => ?_
        split
        exacts [le_rfl, zero_le]

theorem Leftover.mono {T T' : ℕ} {L : S.Logs} (h : S.Leftover T L) (hT : T ≤ T') :
    S.Leftover T' L := ⟨h.1, h.2.1.trans hT, h.2.2.1, h.2.2.2.trans hT⟩

/-- A failed attempt leaves a seed expansion and key-proof queries. -/
theorem leftover_of_fail (hc : S.pk.Costs cp' cv') {T : ℕ} {L : S.Logs} (hL : S.Leftover T L) :
    ∀ o ∈ (S.keyAttempt.run S.rom L).support, o.1 = none → S.Leftover (T + (cp' + 1)) o.2 := by
  intro o ho hn
  simp only [keyAttempt, run_bind, run_coin, PMF.bind_map, PMF.mem_support_bind_iff,
    Function.comp_def] at ho
  obtain ⟨seed, -, o₁, ho₁, ho⟩ := ho
  have h₁ : S.Leftover (T + 1) o₁.2 ∧ o₁.2.2.2 = L.2.2 := by
    erw [run_hash_rom] at ho₁
    rw [PMF.support_map] at ho₁
    obtain ⟨o₁, ho₁, rfl⟩ := ho₁
    refine ⟨⟨?_, ?_, hL.2.2.1, hL.2.2.2.trans (by omega)⟩, rfl⟩ <;>
      rcases mem_support_ro _ ho₁ with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp only [e]
    · exact hL.1
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [⟨_, rfl⟩, hL.1 x hx]
    · exact hL.2.1.trans (by omega)
    · simpa using hL.2.1
  split at ho
  · simp only [run_bind, run_coin, PMF.bind_map, PMF.mem_support_bind_iff,
      Function.comp_def] at ho
    obtain ⟨c, -, ho⟩ := ho
    split at ho
    · obtain rfl : o = (none, o₁.2) := by simpa using ho
      exact h₁.1.mono (by omega)
    · simp only [run_bind, run_coin, PMF.bind_map, PMF.mem_support_bind_iff,
        Function.comp_def, run_liftPk] at ho
      obtain ⟨m, -, ⟨_ | π, L₂⟩, ho₂, ho⟩ := ho
      · obtain rfl : o = (none, o₁.2.1, o₁.2.2.1, L₂) := by simpa using ho
        have := run_ro_length _ (hc.prove _ _ _ _) _ _ ho₂
        have := h₁.1.2.2.2
        exact ⟨h₁.1.1, h₁.1.2.1.trans (by omega), h₁.1.2.2.1, by dsimp only at *; omega⟩
      · simp only [run_bind, PMF.mem_support_bind_iff, pure_def, run_pure, PMF.support_pure,
          Set.mem_singleton_iff] at ho
        obtain ⟨_, -, rfl⟩ := ho
        simp at hn
  · obtain rfl : o = (none, o₁.2) := by simpa using ho
    exact h₁.1.mono (by omega)

theorem leftover_nil (T : ℕ) : S.Leftover T S.noLogs := ⟨by simp, by simp, rfl, by simp⟩

theorem leftover_startLogs (hc : S.pk.Costs cp' cv') (n T : ℕ) (L : S.Logs) (hL : S.Leftover T L) :
    ∀ L' ∈ (S.startLogs n L).support, S.Leftover (T + n * (cp' + 1)) L' := by
  induction n generalizing T L with
  | zero => intro L' h; obtain rfl : L' = L := by simpa [startLogs] using h
            simpa using hL
  | succ n ih =>
    intro L' h
    obtain ⟨⟨_ | sk, L₁⟩, ho, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    · exact (ih _ _ (leftover_of_fail hc hL _ ho rfl) _ h).mono (by rw [add_mul]; omega)
    · obtain rfl : L' = L := by simpa using h
      exact hL.mono (by omega)

open Classical in
/-- If every attempt from leftover tables succeeds with probability at least `a`, then `a` times the value after
retrying is at most the value of one attempt from the tables that `startLogs` samples. -/
theorem retry_le_start (hc : S.pk.Costs cp' cv') (g : Option S.ServerKey × S.Logs → ℝ≥0∞)
    (hg : ∀ L, g (none, L) = 0) {T₀ : ℕ} {a : ℝ≥0∞}
    (ha : ∀ L, S.Leftover T₀ L → a ≤ Pr (S.keyAttempt.run S.rom L) fun o => o.1.isSome = true)
    (n T : ℕ) (hT : T + n * (cp' + 1) ≤ T₀) (L : S.Logs) (hL : S.Leftover T L) :
    a * Ex ((retry S.keyAttempt n).run S.rom L) g
      ≤ Ex (S.startLogs n L) fun L => Ex (S.keyAttempt.run S.rom L) g := by
  induction n generalizing T L with
  | zero => simp [retry, ex_pure, hg]
  | succ n ih =>
    have hL' := hL.mono (T' := T₀) (by omega)
    rw [retry, run_bind, ex_bind, startLogs, ex_bind]
    set b := fun L => Ex (S.keyAttempt.run S.rom L) g
    calc _ ≤ Ex (S.keyAttempt.run S.rom L) fun o =>
          g o * a + if o.1.isSome then 0 else Ex (S.startLogs n o.2) b := by
          rw [mul_comm, ← ex_mul_const]
          refine ex_mono _ fun o ho => ?_
          obtain ⟨_ | sk, L'⟩ := o
          · simpa [hg, mul_comm] using ih (T + (cp' + 1)) (by rw [add_mul] at hT; omega) L'
              (leftover_of_fail hc hL _ ho rfl)
          · simp [ex_pure]
      _ ≤ Ex (S.keyAttempt.run S.rom L) fun o => (if o.1.isSome = true then 1 else 0) * b L
          + if o.1.isSome then 0 else Ex (S.startLogs n o.2) b := by
          rw [ex_add, ex_add, ex_mul_const, ex_mul_const, ex_ite_eq_pr, mul_comm]
          gcongr
          exact ha L hL'
      _ = _ := by
          congr 1; funext o
          split <;> simp [ex_pure]

open Classical in
theorem cost_keyGen_cl : S.keyGen.Cost wCl 0 := by
  have h : S.keyAttempt.Cost wCl 0 := by
    refine .sample _ _ _ fun seed => (cost_hash (fun _ => rfl) _).bind (m := 0) fun r => ?_
    split
    · refine .sample _ _ _ fun c => ?_
      change Cost _ (if _ then _ else _) _
      split
      · exact .pure _ _
      refine .sample _ _ _ fun m => ?_
      refine (Cost.subst (fun q => Cost.ask (w := wCl) (.inr (.inr q))) (Cost.zero _)).bind
        (m := 0) fun o => ?_
      split
      · exact (cost_hash (fun _ => rfl) _).bind (m := 0) fun _ => .pure _ _
      · exact .pure _ _
    · exact .pure _ _
  unfold keyGen
  induction S.P.keyTries with
  | zero => exact .pure _ _
  | succ n ih => exact h.bind (m := 0) fun o => by cases o; exacts [ih, .pure _ _]

/-- **Extraction hop**, once for the whole game. -/
theorem omuAdv_le_won (hc : S.cl.Costs cp cv) {ext : S.Ext} (hx : S.cl.Extracts S.RelCl ext ε)
    {A : S.OmuAdv} (hA : A.Bounded qH qE qV) :
    S.omuAdv A ≤ Ex (S.keyGen.run S.rom S.noLogs) (wonAfter A ext) + ε (qH + qE * cv) := by
  rw [omuAdv, run_bind, pr_bind_ex]
  refine ex_le_add _ fun o ho => ?_
  have hL : o.2.2.1 = [] := by
    rw [run_outCl, PMF.support_map] at ho
    obtain ⟨o, ho, rfl⟩ := ho
    simpa using run_ro_length _ (qbound_outCl cost_keyGen_cl _) _ _ ho
  obtain ⟨_ | sk, L⟩ := o
  · exact (pr_eq_zero (by simp)).le.trans zero_le
  refine (Pr_mono _ (F := fun o => Won ext sk.full o ∨ ExtBad ext sk.full o.2.2.1)
    fun o _ h => by unfold Won; tauto).trans ((Pr_or _ _ _).trans (add_le_add le_rfl ?_))
  rw [Option.elim, run_outCl, Pr_map, hL]
  exact hx (fun _ => sk.full) _ _ _ (qbound_outCl (cost_omuPlay_cl hA hc sk) _)

variable (hN : S.P.NoWrap) (hc : S.cl.Costs cp cv) (hc' : S.pk.Costs cp' cv')
    (C : S.Setup) (hx : S.cl.Extracts S.RelCl C.ext ε) (hA : C.A.Bounded qH qE qV)
    (hz : C.X.ZK S.HonPk cp' δ) {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : Monotone φ) (hp : S.PkHides C.X C.Z φ)
    (hr : S.ExpandsUniformly C.resample) {T₀ : ℕ} (h₀ : S.P.keyTries * (cp' + 1) ≤ T₀)
include hN hc hc' hx hA hz hφ hp hr h₀

/-- The same, losing the inverse of a lower bound `a` on the success rate of an attempt. -/
theorem omuAdv_le_rate (hD : C.DL = S.startLogs S.P.keyTries S.noLogs) {a : ℝ≥0∞} (ha0 : a ≠ 0)
    (ha : ∀ L, S.Leftover T₀ L → a ≤ Pr (S.keyAttempt.run S.rom L) fun o => o.1.isSome = true) :
    S.omuAdv C.A ≤ ε (qH + qE * cv) +
      (δ (T₀ + qH) + T₀ / Fintype.card S.H.Seed + φ (C.real true)) / a := by
  refine (omuAdv_le_won hc hx hA).trans ?_
  rw [add_comm]
  gcongr
  have hat : a ≠ ∞ := ne_top_of_le_ne_top one_ne_top
    ((ha _ (leftover_nil _)).trans (Pr_le_one _ _))
  rw [ENNReal.le_div_iff_mul_le (.inl ha0) (.inl hat), mul_comm]
  refine (retry_le_start hc' _ (fun _ => rfl) ha _ 0 (by omega) _ (leftover_nil 0)).trans ?_
  rw [← hD]
  exact attempt_le (keysDecrypt hN) hc C hA hz hφ hp hr
    (fun L h => (leftover_startLogs hc' _ 0 _ (leftover_nil 0) L (hD ▸ h)).mono (by omega))
    (Nat.le_add_right _ _) (Nat.le_add_left _ _)
end

end Suite
end Sylvanite
