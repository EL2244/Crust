import Sylvanite.Spec.Math.Protocol.Bytes.KidOmu
import Sylvanite.Spec.BytesGames
import Sylvanite.Proof.Math.Protocol.Bytes.Kid
import Sylvanite.Proof.Math.Oracle.Loops
/-! One-more unforgeability with the two-level key id reduces to the typed game. -/
open PMF ENNReal
namespace Sylvanite
open Sylvanite.Comp Privacy

namespace Comp
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α σ τ : Type}

theorem sim_map_state {h : ∀ q, σ → Comp Q' R' (R q × σ)} {h' : ∀ q, τ → Comp Q' R' (R q × τ)}
    (f : τ → σ) (e : ∀ q t, h q (f t) = (fun o => (o.1, f o.2)) <$> h' q t) (c : Comp Q R α)
    (t : τ) : c.sim h (f t) = (fun o => (o.1, f o.2)) <$> c.sim h' t := by
  induction c generalizing t with
  | pure a => rfl
  | query q k ih => simp [e, ih]
  | sample p k ih => simp only [sim_sample, ih]; rfl

theorem Cost.bind0 {β} {w : Q → ℕ} {c : Comp Q R α} {f : α → Comp Q R β} {m : ℕ}
    (h : Cost w c 0) (hf : ∀ a, Cost w (f a) m) : Cost w (c >>= f) m := h.bind' hf (by simp)

theorem Cost.sim_quiet {w : Q → ℕ} {c : Comp Q R α} (hc : c.Cost w 0)
    {h : ∀ q, σ → Comp Q R (R q × σ)} (e : ∀ q s, w q = 0 → h q s = (·, s) <$> Comp.ask q)
    (s : σ) : c.sim h s = (·, s) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih =>
    have := hc.of_query
    rw [sim_query, e q s (by omega)]
    exact congrArg (Comp.query q) (funext fun r => ih r ((this.2 r).mono (by omega)))
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b (hc.of_sample b))

theorem Cost.subst_quiet {w : Q → ℕ} {c : Comp Q R α} (hc : c.Cost w 0)
    {g : ∀ q, Comp Q R (R q)} (e : ∀ q, w q = 0 → g q = Comp.ask q) : c.subst g = c := by
  induction c with
  | pure a => rfl
  | query q k ih =>
    have := hc.of_query
    rw [subst_query, e q (by omega)]
    exact congrArg (Comp.query q) (funext fun r => ih r ((this.2 r).mono (by omega)))
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b (hc.of_sample b))
end Comp

namespace Suite
variable {S : Suite} {α : Type}

/-- Counts the queries that concern keys: seed expansion and key ids. -/
def wKey : S.Q → ℕ
  | .inl (.kid ..) => 1
  | .inl (.expA _) => 1
  | _ => 0
/-- Counts key-id queries. -/
def wKid : S.Q → ℕ
  | .inl (.kid ..) => 1
  | _ => 0

theorem wKid_le (q : S.Q) : wKid q ≤ wKey q := by
  rcases q with q | q
  · cases q <;> simp [wKid, wKey]
  · rfl

theorem quiet_cl (c : Comp S.cl.Q S.cl.R α) : (liftCl c).Cost wKey 0 :=
  Cost.subst (fun q => Cost.ask (w := wKey) (.inr (.inl q))) (Cost.zero c)
theorem quiet_pk (c : Comp S.pk.Q S.pk.R α) : (liftPk c).Cost wKey 0 :=
  Cost.subst (fun q => Cost.ask (w := wKey) (.inr (.inr q))) (Cost.zero c)
theorem quiet_hash {w : S.Q → ℕ} (q : S.HQ) (h : w (.inl q) = 0) : (hash q).Cost w 0 :=
  h ▸ Cost.ask (w := w) (.inl q)

theorem quiet_prf (kid k tag input) : (S.prf kid k tag input).Cost wKey 0 := by
  refine .bind0 (quiet_hash _ rfl) fun r => ?_
  dsimp only
  split
  · refine .bind0 (quiet_hash _ rfl) fun r => ?_
    split_ifs
    exacts [.pure _ _, (quiet_hash _ rfl).map _]
  · exact .pure _ _

theorem quiet_evaluate (sk tag req) : (S.evaluate sk tag req).Cost wKey 0 := by
  refine .bind0 (quiet_hash _ rfl) fun r => ?_
  split
  · refine .bind0 (quiet_cl _) fun r => ?_
    split_ifs
    · refine Cost.map ?_ _
      unfold respond
      dsimp only
      split_ifs
      exacts [.pure _ _, .bind' (quiet_hash _ rfl) (fun _ => .pure _ 0) (Nat.le_refl 0)]
    · exact .pure _ _
  · exact .pure _ _

theorem quiet_blindN (ck tag inputs) : (S.blindN ck tag inputs).Cost wKey 0 := by
  refine .bind0 (quiet_hash _ rfl) fun r => ?_
  split
  · refine .bind0 (cost_forFin (m := 0) fun i => (quiet_hash _ rfl).map _) fun r => ?_
    split_ifs
    exacts [.pure _ _, quiet_cl _]
  · exact .pure _ _

theorem quiet_finalize (st resp) : (S.finalize st resp).Cost wKey 0 := by
  refine .bind0 ?_ fun r => ?_
  · unfold accept
    split_ifs
    exacts [.pure _ _, .pure _ _, .bind' (quiet_hash _ rfl) (fun _ => .pure _ 0) (Nat.le_refl 0)]
  · split_ifs
    · refine Cost.map ((cost_forFin (m := 0) fun i => ?_).mono (by simp)) _
      exact quiet_hash _ rfl
    · exact .pure _ _

theorem quiet_allC (l : List (S.M Bool)) (h : ∀ c ∈ l, c.Cost wKey 0) : (allC l).Cost wKey 0 := by
  induction l with
  | nil => exact .pure _ _
  | cons c l ih =>
    exact .bind' (h c (by simp)) (fun _ => .bind' (ih fun c hc => h c (by simp [hc]))
      (fun _ => .pure _ 0) (Nat.le_refl 0)) (Nat.le_refl 0)

theorem quiet_check (sk : S.ServerKey) (fg : S.Forgery) : (allC (fg.2.map fun io =>
    (fun o => decide (o = some io.2)) <$> S.direct sk fg.1 io.1)).Cost wKey 0 :=
  quiet_allC _ fun c hc => by
    obtain ⟨io, -, rfl⟩ := List.mem_map.1 hc
    exact (quiet_prf ..).map _

theorem quiet_omuOracle (sk : S.ServerKey) {q : S.OQ} (h : ∀ q', q ≠ .hash q') (n) :
    (S.omuOracle sk q n).Cost wKey 0 := by
  cases q with
  | hash q => exact absurd rfl (h q)
  | eval => exact .bind' (quiet_evaluate ..) (fun _ => .pure _ 0) (Nat.le_refl 0)
  | check => exact .bind' (quiet_prf ..) (fun _ => .pure _ 0) (Nat.le_refl 0)

theorem cost_keyAttempt : S.keyAttempt.Cost wKid 1 := by
  refine .bind0 (.coin _ 0) fun s => .bind0 (quiet_hash _ rfl) fun r => ?_
  dsimp only
  split
  · refine .bind0 (.coin _ 0) fun c => ?_
    split_ifs
    · refine .bind0 (.coin _ 0) fun m => .bind0 ((quiet_pk _).mono_weight wKid_le) fun π => ?_
      split
      exacts [.bind' (Cost.ask _) (fun _ => .pure _ 0) (Nat.le_refl 1), .pure _ _]
    · exact .pure _ _
  · exact .pure _ _
end Suite

namespace Seeding
open Suite
variable {S : Suite} {Z : Seeding S} {α : Type}

theorem cost_lift {c : S.M α} {n : ℕ} (h : c.Cost wKid n) : (Z.lift c).Cost Z.wK (3 * n) := by
  refine Cost.subst (fun q => ?_) (h.smul 3)
  by_cases hq : ∀ pk π, q ≠ .inl (.kid pk π)
  · rw [base_of hq]; exact (Cost.ask _).mono (Nat.zero_le _)
  · push Not at hq; obtain ⟨pk, π, rfl⟩ := hq
    exact .bind' (Cost.ask _) (fun _ => .bind' (Cost.ask _) (fun _ => Cost.ask _) (Nat.le_refl 2))
      (Nat.le_refl 3)

theorem cost_lift_quiet {c : S.M α} (h : c.Cost wKey 0) : (Z.lift c).Cost Z.wK 0 :=
  cost_lift (h.mono_weight wKid_le)

theorem hon_quiet {c : S.M α} (h : c.Cost wKid 0) (t : Z.Tab) : c.sim hon t = (·, t) <$> c :=
  h.sim_quiet (fun q s e => hon_of (by rintro pk π rfl; cases e) s) t

theorem subst_liftL (c : S.M α) : (liftL c).subst Z.lowerK = Z.lift c := by
  rw [liftL, subst_subst]; exact congrArg (c.subst ·) (funext fun q => subst_ask _ _)

theorem sim_liftL (c : S.M α) (t : Z.Tab) : (liftL c).sim Z.both t = c.sim hon t := by
  rw [liftL, sim_subst]; exact congrArg (c.sim · t) (funext fun q => funext fun t => sim_ask _ _ _)

/-- The law of the table after the digests of `pk` and `π` are recorded. -/
noncomputable def regP (pk : PubKey S.H) (π : S.pk.Proof) (t : Z.Tab) : PMF Z.Tab :=
  (ro (unif Z.XR) (.kid1 pk) t.2).bind fun o => (ro (unif Z.XR) (.kid2 π) o.2).map
    fun o' => (t.1, o'.2)

theorem run_reg {σ} (h : ∀ q, σ → PMF (S.R q × σ)) (pk π) (t : Z.Tab) (s : σ) :
    (reg pk π t).run h s = (regP pk π t).map (·, s) := by
  simp [reg, regP, own, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]

/-- Records the key that KeyGen returns. -/
noncomputable def after (t : Z.Tab) : Option S.ServerKey → S.M (Option S.ServerKey × Z.Tab)
  | none => .pure (none, t)
  | some sk => (some sk, ·) <$> reg sk.pk sk.π t

theorem run_keyAttempt (t : Z.Tab) (L : S.Logs) :
    (S.keyAttempt.sim hon t).run S.rom L = (S.keyAttempt >>= after t).run S.rom L := by
  simp only [Suite.keyAttempt, sim_bind, bind_assoc, sim_coin, run_bind, run_map, PMF.bind_map,
    hon_quiet (quiet_hash (.expA _) rfl), Function.comp_def]
  congr 1; funext s; congr 1; funext r
  split
  · simp only [sim_bind, sim_coin, run_bind, run_map, PMF.bind_map, Function.comp_def,
      PMF.bind_bind]
    congr 1; funext c
    split_ifs
    · simp only [sim_bind, sim_coin, run_bind, run_map, PMF.bind_map, Function.comp_def,
        PMF.bind_bind, hon_quiet ((quiet_pk _).mono_weight wKid_le)]
      congr 1; funext m; congr 1; funext π
      split
      · simp only [sim_bind, run_bind, PMF.bind_bind, pure_def, sim_pure, run_pure, PMF.pure_bind,
          after, run_map, run_reg]
        erw [sim_ask]
        simp only [hon, run_bind, run_map, run_reg, PMF.bind_map, PMF.bind_bind, PMF.map_comp,
          Function.comp_def]
        exact PMF.bind_comm _ _ _
      · simp [after]
    · simp [after]
  · simp [after]

theorem run_keyGen (t : Z.Tab) (n : ℕ) (L : S.Logs) :
    ((retry S.keyAttempt n).sim hon t).run S.rom L =
      (retry S.keyAttempt n >>= after t).run S.rom L := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    simp only [retry_succ, sim_bind, run_bind, run_keyAttempt, PMF.bind_bind] at ih ⊢
    congr 1; funext ⟨o, L⟩
    cases o <;> simp [after, ih, PMF.bind_map, Function.comp_def]
    rfl

def OmuAdv.Bounded (A : Z.OmuAdv) (qH qE qV : ℕ) : Prop :=
  ∀ pk π, (A pk π).Cost wH qH ∧ (A pk π).Cost (Sum.elim OQ.wE fun _ => 0) qE ∧
    (A pk π).Cost (Sum.elim OQ.wV fun _ => 0) qV

theorem qb_own (x : Z.XQ) (t) {w : S.Q → ℕ} : (own x t).Cost w 0 := (Cost.coin _ _).map _
theorem qb_reg (pk π) (t : Z.Tab) {w : S.Q → ℕ} : (reg pk π t).Cost w 0 :=
  .bind' (qb_own _ _) (fun _ => (qb_own _ _).map _) (Nat.le_refl 0)
theorem qb_raiseX (x : Z.XQ) (t) : (raiseX x t).QBound 1 := by
  cases x with
  | kid0 d d' =>
    simp only [raiseX]; split
    exacts [(Cost.ask _).map _, (qb_own _ _).mono (by simp)]
  | _ => exact (qb_own _ _).mono (by simp)
theorem qb_raiseB (q : S.Q) (t : Z.Tab) : (raiseB q t).QBound 1 := by
  by_cases hq : ∀ pk π, q ≠ .inl (.kid pk π)
  · rw [raiseB_of hq]; exact (Cost.ask _).map _
  · push Not at hq; obtain ⟨pk, π, rfl⟩ := hq; exact (Cost.coin _ _).map _

theorem cost_typedOmu {A : Z.OmuAdv} {w : S.OQ → ℕ} {a n : ℕ} (hw : ∀ q, w (.hash q) = a) (pk π)
    (h : (A pk π).Cost (Sum.elim w fun _ => a) n) : (Z.typedOmu A pk π).Cost w n := by
  have via : ∀ {β} {c : S.M β}, c.QBound 1 → (c.subst viaO).Cost w a := fun hc =>
    (Cost.subst (w := fun _ => a * 1)
      (fun q => (Cost.ask (w := w) (.hash q)).mono (by simp [hw])) (hc.smul a)).mono (by simp)
  refine .bind' (n := 0) (Cost.subst (fun q => Cost.ask _) (qb_reg ..))
    (fun t => (Cost.sim (fun q t => ?_) h t).map _) (by simp)
  rcases q with q | x
  · cases q with
    | hash q => exact (via (qb_raiseB ..)).mono (by simp [hw])
    | _ => exact (Cost.ask _).map _
  · exact via (qb_raiseX ..)

theorem typedOmu_bounded {A : Z.OmuAdv} {qH qE qV : ℕ} (h : A.Bounded qH qE qV) :
    (Z.typedOmu A).Bounded qH qE qV := fun pk π =>
  ⟨cost_typedOmu (fun _ => rfl) pk π (h pk π).1, cost_typedOmu (fun _ => rfl) pk π (h pk π).2.1,
    cost_typedOmu (fun _ => rfl) pk π (h pk π).2.2⟩

abbrev C (Z : Seeding S) := Comp (S.Q ⊕ Z.Q) (SumR S.R Z.R)
def direct (q : Z.Q) : Z.C (Z.R q) := ask (Q := S.Q ⊕ Z.Q) (R := SumR S.R Z.R) (.inr q)

noncomputable def omuC (sk : S.ServerKey) : ∀ q : S.OQ ⊕ Z.XQ, (S.H.Tag → ℕ) →
    Z.C (SumR S.OR Z.XR q × (S.H.Tag → ℕ))
  | .inl (.hash q), n => (·, n) <$> direct (.inl q)
  | .inl q, n => liftL (S.omuOracle sk q n)
  | .inr x, n => (·, n) <$> direct (.inr x)

open Classical in
noncomputable def gameC (A : Z.OmuAdv) : Z.C Bool := do
  let some sk ← liftL S.keyGen | .pure false
  let (fg, n) ← (A sk.pk sk.π).sim (omuC sk) fun _ => 0
  if S.OneMore n fg then
    liftL (allC (fg.2.map fun io => (fun o => decide (o = some io.2)) <$> S.direct sk fg.1 io.1))
  else .pure false

theorem gameC_lower (A : Z.OmuAdv) : (gameC A).subst Z.lowerK = Z.midOmuGame A := by
  simp only [gameC, midOmuGame, subst_bind, subst_liftL]
  congr 1; funext o
  cases o with
  | none => rfl
  | some sk =>
    simp only [subst_bind, subst_sim]
    congr 1
    · congr 1; funext q n
      rcases q with q | x
      · cases q with
        | hash q => rfl
        | _ => exact subst_liftL _
      · rfl
    · funext o; split_ifs
      exacts [subst_liftL _, rfl]

theorem sim_viaO (sk : S.ServerKey) (c : S.M α) (n) :
    (c.subst viaO).sim (S.omuOracle sk) n = (·, n) <$> c := by
  rw [sim_subst]
  exact (Cost.zero c).sim_quiet (fun q s _ => sim_ask _ _ _) n

theorem play_eq (A : Z.OmuAdv) (sk : S.ServerKey) (t : Z.Tab) (n) :
    ((A sk.pk sk.π).sim (omuC sk) n).sim Z.both t = (fun o => ((o.1.1, o.2), o.1.2)) <$>
      ((A sk.pk sk.π).sim omuSim t).sim (S.omuOracle sk) n := by
  rw [sim_sim, sim_sim]
  erw [sim_map_state (τ := Z.Tab × (S.H.Tag → ℕ)) Prod.swap (h' := fun q s =>
    (fun o => (o.1.1, o.1.2, o.2)) <$> (omuSim q s.1).sim (S.omuOracle sk) s.2) _ _ (t, n)]
  · simp
  rintro q ⟨t, n⟩
  rcases q with q | x
  · cases q with
    | hash q => simp only [omuC, omuSim, sim_viaO, sim_map, direct]; erw [sim_ask]; simp [both, raise]
    | eval | check =>
      simp only [omuC, omuSim, sim_map, sim_liftL]
      erw [sim_ask, hon_quiet ((quiet_omuOracle sk (by simp) _).mono_weight wKid_le)]
      simp
  · simp only [omuC, omuSim, sim_viaO, sim_map, direct]; erw [sim_ask]; simp [both, raise]

theorem gameC_both (A : Z.OmuAdv) (L : S.Logs) :
    (((gameC A).sim Z.both ([], [])).run S.rom L).map (fun o => o.1.1) =
      ((S.keyGen >>= fun sk => sk.elim (.pure false) (S.omuPlay (Z.typedOmu A))).run S.rom L).map
        Prod.fst := by
  simp only [gameC, sim_bind, sim_liftL, Suite.keyGen, run_bind, run_keyGen, PMF.bind_bind, PMF.map_bind]
  congr 1; funext ⟨o, L⟩
  cases o with
  | none => simp [after, PMF.pure_map]
  | some sk =>
    simp only [after, Option.elim, omuPlay, typedOmu, sim_bind, sim_viaO, play_eq, run_bind,
      run_map, sim_map, PMF.bind_map, PMF.bind_bind, PMF.map_bind, Function.comp_def]
    congr 1; funext t; congr 1; funext o
    split_ifs
    · rw [sim_liftL, hon_quiet ((quiet_check ..).mono_weight wKid_le), run_map, PMF.map_comp]; rfl
    · simp [PMF.pure_map]

theorem cost_midOmuGame {A : Z.OmuAdv} {qH : ℕ} (h : ∀ pk π, (A pk π).Cost wH qH) :
    (Z.midOmuGame A).Cost Z.wK (qH + 3 * S.P.keyTries) := by
  refine .bind' (m := qH) (cost_lift (cost_retry cost_keyAttempt _)) (fun o => ?_) (by omega)
  cases o with
  | none => exact .pure _ _
  | some sk =>
    refine .bind' (m := 0) (Cost.sim (fun q n => ?_) (h _ _) _) (fun o => ?_) le_rfl
    · rcases q with q | x
      · cases q with
        | hash q => exact ((Cost.ask _).map _).mono (Nat.zero_le _)
        | _ => exact cost_lift_quiet (quiet_omuOracle sk (by simp) _)
      · exact ((Cost.ask _).map _).mono (by cases x <;> simp [wK, wX, wH])
    · dsimp only; split_ifs
      exacts [cost_lift_quiet (quiet_check ..), .pure _ _]

/-- **One-more unforgeability with the two-level key id.** -/
theorem midOmu_le {A : Z.OmuAdv} {qH qE qV : ℕ} (h : A.Bounded qH qE qV) :
    Pr ((Z.midOmuGame A).run Z.rom Z.noLogs) (fun o => o.1 = true) ≤
      S.omuAdv (Z.typedOmu A) + 2 * Z.kidErr (qH + 3 * S.P.keyTries) := by
  have c := both_close (gameC A) (gameC_lower A ▸ cost_midOmuGame fun pk π => (h pk π).1)
  rw [gameC_lower, gameC_both] at c
  simpa only [Pr_map, Suite.omuAdv, pure_def] using (c (· = true)).1

end Seeding
end Sylvanite
