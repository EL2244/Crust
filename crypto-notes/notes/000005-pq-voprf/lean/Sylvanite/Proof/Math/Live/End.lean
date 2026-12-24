import Sylvanite.Proof.Math.Live.EndEq
import Sylvanite.Proof.Math.Live.EndBad
import Sylvanite.Proof.Math.Protocol.Bytes.Watch
/-! Liveness and correctness over one random oracle on strings. -/
open PMF ENNReal Function
namespace Sylvanite.Seeding
open Suite Bridge Privacy Seeds
open _root_.Sylvanite.Comp hiding pure bind
variable {S : Suite} {Z : Seeding S} {W : S.Codec} {α : Type} {Dcl : PMF Z.CCl} {Dpk : PMF Z.CPk}
  {ε εt ε₁ εT f a : ℝ≥0∞} {cp cv cpk cvk : ℕ}

theorem run_lift_quiet {c : S.M α} (h : c.Cost wKid 0) (s : Z.Logs) :
    (Z.lift c).run Z.rom s = (c.run S.rom s.1).map fun o => (o.1, o.2, s.2) := by
  induction c generalizing s with
  | pure a => simp [lift, PMF.pure_map]
  | sample p k ih =>
    simp only [lift, subst_sample, run_sample, PMF.map_bind] at ih ⊢
    exact congrArg _ (funext fun b => ih b (h.of_sample b) s)
  | query q k ih =>
    obtain ⟨h1, h2⟩ := h.of_query
    have hq : ∀ pk π, q ≠ .inl (.kid pk π) := by rintro pk π rfl; simp [wKid] at h1
    simp only [lift, subst_query, run_bind, base_of hq, run_ask, rom_b, run_query, PMF.map_bind,
      PMF.bind_map, Function.comp_def] at ih ⊢
    exact congrArg _ (funext fun o => ih o.1 (by simpa using h2 o.1) _)

/-- No table has more than `n` entries that matter. -/
def Small (n : ℕ) (s : Z.Logs) : Prop :=
  s.1.1.length ≤ n ∧ s.1.2.1.length ≤ n ∧ wt Z.seedOf s.2 ≤ n

theorem rom_h_length (q : Z.Q) (s : Z.Logs) :
    ∀ o ∈ (Z.rom q s).support, o.2.1.1.length ≤ s.1.1.length + 1 := by
  rcases q with (q | q) | q <;> simp only [rom, Suite.rom, sumH, mem_support_map_iff]
  · rintro _ ⟨_, ⟨o, ho, rfl⟩, rfl⟩
    rcases mem_support_ro _ ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp [e]
  · rintro _ ⟨_, ⟨o, ho, rfl⟩, rfl⟩; simp
  · rintro _ ⟨o, ho, rfl⟩; simp

theorem Small.run {c : Z.M α} {n m : ℕ} (hc : c.QBound m) {s : Z.Logs} (hs : Small n s) :
    ∀ o ∈ (c.run Z.rom s).support, Small (n + m) o.2 := fun o ho => by
  have h1 := hc.run_measure (fun s : Z.Logs => s.1.1.length) rom_h_length s o ho
  have h2 := hc.run_measure (h := Z.rom) (fun s : Z.Logs => s.1.2.1.length) (fun q s => by
    rcases q with (q | q | q) | q <;> simp only [rom, Suite.rom, sumH, mem_support_map_iff]
    · rintro _ ⟨_, ⟨o, ho, rfl⟩, rfl⟩; simp
    · rintro _ ⟨_, ⟨_, ⟨o, ho, rfl⟩, rfl⟩, rfl⟩
      rcases mem_support_ro _ ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp [e]
    · rintro _ ⟨_, ⟨_, ⟨o, ho, rfl⟩, rfl⟩, rfl⟩; simp
    · rintro _ ⟨o, ho, rfl⟩; simp) s o ho
  have h3 := wt_run S.rom Z.seedOf (hc.mono_weight fun q => by
    rcases q with q | q <;> simp only [wS]
    exacts [Nat.zero_le _, by split <;> omega]) s o ho
  obtain ⟨a, b, c⟩ := hs
  exact ⟨by omega, by omega, by omega⟩

/-- The chance, for each hash call, of a value that stops the honest parties. -/
noncomputable abbrev stuckRate (εt ε₁ εT : ℝ≥0∞) (T : ℕ) : ℝ≥0∞ := εt + 3 * ε₁ + T * εT

theorem pr_stuck {k} (ht : S.TagFails εt) (hs : S.H.Spread ε₁ εT) {c : Z.M α} {n m T : ℕ}
    (hn : c.Cost (Sum.elim wPt fun _ => 0) n) (hc : c.QBound m) {s : Z.Logs} (hT : s.1.1.length + m ≤ T) (hb : ¬ Stuck k s.1.1) :
    Pr (c.run Z.rom s) (fun o => Stuck k o.2.1.1) ≤ n * stuckRate εt ε₁ εT T := by
  refine run_hazard (fun m (s : Z.Logs) => s.1.1.length + m ≤ T) (fun s => Stuck k s.1.1)
    (fun q m s h _ o ho => .inr (by have := rom_h_length q s o ho; omega)) ?_ hn hc s hT hb
  intro q m s h hb
  rcases q with (q | q) | q <;> simp only [rom, Suite.rom, sumH, Pr_map]
  · exact stuck_step ht hs (by omega) hb q
  all_goals exact (pr_eq_zero fun _ _ => hb).le.trans zero_le

/-- The loss for deriving Blind's coins from a seed. -/
noncomputable def seedErr (Z : Seeding S) (ε : ℝ≥0∞) (T : ℕ) : ℝ≥0∞ :=
  ((S.P.blindTries + 2) * (T + 2 * S.P.blindTries) : ℕ) / Fintype.card Z.Sd + S.P.blindTries * ε

theorem qb_blindN (hc : S.cl.Costs cp cv) (ck tag xs) :
    (S.blindN ck tag xs).QBound (1 + S.P.nMain + S.P.blindTries * cp) := by
  refine .bind' (m := S.P.nMain + S.P.blindTries * cp) (Cost.ask _) (fun r => ?_) (by omega)
  split
  swap; · exact .pure _ _
  refine .bind (BW.qb_forFin fun i => (Cost.ask (w := fun _ => 1) _).map _) fun r => ?_
  split_ifs
  · exact .pure _ _
  exact Cost.subst (fun q => Cost.ask (w := fun _ => 1) _)
    (retryN_qbound (blindAttempt_qbound hc ..) _)

theorem pt_lift {c : S.M α} {n} (h : c.Cost wPt n) :
    (Z.lift c).Cost (Sum.elim wPt fun _ => 0) n := by
  refine Cost.subst (fun q => ?_) h
  rcases q with (_ | _ | _ | _ | _ | _) | q
  case inl.kid => exact .bind0 (Cost.ask _) fun _ => .bind0 (Cost.ask _) fun _ => Cost.ask _
  all_goals exact Cost.ask _

theorem pt_blindN (ck tag xs) : (S.blindN ck tag xs).Cost wPt (1 + S.P.nMain) := by
  refine .bind (Cost.ask _) fun r => ?_
  split
  swap; · exact .pure _ _
  refine .bind' (m := 0) (cost_forFin (m := 1) fun i => (Cost.ask (w := wPt) _).map _)
    (fun r => ?_) (by omega)
  split_ifs
  · exact .pure _ _
  exact Cost.subst (fun q => Cost.ask (w := wPt) (.inr (.inl q))) (Cost.zero _)

/-- The adversary's choice, then Blind, then a verdict `K` that is `false` after a successful Blind
only on a stuck table. -/
theorem pr_choice (hZ : Z.Faithful Dcl Dpk ε) (hc : S.cl.Costs cp cv) {T₀ : ℕ}
    (hf : S.BlindFails T₀ f) (ht : S.TagFails εt) (hs : S.H.Spread ε₁ εT) {k} {X : Type}
    {c : Z.M (Option X)} (ck : X → S.ClientKey) (tag : X → S.H.Tag) (xs : X → S.Inputs)
    {K : X → ℕ × Option (S.Request × S.ClientState) → S.M Bool} {q m p n T : ℕ}
    (hq : c.QBound q) (hm : ∀ x r, (K x r).QBound m) (hp : ∀ x r, (K x r).Cost wPt p)
    (h0 : ∀ x r, (K x r).Cost wKey 0)
    (hK : ∀ x r L, r.2.isSome → ∀ o ∈ ((K x r).run S.rom L).support, o.1 = false → Stuck k o.2.1)
    {s : Z.Logs} (hn : Small n s) (hb : ¬ Stuck k s.1.1)
    (hT : n + (q + 3 * (1 + S.P.nMain + S.P.blindTries * cp + m)) ≤ T) (hT₀ : T ≤ T₀) :
    Pr ((c >>= fun o => o.elim (pure true) fun x => coin (uniformOfFintype Z.Sd) >>=
        Z.blindN (ck x) (tag x) (xs x) >>= fun r => Z.lift (K x r)).run Z.rom s) (·.1 = false)
      ≤ f ^ S.P.blindTries + (q + (1 + S.P.nMain + p) : ℕ) * stuckRate εt ε₁ εT T
        + Z.seedErr ε T := by
  let g : Option X → Z.M Bool := fun o => o.elim (pure true) fun x =>
    Z.lift (S.blindN (ck x) (tag x) (xs x) >>= K x)
  have h1 : Pr ((c >>= g).run Z.rom s) (·.1 = false)
      ≤ f ^ S.P.blindTries + (q + (1 + S.P.nMain + p) : ℕ) * stuckRate εt ε₁ εT T := by
    refine (Pr_mono _ (F := fun o : Bool × Z.Logs => (o.1 = false ∧ ¬ Stuck k o.2.1.1) ∨ Stuck k o.2.1.1)
      fun o _ h => (em _).elim .inr fun n => .inl ⟨h, n⟩).trans ((Pr_or ..).trans (add_le_add ?_ ?_))
    · rw [run_bind, pr_bind_ex]
      refine ex_le_of_le _ fun o ho => ?_
      obtain ⟨_ | x, s'⟩ := o
      · exact (pr_eq_zero (by simp [g])).le.trans zero_le
      have := (hn.run hq _ ho).2.1
      simp only [g, Option.elim_some]
      rw [run_lift_quiet (((quiet_blindN ..).bind0 (h0 x)).mono_weight wKid_le), Pr_map]
      exact pr_blindN hc hf _ _ _ (hK x) _ (by dsimp only at this ⊢; omega)
    · refine pr_stuck ht hs (m := q + 3 * (1 + S.P.nMain + S.P.blindTries * cp + m))
        ((hq.mono_weight ?_).bind fun o => ?_) (hq.bind fun o => ?_) (by have := hn.1; omega) hb
      · rintro (((_ | _ | _ | _ | _ | _) | _) | _) <;> simp [wPt]
      · rcases o with _ | x
        exacts [.pure _ _, pt_lift ((pt_blindN ..).bind (hp x))]
      · rcases o with _ | x
        exacts [.pure _ _, BW.qb_lift ((qb_blindN hc ..).bind (hm x))]
  refine le_trans ?_ (add_le_add h1 le_rfl)
  rw [run_bind, run_bind, pr_bind_ex, pr_bind_ex]
  refine ex_le_add _ fun o ho => ?_
  obtain ⟨_ | x, s'⟩ := o
  · exact le_self_add
  have := (blindN_CC hZ T 0 (ck x) (tag x) (xs x) Bool (fun r => Z.lift (K x r))
    (fun _ => cost_lift_seed _) s' ((hn.run hq _ ho).2.2.trans (by omega)) (· = false)).1
  simp only [Pr_map, add_zero] at this
  simp only [g, Option.elim_some, lift, subst_bind]
  exact this

theorem cost_keyGen_pt (seed) : (Z.keyGen seed).Cost (Sum.elim wPt fun _ => 0) 0 := by
  have one : ∀ t, (Z.keyAttempt t).Cost wPt 0 := fun t => by
    refine .bind0 (quiet_hash _ rfl) fun r => ?_
    dsimp only
    split
    · split_ifs
      · split
        · refine .bind0 (Cost.subst (fun q => Cost.ask (w := wPt) (.inr (.inr q))) (Cost.zero _))
            fun π => ?_
          split
          exacts [.bind0 (quiet_hash _ rfl) fun _ => .pure _ _, .pure _ _]
        · exact .pure _ _
      · exact .pure _ _
    · exact .pure _ _
  refine .bind0 (.bind0 (cost_forFin (m := 0) fun _ => Cost.ask _) fun _ =>
    cost_forFin (m := 0) fun _ => Cost.ask _) fun ts => pt_lift ?_
  induction List.finRange S.P.keyTries with
  | nil => exact .pure _ _
  | cons t l ih => exact .bind0 ((one _).map _) fun o => by cases o; exacts [ih, .pure _ _]

theorem not_stuck_keyGen (k seed) :
    ∀ o ∈ ((Z.keyGen seed).run Z.rom Z.noLogs).support, ¬ Stuck k o.2.1.1 := fun o ho => by
  have h := (cost_keyGen_pt seed).run_measure (h := Z.rom)
    (fun s : Z.Logs => (s.1.1.map fun e => wPt (.inl e.1)).sum) (fun q s => by
      rcases q with (q | q) | q <;> simp only [rom, Suite.rom, sumH, mem_support_map_iff]
      · rintro _ ⟨_, ⟨o, ho, rfl⟩, rfl⟩
        rcases mem_support_ro _ ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp [e, add_comm]
      · rintro _ ⟨_, ⟨o, ho, rfl⟩, rfl⟩; simp
      · rintro _ ⟨o, ho, rfl⟩; simp) _ o ho
  have z : ∀ e ∈ o.2.1.1, wPt (.inl e.1) = 0 := fun e he => by
    have := List.single_le_sum (l := o.2.1.1.map fun e => wPt (.inl e.1)) (by simp) _
      (List.mem_map_of_mem he)
    simp only [List.map_nil, List.sum_nil] at h; omega
  rintro (⟨_, _, _, a, -⟩ | ⟨_, _, _, _, a, -⟩) <;> cases z _ (Log.mem_of_get a)

theorem pr_keyGen_none (hZ : Z.Faithful Dcl Dpk ε) (hk : S.pk.Costs cpk cvk) {T₀ : ℕ}
    (ha : S.KeyRate T₀ a) (h₀ : S.P.keyTries * (cpk + 1) ≤ T₀) :
    Pr ((coin (uniformOfFintype Z.Sd) >>= Z.keyGen).run Z.rom Z.noLogs) (·.1 = none)
      ≤ (1 - a) ^ S.P.keyTries + Z.keyErr ε 0 := by
  have h1 := (keyGen_CC hZ 0 _ pure (fun _ => .pure _ _) Z.noLogs le_rfl (· = none)).1
  have h2 := (both_close (liftL S.keyGen) (T := 0 + 3 * S.P.keyTries) (subst_liftL (Z := Z) _ ▸
    (cost_lift (cost_retry cost_keyAttempt _)).mono (by omega)) (· = none)).1
  rw [subst_liftL, sim_liftL, Suite.keyGen, run_keyGen, Pr_map, Pr_map, run_bind, pr_bind_ex] at h2
  have h3 := Suite.pr_keyGen_none hk ha h₀
  have h4 : (Ex ((retry S.keyAttempt S.P.keyTries).run S.rom S.noLogs) fun o =>
      Pr ((after (Z := Z) ([], []) o.1).run S.rom o.2) fun o => o.1.1 = none)
      ≤ (1 - a) ^ S.P.keyTries := by
    classical
    refine le_trans (ex_mono _ fun o _ => ?_) ((ex_ite_eq_pr _ _).trans_le h3)
    obtain ⟨_ | sk, L⟩ := o
    · simpa using Pr_le_one _ _
    · refine (pr_eq_zero fun p hp => ?_).le.trans zero_le
      simp only [after, run_map, mem_support_map_iff] at hp
      obtain ⟨_, -, rfl⟩ := hp; simp
  erw [_root_.bind_pure, _root_.bind_pure] at h1
  simp only [Pr_map, ← _root_.map_bind, run_map, Option.map_eq_none_iff] at h1
  rw [keyErr, ← add_assoc]
  exact h1.trans (add_le_add (h2.trans (add_le_add h4 le_rfl)) le_rfl)

theorem qb_directAll (sk : S.ServerKey) (t xs) : (directAll sk t xs).QBound (S.P.nMain * 3) := by
  refine (cost_forFin fun i => .bind' (m := 2) (Cost.ask _) (fun r => ?_) le_rfl).map _
  dsimp only
  split
  · refine .bind' (m := 1) (Cost.ask _) (fun r => ?_) le_rfl
    split_ifs
    exacts [.pure _ _, (Cost.ask (w := fun _ => 1) _).map _]
  · exact .pure _ _

theorem pt_directAll (sk : S.ServerKey) (t xs) : (directAll sk t xs).Cost wPt (S.P.nMain * 2) := by
  refine (cost_forFin fun i => .bind' (m := 1) (Cost.ask _) (fun r => ?_) le_rfl).map _
  dsimp only
  split
  · refine .bind' (m := 0) (Cost.ask _) (fun r => ?_) le_rfl
    split_ifs
    exacts [.pure _ _, (Cost.ask (w := wPt) _).map _]
  · exact .pure _ _

/-- Hash calls of the honest parties that the bounds count: KeyGen, Blind and Evaluate. -/
def honestCost (S : Suite) (cp cpk : ℕ) : ℕ :=
  S.P.keyTries * (3 * cpk + 8) + 3 * (1 + S.P.nMain + S.P.blindTries * cp + S.P.nMain * 3)

theorem pr_upTo (hZ : Z.Faithful Dcl Dpk ε) (hc : S.cl.Costs cp cv) (hk : S.pk.Costs cpk cvk)
    {T₀ T₁ : ℕ} (ha : S.KeyRate T₀ a) (h₀ : S.P.keyTries * (cpk + 1) ≤ T₀) (hf : S.BlindFails T₁ f)
    (ht : S.TagFails εt) (hs : S.H.Spread ε₁ εT) {A : Z.Sd → S.ServerKey → Z.M (Bytes × List Bytes)}
    {q T : ℕ} (hq : ∀ s sk, (A s sk).QBound q) (hT : q + honestCost S cp cpk ≤ T) (hT₁ : T ≤ T₁) :
    Pr ((upTo W A >>= Sum.elim pure fun a => Z.blindOnly a.1 a.2.1 a.2.2).run Z.rom Z.noLogs)
      (·.1 = false) ≤ (1 - a) ^ S.P.keyTries + Z.keyErr ε 0
        + (f ^ S.P.blindTries + (q + (1 + S.P.nMain + S.P.nMain * 2) : ℕ) * stuckRate εt ε₁ εT T
          + Z.seedErr ε T) := by
  classical
  refine le_trans ?_ (add_le_add (pr_keyGen_none hZ hk ha h₀) le_rfl)
  simp only [upTo, bind_assoc, coin_bind, sample_bind, run_sample, pr_bind_ex]
  refine ex_le_add _ fun seed _ => ?_
  rw [run_bind, pr_bind_ex, pr_eq_ex]
  refine ex_le_add _ fun o ho => ?_
  have hn := Small.run (BW.qb_keyGen hZ hk seed) (n := 0) ⟨le_rfl, le_rfl, le_rfl⟩ o ho
  have hb := fun k => not_stuck_keyGen k seed o ho
  obtain ⟨_ | ⟨i, sk⟩, s⟩ := o
  · exact le_add_right (by simp)
  refine le_add_left (le_trans (le_of_eq ?_) (pr_choice hZ hc hf ht hs (k := sk.coins.k)
    (c := (fun c => if h : Admissible W c.1 c.2 then some (h.1.choose, h.2.choose) else none) <$>
      A seed sk) (fun _ => ⟨sk.kid, sk.full⟩) Prod.fst Prod.snd
    (K := fun x => verdict sk x.1 x.2) ((hq seed sk).map _)
    (fun _ _ => (qb_directAll ..).map _) (fun _ _ => (pt_directAll ..).map _)
    (fun _ _ => ((cost_forFin (m := 0) fun _ => quiet_prf ..).map _).map _)
    (fun x r L hr o ho e => ?_) hn (hb _) (by rw [honestCost] at hT; omega) hT₁))
  · simp only [bind_assoc, bind_map_left]
    congr 3; funext c
    split_ifs <;> rfl
  · rw [verdict, run_map, mem_support_map_iff] at ho
    obtain ⟨v, hv, rfl⟩ := ho
    exact stuck_of_directAll hv (by simpa [hr] using e)

variable {Bq A : Type} [Fintype A] [Nonempty A] [DecidableEq Bq] (β : Bridge Bq A Z.Q Z.R)

/-- A program over strings as a program over typed queries. -/
noncomputable def raiseAll (c : Comp Bq (RB Bq A) α) : Z.M α :=
  Prod.fst <$> (liftL c).sim β.raise ([], [])

omit [Fintype A] [DecidableEq Bq] in
theorem liftL_lower (c : Comp Bq (RB Bq A) α) : (liftL c).subst β.lower = c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg _ (funext ih)
  | sample p k ih => exact congrArg _ (funext ih)

theorem qb_raiseAll {c : Comp Bq (RB Bq A) α} {q} (h : c.QBound q) : (raiseAll β c).QBound q :=
  (β.raise_qbound (Cost.liftL h) _).map _

theorem qb_wValidate (hk : S.pk.Costs cpk cvk) (b) : (Z.wValidate W b).QBound (3 * (cvk + 2)) := by
  unfold wValidate
  split
  swap; · exact .pure _ _
  refine BW.qb_lift (.bind' (m := cvk + 1) (Cost.ask _) (fun r => ?_) (by omega))
  split
  · refine .bind (Cost.subst (fun q => Cost.ask (w := fun _ => 1) _) (hk.verify ..)) fun b => ?_
    split_ifs
    exacts [.bind' (Cost.ask _) (fun _ => .pure _ 0) (Nat.le_refl 1), .pure _ _]
  · exact .pure _ _

theorem failure_eq (c : Comp (Bq ⊕ Z.Q) (SumR (RB Bq A) Z.R) Bool) :
    failProb (c.subst β.lower) =
      Pr (out (unif Z.R) (Prod.fst <$> c.sim β.raise ([], [])) []) (· = false) := by
  rw [failProb, ← Pr_map _ Prod.fst (· = false), β.law c, out, run_map, PMF.map_comp]; rfl

/-- **Liveness and correctness of an honest run.** -/
theorem honest_le (hW : W.Inj) (hZ : Z.Faithful Dcl Dpk ε) (hY : Z.Yields) (hP : Z.YieldsPk)
    (hN : S.P.NoWrap) {wMax βMax : ℕ} (hB : S.Bounded wMax βMax)
    (hcl : S.cl.Complete fun _ _ _ => True) (hpk : S.pk.Complete S.HonPk)
    (hc : S.cl.Costs cp cv) (hk : S.pk.Costs cpk cvk)
    {T₀ T₁ : ℕ} (ha : S.KeyRate T₀ a) (h₀ : S.P.keyTries * (cpk + 1) ≤ T₀) (hf : S.BlindFails T₁ f)
    (ht : S.TagFails εt) (hs : S.H.Spread ε₁ εT)
    {Adv : Z.Sd → S.ServerKey → Comp Bq (RB Bq A) (Bytes × List Bytes)}
    {q T : ℕ} (hq : ∀ s sk, (Adv s sk).QBound q) (hT : q + honestCost S cp cpk ≤ T) (hT₁ : T ≤ T₁) :
    failProb (wireHonestGame W β Adv) ≤ (1 - a) ^ S.P.keyTries + Z.keyErr ε 0
        + (f ^ S.P.blindTries + (q + (1 + S.P.nMain + S.P.nMain * 2) : ℕ) * stuckRate εt ε₁ εT T
          + Z.seedErr ε T) := by
  classical
  let c : Comp (Bq ⊕ Z.Q) (SumR (RB Bq A) Z.R) Bool := do
    let seed ← Comp.coin (PMF.uniformOfFintype Z.Sd)
    let some (_, sk) ← liftR (Z.keyGen seed) | Pure.pure false
    let (info, inputs) ← liftL (Adv seed sk)
    if Admissible W info inputs then liftR (Z.wRun W sk info inputs) else Pure.pure true
  have h1 : c.subst β.lower = wireHonestGame W β Adv := by
    simp only [c, wireHonestGame, subst_bind, subst_coin, liftR_lower]
    congr 1; funext seed; congr 1; funext o
    rcases o with _ | ⟨a, sk⟩
    · rfl
    · simp only [subst_bind, liftL_lower]
      congr 1; funext o
      split_ifs
      · exact liftR_lower ..
      · rfl
  have h2 : Prod.fst <$> c.sim β.raise ([], []) = upTo W (fun s sk => raiseAll β (Adv s sk)) >>=
      Sum.elim pure fun a => Z.wRun W a.1 (W.tag a.2.1) (W.inputs a.2.2) := by
    simp only [c, upTo, sim_bind, sim_coin, liftR_raise, _root_.map_bind, bind_map_left, bind_assoc]
    congr 1; funext seed; congr 1; funext o
    rcases o with _ | ⟨a, sk⟩
    · rfl
    · simp only [sim_bind, raiseAll, _root_.map_bind, bind_map_left, bind_assoc]
      congr 1; funext o
      split_ifs with h
      · simp [liftR_raise, h.1.choose_spec, h.2.choose_spec]
      · rfl
  rw [← h1, failure_eq, h2, (honest_eq hW hY hP hN hB hcl hpk _).out, out, run_rom, Pr_map]
  exact pr_upTo hZ hc hk ha h₀ hf ht hs (fun _ _ => qb_raiseAll β (hq ..)) hT hT₁

/-- **Blind returns under every key.** `Adv` may also run honest parties, on typed queries. -/
theorem blind_le (hW : W.Inj) (hZ : Z.Faithful Dcl Dpk ε) (hc : S.cl.Costs cp cv) {T₁ : ℕ}
    (hf : S.BlindFails T₁ f) (ht : S.TagFails εt) (hs : S.H.Spread ε₁ εT)
    {Adv : Comp (Bq ⊕ Z.Q) (SumR (RB Bq A) Z.R) (S.ClientKey × Bytes × List Bytes)} {q T : ℕ}
    (hq : Adv.QBound q)
    (hT : q + 3 * (1 + S.P.nMain + S.P.blindTries * cp) ≤ T) (hT₁ : T ≤ T₁) :
    failProb (wireBlindGame W β (Adv.subst β.lower))
      ≤ f ^ S.P.blindTries + (q + (1 + S.P.nMain + 0) : ℕ) * stuckRate εt ε₁ εT T
        + Z.seedErr ε T := by
  classical
  let c : Comp (Bq ⊕ Z.Q) (SumR (RB Bq A) Z.R) Bool := do
    let (ck, info, inputs) ← Adv
    if Admissible W info inputs then
      let rnd ← Comp.coin (PMF.uniformOfFintype Z.Sd)
      liftR ((·.2.isSome) <$> Z.wBlind W ck info inputs rnd)
    else Pure.pure true
  have h1 : c.subst β.lower = wireBlindGame W β (Adv.subst β.lower) := by
    simp only [c, wireBlindGame, subst_bind]
    congr 1; funext o
    split_ifs
    · simp only [subst_bind, subst_coin, liftR_lower]
    · rfl
  rw [← h1, failure_eq, out, run_rom, Pr_map]
  refine le_trans (le_of_eq ?_) (pr_choice hZ hc hf ht hs (k := 0)
    (c := (fun c => if h : Admissible W c.2.1 c.2.2 then some (c.1, h.1.choose, h.2.choose)
      else none) <$> Prod.fst <$> Adv.sim β.raise ([], [])) Prod.fst (·.2.1) (·.2.2)
    (K := fun _ r => pure r.2.isSome) (m := 0) (n := 0) (((β.raise_qbound hq _).map _).map _)
    (fun _ _ => .pure _ _) (fun _ _ => .pure _ _) (fun _ _ => .pure _ _) (fun x r L hr o ho e => ?_)
    (s := Z.noLogs) ⟨le_rfl, le_rfl, le_rfl⟩ (by simp [Stuck]) (by omega) hT₁)
  · simp only [c, sim_bind, _root_.map_bind, bind_map_left, Functor.map_map]
    congr 3; funext ⟨⟨ck, info, inputs⟩, t⟩
    dsimp only
    split_ifs with h
    · have e1 : partialInv W.tag info = some h.1.choose := by
        conv_lhs => rw [← h.1.choose_spec]
        exact partialInv_left hW.tag _
      have e2 : partialInv W.inputs inputs = some h.2.choose := by
        conv_lhs => rw [← h.2.choose_spec]
        exact partialInv_left hW.inputs _
      simp only [sim_bind, sim_coin, liftR_raise, wBlind, e1, e2, _root_.map_bind, bind_map_left,
        Functor.map_map, Option.elim_some, bind_assoc, Option.isSome_map]
      rfl
    · rfl
  · obtain rfl : o = (r.2.isSome, L) := by simpa using ho
    simp [hr] at e

end Sylvanite.Seeding
