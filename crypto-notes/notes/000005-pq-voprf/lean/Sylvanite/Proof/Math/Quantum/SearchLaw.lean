import Sylvanite.Proof.Math.Quantum.Search
import Sylvanite.Proof.Math.Quantum.Closure
/-! The search theorem for the law of a game: a quantum program, then a classical judge. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
open Privacy (Pr_mono Pr_or Pr_false)
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α γ : Type} {Good : Part R → Prop} {rel : Q → Prop} {s : ℕ} {m Dl : ℝ≥0∞}

/-- `p` holds every entry of `L`. -/
def Extends (L : Log Q R) (p : Part R) : Prop := ∀ q r, L.get q = some r → p q = some r

theorem extends_view (L : Log Q R) (db : Db R M) : Extends L (view L db) :=
  fun _ _ h => view_of_get h db

/-- `co` followed by the projection on good views. -/
noncomputable def cg (Good : Part R → Prop) (x : Op R M ⊕ AP R) (L : Log Q R) :
    KProg (Bas R M) (SumR OpR APR x × Log Q R) := coG (β := Unit) Good (.inl x) L

theorem cg_good (x : Op R M ⊕ AP R) (L) (ψ : Vec (Bas R M)) :
    Always (cg Good x L) (fun o => OnGood Good o.2) ψ :=
  coG_always (.of_forall _ (fun _ _ _ _ h => h) _)

/-- `search_amp` for games without measurements. -/
theorem search_amp_game {d : Op R M ⊕ AP R → ℝ≥0∞} (hD : Dep Good rel)
    (hd : ∀ x, Step (β := Unit) Good rel s (.inl x) (d x)) {c : Game R M α} {T t : ℕ}
    (hT : c.Cost (wq rel) T) (hc : c.CostE d Dl) (ht : t + T ≤ s)
    {f : α × Log Q R → Vec (Bas R M) → ℝ≥0∞} (hf : ∀ a, Eff (f a)) {L ψ} (hs : Supp rel t L ψ)
    (hg : OnGood Good L ψ) :
    rt (wp (c.sim co L) f ψ) ≤ rt (wp (c.sim (cg Good) L) f ψ) + Dl * rt (nsq ψ) :=
  hybrid_costE co_sub (fun x => coG_sub (.inl x)) (fun t L ψ => Supp rel t L ψ ∧ OnGood Good L ψ) s
    (fun t x L ψ _ h => ⟨coG_inv (β := Unit) (.inl x) h.1,
      step_dev hD (hd x) (fun b hb => (h.1 b hb).trans (by omega)) h.2⟩) hT hc hf ht ⟨hs, hg⟩

open Classical in
/-- Counts the calls that program an input in `rel`. -/
noncomputable def wp' (rel : Q → Prop) : Op R M ⊕ AP R → ℕ
  | .inr (.prog q _) => if rel q then 1 else 0
  | _ => 0

/-- The same with one bound `m` for all inputs. -/
theorem search_amp_co (hD : Dep Good rel) (hm : ∀ q, rel q → Cap Good rel s q m) {c : Game R M α}
    {T t : ℕ} (hT : c.Cost (wq rel) T) (hP : c.Cost (wp' rel) 0) (ht : t + T ≤ s)
    {f : α × Log Q R → Vec (Bas R M) → ℝ≥0∞} (hf : ∀ a, Eff (f a)) {L ψ} (hs : Supp rel t L ψ)
    (hg : OnGood Good L ψ) :
    rt (wp (c.sim co L) f ψ) ≤ rt (wp (c.sim (cg Good) L) f ψ) + T * rt (8 * m) * rt (nsq ψ) := by
  have all : ∀ q, Cap Good rel s q m := fun q => by
    by_cases h : rel q
    exacts [hm q h, (hD.cap h s).mono zero_le]
  have := search_amp_game hD (fun x => ?_) hT ((hT.costE (rt (8 * m))).add (hP.costE 1)) ht hf hs hg
  · simpa using this
  rcases x with (I | q) | (q | ⟨q, r⟩)
  · exact .inr trivial
  · exact .inr ⟨m, fun _ c _ => all c, by simp [wq, weight]⟩
  · by_cases h : rel q
    · refine .inr ⟨m, hm q h, ?_⟩
      simp only [wq, weight, h, if_true, Nat.cast_one, one_mul]
      exact le_add_right (rt_mono (by gcongr; norm_num))
    · exact .inr ⟨0, hD.cap h s, by simp⟩
  · by_cases h : rel q
    · exact .inl (le_add_left (by simp [wp', h]))
    · exact .inr h

theorem always_cread_ro (q : Q) (L : Log Q R) (ψ : Vec (Bas R M)) :
    Always (cread q L) (fun o _ => o ∈ (ro (unif R) q L).support) ψ :=
  always_cread (fun r h => by simp [ro_of_some _ h]) (fun _ r h => by simp [ro_of_none _ h])
    fun _ r h => by simp [ro_of_none _ h]

theorem cg_ask (q : Q) (L : Log Q R) (ψ : Vec (Bas R M)) :
    Always (cg Good (.inr (.ask q)) L)
      (fun o φ => o ∈ (ro (unif R) q L).support ∧ OnGood Good o.2 φ) ψ :=
  coG_always ((always_cread_ro q L ψ).mono fun _ _ h _ _ h' => ⟨h, h'⟩)

/-- A classical program meets only tables that the lazy oracle can produce. -/
theorem cg_reads (p : Comp Q R γ) {L} {ψ : Vec (Bas R M)} (hg : OnGood Good L ψ) :
    Always ((inGame (reads p)).sim (cg Good) L)
      (fun o φ => o ∈ (p.run (ro (unif R)) L).support ∧ OnGood Good o.2 φ) ψ := by
  induction p generalizing L ψ with
  | pure a => exact ⟨by simp, hg⟩
  | query q k ih =>
    refine (always_bind ..).2 ((cg_ask q L ψ).mono fun o φ ho => (ih o.1 ho.2).mono
      fun o' φ' h' => ⟨?_, h'.2⟩)
    rw [run_query, PMF.mem_support_bind_iff]; exact ⟨o, ho.1, h'.1⟩
  | sample p k ih =>
    refine fun b hb => (ih b hg).mono fun o' φ' h' => ⟨?_, h'.2⟩
    rw [run_sample, PMF.mem_support_bind_iff]; exact ⟨b, hb, h'.1⟩

open Classical in
theorem supp_start_of_le {L : Log Q R} {t : ℕ} (h : (L.filter fun e => rel e.1).length ≤ t) :
    Supp rel t L (start R M) := fun b hb => by
  have : b.2 = fun _ => none := by by_contra e; simp [start, e] at hb
  simpa [size, this] using h

theorem onGood_start {L : Log Q R} (h : Good L.get) : OnGood Good L (start R M) := fun b hb => by
  have : b.2 = fun _ => none := by by_contra e; simp [start, e] at hb
  convert h
  funext q; simp [view, this]

/-- From an amplitude bound to the probability that the judge `j` returns a value in `E`. -/
theorem judge_le {c : Game R M α} {j : α → Comp Q R γ} {E : γ → Prop} {L₀ : Log Q R}
    (I : α × Log Q R → Prop) (h0 : Good L₀.get)
    (hI : Always (c.sim (cg Good) L₀) (fun o _ => I o) (start R M))
    (hE : ∀ a L, I (a, L) → ∀ o ∈ ((j a).run (ro (unif R)) L).support, E o.1 →
      ∀ p, Extends o.2 p → ¬ Good p)
    (amp : ∀ f : γ × Log Q R → Vec (Bas R M) → ℝ≥0∞, (∀ a, Eff (f a)) →
      rt (wp ((c >>= fun a => inGame (reads (j a))).sim co L₀) f (start R M)) ≤
      rt (wp ((c >>= fun a => inGame (reads (j a))).sim (cg Good) L₀) f (start R M)) + Dl) :
    Pr (law (c >>= fun a => inGame (reads (j a))) L₀) E ≤ Dl ^ 2 := by
  classical
  rw [pr_eq_ex, law_eq_cval]
  have h := amp _ (Eff.out (g := fun o : γ × Log Q R => if E o.1 then 1 else 0)
    fun _ => by split_ifs <;> simp)
  rw [wp_zero_of_always (m := Comp.sim (cg Good) _ _), rt_zero, zero_add] at h
  · exact le_sq_of_rt_le h
  rw [sim_bind, always_bind]
  refine (hI.and (Always.sim (Inv := OnGood Good) (fun x L ψ _ => cg_good x L ψ) c
    (onGood_start h0))).mono fun o φ ho => (cg_reads (j o.1) ho.2).mono fun o' φ' h' => ?_
  by_cases e : E o'.1
  · rw [out, nsq_eq_zero.2 (funext fun b => not_not.1 fun hb =>
      hE o.1 o.2 ho.1 o' h'.1 e _ (extends_view _ _) (h'.2 b hb)), mul_zero]
  · simp [out, e]

theorem cost_reads {j : Comp Q R γ} {n : ℕ} {w : Op R M ⊕ AP R → ℕ}
    (h : j.Cost (fun q => w (.inr (.ask q))) n) : (inGame (reads j) : Game R M γ).Cost w n :=
  Cost.subst (w := fun x => w (.inr x)) (fun _ => Cost.ask _)
    (Cost.subst (fun q => Cost.ask (w := fun x => w (.inr x)) (AP.ask q)) h)

theorem out_den_eq_law (c : Prog R M Q R α) (L : Log Q R) :
    Sylvanite.out (unif R) (den ask c) L = law (toGame c) L :=
  pmf_ext_ex fun _ hg => (mean_out (den ask c) hg L).unique
    ((mean_law (toGame c) hg L).congr fun H => by rw [lawAt_toGame, eval_den])

theorem toGame_liftR (j : Comp Q R γ) :
    toGame (liftR j : Prog R M Q R γ) = inGame (reads j) := by
  induction j with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query _) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem cost_toGame {c : Prog R M Q R α} {n : ℕ} {w : Op R M ⊕ AP R → ℕ}
    (h : c.Cost (Sum.elim (fun o => w (.inl o)) fun q => w (.inr (.ask q))) n) :
    (toGame c).Cost w n :=
  Cost.subst (by rintro (o | q) <;> exact Cost.ask _) h

theorem toGame_le (c : Prog R M Q R α) (L₀ : Log Q R) (ψ : Vec (Bas R M)) :
    Always ((toGame c).sim (cg Good) L₀) (fun o _ => L₀.Le o.2) ψ := by
  rw [toGame, sim_subst]
  refine Always.sim (Inv := fun L _ => L₀.Le L) (fun x L ψ h => ?_) c (.refl _)
  rcases x with (I | q) | q
  · exact (always_bind ..).2 (coG_always (β := Unit) fun _ _ _ _ => h)
  · exact (always_bind ..).2 (coG_always (β := Unit) fun _ _ _ _ => h)
  · exact (always_bind ..).2 ((cg_ask q L ψ).mono fun o _ ho => h.trans (ro_le _ ho.1))

open Classical in
/-- A quantum program with `T` queries, then a classical judge with `n`: if the judge's verdict `E`
implies that the table is bad, it has probability at most `8 (T + n)² m`. -/
theorem search_prog (hD : Dep Good rel) {c : Prog R M Q R α} {j : α → Comp Q R γ} {E : γ → Prop}
    {T n t : ℕ} (hm : ∀ q, rel q → Cap Good rel (t + (T + n)) q m)
    (hT : c.Cost (weight 1 fun q => if rel q then 1 else 0) T)
    (hj : ∀ a, (j a).Cost (fun q => if rel q then 1 else 0) n)
    {L₀ : Log Q R} (hL : (L₀.filter fun e => rel e.1).length ≤ t) (h0 : Good L₀.get)
    (hE : ∀ a L, L₀.Le L → ∀ o ∈ ((j a).run (ro (unif R)) L).support, E o.1 →
      ∀ p, Extends o.2 p → ¬ Good p) :
    Pr (Sylvanite.out (unif R) (den ask (c >>= fun a => liftR (j a))) L₀) E
      ≤ 8 * ((T + n : ℕ) : ℝ≥0∞) ^ 2 * m := by
  have e : toGame (c >>= fun a => liftR (j a)) = toGame c >>= fun a => inGame (reads (j a)) := by
    rw [toGame, subst_bind]; exact congrArg _ (funext fun a => toGame_liftR _)
  rw [out_den_eq_law, e]
  refine (judge_le (fun o => L₀.Le o.2) h0 (toGame_le c L₀ _) hE
    (Dl := (T + n : ℕ) * rt (8 * m)) fun f hf => ?_).trans (le_of_eq ?_)
  · have h1 : (toGame c).Cost (wq rel) T :=
      cost_toGame (hT.mono_weight (by rintro ((_ | _) | _) <;> exact le_rfl))
    have h2 : (toGame c).Cost (wp' rel) 0 :=
      cost_toGame ((Cost.zero c).mono_weight (by rintro ((_ | _) | _) <;> exact le_rfl))
    simpa [nsq_start] using search_amp_co hD hm (h1.bind fun a => cost_reads (hj a))
      (h2.bind (m := 0) fun a => cost_reads (Cost.zero _)) le_rfl hf (supp_start_of_le hL)
      (onGood_start h0)
  · rw [mul_pow, rt_sq]; ring

open Classical in
/-- The same for a judge that tosses no coins. -/
theorem search_judge (hD : Dep Good rel) {c : Prog R M Q R α} {j : α → Comp Q R Bool} {T n : ℕ}
    (hm : ∀ q, rel q → Cap Good rel (T + n) q m) (hT : c.Cost (weight 1 fun _ => 1) T)
    (hdet : ∀ a, (j a).Det) (hj : ∀ a, (j a).QBound n) {L₀ : Log Q R}
    (hL : ∀ e ∈ L₀, ¬ rel e.1) (h0 : Good L₀.get)
    (hE : ∀ a L p, L₀.Le L → L.evalLog (j a) = some true → Extends L p → ¬ Good p) :
    Pr (Sylvanite.out (unif R) (den ask (c >>= fun a => liftR (j a))) L₀) (· = true)
      ≤ 8 * ((T + n : ℕ) : ℝ≥0∞) ^ 2 * m :=
  search_prog hD (t := 0) (by simpa using hm)
    (hT.mono_weight (by rintro ((_ | _) | _) <;> simp [weight]; split_ifs <;> simp))
    (fun a => (hj a).mono_weight fun _ => by split_ifs <;> simp)
    (by simpa [List.filter_eq_nil_iff] using hL) h0 fun a L h o ho e p hp =>
      hE a o.2 p (h.trans (run_ro_le _ _ _ o ho)) (e ▸ evalLog_of_run _ (hdet a) L o ho) hp

/-- Records the classical calls of a program with their answers. -/
def record : ∀ x : Op R M ⊕ Q, Log Q R → Prog R M Q R (SumR OpR R x × Log Q R)
  | .inl o, l => (·, l) <$> ask (Q := Op R M ⊕ Q) (R := SumR OpR R) (.inl o)
  | .inr q, l => (fun r => (r, ⟨q, r⟩ :: l)) <$> ask (Q := Op R M ⊕ Q) (R := SumR OpR R) (.inr q)

theorem record_sub (c : Prog R M Q R α) {l L : Log Q R} (h : ∀ e ∈ l, L.get e.1 = some e.2)
    (ψ : Vec (Bas R M)) : Always ((toGame (c.sim record l)).sim (cg Good) L)
      (fun o _ => ∀ e ∈ o.1.2, o.2.get e.1 = some e.2) ψ := by
  induction c generalizing l L ψ with
  | pure a => exact h
  | sample p k ih => exact fun b _ => ih b h ψ
  | query x k ih =>
    rcases x with (I | q) | q
    · exact (always_bind ..).2 (coG_always (β := Unit) fun _ _ _ _ => ih _ h _)
    · exact (always_bind ..).2 (coG_always (β := Unit) fun _ _ _ _ => ih _ h _)
    · refine (always_bind ..).2 ((cg_ask q L ψ).mono fun o φ ho => ih o.1 ?_ φ)
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      exacts [ro_get _ ho.1, ro_le _ ho.1 _ _ (h e he)]

open Classical in
/-- The recorded classical calls form a bad table with probability at most `8 T² m`. -/
theorem search_record (hD : Dep Good rel) {c : Prog R M Q R α} {T t : ℕ}
    (hm : ∀ q, rel q → Cap Good rel (t + T) q m)
    (hT : c.Cost (weight 1 fun q => if rel q then 1 else 0) T) {L₀ : Log Q R}
    (hL : (L₀.filter fun e => rel e.1).length ≤ t) (h0 : Good L₀.get) {E : α × Log Q R → Prop}
    (hE : ∀ o, E o → ∀ p : Part R, (∀ e ∈ o.2, p e.1 = some e.2) → ¬ Good p) :
    Pr (Sylvanite.out (unif R) (den ask (c.sim record [])) L₀) E ≤ 8 * (T : ℝ≥0∞) ^ 2 * m := by
  have hc : (c.sim record []).Cost (weight 1 fun q => if rel q then 1 else 0) T :=
    Cost.sim (by rintro (o | q) l <;> exact (Cost.ask _).map _) hT _
  have e : toGame (c.sim record []) =
      toGame (c.sim record []) >>= fun a => inGame (reads (.pure a)) := (bind_pure _).symm
  rw [out_den_eq_law, e]
  refine (judge_le (fun o => ∀ e ∈ o.1.2, o.2.get e.1 = some e.2) h0
    (record_sub c (by simp) _) (fun a L h o ho he p hp => ?_)
    (Dl := T * rt (8 * m)) fun f hf => ?_).trans (le_of_eq ?_)
  · obtain rfl : o = (a, L) := by simpa using ho
    exact hE a he p fun e h' => hp _ _ (h e h')
  · have h1 : (toGame (c.sim record [])).Cost (wq rel) T :=
      cost_toGame (hc.mono_weight (by rintro ((_ | _) | _) <;> exact le_rfl))
    have h2 : (toGame (c.sim record [])).Cost (wp' rel) 0 :=
      cost_toGame ((Cost.zero _).mono_weight (by rintro ((_ | _) | _) <;> exact le_rfl))
    rw [← e]
    simpa [nsq_start] using search_amp_co hD hm h1 h2 le_rfl hf (supp_start_of_le hL)
      (onGood_start h0)
  · rw [mul_pow, rt_sq]; ring

end Sylvanite.Quantum
