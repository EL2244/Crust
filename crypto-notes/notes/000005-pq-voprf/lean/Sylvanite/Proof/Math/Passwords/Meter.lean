import Sylvanite.Spec.Passwords.Allowance
import Sylvanite.Proof.Math.Passwords.BridgeCostBase
import Sylvanite.Proof.Math.Passwords.Quota
import Sylvanite.Proof.Math.Final.Average
/-! Every evaluation that a server makes is charged to the quota of its name. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Sylvanite.Comp
variable {K St SK α β : Type} (f : Bytes → Block)

abbrev Asks := List (Bytes × Bytes × Bytes)

/-- Hash calls are answered by `f`, and random strings have the length asked. -/
def Call.by : ∀ q : Call K St SK, q.Ans → Prop
  | .block s, r => r = f s
  | .rand n, r => r.length = n
  | _, _ => True

/-- On every path under `f` the result satisfies `P`. -/
abbrev Under (P : α → Prop) (c : Hon K St SK α) : Prop := SP (fun _ => 0) (Call.by f) P c 0

theorem Under.any (c : Hon K St SK α) : Under f (fun _ => True) c := .of_cost (Cost.zero c)

/-- The same for a server's program, with its log of evaluations. -/
def Logs' (c : Party K St (Key SK) α) (l : Asks) (P : Except Err α → Asks → Prop) : Prop :=
  Under f (fun o => P o.1 o.2) (c.run.sim logged l)

/-- No evaluation, and a result in `φ`. -/
def Quiet (c : Party K St (Key SK) α) (φ : α → Prop) : Prop :=
  ∀ l, Logs' f c l fun r l' => l' = l ∧ ∀ a, r = .ok a → φ a

variable {f}
namespace Logs'
variable {l : Asks} {P : Except Err β → Asks → Prop}
theorem bind {c : Party K St (Key SK) α} {k : α → Party K St (Key SK) β} {T} (h : Logs' f c l T)
    (he : ∀ e l', T (.error e) l' → P (.error e) l') (hk : ∀ a l', T (.ok a) l' → Logs' f (k a) l' P) :
    Logs' f (c >>= k) l P := by
  unfold Logs'
  rw [ExceptT.run_bind, sim_bind]
  refine SP.bind h fun o t => ?_
  rcases o with ⟨e | a, l'⟩
  exacts [he _ _ t, hk _ _ t]
theorem quiet {c : Party K St (Key SK) α} {k : α → Party K St (Key SK) β} {φ} (h : Quiet f c φ)
    (he : ∀ e, P (.error e) l) (hk : ∀ a, φ a → Logs' f (k a) l P) : Logs' f (c >>= k) l P :=
  bind (h l) (fun e _ t => t.1 ▸ he e) fun a _ t => t.1 ▸ hk a (t.2 a rfl)
theorem mono {c : Party K St (Key SK) β} {T} (h : Logs' f c l T) (hT : ∀ r l', T r l' → P r l') : Logs' f c l P :=
  SP.mono h fun _ => hT _ _
end Logs'

namespace Quiet
theorem pure' {a : α} {φ : α → Prop} (h : φ a) : Quiet f (pure a : Party K St (Key SK) α) φ :=
  fun _ => ⟨rfl, fun _ e => by cases e; exact h⟩
theorem throw' (e) {φ : α → Prop} : Quiet f (throw e : Party K St (Key SK) α) φ := fun _ => ⟨rfl, nofun⟩
theorem bind {c : Party K St (Key SK) α} {k : α → Party K St (Key SK) β} {φ ψ} (h : Quiet f c φ)
    (hk : ∀ a, φ a → Quiet f (k a) ψ) : Quiet f (c >>= k) ψ :=
  fun l => .quiet h (fun _ => ⟨rfl, nofun⟩) fun a e => hk a e l
theorem need (e) (o : Option α) : Quiet f (need e o : Party K St (Key SK) α) (o = some ·) := by
  cases o; exacts [throw' e, pure' rfl]
theorem check (e p) : Quiet f (check e p : Party K St (Key SK) _) fun _ => p = true := by
  cases p; exacts [throw' e, pure' rfl]
theorem lift (x : Except Err α) : Quiet f (lift x : Party K St (Key SK) α) (x = .ok ·) := fun _ => ⟨rfl, fun _ e => e⟩
theorem hash (n s fs) : Quiet f (hash n s fs : Party K St (Key SK) _) (· = first n (f (frame s fs))) :=
  fun _ => ⟨le_rfl, fun _ e => ⟨rfl, fun _ r => by cases r; rw [e]⟩⟩
theorem mapM {ι} {g : ι → Party K St (Key SK) α} (l : List ι) (h : ∀ i, Quiet f (g i) fun _ => True) :
    Quiet f (l.mapM g) (·.length = l.length) := by
  induction l with
  | nil => exact pure' rfl
  | cons i l ih => rw [List.mapM_cons]; exact (h i).bind fun _ _ => ih.bind fun _ e => pure' (by simp [e])
end Quiet

/-- The bucket of a name. -/
abbrev bucket (f : Bytes → Block) (name : Bytes) : Bytes := first 16 (f (frame "quota" [name]))

theorem spend_run (r name now full n c q) (l : Asks) : Logs' f (spend r name now full n c q : Party K St (Key SK) _) l
    fun o l' => l' = l ∧ o = (charge r (q (bucket f name)) n now).bind fun new =>
      if full then .error (.limited 60) else .ok (if c then Function.update q (bucket f name) new else q) := by
  unfold spend
  refine Logs'.bind (T := fun o l' => l' = l ∧ o = .ok (bucket f name))
    ⟨le_rfl, fun _ e => ⟨rfl, by rw [show _ = _ from e]⟩⟩ (by simp) fun a _ ⟨e, e'⟩ => ?_
  cases e; cases e'
  generalize charge r (q (bucket f name)) n now = x
  cases x
  · exact ⟨rfl, rfl⟩
  · cases full <;> exact ⟨rfl, rfl⟩

theorem Rate.charge_mono {r : Rate} {old n m now : ℕ} (h : (r.charge old n now).2 = 0) (le : m ≤ n) :
    (r.charge old m now).2 = 0 := by
  have := Nat.mul_le_mul_right r.every le
  simp only [Rate.charge, sat] at h ⊢
  omega

theorem charge_mono {r old n m now new} (h : charge r old n now = .ok new) (le : m ≤ n) :
    ∃ new', charge r old m now = .ok new' := by
  obtain ⟨-, a, b⟩ := charge_eq_ok h
  simp only [charge, Rate.charge_mono a le, Rate.charge_mono b le, max_self, if_true]
  exact ⟨_, rfl⟩

theorem answers_run (seen t) (ws : List (Key SK × Bytes × Bytes × ℕ)) (l) :
    Logs' f (answers seen t ws : Party K St _ _) l fun o l' => ∃ a Δ, o = .ok a ∧ l' = Δ ++ l ∧ (∀ e ∈ Δ, e.2.1 = t) ∧
      Δ.length = a.2.length ∧ a.2.length ≤ ws.countP fun w => ((seen w.2.2.1).filter (·.length = w.2.2.2)).isNone := by
  induction ws generalizing l with
  | nil => exact ⟨_, [], rfl, rfl, by simp, rfl, by simp⟩
  | cons w ws ih =>
    obtain ⟨sk, req, id, len⟩ := w
    simp only [answers, List.countP_cons, map_eq_pure_bind]
    split
    · refine (ih l).bind (by simp) fun a l' ⟨_, Δ, e, h⟩ => ?_
      cases e; exact ⟨_, Δ, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.trans (Nat.le_add_right ..)⟩
    · rename_i e
      refine Logs'.bind (T := fun o l' => ∃ r, o = .ok r ∧ l' = if r.isSome then (sk.1, t, req) :: l else l)
        ⟨le_rfl, fun r _ => ⟨r, rfl, rfl⟩⟩ (by simp) fun r _ ⟨_, e₀, e₁⟩ => ?_
      cases e₀; subst e₁
      rcases r with _ | r
      · exact ⟨_, [], rfl, rfl, by simp, rfl, by simp⟩
      simp only [Option.isSome_some, if_true]
      split
      · exact ⟨_, [(sk.1, t, req)], rfl, rfl, by simp, rfl, by simp [e]⟩
      · refine (ih _).bind (by simp) fun a l' ⟨_, Δ, e', h⟩ => ?_
        cases e'
        refine ⟨_, Δ ++ [(sk.1, t, req)], rfl, by simp [h.1], ?_, by simp [h.2.2.1], by simpa [e] using h.2.2.2⟩
        simpa [or_imp, forall_and] using h.2.1

/-- What one call adds to the log under tag `t` is charged to the bucket `id`. -/
def Charged (r : Rate × Rate) (id t : Bytes) (now : ℕ) (q : Quota) (l : Asks) (q' : Quota) (l' : Asks) : Prop :=
  (l' = l ∧ q' = q) ∨ ∃ Δ n new, l' = Δ ++ l ∧ (∀ e ∈ Δ, e.2.1 = t) ∧ Δ.length ≤ n ∧
    charge r (q id) n now = .ok new ∧ q' = Function.update q id new

theorem evaluate_run (sh keys seen t asks r name now full q l) {u : ℕ → ℕ} (hu : Monotone u)
    (hu' : ∀ m ≤ List.length asks, m ≤ u m) :
    Logs' f (evaluate sh keys seen t asks (fun n => spend r name now full (u n)) q : Party K St (Key SK) _) l
      fun o l' => Charged r (bucket f name) t now q l (o.toOption.elim q (·.2.2)) l' := by
  unfold evaluate
  refine .quiet (.mapM _ fun _ => (Quiet.need _ _).bind fun _ _ => (Quiet.need _ _).bind fun _ _ =>
    (Quiet.check _ _).bind fun _ _ => (Quiet.hash _ _ _).bind fun _ _ => .pure' trivial) (fun _ => .inl ⟨rfl, rfl⟩)
    fun w hw => ?_
  generalize hn : (w.countP fun w => ((seen w.2.2.1).filter (·.length = w.2.2.2)).isNone) = n
  have hl : n ≤ asks.length := hn ▸ hw ▸ List.countP_le_length
  have k : (0 < n → full = false ∧ ∃ new, charge r (q (bucket f name)) (u n) now = .ok new) →
      Logs' f (answers seen t w >>= fun o => if o.2 = [] then pure (o.1, o.2, q) else
        spend r name now full (u o.2.length) true q >>= fun b => pure (o.1, o.2, b) : Party K St (Key SK) _) l
      fun o l' => Charged r (bucket f name) t now q l (o.toOption.elim q (·.2.2)) l' := fun h => by
    refine (answers_run _ _ _ _).bind (by simp) fun a l' ⟨_, Δ, e, e₁, e₂, e₃, e₄⟩ => ?_
    cases e
    split_ifs with z
    · exact .inl ⟨by simp_all, rfl⟩
    · rw [hn] at e₄
      obtain ⟨rfl, new, c⟩ := h ((List.length_pos_iff.2 z).trans_le e₄)
      obtain ⟨new', c'⟩ := charge_mono c (hu e₄)
      refine (spend_run _ _ _ _ _ _ _ _).bind (by simp [c', Except.bind]) fun b _ ⟨e, e'⟩ => ?_
      simp only [c', Except.bind, Bool.false_eq_true, if_false, if_true, Except.ok.injEq] at e'
      exact .inr ⟨Δ, _, new', e ▸ e₁, e₂, e₃.trans_le (hu' _ (e₄.trans hl)), c', e'⟩
  simp only [pure_bind]
  split_ifs with z
  · rw [show ∀ c : Party K St (Key SK) Quota, discard c = c >>= fun _ => pure () from fun c => by
      simp only [discard, Functor.mapConst, Function.comp_def, map_eq_pure_bind]; rfl, bind_assoc]
    refine (spend_run _ _ _ _ _ _ _ _).bind (fun _ _ h => .inl ⟨h.1, rfl⟩) fun b _ ⟨e, e'⟩ => e ▸ k fun _ => ?_
    cases c : charge r (q (bucket f name)) (u n) now <;> cases full <;> simp_all [Except.bind]
  · exact k fun h => (z h).elim

variable {r : Rate × Rate} {t₀ t₁ : ℕ} {q : Quota} {cnt : Bytes → ℕ}

/-! ### Invariants of a game -/

theorem _root_.Sylvanite.Comp.SP.run {Q α σ : Type} {R : Q → Type} {fit : ∀ q : Q, R q → Prop} {P : α → Prop} {c : Comp Q R α} {w n}
    (hc : SP w fit P c n) {h : ∀ q, σ → PMF (R q × σ)} (hh : ∀ q s, ∀ o ∈ (h q s).support, fit q o.1) (s) :
    ∀ o ∈ (c.run h s).support, P o.1 := by
  induction c generalizing n s with
  | pure a => intro o ho; simp at ho; subst ho; exact hc
  | query q k ih =>
    intro o ho
    obtain ⟨a, ha, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    exact ih _ (hc.2 _ (hh q s a ha)) _ o ho
  | sample p k ih =>
    intro o ho
    obtain ⟨a, ha, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    exact ih _ (hc a ha) _ o ho

variable {Leak G : Type} {RG : G → Type} (S : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes)
  {M : Model Bytes H}

/-- A game is never won if an invariant excludes it and the adversary makes no call outside `ok`. -/
theorem Game.never {g : Game G RG α} {good} (hM : M.Pointwise good) (ok : G → Prop) [DecidablePred ok]
    (I : (Bytes → Block) → g.σ S.CK S.St S.SK → Prop) (init : ∀ f, Under f (I f) g.init)
    (step : ∀ f q s, ok q → I f s → Under f (fun o => I f o.2) (g.step q s))
    (tick : ∀ f n s, I f s → I f (g.tick n s)) (judge : ∀ f a s, I f s → g.judge a s = false)
    {A : Adv M Leak G RG α} (hA : Calls A (Sum.elim (fun q => if ok q then 0 else 1) fun _ => 0) 0) :
    g.play S hard A true = 0 := by
  rw [← pr_true_eq, ← nonpos_iff_eq_zero]
  refine hM.pr_le_const fun H _ τ e t => (pr_eq_zero fun b hb => ?_).le
  let fit : ∀ q : M.E ⊕ Bytes, SumR M.RE Pw.H q → Prop | .inl _, _ => True | .inr s, r => r = H s
  have low : ∀ {β} {P : β → Prop} {c : Hon S.CK S.St S.SK β} (l), Under (fun s => H (domain ++ s)) P c →
      SP (fun _ => 0) fit (fun o => P o.1) (hon (M := M) (c.sim (world S hard) l)) 0 := fun l h => by
    refine SP.subst (w := fun _ => 0) (fit := fun s r => r = H s) (fun s => SP.ask (fit := fit) (.inr s)) ?_
    refine (SP.sim (fun _ => True) (fun q s _ => ?_) h trivial).mono fun _ e => e.1
    cases q
    case block => exact ⟨le_rfl, fun _ e => ⟨e, trivial⟩⟩
    case rand =>
      refine SP.map (SP.coin _) fun b e => ⟨?_, trivial⟩
      obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
      exact x.2
    all_goals exact (SP.of_cost (Cost.zero _)).mono fun _ _ => ⟨trivial, trivial⟩
  simp only [Model.run, PMF.pure_bind, PMF.mem_support_map_iff] at hb
  obtain ⟨o, ho, rfl⟩ := hb
  refine Bool.eq_false_iff.1 (SP.run (fit := fit) (w := fun _ => 0) (n := 0) (P := (· = false)) ?_ ?_ t o ho)
  · refine (low _ (init _)).bind fun a ha => SP.map (m := 0) (SP.sim_idx (w := fun _ => 0)
      (fun m (s : _ × List Leak) => m = 0 ∧ I (fun s => H (domain ++ s)) s.1) ?_ (Cost.zero A) hA ⟨rfl, ha⟩)
      fun o ⟨_, _, h⟩ => judge _ _ _ h
    rintro (q | q | q) m s ⟨z, h⟩
    · exact SP.map (SP.ask _) fun _ _ => ⟨by simpa using z, tick _ _ _ h⟩
    · have hq : ok q := by by_contra n; simp [n] at z
      simp only [hon_map]
      exact SP.map (low _ (step _ q _ hq h)) fun _ e => ⟨by omega, e⟩
    · exact ⟨by simpa using z, h⟩
  · rintro (x | s) u o ho
    · trivial
    · simp at ho; rw [ho]

end Sylvanite.Pw
