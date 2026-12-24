import Sylvanite.Proof.Math.Quantum.Guess
import Sylvanite.Spec.Final.Quantum
import Sylvanite.Proof.Math.Final.Core
import Sylvanite.Proof.Math.Oracle.Split
import Sylvanite.Proof.Math.Protocol.Omu.Queries
import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.Model
/-! The deviation core in the quantum random-oracle model, for any simulator that checks a digest. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite

namespace Comp
variable {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type}

/-- Whatever the oracle answers, the result satisfies `P`. -/
def Sure : Comp Q R α → (α → Prop) → Prop
  | .pure a, P => P a
  | .query _ k, P => ∀ r, (k r).Sure P
  | .sample p k, P => ∀ b ∈ p.support, (k b).Sure P

theorem Sure.bind {c : Comp Q R α} {P} (h : c.Sure P) {f : α → Comp Q R β} {P'}
    (hf : ∀ a, P a → (f a).Sure P') : (c >>= f).Sure P' := by
  induction c with
  | pure a => exact hf a h
  | query q k ih => exact fun r => ih r (h r)
  | sample p k ih => exact fun b hb => ih b (h b hb)

theorem Sure.mono {c : Comp Q R α} {P P'} (h : c.Sure P) (e : ∀ a, P a → P' a) : c.Sure P' := by
  simpa using h.bind (f := Comp.pure) e

theorem Sure.map {c : Comp Q R α} {f : α → β} {P} (h : c.Sure fun a => P (f a)) :
    (f <$> c).Sure P := h.bind fun _ h => h

theorem Sure.triv (c : Comp Q R α) : c.Sure fun _ => True := by
  induction c with
  | pure a => trivial
  | query q k ih => exact ih
  | sample p k ih => exact fun b _ => ih b

theorem Sure.subst {c : Comp Q R α} {P} (h : c.Sure P) (g : ∀ q, Comp Q' R' (R q)) :
    (c.subst g).Sure P := by
  induction c with
  | pure a => exact h
  | query q k ih => exact (Sure.triv _).bind fun r _ => ih r (h r)
  | sample p k ih => exact fun b hb => ih b (h b hb)

theorem Sure.sim {k : ∀ q, σ → Comp Q' R' (R q × σ)} {I : σ → Prop}
    (hk : ∀ q s, I s → (k q s).Sure fun o => I o.2) (c : Comp Q R α) {s} (h : I s) :
    (c.sim k s).Sure fun o => I o.2 := by
  induction c generalizing s with
  | pure a => exact h
  | query q f ih => exact (hk q s h).bind fun o ho => ih o.1 ho
  | sample p f ih => exact fun b _ => ih b h

theorem Sure.run {c : Comp Q R α} {P} (h : c.Sure P) (g : ∀ q, σ → PMF (R q × σ)) (s) :
    ∀ o ∈ (c.run g s).support, P o.1 := by
  induction c generalizing s with
  | pure a => intro o ho; simp at ho; subst ho; exact h
  | query q k ih =>
    intro o ho
    obtain ⟨a, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih _ (h _) _ o ho
  | sample p k ih =>
    intro o ho
    obtain ⟨a, ha, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih _ (h _ ha) _ o ho

end Comp

namespace Final
open Model Quantum Privacy
open _root_.Sylvanite.Comp hiding pure bind
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α Dg B : Type} (dg : ∀ q, R q → Option Dg) {p κ : ℝ≥0∞}

open Classical in
/-- One for the inputs that have digests. -/
noncomputable def wDig (q : Q) : ℕ := if Digested dg q then 1 else 0

/-- Runs a test; the state records whether one has passed. -/
noncomputable def testing (t : Test Q Dg B p) (b : Bool) : Comp Q R (Bool × Bool) :=
  (fun v => (v, b || v)) <$> runTest dg t

/-- **Guessing**, in the model `qrom`. -/
theorem guess_qrom (hκ : ∀ q d, Pr (unif R q) (fun r => dg q r = some d) ≤ κ)
    {c : (qrom R M).Adv (Test Q Dg B p) (fun _ => Bool) α} {T n : ℕ}
    (hT : c.Cost (Sum.elim (Sum.elim (qrom R M).cost (wDig dg)) fun _ => 1) T)
    (hn : c.Budget (onR fun _ v => if v then 0 else 1) n) :
    Pr ((qrom R M).run (serve (testing dg) c false)) (fun o => o.2 = true)
      ≤ (rt n * (rt p + rt (2 * κ)) + T * rt (8 * (T * κ))) ^ 2 := by
  let up : ∀ x : (Op R M ⊕ Q) ⊕ Test Q Dg B p,
      GameT R M Dg B p (SumR (SumR OpR R) (fun _ => Bool) x) := fun
    | .inl (.inl o) => Comp.ask (R := SumR (SumR OpR APR) fun _ => Bool) (.inl (.inl o))
    | .inl (.inr q) => Comp.ask (R := SumR (SumR OpR APR) fun _ => Bool) (.inl (.inr (.ask q)))
    | .inr t => Comp.ask (R := SumR (SumR OpR APR) fun _ => Bool) (.inr t)
  have h := guess_le dg hκ (c := Comp.subst up c) (T := T) (n := n)
    (Cost.subst (fun x => by
      rcases x with (o | q) | t
      · exact (Cost.ask _).mono (by cases o <;> exact le_rfl)
      · exact Cost.ask _
      · exact Cost.ask _) hT)
    (Cost.subst (w := fun _ => 0) (fun x => by
      rcases x with (o | q) | t <;> exact Cost.ask _) (Cost.zero _))
    (Budget.subst (fun x => by rcases x with (o | q) | t <;> exact Pays.ask _) hn)
  rw [← pr_true_eq] at h
  rw [← Pr_map _ Prod.snd (· = true), show ((qrom R M).run (serve (testing dg) c false)).map Prod.snd =
    (qrom R M).run (Prod.snd <$> serve (testing dg) c false) by
      simp [Model.run, PMF.map_bind, PMF.map_comp, Function.comp_def]]
  erw [qrom_eq_law]
  refine le_of_eq_of_le ?_ h
  refine congrArg (fun c => Pr (law c []) _) ?_
  unfold ofProg
  erw [subst_map, serve, subst_sim, sim_subst]
  congr 2; funext x b
  rcases x with (o | q) | t
  · rfl
  · rfl
  · simp only [up, sim_ask, tester, testing, hon, subst_map, subst_subst, inGame, reads]; rfl

namespace Scheme
variable {Leak : Type} {S : Scheme Q R Leak} (X : S.ClientSim)

/-- The result of `finish` names a deviation. -/
abbrev Deviates (o : (Leak × Option (List X.Dev)) × X.St) : Prop := ∃ d, o.1.2 = some d ∧ ∃ a ∈ d, a ≠ X.one

/-- `finish` is one test, and it rejects if the test fails. -/
def IsTest (B : Type) (I : X.St → Prop) (p : ℝ≥0∞) (st : X.St) (r : Bytes) : Prop :=
  ∃ (t : Test Q Dg B p) (post : Bool → (Leak × Option (List X.Dev)) × X.St),
    X.finish st r = post <$> runTest dg t ∧ (post false).1.2 = none ∧ ∀ v, I (post v).2

/-- In the states `I` that it reaches, the simulator accepts a deviation only after a test. Only
`finish` asks for a digest, at most once. -/
structure Checks (B : Type) (I : X.St → Prop) (p : ℝ≥0∞) : Prop where
  start : ∀ k t l, (X.start k t l).Sure fun o => ∀ r ∈ o.2, I r.2
  finish : ∀ st r, I st → IsTest dg X B I p st r ∨
    (X.finish st r).Sure fun o => ¬ Deviates X o ∧ I o.2
  validate : ∀ pk r, (S.validate pk r).Cost (wDig dg) 0
  stored : ∀ sh r, (S.stored sh r).Cost (wDig dg) 0
  cstart : ∀ k t l, (X.start k t l).Cost (wDig dg) 0
  cfinish : ∀ st r, (X.finish st r).Cost (wDig dg) 1
  fn : ∀ k d t x, (X.fn k d t x).Cost (wDig dg) 0

abbrev Marked := (S.simulated X.marked true).Clients
abbrev Sess := (Bytes × Bytes × List Bytes) × (S.CK × Bytes × List Bytes) × X.St × Bool

open Classical in
/-- What the clients do after the simulator's verdict. -/
noncomputable def afterFinish (j : ℕ) (s : Marked X) (x : Sess X)
    (o : (Leak × Option (List X.Dev)) × X.St) :
    Comp Q R ((List Leak × Option (List Bytes)) × Marked X) :=
  (fun out => (([o.1.1], out), { s with
    sessions := s.sessions.set j (some (x.1, x.2.1, o.2, x.2.2.2 || decide (Deviates X o)))
    accepted := s.accepted ++ out.toList.map fun y => ⟨x.1.1, x.1.2.1, x.1.2.2, y⟩
    rejected := s.rejected + if out.isSome then 0 else 1 })) <$>
  o.1.2.elim (pure none) fun d => some <$> (x.2.1.2.2.zip d).mapM fun xd =>
    (·.getD []) <$> X.fn x.2.1.1 X.one x.2.1.2.1 xd.1

theorem clients_finish (lim : ℕ∞) {j r} {s : Marked X} {x} (h : s.sessions[j]? = some (some x))
    (hl : ¬ lim ≤ s.rejected) : (S.simulated X.marked true).clients lim (.finish j r) s =
      X.finish x.2.2.1 r >>= afterFinish X j s x := by
  obtain ⟨a, b, st, m⟩ := x
  rw [clients]; erw [h]
  simp only [hl, if_false, simulated, ClientSim.marked, bind_assoc, bind_map_left]
  congr 1; funext ⟨⟨l, d⟩, st'⟩
  cases d <;> simp [afterFinish, Deviates, map_def] <;> rfl

theorem clients_finish_skip (lim : ℕ∞) {j r} {s : Marked X}
    (h : ¬ ∃ x, s.sessions[j]? = some (some x) ∧ ¬ lim ≤ s.rejected) :
    (S.simulated X.marked true).clients lim (.finish j r) s = pure (([], none), s) := by
  simp only [clients]
  split
  · next e => rw [if_pos (by by_contra c; exact h ⟨_, e, c⟩)]
  · rfl

variable {X} {I : X.St → Prop}

theorem afterFinish_cost (H : Checks dg X B I p) (j s x o) :
    (afterFinish X j s x o).Cost (wDig dg) 0 := by
  refine Cost.map ?_ _
  rcases o with ⟨⟨l, _ | d⟩, st⟩
  · exact Cost.pure _ _
  refine Cost.map ?_ _
  induction x.2.1.2.2.zip d with
  | nil => exact Cost.pure _ _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact ((H.fn ..).map _).bind (m := 0) fun _ => ih.bind (m := 0) fun _ => Cost.pure _ _

theorem clients_cost (H : Checks dg X B I p) (lim : ℕ∞) (q) (s : Marked X) :
    ((S.simulated X.marked true).clients lim q s).Cost (wDig dg) q.wFinish := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩
  · exact (H.validate ..).bind (m := 0) fun _ => Cost.pure _ _
  · simp only [clients]
    split_ifs
    · exact (H.stored ..).bind (m := 0) fun _ => Cost.pure _ _
    · exact Cost.pure _ _
  · simp only [clients]
    split
    · exact (((H.cstart ..).map _).map _).bind (m := 0) fun _ => Cost.pure _ _
    · exact Cost.pure _ _
  · by_cases h : ∃ x, s.sessions[j]? = some (some x) ∧ ¬ lim ≤ s.rejected
    · obtain ⟨x, h, hl⟩ := h
      rw [clients_finish X lim h hl]
      exact (H.cfinish ..).bind (m := 0) fun _ => afterFinish_cost dg H ..
    · rw [clients_finish_skip X lim h]; exact Cost.pure _ _

/-- Under `Checks`, after a call other than `finish` every session is an old one, or is unmarked and in `I`. -/
theorem clients_keep (H : Checks dg X B I p) (lim : ℕ∞) (q) (hq : q.wFinish = 0) (s : Marked X) :
    ((S.simulated X.marked true).clients lim q s).Sure fun o => 
      ∀ x, some x ∈ o.2.sessions → some x ∈ s.sessions ∨ I x.2.2.1 ∧ x.2.2.2 = false := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩
  · exact (Sure.triv _).bind fun _ _ _ h => .inl h
  · simp only [clients]
    split_ifs
    · exact (Sure.triv _).bind fun _ _ _ h => .inl h
    · exact fun _ h => .inl h
  · simp only [clients]
    split
    · refine Sure.bind (P := fun o => ∀ r ∈ o.2, I r.2.2.1 ∧ r.2.2.2 = false)
        (Sure.map (Sure.map ((H.start ..).mono fun o h r hr => ?_))) fun o ho x hx => ?_
      · obtain ⟨l, _ | a⟩ := o
        · cases hr
        · cases hr; exact ⟨h a rfl, rfl⟩
      · rcases List.mem_append.1 hx with h | h
        · exact .inl h
        · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 (List.mem_singleton.1 h).symm
          exact .inr (ho r hr)
    · exact fun x hx => .inl (by simpa using hx)
  · cases hq

/-- `afterFinish` stores the finished session with its mark, and counts a rejection if the simulator refused. -/
theorem afterFinish_ends (j s x o) : (afterFinish X j s x o).Ends fun r =>
    r.2.sessions = s.sessions.set j (some (x.1, x.2.1, o.2, x.2.2.2 || by
      classical exact decide (Deviates X o))) ∧
    s.rejected + (if o.1.2.isSome then 0 else 1) ≤ r.2.rejected := by
  rcases o with ⟨⟨l, _ | d⟩, st⟩
  · exact .pure _ ⟨rfl, le_rfl⟩
  · exact Ends.bind' _ fun _ => .pure _ ⟨rfl, by simp⟩

/-- No call lowers the count of rejections. -/
theorem clients_rejected (lim : ℕ∞) (q) (s : Marked X) :
    ((S.simulated X.marked true).clients lim q s).Ends fun o => s.rejected ≤ o.2.rejected := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩
  · exact Ends.bind' _ fun _ => .pure _ le_rfl
  · simp only [clients]
    split_ifs
    · exact Ends.bind' _ fun _ => .pure _ le_rfl
    · exact .pure _ le_rfl
  · simp only [clients]
    split
    · exact Ends.bind' _ fun _ => .pure _ le_rfl
    · exact .pure _ le_rfl
  · by_cases h : ∃ x, s.sessions[j]? = some (some x) ∧ ¬ lim ≤ s.rejected
    · obtain ⟨x, h, hl⟩ := h
      rw [clients_finish X lim h hl]
      exact Ends.bind' _ fun _ => (afterFinish_ends ..).mono fun _ h => le_self_add.trans h.2
    · rw [clients_finish_skip X lim h]; exact .pure _ le_rfl

variable (I) in
/-- Sessions are in `I`, and a mark means that a test has passed. -/
def Sound (s : Marked X) (b : Bool) : Prop :=
  ∀ x, some x ∈ s.sessions → I x.2.2.1 ∧ (x.2.2.2 = true → b = true)

variable (I p) in
/-- The call is a test followed by `K`. -/
def Tested (lim : ℕ) (q : Cli (List Bytes)) (s : Marked X) (t : Test Q Dg B p)
    (K : Bool → Comp Q R (q.Ans Leak × Marked X)) : Prop :=
  (S.simulated X.marked true).clients lim q s = runTest dg t >>= K ∧ q.wFinish = 1 ∧
  s.rejected < lim ∧ ∀ v, (K v).Cost (wDig dg) 0 ∧
    (K v).Ends fun o => s.rejected + (if v then 0 else 1) ≤ o.2.rejected ∧
      ∀ b, Sound I s b → Sound I o.2 (b || v)

theorem Ends.sure {β} {c : Comp Q R β} {P} (h : c.Ends P) : c.Sure P := by
  induction h with
  | pure a h => exact h
  | query q k _ ih => exact ih
  | sample p k _ ih => exact fun b _ => ih b

theorem sound_set {s : Marked X} {b b' j} {x : Sess X} (h : Sound I s b) (hb : b = true → b' = true)
    (hx : I x.2.2.1 ∧ (x.2.2.2 = true → b' = true)) {s' : Marked X}
    (e : s'.sessions = s.sessions.set j (some x)) : Sound I s' b' := fun y hy => by
  rcases List.mem_or_eq_of_mem_set (e ▸ hy) with hy | hy
  · exact ⟨(h y hy).1, fun m => hb ((h y hy).2 m)⟩
  · cases hy; exact hx

theorem untested (H : Checks dg X B I p) {lim : ℕ} {q} {s : Marked X} {b} (hs : Sound I s b)
    (h : ¬ ∃ (t : Test Q Dg B p), ∃ K, Tested dg p I lim q s t K) :
    ((S.simulated X.marked true).clients lim q s).Sure fun o => Sound I o.2 b := by
  classical
  by_cases hq : q.wFinish = 0
  · exact (clients_keep dg H _ q hq s).mono fun o ho x hx =>
      (ho x hx).elim (hs x) fun e => ⟨e.1, by simp [e.2]⟩
  obtain ⟨j, r, rfl⟩ : ∃ j r, q = .finish j r := by cases q <;> simp_all [Cli.wFinish]
  by_cases e : ∃ x, s.sessions[j]? = some (some x) ∧ ¬ (lim : ℕ∞) ≤ s.rejected
  swap
  · rw [clients_finish_skip X _ e]; exact hs
  obtain ⟨x, e, hl⟩ := e
  have hx := hs x (List.mem_of_getElem? e)
  rcases H.finish _ r hx.1 with ⟨t, post, e₁, e₂, e₃⟩ | e'
  · refine (h ⟨t, fun v => afterFinish X j s x (post v), ?_, rfl, by simpa using hl, fun v =>
      ⟨afterFinish_cost dg H .., (afterFinish_ends ..).mono fun o ho => ⟨?_, fun b hb => ?_⟩⟩⟩).elim
    · rw [clients_finish X _ e hl, e₁, bind_map_left]
    · cases v
      · simpa [e₂] using ho.2
      · exact le_self_add.trans ho.2
    · refine sound_set hb (by simp +contextual) ⟨e₃ v, fun m => ?_⟩ ho.1
      cases v
      · simpa using (hb x (List.mem_of_getElem? e)).2 (by simpa [Deviates, e₂] using m)
      · simp
  · rw [clients_finish X _ e hl]
    exact e'.bind fun o ho => (Ends.sure (afterFinish_ends ..)).mono fun r hr =>
      sound_set hs id ⟨ho.2, fun m => hx.2 (by simpa [ho.1] using m)⟩ hr.1

open Classical in
variable (B I p) in
/-- The clients, with their tests as calls. -/
noncomputable def viaTests (lim : ℕ) (q : Cli (List Bytes)) (s : Marked X) :
    (qrom R M).Adv (Test Q Dg B p) (fun _ => Bool) (q.Ans Leak × Marked X) :=
  if h : ∃ (t : Test Q Dg B p), ∃ K, Tested dg p I lim q s t K then
    call h.choose >>= fun v => alone (hon (h.choose_spec.choose v))
  else alone (hon ((S.simulated X.marked true).clients lim q s))

theorem serve_plain {β} (c : (qrom R M).Prog β) (b) :
    serve (testing dg (B := B) (p := p)) (alone c) b = (·, b) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih =>
    simp only [serve, alone] at ih ⊢
    simp only [subst_query, sim_bind, sim_ask, bind_map_left, ih]; rfl
  | sample p k ih => exact congrArg _ (funext ih)

theorem serve_viaTests (H : Checks dg X B I p) (lim : ℕ) (q) (s : Marked X) (b) :
    Prod.fst <$> serve (testing dg) (viaTests (M := M) B dg p I lim q s) b
      = hon ((S.simulated X.marked true).clients lim q s) ∧
    (Sound I s b → (serve (testing dg) (viaTests (M := M) B dg p I lim q s) b).Sure
      fun o => Sound I o.1.2 o.2) := by
  unfold viaTests
  split_ifs with h
  · obtain ⟨e, -, -, hK⟩ := h.choose_spec.choose_spec
    have : serve (testing dg) (call h.choose >>= fun v => alone (hon (h.choose_spec.choose v))) b
        = hon (runTest dg h.choose) >>= fun v =>
          (·, b || v) <$> hon (M := qrom R M) (h.choose_spec.choose v) := by
      simp only [← serve_plain dg (B := B) (p := p)]
      simp only [serve, call, sim_bind, sim_ask, testing, hon, subst_map, bind_map_left]
    rw [this, e]
    refine ⟨by simp [hon], fun hs => (Sure.triv _).bind fun v _ => Sure.map
      (((Ends.sure (hK v).2).mono fun o ho => ho.2 b hs).subst _)⟩
  · rw [serve_plain]
    exact ⟨by simp, fun hs => Sure.map ((untested dg H hs h).subst _)⟩

theorem budget_plain {β γ} {c : Comp Q R β} {P} (h : c.Ends P) {n}
    {K : β → (qrom R M).Adv (Test Q Dg B p) (fun _ => Bool) γ}
    (hK : ∀ a, P a → (K a).Budget (onR fun _ v => if v then 0 else 1) n) :
    (alone (hon c) >>= K).Budget (onR fun _ v => if v then 0 else 1) n := by
  induction h with
  | pure a h => exact hK a h
  | query q k _ ih => exact fun r => ⟨Nat.zero_le _, ih r⟩
  | sample p k _ ih => exact ih

theorem viaTests_budget (lim : ℕ) (A : Env (qrom R M) Leak α) (s : Marked X) :
    (wrap (viaTests B dg p I lim) A s).Budget (onR fun _ v => if v then 0 else 1)
      (lim - s.rejected) := by
  induction A generalizing s with
  | pure a => trivial
  | sample P k ih => exact fun b => ih b s
  | query x k ih =>
    rcases x with x | q
    · exact fun r => ⟨Nat.zero_le _, ih r s⟩
    show Budget _ (viaTests B dg p I lim q s >>= fun o => wrap (viaTests B dg p I lim) (k o.1) o.2) _
    unfold viaTests
    split_ifs with h
    · obtain ⟨-, -, hl, hK⟩ := h.choose_spec.choose_spec
      rw [bind_assoc]
      refine fun v => ⟨?_, budget_plain (hK v).2 fun o ho => (ih _ _).mono ?_⟩
      · simp only [onR]; split_ifs <;> omega
      · have := ho.1; simp only [onR]; omega
    · exact budget_plain (clients_rejected _ q s) fun o ho => (ih _ _).mono (by omega)

theorem viaTests_cost (H : Checks dg X B I p) (lim : ℕ) (q) (s : Marked X) :
    (viaTests (M := M) B dg p I lim q s).Cost
      (Sum.elim (Sum.elim (qrom R M).cost (wDig dg)) fun _ => 1) q.wFinish := by
  have pl : ∀ {β} {c : Comp Q R β} {n}, c.Cost (wDig dg) n →
      (alone (hon c) : (qrom R M).Adv (Test Q Dg B p) (fun _ => Bool) β).Cost
        (Sum.elim (Sum.elim (qrom R M).cost (wDig dg)) fun _ => 1) n := fun h =>
    Cost.subst (fun _ => Cost.ask _) (Cost.subst (fun _ => Cost.ask _) h)
  unfold viaTests
  split_ifs with h
  · obtain ⟨-, e, -, hK⟩ := h.choose_spec.choose_spec
    rw [e]; exact (Cost.ask _).bind (m := 0) fun v => pl (hK v).1
  · exact pl (clients_cost dg H ..)

/-- The error of the deviation core: `lim` guesses of a point or a digest, and a collision among
`T` digests, added in amplitude. -/
noncomputable def devErr (p κ : ℝ≥0∞) (lim T : ℕ) : ℝ≥0∞ :=
  (rt lim * (rt p + rt (2 * κ)) + T * rt (8 * (T * κ))) ^ 2

/-- **The deviation core in the QROM.** -/
theorem devCore_qrom (hκ : ∀ q d, Pr (unif R q) (fun r => dg q r = some d) ≤ κ)
    (H : Checks dg X B I p) :
    S.DevCore X (qrom R M) fun lim qH _ _ qF => devErr p κ lim (qH + qF) := by
  intro α A lim qH qL qS qF hA
  have key : ∀ (A : Env (qrom R M) Leak α) (s : Marked X) b,
      Prod.fst <$> serve (testing dg) (wrap (viaTests B dg p I lim) A s) b
        = serve ((S.simulated X.marked true).clients lim) A s ∧
      (Sound I s b → (serve (testing dg) (wrap (viaTests B dg p I lim) A s) b).Sure
        fun o => Sound I o.1.2 o.2) := fun A => by
    induction A with
    | pure a => exact fun s b => ⟨rfl, id⟩
    | sample P k ih =>
      exact fun s b => ⟨congrArg _ (funext fun x => (ih x s b).1), fun h x _ => (ih x s b).2 h⟩
    | query x k ih =>
      intro s b
      rcases x with x | q
      · exact ⟨congrArg _ (funext fun x => (ih x s b).1), fun h x => (ih x s b).2 h⟩
      obtain ⟨e, hS⟩ := serve_viaTests (M := M) dg H lim q s b
      have e' : serve (testing dg) (wrap (viaTests B dg p I lim) (.query (.inr q) k) s) b =
          serve (testing dg) (viaTests B dg p I lim q s) b >>= fun o =>
            serve (testing dg) (wrap (viaTests B dg p I lim) (k o.1.1) o.1.2) o.2 := sim_bind ..
      rw [e']
      refine ⟨?_, fun h => (hS h).bind fun o ho => (ih _ _ _).2 ho⟩
      show _ = hon _ >>= _
      rw [← e, map_bind, bind_map_left]
      exact congrArg _ (funext fun o => (ih _ _ _).1)
  obtain ⟨e, hS⟩ := key A {} false
  refine le_trans ?_ (guess_qrom dg hκ (c := wrap (viaTests B dg p I lim) A {}) (n := lim)
    (Cost.sim (w := fun x => Sum.elim (Sum.elim (qrom R M).cost fun _ => 1) (fun _ => 0) x +
      Sum.elim (fun _ => 0) Cli.wFinish x) (fun x s => ?_) (hA.hash.add hA.finish) _)
    (viaTests_budget dg lim A {}))
  · rw [devAdv, ← e]
    simp only [Model.run, Pr_bind, run_map, Pr_map]
    refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right (Pr_mono _ fun o ho ⟨x, hx, m⟩ => ?_) _
    exact ((hS fun _ h => by simp at h).run _ _ o ho x hx).2 m
  · rcases x with x | q
    · refine Cost.map ((Cost.ask _).mono ?_) _
      rcases x with o | q
      · exact le_rfl
      · simp only [Sum.elim_inl, Sum.elim_inr, wDig]; split_ifs <;> simp
    · simpa using viaTests_cost dg H lim q s

end Scheme
end Final
end Sylvanite
