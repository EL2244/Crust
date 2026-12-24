import Gyre.Records.Proof.SplitRoute
import Gyre.Records.Proof.Frame
/-! # The real parties on one table, with their keys as a parameter -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {Q Q' α β τ : Type} {R : Q → Type} {R' : Q' → Type}

theorem closed_via (c : Prog Empty Nil α) (h : (x : Q) → Prog Q' R' (R x)) : (closed c : Prog Q R α).via h = closed c := by
  rw [closed, via_via]; congr 1; funext x; exact x.elim
theorem lawWith_closed (h : (x : Q) → τ → PMF (R x × τ)) (c : Prog Empty Nil α) (s : τ) :
    lawWith h (closed c) s = (Env.closed.law c).map (·, s) := by
  induction c with
  | ret a => exact (by rw [show Prog.ret a = pure a from rfl, Env.law_pure, PMF.pure_map]; rfl)
  | draw l k ih =>
    rw [show Prog.draw l k = sample l >>= k from rfl, Env.law_sample_seq, PMF.map_bind]
    exact congrArg l.bind (funext ih)
  | ask x k ih => exact x.elim
theorem service_via {n : ℕ} (C : Finset (Fin n)) (a b : Prop) (z : Seeds n π) (x bk) (h : (x : Q) → Prog Q' R' (R x)) :
    (service (Q := Q) (R := R) C a b z x bk).via h = service C a b z x bk := by
  unfold service
  cases x <;> simp only [serveWith, via_ite, via_pure, via_map, closed_via]
  · congr 1
    cases List.find? .. <;> simp only [via_pure, via_map, closed_via]
  · congr 2
    cases uniformKey .. <;> rfl
theorem service_shut {n : ℕ} (C : Finset (Fin n)) (a b : Prop) (z : Seeds n π) (x bk) :
    service (Q := Q) (R := R) C a b z x bk = closed (service C a b z x bk) := (service_via C a b z x bk _).symm

abbrev One (p : Setup) (π : Primitives) := Prog (In p π) In.Out
variable (z : Seeds p.N π)
def within (b : Book p.N π) (c : Code p π α) : One p π (α × Book p.N π) := c.serve (fun
  | .inl x, b => service p.C True True z x b
  | .inr x, b => (·, b) <$> call x) b
theorem within_via (g keys) (m : Mem p π) (c : Code p π α) :
    (within z m.book c).via (look g z keys True m) = inside g z keys m c := by
  rw [within, via_serve, inside]
  congr 1
  funext x b
  cases x <;> simp only [service_via, via_map, via_call]
/-- The service outside and the table inside, or both inside. -/
theorem keeps_service (c : Code p π α) (T b) (φ : α → ℝ≥0∞) :
    mean (Env.closed.law ((c.serve (keeps In.law) T).serve (service p.C True True z) b)) (fun r => φ r.1.1) =
      mean (lawWith (ro In.law) (within z b c) T) fun r => φ r.1.1 := by
  induction c generalizing T b with
  | ret a => exact (by rw [show (Prog.serve (keeps In.law) (Prog.ret a) T).serve (service p.C True True z) b = pure ((a, T), b)
      from rfl, Env.law_pure]; simp [within, Prog.serve, lawWith])
  | draw l k ih =>
    have := Env.law_sample_seq Env.closed l fun y => ((k y).serve (keeps In.law) T).serve (service p.C True True z) b
    rw [show (Prog.serve (keeps In.law) (Prog.draw l k) T).serve (service p.C True True z) b = sample l >>= _ from rfl, this]
    simp only [mean_bind, ih]
    exact (mean_bind _ _ _).symm
  | ask x k ih =>
    rw [show Prog.ask x k = call x >>= k from rfl, within]
    simp only [serve_seq, serve_call]
    rw [mean_lawWith_seq]
    cases x with
    | inl x =>
      simp only [keeps, serve_map, serve_call, bind_map_left]
      rw [service_shut (Q := In p π), lawWith_closed, mean_map, Env.mean_law, Env.mean_law]
      refine mean_congr _ fun _ _ => ?_
      rw [mean_lawWith_seq]
      refine mean_congr _ fun r _ => ?_
      have := ih r.1.1 T r.1.2
      rw [Env.mean_law] at this
      simp only [Env.closed, Env.fixed, within, mean_pure] at this ⊢
      exact this
    | inr x =>
      rw [mean_lawWith_map, lawWith_call]
      cases h : T x with
      | some v => simp only [keeps, h, ro_some _ h, mean_pure, serve_pure, pure_bind]; exact ih v T b
      | none =>
        simp only [keeps, h, ro_none _ h, mean_map, serve_map, serve_sample, bind_map_left, Env.law_sample_seq, mean_bind]
        exact mean_congr _ fun v _ => ih v _ b

variable (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- Dealing, from the keys on. -/
def dealRest (x : Proc p π) (M : Members p) (e : Party p → π.kem.EK) (links : Party p → Option (Bool × π.kem.CT × Key))
    (coins k : Party p → Key) : Code p π (Sent p π × Proc p π) := do
  let j := x.party; let sid : Batch p π := (x.job, M)
  let κ ← each p.N fun l => ask (.kappa (k l) sid j l)
  let s ← each p.N fun l => spread sid.rows <$> ask (.stream (k l) sid j l)
  let c : Rows p (Poly p) := fun t => through x.job.com M j (s · t)
  publish enc x M e links k coins (fun t => x.job.com.at (c t) j) κ (fun l t => x.job.com.at (c t) l - s l t) (fun w => ask (.deal sid j w))
    fun γ => (header sid.rows c γ).sigma
def dealWith (σ : Drawn p π) (key : Code p π (Party p → Key)) (n : ℕ) (x : Proc p π) (M : Members p) (e : Party p → π.kem.EK)
    (a b : Sigs p π) : Code p π (Sent p π × Proc p π) := sample (unif (Party p → Key)) >>= fun coins =>
  checkList enc σ n x M e a b coins >>= fun o => o.elim (pure ({}, x)) fun links => key >>= dealRest enc x M e links coins
theorem deal_eq (σ n) (x : Proc p π) (M e a b) : (deal enc σ n x M e a b).Same (dealWith enc σ (sample (unif _)) n x M e a b) := by
  let f (k coins : Party p → Key) : Code p π (Sent p π × Proc p π) :=
    checkList enc σ n x M e a b coins >>= fun o => o.elim (pure ({}, x)) fun links => dealRest enc x M e links coins k
  have : deal enc σ n x M e a b = sample (unif ((Party p → Key) × (Party p → Key))) >>= fun c => f c.1 c.2 :=
    congrArg (sample _ >>= ·) (funext fun c => congrArg (checkList enc σ n x M e a b c.2 >>= ·) (funext fun o => by cases o <;> rfl))
  rw [this, unif_prod]
  refine (Prog.Same.sample_pair _ _ f).symm.trans ((Prog.Same.sample_swap _ _ f).trans (.right _ fun coins => ?_))
  refine (Prog.Same.sample_comm _ _ fun k (o : Option _) =>
    o.elim (pure ({}, x)) fun links => dealRest enc x M e links coins k).trans (.right _ fun o => ?_)
  cases o
  exacts [.sample_const _ _, .refl _]
def answerWith (key : ℕ → Code p π (Party p → Key)) :
    (x : In p π ⊕ Move p π) → State p π → Code p π (Two In.Out (fun _ => Sent p π) x × State p π)
  | .inr (.deal n M e a b), s => (s.procs[n]?).elim (pure ({}, s)) fun x =>
      (fun y => (y.1, { s with procs := s.procs.set n y.2 })) <$> dealWith enc s.seeds (key n) n x M e a b
  | x, s => answer enc Γ H E x s
theorem answer_eq (x s) : (answer enc Γ H E x s).Same (answerWith enc Γ H E (fun _ => sample (unif _)) x s) := by
  rcases x with x | mv
  · exact .refl _
  · cases mv with
    | deal n M e a b =>
      simp only [answer, answerWith, drive, Move.proc]
      cases s.procs[n]? with
      | none => exact .refl _
      | some x => exact (deal_eq enc s.seeds n x M e a b).map _
    | _ => exact .refl _
theorem admit_idle (σ n) (x : Proc p π) (M e a b c) :
    Leaves (fun o => o.isSome → x.members = none) (checkList enc σ n x M e a b c) :=
  lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_pure (by split <;> simp_all)
theorem rest_busy (x : Proc p π) (M e links c k) : Leaves (fun y => y.2.members.isSome) (dealRest enc x M e links c k) :=
  lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => rfl
def hostWith (key : ℕ → Code p π (Party p → Key)) (x : In p π ⊕ Move p π) (u : State p π × Book p.N π) :
    One p π (Two In.Out (fun _ => Sent p π) x × State p π × Book p.N π) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> within z u.2 (answerWith enc Γ H E key x u.1)
/-- The processes that have dealt. -/
def Busy (s : State p π) (n : ℕ) : Prop := ∃ x ∈ s.procs[n]?, x.members.isSome
theorem answerWith_keeps (key x) (s : State p π) : Leaves (fun y => (∀ n, Busy s n → Busy y.2 n) ∧
    (s.procs.length ≤ p.procs → y.2.procs.length ≤ p.procs)) (answerWith enc Γ H E key x s) := by
  have set {n : ℕ} {x y : Proc p π} {t : State p π} (hx : s.procs[n]? = some x) (e : t.procs = s.procs.set n y)
      (k : x.members.isSome → y.members.isSome) :
      (∀ n, Busy s n → Busy t n) ∧ (s.procs.length ≤ p.procs → t.procs.length ≤ p.procs) := by
    refine ⟨fun m ⟨w, hw, b⟩ => ?_, by simp [e]⟩
    by_cases h : n = m
    · subst h
      obtain rfl : x = w := by simpa [hx] using hw
      exact ⟨y, by rw [e]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, k b⟩
    · exact ⟨w, by rw [e, Option.mem_def, List.getElem?_set_ne h]; exact hw, b⟩
  have other (mv : Move p π) (hm : ¬ mv matches .deal ..) : Leaves (fun y => (∀ n, Busy s n → Busy y.2 n) ∧
      (s.procs.length ≤ p.procs → y.2.procs.length ≤ p.procs)) (drive enc Γ H E mv s) := by
    refine lv_mono (drive_frame enc Γ H E mv hm s) ?_
    rintro y (e | ⟨a, b, c, d, k⟩ | ⟨a, e, -, -, -, l⟩)
    · simp [Busy, e]
    · exact set c d (k.members ▸ id)
    · exact ⟨fun m ⟨w, hw, b⟩ => ⟨w, by
        rw [e, Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hw).1]; exact hw, b⟩, by simp [e]; omega⟩
  rcases x with x | mv
  · exact lv_map _ fun _ => ⟨fun _ => id, id⟩
  · cases mv with
    | deal n M e a b =>
      simp only [answerWith]
      cases hx : s.procs[n]? with
      | none => exact ⟨fun _ => id, id⟩
      | some x =>
        refine lv_map' (lv_seq _ fun c => lv_seq _ fun o => ?_)
        cases o with
        | none => exact set hx rfl id
        | some l => exact lv_seq _ fun k => lv_mono (rest_busy enc x M e l c k) fun y h => set hx rfl fun _ => h
    | _ => simp only [answerWith, answer]; apply other; exact Bool.false_ne_true
end Gyre.Records
