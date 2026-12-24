import Sylvanite.Proof.Math.Uc.QMixLower
import Sylvanite.Proof.Math.Quantum.SearchInst
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Protocol.Omu.Queries
/-! Coins drawn first, and calls that read the oracle without the programmed entries. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Unp
open Quantum Privacy
open Sylvanite.Comp hiding pure
variable {Q G σ T α β : Type} {R : Q → Type} {RG : G → Type}

/-! ### A tape of coins -/

noncomputable def iid (p : PMF T) : ℕ → PMF (List T)
  | 0 => PMF.pure []
  | n + 1 => p.bind fun t => (iid p n).map (t :: ·)

theorem iid_length (p : PMF T) (n : ℕ) : ∀ l ∈ (iid p n).support, l.length = n := by
  induction n with
  | zero => simp [iid]
  | succ n ih =>
    simp only [iid, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    rintro _ ⟨t, -, l, hl, rfl⟩; simp [ih l hl]

theorem run_tape (p : PMF T) {w : G → ℕ} {h : ∀ x, σ → PMF (RG x × σ)} {σ' : Type}
    (f : σ → List T → σ') {h' : ∀ x, σ' → PMF (RG x × σ')}
    (step : ∀ x s n, ((iid p (n + w x)).bind fun τ => h' x (f s τ)) =
      (h x s).bind fun o => (iid p n).map fun τ => (o.1, f o.2 τ))
    {c : Comp G RG α} {n : ℕ} (hc : c.Cost w n) (s : σ) :
    (c.run h s).map Prod.fst = (iid p n).bind fun τ => (c.run h' (f s τ)).map Prod.fst := by
  induction hc generalizing s with
  | pure a n => simp [PMF.pure_map]
  | sample q k n _ ih => simp only [run_sample, PMF.map_bind, ih]; exact PMF.bind_comm ..
  | query x k n _ ih =>
    have := congrArg (·.bind fun o => ((k o.1).run h' o.2).map Prod.fst) (step x s n)
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def] at this
    simp only [run_query, PMF.map_bind, ih, add_comm (w x) n, this]

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}
  {h : ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R)}

/-- The calls in `a` take their coins from the tape. -/
def taped (a : G → Bool) (t₀ : T) (h : ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R))
    (ht : T → ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R)) (g : G) (s : σ × List T) :
    Comp Q R ((RG g × (σ × List T)) × Log Q R) :=
  if a g then (fun o => ((o.1.1, o.1.2, s.2.tail), o.2)) <$> ht (s.2.headD t₀) g s.1
  else (fun o => ((o.1.1, o.1.2, s.2), o.2)) <$> h g s.1

theorem evalAt_map {γ} (f : β → γ) (c : Prog R M Q R β) (H) :
    evalAt (f <$> c) H = (evalAt c H).map f := by
  simp [evalAt, PMF.map_comp, Function.comp_def]

theorem patchedLaw_tape (p : PMF T) {a : G → Bool} (t₀ : T)
    {ht : T → ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R)}
    (e : ∀ g s H, a g → (h g s).eval H = p.bind fun t => (ht t g s).eval H) (b : G → Bool)
    {c : Comp (Op R M ⊕ G) (SumR OpR RG) α} {n : ℕ}
    (hc : c.Cost (weight 0 fun g => if a g then 1 else 0) n) (s : σ) :
    patchedLaw b h c s = (iid p n).bind fun τ => patchedLaw b (taped a t₀ h ht) c (s, τ) := by
  refine Eq.trans (qrom_congr (c' := coin (iid p n) >>= fun τ =>
    Prod.fst <$> c.sim (patched b (taped a t₀ h ht)) ([], s, τ)) fun H => ?_)
    (Model.run_coin_bind (M := qrom R M) _ _)
  have : ∀ (k : List T → Prog R M Q R α), evalAt (coin (iid p n) >>= k) H =
      (iid p n).bind fun τ => evalAt (k τ) H := fun k => by simp [evalAt, coin_bind, PMF.map_bind]
  refine ((evalAt_map _ _ _).trans (congrArg _ (evalAt_patched ..))).trans (Eq.trans ?_ (this _).symm)
  simp only [ evalAt_map, evalAt_patched, PMF.map_comp, Function.comp_def]
  refine run_tape p (fun (s : (Log Q R × σ) × Ket M.W) τ => ((s.1.1, s.1.2, τ), s.2)) ?_ hc
    (([], s), M.init)
  rintro (o | g) ⟨⟨P, s⟩, ψ⟩ n
  · have : weight (R := R) (M := M) 0 (fun g => if a g then 1 else 0) (Sum.inl o : _ ⊕ G) = 0 := by
      cases o <;> rfl
    simp only [this, patchedAt, add_zero, PMF.bind_map, Function.comp_def]
    simp only [PMF.map, Function.comp_def]; exact PMF.bind_comm ..
  · cases ha : a g
    · simp only [weight, ha, patchedAt, taped, eval_map, PMF.map_comp, PMF.bind_map,
        Function.comp_def, Bool.false_eq_true, if_false, add_zero]
      simp only [PMF.map, Function.comp_def]; exact PMF.bind_comm ..
    · simp only [weight, ha, patchedAt, taped, eval_map, PMF.map_comp, PMF.bind_map,
        Function.comp_def, if_true, iid, PMF.bind_bind, e g s _ ha, List.headD_cons, List.tail_cons]
      congr 1; funext t
      simp only [PMF.map, Function.comp_def]; exact PMF.bind_comm ..

/-! ### Identical until a programmed input is asked -/

/-- Records the answers. -/
def note (q : Q) (l : Log Q R) : Comp Q R (R q × Log Q R) := (fun r => (r, ⟨q, r⟩ :: l)) <$> ask q

theorem sim_note (c : Comp Q R β) (l l' : Log Q R) :
    c.sim note (l ++ l') = Prod.map id (· ++ l') <$> c.sim note l := by
  induction c generalizing l with
  | pure a => rfl
  | sample p k ih => simp only [sim_sample, ih]; rfl
  | query q k ih =>
    simp only [sim_query, note, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r (⟨q, r⟩ :: l))

theorem note_until (P : Log Q R) (H) (c : Comp Q R β) (l : Log Q R) :
    Lift (fun o o' => (∃ e ∈ o.2, P.get e.1 ≠ none) ∨ o.1 = o') 0 ((c.sim note l).eval H)
      (c.eval (P.overlay H)) := by
  induction c generalizing l with
  | pure a => exact .pure (.inr rfl)
  | sample p k ih => exact Lift.bind_same p fun b _ => ih b l
  | query q k ih =>
    have e1 : ((query q k).sim note l).eval H = ((k (H q)).sim note (⟨q, H q⟩ :: l)).eval H := by
      simp [note]
    rw [e1, eval_query]
    cases e : P.get q with
    | none => simpa [Log.overlay, e] using ih (H q) _
    | some r =>
      have : ∀ o ∈ (((k (H q)).sim note (⟨q, H q⟩ :: l)).eval H).support,
          ∃ e ∈ o.2, P.get e.1 ≠ none := by
        rw [show (⟨q, H q⟩ :: l : Log Q R) = [] ++ ⟨q, H q⟩ :: l from rfl, sim_note, eval_map]
        simp only [PMF.mem_support_map_iff]
        rintro _ ⟨o, -, rfl⟩
        exact ⟨⟨q, H q⟩, by simp, by simp [e]⟩
      exact .of_forall (fun a ha _ _ => .inl (this a ha)) _

theorem eval_note (H) (c : Comp Q R β) (l : Log Q R) :
    ((c.sim note l).eval H).map Prod.fst = c.eval H := by
  induction c generalizing l with
  | pure a => simp [PMF.pure_map]
  | sample p k ih => simp [PMF.map_bind, ih]
  | query q k ih => simp [note, ih]

/-- `patched` with a record of all classical queries, and a flag for a call in `b` that asks a
programmed input. -/
noncomputable def watched (b : G → Bool) (h : ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R)) :
    ∀ x : Op R M ⊕ G, (Log Q R × σ) × Log Q R × Prop →
      Prog R M Q R (SumR OpR RG x × ((Log Q R × σ) × Log Q R × Prop))
  | .inl o, s => (fun r => (r.1, r.2, s.2)) <$> patched b h (.inl o) s.1
  | .inr g, s => (fun o => (o.1.1.1, (o.1.2 ++ s.1.1, o.1.1.2), o.2 ++ s.2.1,
      s.2.2 ∨ (b g ∧ ∃ e ∈ o.2, s.1.1.get e.1 ≠ none))) <$>
      liftR ((if b g then h g s.1.2 else onPatch s.1.1 (h g s.1.2)).sim note [])

theorem watched_record (b : G → Bool) (c : Comp (Op R M ⊕ G) (SumR OpR RG) α) (s l F) :
    (fun o => ((o.1, o.2.1), o.2.2.1)) <$> c.sim (watched b h) (s, l, F) =
      (c.sim (patched b h) s).sim record l := by
  have lr : ∀ {γ} (d : Comp Q R γ) l, (liftR d : Prog R M Q R γ).sim record l = liftR (d.sim note l) := by
    intro γ d l
    rw [liftR, liftR, sim_subst, subst_sim]
    congr 1
  induction c generalizing s l F with
  | pure a => rfl
  | sample p k ih => simp only [sim_sample, ← ih _ s l F]; rfl
  | query x k ih =>
    rw [sim_query, sim_query, sim_bind, _root_.map_bind]
    rcases x with (I | q) | g
    · simp only [watched, patched, Functor.map_map, bind_map_left, sim_map, sim_ask, record, ih]
    · simp only [watched, patched, Functor.map_map, bind_map_left, sim_map, sim_ask, record, ih]
    · have := sim_note (if b g then h g s.2 else onPatch s.1 (h g s.2)) [] l
      simp only [watched, patched, bind_map_left, sim_map, lr, ih]
      rw [List.nil_append] at this
      rw [this, liftR, liftR, subst_map, bind_map_left]
      rfl

noncomputable def watchedAt (H : ∀ q, R q) (b : G → Bool)
    (h : ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R)) :
    ∀ x : Op R M ⊕ G, ((Log Q R × σ) × Log Q R × Prop) × Ket M.W →
      PMF (SumR OpR RG x × (((Log Q R × σ) × Log Q R × Prop) × Ket M.W))
  | .inl o, s => (opAt (s.1.1.1.overlay H) o s.2).map fun r => (r.1, s.1, r.2)
  | .inr g, s => (((if b g then h g s.1.1.2 else onPatch s.1.1.1 (h g s.1.1.2)).sim note []).eval H).map
      fun o => (o.1.1.1, ((o.1.2 ++ s.1.1.1, o.1.1.2), o.2 ++ s.1.2.1,
        s.1.2.2 ∨ (b g ∧ ∃ e ∈ o.2, s.1.1.1.get e.1 ≠ none)), s.2)

theorem evalAt_watched (H) (b : G → Bool) (c : Comp (Op R M ⊕ G) (SumR OpR RG) α) (s) :
    evalAt (c.sim (watched b h) s) H =
      (c.run (watchedAt H b h) (s, M.init)).map fun o => (o.1, o.2.1) := by
  rw [evalAt, run_sim, PMF.map_comp,
    ← run_map_state' (fun s : ((Log Q R × σ) × Log Q R × Prop) × Ket M.W × Unit => (s.1, s.2.1))
    (h := compose (watched b h) _) _ c (s, M.init, ()), PMF.map_comp]
  · rfl
  rintro ((I | q) | g) ⟨s, ψ, u⟩
  · simp [compose, watched, patched, stepAt, watchedAt, opAt, PMF.map_comp, Function.comp_def]
  · simp [compose, watched, patched, stepAt, watchedAt, opAt, PMF.pure_map, overQuery]
    rfl
  · simp only [compose, watched, watchedAt, run_map, run_stepAt_liftR, eval_eq_run, PMF.map_comp,
      Function.comp_def]

theorem close_watched (b : G → Bool) (c : Comp (Op R M ⊕ G) (SumR OpR RG) α) (s : σ) :
    Close (Pr ((qrom R M).run (c.sim (watched b h) (([], s), [], False))) fun o => o.2.2.2)
      (patchedLaw (fun _ => false) h c s) (patchedLaw b h c s) := by
  let W := c.sim (watched (M := M) b h) (([], s), [], False)
  have pr : ∀ {γ} (d : Prog R M Q R γ) (E : γ → Prop),
      Mean (fun H => Pr (evalAt d H) E) (Pr ((qrom R M).run d) E) := fun d E => by
    simpa only [qrom_run, eval_den] using mean_pr_out (den ask d) E
  have pt : ∀ H, Close (Pr (evalAt W H) fun o => o.2.2.2)
      (evalAt (Prod.fst <$> c.sim (patched b h) ([], s)) H)
      (evalAt (Prod.fst <$> c.sim (patched (fun _ => false) h) ([], s)) H) := by
    intro H
    have e1 : evalAt (Prod.fst <$> c.sim (patched b h) ([], s)) H =
        (c.run (watchedAt H b h) ((([], s), [], False), M.init)).map Prod.fst := by
      rw [evalAt_map, evalAt_patched, PMF.map_comp, ← run_map_state'
        (fun s : ((Log Q R × σ) × Log Q R × Prop) × Ket M.W => (s.1.1, s.2))
        (h := watchedAt H b h) _ c ((([], s), [], False), M.init), PMF.map_comp]
      · rfl
      rintro (o | g) s
      · simp [watchedAt, patchedAt, PMF.map_comp, Function.comp_def]
      · simp only [watchedAt, patchedAt, PMF.map_comp, Function.comp_def]
        split_ifs
        · rw [← eval_note H (h g s.1.1.2) [], PMF.map_comp]; rfl
        · rw [← eval_onPatch, ← eval_note H (onPatch s.1.1.1 (h g s.1.1.2)) [], PMF.map_comp]; rfl
    have := run_until_bad (h := watchedAt H b h) (h' := patchedAt H (fun _ => false) h)
      (fun t t' => (t.1.1, t.2) = t') (fun t => t.1.2.2) (fun _ => False) ?_ (by simp) ?_ c
      (s := ((([], s), [], False), M.init)) rfl
    · rw [e1, evalAt_watched, Pr_map, evalAt_map, evalAt_patched, PMF.map_comp]
      simpa [Function.comp_def] using this.close_bad_left (u := Prod.fst) (v := Prod.fst) (bad := fun o => o.2.1.2.2)
        fun _ _ x => x.imp_right fun x => (x.resolve_left id).1
    · rintro (o | g) t ht _ ho <;> obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
      exacts [ht, .inl ht]
    rintro (o | g) t _ rfl - -
    · exact .of_map _ _ _ fun _ _ => .inr (.inr ⟨rfl, rfl⟩)
    · simp only [watchedAt, patchedAt, Bool.false_eq_true, if_false]
      refine Lift.map_iff ?_
      split_ifs with hb
      · refine (note_until t.1.1.1 H _ []).mono (fun x y e => ?_) le_rfl
        rcases e with e | rfl
        exacts [.inl (.inr ⟨hb, e⟩), .inr (.inr ⟨rfl, rfl⟩)]
      · rw [← eval_onPatch]
        conv => arg 4; rw [← eval_note H _ []]
        exact Lift.map_right (.refl _ fun _ _ => .inr (.inr ⟨rfl, rfl⟩))
  exact fun E => ⟨(Mean.le_add (ε := 0) (pr _ E) ((pr _ E).add (pr W _)) fun H =>
      (pt H E).2.trans_eq (add_zero _).symm).trans_eq (add_zero _),
    (Mean.le_add (ε := 0) (pr _ E) ((pr _ E).add (pr W _)) fun H =>
      (pt H E).1.trans_eq (add_zero _).symm).trans_eq (add_zero _)⟩

/-! ### Invariants -/

/-- Every call meets `pre`, as long as the answers meet `post`. -/
inductive Runs {X : Type} {RX : X → Type} (pre : X → Prop) (post : ∀ x, RX x → Prop) :
    Comp X RX α → (α → Prop) → Prop
  | pure (a) (P : α → Prop) : P a → Runs pre post (.pure a) P
  | query (x k P) : pre x → (∀ r, post x r → Runs pre post (k r) P) → Runs pre post (.query x k) P
  | sample {β : Type} (p : PMF β) (k P) : (∀ b, Runs pre post (k b) P) → Runs pre post (.sample p k) P

namespace Runs
variable {X Y τ : Type} {RX : X → Type} {RY : Y → Type} {pre : X → Prop} {post : ∀ x, RX x → Prop}
  {P : α → Prop}

theorem bind {c : Comp X RX α} {f : α → Comp X RX β} {P' : β → Prop} (h : Runs pre post c P)
    (hf : ∀ a, P a → Runs pre post (f a) P') : Runs pre post (c >>= f) P' := by
  induction h with
  | pure a P ha => exact hf a ha
  | query x k P hx _ ih => exact .query _ _ _ hx fun r hr => ih r hr hf
  | sample p k P _ ih => exact .sample _ _ _ fun b => ih b hf

theorem map {c : Comp X RX α} {f : α → β} {P' : β → Prop} (h : Runs pre post c P)
    (hf : ∀ a, P a → P' (f a)) : Runs pre post (f <$> c) P' :=
  h.bind fun a ha => .pure _ _ (hf a ha)

theorem sim {k : ∀ y, τ → Comp X RX (RY y × τ)} {I : τ → Prop}
    (hk : ∀ y t, I t → Runs pre post (k y t) (I ·.2)) (c : Comp Y RY α) {t} (ht : I t) :
    Runs pre post (c.sim k t) (I ·.2) := by
  induction c generalizing t with
  | pure a => exact .pure _ _ ht
  | query y f ih => exact (hk y t ht).bind fun o ho => ih _ ho
  | sample p f ih => exact .sample _ _ _ fun b => ih b ht

theorem ends {k : ∀ x, τ → Comp Y RY (RX x × τ)} {I : τ → Prop}
    (hk : ∀ x t, I t → pre x → (k x t).Ends fun o => post x o.1 ∧ I o.2) {c : Comp X RX α}
    (h : Runs pre post c P) {t} (ht : I t) : (c.sim k t).Ends fun o => P o.1 ∧ I o.2 := by
  induction h generalizing t with
  | pure a P ha => exact .pure _ ⟨ha, ht⟩
  | query x f P hx _ ih => exact (hk x t ht hx).bind fun o ho => ih _ ho.1 ho.2
  | sample p f P _ ih => exact .sample _ _ fun b => ih b ht

theorem subst {g : ∀ x, Comp Y RY (RX x)} {pre' : Y → Prop} {post' : ∀ y, RY y → Prop}
    (hg : ∀ x, pre x → Runs pre' post' (g x) (post x)) {c : Comp X RX α} (h : Runs pre post c P) :
    Runs pre' post' (c.subst g) P := by
  induction h with
  | pure a P ha => exact .pure _ _ ha
  | query x f P hx _ ih => exact (hg x hx).bind ih
  | sample p f P _ ih => exact .sample _ _ _ ih
end Runs

end Sylvanite.Final.Uc.Unp
