import Sylvanite.Spec.Uc.QFPhys
import Sylvanite.Proof.Math.Uc.QFTrans
import Sylvanite.Proof.Math.Quantum.PhysAlg
/-! What the transformer's query does when the outer oracle is a fixed function. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure

/-! ### Programs on a fixed function -/
section At
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Nonempty (R q)] {M : Reg Q} {α β : Type}
  (H : ∀ q, R q)

noncomputable abbrev gFix : ∀ q, Unit → PMF (R q × Unit) := fun q u => PMF.pure (H q, u)

noncomputable def atH (c : Prog R M Q R α) (f : α → Vec M.W → ℝ≥0∞) (ψ : Vec M.W) : ℝ≥0∞ :=
  wp (c.sim (kstep ask (gFix H)) ()) (fun o => f o.1) ψ

variable {H}
theorem atH_bind (c : Prog R M Q R α) (k : α → Prog R M Q R β) (f ψ) :
    atH H (c >>= k) f ψ = atH H c (fun a => atH H (k a) f) ψ := wp_sim_bind ..
theorem atH_map (c : Prog R M Q R α) (k : α → β) (f ψ) :
    atH H (k <$> c) f ψ = atH H c (fun a => f (k a)) ψ := wp_sim_map ..
theorem atH_query (q : Query R M) (f ψ) :
    atH H (ask (Q := Op R M ⊕ Q) (R := SumR OpR R) (.inl (.query q))) f ψ =
      f () (permLin (q.σ H) ψ) := by
  rw [atH, sim_ask]; exact wp_kstep_query (fun q => by simp) q _ ψ
theorem atH_ask (q : Q) (f) (ψ : Vec M.W) :
    atH H (ask (Q := Op R M ⊕ Q) (R := SumR OpR R) (.inr q)) f ψ = f (H q) ψ := by
  rw [atH, sim_ask]; exact ex_pure ..
theorem atH_perform {γ : Type} [Fintype γ] (K : γ → Lin M.W) (h f ψ) :
    atH H (perform K h) f ψ = ∑ b, f b (K b ψ) := wp_perform ..
theorem atH_zero (c : Prog R M Q R α) {f : α → Vec M.W → ℝ≥0∞} (h : ∀ a, f a 0 = 0) :
    atH H c f 0 = 0 :=
  wp_zero_of_always ((always_zero _).mono fun o φ e => by rw [e]; exact h _)

theorem ex_evalAt_atH (c : Prog R M Q R α) (g : α → ℝ≥0∞) :
    Ex (evalAt c H) g = atH H c (out g) M.init.1 := by
  have := congrArg (PMF.map Prod.fst) (eval_eq_run (H := H) (den ask c) ())
  rw [PMF.map_comp] at this
  have e : (den ask c).eval H = _ := (PMF.map_id _).symm.trans this.symm
  rw [← eval_den, e, ex_map, ex_den]; rfl
end At

theorem permLin_trans {W : Type} (e e' : Equiv.Perm W) (ψ : Vec W) :
    permLin e' (permLin e ψ) = permLin (e.trans e') ψ := rfl

theorem permLin_pad {Q : Type} {R : Q → Type} {M : Reg Q} {X : Type} [Fintype X] [DecidableEq X]
    {x₀ : X} {e : Equiv.Perm (Bas R M)} {e' : Equiv.Perm (Bas R (M.ext x₀))}
    (h : ∀ w db, e' ((w, x₀), db) = (((e (w, db)).1, x₀), (e (w, db)).2)) (ψ : Vec (Bas R M)) :
    permLin e' (pad x₀ ψ) = pad x₀ (permLin e ψ) := by
  funext ⟨⟨w, x⟩, db⟩
  show pad x₀ ψ (e'.symm _) = _
  by_cases hx : x = x₀
  · subst hx
    have := h (e.symm (w, db)).1 (e.symm (w, db)).2
    simp only [Prod.mk.eta, Equiv.apply_symm_apply] at this
    rw [(Equiv.symm_apply_eq _).2 this.symm]; simp [pad, permLin, LinearMap.funLeft]
  · simp only [pad, if_neg hx]
    refine if_neg fun e₀ => hx ?_
    have := h (e'.symm ((w, x), db)).1.1 (e'.symm ((w, x), db)).2
    rw [← e₀] at this
    simp only [Prod.mk.eta, Equiv.apply_symm_apply] at this
    exact (congrArg (·.1.2) this).trans e₀

/-! ### The slots along a run -/
section Walk
variable {Z β : Type} {RZ : Z → Type} [DecidableEq Z] {dom : Finset Z} (H : ∀ z, RZ z)

def advance : Comp Z RZ β → Comp Z RZ β
  | .query z k => k (H z)
  | c => c

def headIn (dom : Finset Z) : Comp Z RZ β → Option dom
  | .query z _ => if h : z ∈ dom then some ⟨z, h⟩ else none
  | _ => none

/-- The content of slot `i`. -/
def slotAt (dom : Finset Z) (c : Comp Z RZ β) (i : ℕ) : Slot RZ dom :=
  (headIn dom ((advance H)^[i] c)).map fun z => ⟨z, H z⟩

abbrev AsksIn (dom : Finset Z) (c : Comp Z RZ β) := c.Cost (fun z => if z ∈ dom then 0 else 1) 0

variable {H}
theorem AsksIn.iter {c : Comp Z RZ β} (h : AsksIn dom c) (i) : AsksIn dom ((advance H)^[i] c) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize (advance H)^[i] c = c at ih
    cases c with
    | query z k => exact (ih.of_query.2 _).mono (Nat.sub_le ..)
    | _ => exact ih

theorem slotWalk_eq {c : Comp Z RZ β} (h : AsksIn dom c) {f j} (hf : ∀ i < j, f i = slotAt H dom c i) :
    slotWalk f j c = some ((advance H)^[j] c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [slotWalk, ih fun i hi => hf i (by omega), hf j (by omega), Function.iterate_succ_apply', slotAt]
    have := h.iter (H := H) j
    generalize (advance H)^[j] c = c at this
    cases c with
    | query z k =>
      have hz : z ∈ dom := by have := this.of_query.1; by_contra e; simp [e] at this
      simp [headIn, hz, Slot.feed, advance]
    | _ => rfl

theorem nextQ_eq {c : Comp Z RZ β} (h : AsksIn dom c) {f j} (hf : ∀ i < j, f i = slotAt H dom c i) :
    nextQ f j c = headIn dom ((advance H)^[j] c) := by
  rw [nextQ, slotWalk_eq h hf]
  cases (advance H)^[j] c <;> rfl

theorem iter_eq {c : Comp Z RZ β} (hd : c.Det) {n} (hn : c.QBound n) (d : β) :
    (advance H)^[n] c = .pure (evalD H d c) := by
  induction hd generalizing n with
  | pure a => exact Function.iterate_fixed rfl n
  | query z k _ ih =>
    obtain ⟨n, rfl, hk⟩ := cost_of_query hn
    rw [add_comm, Function.iterate_succ_apply]
    exact ih _ (hk _)

theorem evalD_bind {α : Type} {c : Comp Z RZ α} (hd : c.Det) (k : α → Comp Z RZ β) (d d') :
    evalD H d (c >>= k) = evalD H d (k (evalD H d' c)) := by
  induction hd with
  | pure a => rfl
  | query z k _ ih => exact ih _
end Walk

namespace Foreign
variable {K T Z : Type} {RK : K → Type} {RZ : Z → Type} {A N Ref Key Ld CK : Type}
  {F : Foreign RK T RZ N Ref Key Ld CK} [DecidableEq Ref] [DecidableEq K] [DecidableEq T]
  [DecidableEq Z] [DecidableEq N] [∀ c, Fintype (RK c)] [∀ c, Nonempty (RK c)] [Fintype A]
  [DecidableEq A] [Nonempty A] [∀ z, Fintype (RZ z)] [∀ z, Nonempty (RZ z)] [Fintype T] [Fintype N]
  {M : Reg (Q3 K T Z)} {dom : Finset Z} {n d : ℕ}

theorem place_det (h : F.Laws d) (s p t) : (F.place s p t).Det := by
  refine Det.bind ?_ ?_
  · cases s.lookup (F.col t); exacts [h.det.2.2.2 _ _, .pure _]
  · rintro (_ | k); exacts [.pure _, (h.det.2.1 _ _).bind fun _ => .pure _]

theorem place_cost {w : Z → ℕ} {a b} (h₁ : ∀ p r, (F.find p r).Cost w a)
    (h₂ : ∀ k t, (F.name k t).Cost w b) (s p t) : (F.place s p t).Cost w (a + b) := by
  refine Cost.bind ?_ ?_
  · cases s.lookup (F.col t); exacts [h₁ _ _, .pure _ _]
  · rintro (_ | k); exacts [.pure _ _, (h₂ _ _).map _]

theorem place_eval (h : F.Laws d) (H₀ s p t x) : evalD H₀ x (F.place s p t) =
    (h.ren H₀).turn ((h.ren H₀).force s p) (.inl t) := by
  have e : ∀ k, evalD H₀ x ((·.elim (.inl t) .inr) <$> F.name k t) = F.swap H₀ k (.inl t) := fun k =>
    evalD_bind (h.det.2.1 k t) _ _ none
  simp only [place, Ren.turn, Ren.force, Laws.ren, Sum.elim_inl]
  cases s.lookup (F.col t) with
  | none =>
    rw [Option.elim, evalD_bind (h.det.2.2.2 _ _) _ _ none, Option.getD_none]
    cases evalD H₀ none (F.find p (F.col t)); exacts [rfl, e _]
  | some k => cases k; exacts [rfl, e _]

variable (m : Mix RK RZ A N M dom) (s : St RK Ref Key) (H : ∀ x : Q2 T N Z, R2 A RZ x)

variable (F) in
noncomputable def slotsE : List (Fin n) → Equiv.Perm (joint (RZ := RZ) RK A N M dom n).W
  | [] => Equiv.refl _
  | j :: l => ((F.slotQ m s j).σ H).trans (slotsE l)

theorem atH_slots (l : List (Fin n)) (f ψ) :
    atH H (F.slots m s l) f ψ = f () (permLin (F.slotsE m s H l) ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons j l ih => rw [slots, atH_bind, op, atH_query, ih]; rfl

theorem slotsE_append (l l' : List (Fin n)) :
    F.slotsE m s H (l ++ l') = (F.slotsE m s H l).trans (F.slotsE m s H l') := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.cons_append, slotsE, ih]; rfl

theorem slotsE_reverse (l : List (Fin n)) : F.slotsE m s H l.reverse = (F.slotsE m s H l).symm := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.reverse_cons, slotsE_append, ih]; rfl

variable (F) in
/-- The work register after `j` steps. -/
noncomputable def workAt (j : ℕ) (o : Option T) (p : Part RK) : Work RZ dom n := fun i =>
  if i.1 < j then o.bind fun t => slotAt (fun z => H (.inr z)) dom (F.place s.2 p t) i else none

theorem get_workAt {j} (hj : j ≤ n) (t p) : ∀ i < j, Work.get (F.workAt (dom := dom) (n := n) s H j (some t) p) i =
    slotAt (fun z => H (.inr z)) dom (F.place s.2 p t) i := fun i hi => by
  simp [Work.get, workAt, hi, show i < n by omega]

theorem slotsE_take (hi : F.Inside dom) (j) (hj : j ≤ n) (w db) :
    F.slotsE m s H ((List.finRange n).take j) ((w, fun _ => none), db) =
      ((w, F.workAt s H j (tOf (m.rgt w)) (view s.1 db)), db) := by
  induction j with
  | zero => simp [slotsE]; funext i; simp [workAt]
  | succ j ih =>
    rw [List.take_succ_eq_append_getElem (by simpa using hj), slotsE_append, Equiv.trans_apply,
      ih (by omega), List.getElem_finRange]
    show ((w, Work.flip _ _ (F.need m s j _) _), db) = _
    congr 2
    simp only [need]
    funext i
    cases tOf (m.rgt w) with
    | none => simp [Work.flip, workAt, Function.update_apply]
    | some t =>
      rw [Option.bind_some, nextQ_eq (place_cost hi.find hi.name ..) (get_workAt s H (by omega) _ _)]
      by_cases e : i.1 = j
      · obtain rfl : i = ⟨j, hj⟩ := Fin.ext e
        simp [Work.flip, workAt, slotAt]
      · rw [Work.flip, Function.update_of_ne fun e' => e (by simp [e'])]
        simp only [workAt, show i.1 < j + 1 ↔ i.1 < j by omega]

/-- The query on the base register with the renamed function. -/
noncomputable def Laws.turnE (h : F.Laws d) : Equiv.Perm (Bas RK (base A M)) :=
  let X := h.ren fun z => H (.inr z)
  Equiv.prodCongrLeft fun db => (m.q (joinH (fun x => H (.inl (X.turn (X.force s.2 (view s.1 db)) x)))
    fun z => H (.inr z))).σ (view s.1 db).total

theorem atH_renamed (h : F.Laws d) (hi : F.Inside dom) (hm : ∀ w x, m.rgt w ≠ some (.inl (.inr x)))
    (f ψ) : atH H (F.renamed (n := 2 * d) m s) f (pad _ ψ) =
      f () (pad _ (swapAt s.1 m.any (permLin (h.turnE m s H) (swapAt s.1 m.any ψ)))) := by
  have sw : ∀ ψ, swapAt s.1 (m.any.ext fun _ => none : Query RK (wide (RZ := RZ) A M dom (2 * d)))
      (pad _ ψ) = pad _ (swapAt s.1 m.any ψ) := swapAt_pad fun _ => rfl
  have all := slotsE_take (n := 2 * d) m s H hi _ le_rfl
  rw [List.take_of_length_le (by simp)] at all
  have sw' : ∀ f ψ, atH H ((COp.swap (β := Unit) (M := wide (RZ := RZ) A M dom (2 * d))
      (D₂ := outerD N M dom) s.1 (.ofQuery (m.any.ext fun _ => none))).run) f (pad _ ψ) =
      f () (pad _ (swapAt s.1 m.any ψ)) := fun f ψ =>
    (atH_perform ..).trans ((Fintype.sum_unique _).trans (congrArg _ (sw ψ)))
  refine (atH_bind ..).trans <| (sw' ..).trans <| (atH_bind ..).trans <| (atH_slots ..).trans <|
    (atH_bind ..).trans <| (atH_query ..).trans <| (atH_bind ..).trans <| (atH_slots ..).trans ?_
  rw [permLin_trans, permLin_trans, permLin_pad (e := h.turnE m s H), sw']
  intro w db
  rw [Equiv.trans_apply, Equiv.trans_apply, all, slotsE_reverse, Equiv.symm_apply_eq, all]
  have e : m.rgt (h.turnE m s H (w, db)).1 = m.rgt w := m.keeps ..
  rw [e]
  refine Prod.ext (Prod.ext (m.reads _ _ _ _ fun c hc => ?_) rfl) rfl
  rcases c with (t | x) | z
  · have hc' : tOf (m.rgt w) = some t := by rw [show m.rgt w = _ from hc]; rfl
    simp only [through, joinH, result]
    erw [hc']
    rw [slotWalk_eq (place_cost hi.find hi.name ..) (get_workAt s H le_rfl _ _),
      iter_eq (place_det h ..) ((place_cost h.depth.2 h.depth.1 ..).mono (by omega)) (.inl t),
      place_eval h]
    rfl
  · exact absurd hc (hm _ _)
  · rfl

end Foreign
end Sylvanite.Quantum
