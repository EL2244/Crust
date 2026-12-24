import KeyMoves.Proof.LoadsTest

/-! # False shifts are rare -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {α : Type} {t : Pos T → Val T} {xs ys : List (Act T)} {o : Order T}

theorem keys_born (h : ys <:+ xs) {g} (e : ((after D C (keysAfter D C t xs) t ys).births g).isSome) : keysAfter D C t ys g = keysAfter D C t xs g := by
  rw [← (keyed_real t h).1, show State.births _ = _ from congrArg Prod.fst (keyed_ledger (real_hosts D C) State.births t rfl (real_enrol t) ys)] at e
  rw [keysAfter_eq, keysAfter_eq, (ledger_keeps h e).2]
/-- The set-up of the request is admitted, and its key is born. -/
def State.Ready (s : State T) (D : Design T) (o : Order T) : Prop := o.su ∈ s.past.admitted ∧ (s.births (D.keyOf o.gen)).isSome
theorem stop_miss (hH : Injective D.H) (h : ys <:+ xs) (r : (after D C (keysAfter D C t xs) t ys).Ready D o) (x e) :
    (stopped D C t x ys).2.1.1.miss D (stopped D C t x ys).2.1.2 t (D.H (.order o), e) =
      (after D C (keysAfter D C t xs) t xs).miss D (keysAfter D C t xs) t (D.H (.order o), e) := by
  obtain ⟨tr, etr⟩ := states_head D C (keysAfter D C t xs) t xs
  have tr := (etr ▸ states_on D C _ t xs).trace.sumAt_eq (t := t) (use := .mask (D.H (.order o))) (part := (·.1.1)) hH (etr ▸ mem_states.2 ⟨ys, h, rfl⟩) r.1
  simp only [State.miss, D.orderOf_H hH, stopped, (keyed_real t h).1, tr]
  exact congrArg (· - _ - _) (keys_born h r.2)
theorem Trace.load_ready (hH : Injective D.H) {tr s p l} (h : Trace D C k tr) (hs : s ∈ tr) (e : (s.place p).loads (D.H (.order o)) = some l) :
    l.order = o ∧ s.Ready D o := by
  obtain ⟨a, -, G, b, c⟩ := h.load_born hH hs _ e
  obtain ⟨K, j, -, seat, -⟩ := h.load_spent hH hs e
  obtain ⟨-, -, -, -, -, x, u, v, -⟩ := h.load_ok hH hs e seat
  cases Word.order.inj (hH a)
  exact ⟨rfl, h.admitted hs u v, by rwa [b, D.keyOf_H hH]⟩
/-- The weights of a request that an honest place has loaded are read only after its salt was drawn. -/
theorem TraceOn.opens_ready (hH : Injective D.H) {st tr s s' p l e x} (h : TraceOn D C k t (st :: tr)) (hs : s ∈ st :: tr)
    (load : (s.place p).loads (D.H (.order o)) = some l) (hs' : s' ∈ st :: tr) (op : Opens D C (D.H (.order o), e) x s') : s'.Ready D o := by
  obtain ⟨r, ⟨out, s₁⟩, c⟩ := op
  cases x <;> simp only [Act.reply, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at r
  case sendVerdict => obtain ⟨rfl, -⟩ := r; cases c.did with | sendVerdict load => exact (h.trace.load_ready hH hs' load).2
  obtain rfl := Word.order.inj (hH r.1)
  obtain rfl := (h.trace.load_ready hH hs load).1
  obtain ⟨s₀, h₀, j, G, -, nc, -, m, -, salt, -, gen, me, -⟩ := h.load_from hs load
  obtain ⟨rfl, -, s₂, h₂, count, ad, G', g, born⟩ := h.trace.salt_from hH h₀ salt
  cases ((h.trace.before h₀).gen _ _ m.gen).symm.trans ((h.trace.before h₂).gen _ _ g)
  cases c.did with | weights drawn =>
  have lt := (drawn nc (List.of_mem_zip me).2).resolve_left (by simp [m.named])
  rcases either_first h₂ hs' with ⟨u, a, b⟩ | ⟨u, a, b⟩ <;> have b := (h.trace.suffix a (by simp)).before b
  · exact ⟨b.admitted ad, by rw [gen, D.keyOf_H hH]; exact isSome_keeps b born⟩
  · exact (lt.not_ge ((b.count _).trans count.le)).elim

/-- A false shift on true points has passed the weights or a blind. -/
theorem false_shift (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h₁ : RowsTrue D C (keysAfter D C t xs) (states D C (keysAfter D C t xs) t xs))
    (h₂ : ¬ LoadsTrue D (keysAfter D C t xs) t (states D C (keysAfter D C t xs) t xs)) :
    (∃ x ys, x :: ys <:+ xs ∧ x.weighs = true ∧ LuckyWeights D C (stopped D C t x ys) t) ∨
    ∃ x ys, x :: ys <:+ xs ∧ x.tests = true ∧ LuckyBlind D (stopped D C t x ys) t := by
  have hH := hD.names
  have h := states_on D C (keysAfter D C t xs) t xs
  obtain ⟨tr, etr⟩ := states_head D C (keysAfter D C t xs) t xs
  have mem {ys} (e : ys <:+ xs) : after D C (keysAfter D C t xs) t ys ∈ _ :: tr := etr ▸ mem_states.2 ⟨ys, e, rfl⟩
  rw [etr] at h h₁ h₂
  simp only [LoadsTrue, not_forall] at h₂
  obtain ⟨s, hs, p, kid, w, ew, x, ex, G, eG, ne⟩ := h₂
  obtain ⟨K, j, seat, G', eG', x', ex', ha, Q, signed, form⟩ := h.trace.work_held hH hs ew
  cases eG.symm.trans eG'; cases ex.symm.trans ex'
  obtain ⟨pre, -, h'⟩ := h.trace.upTo hs
  have H := h'.held hH (.head _) ex ha seat
  replace signed := fun l hl => (h.trace.before hs).signed (signed l hl)
  replace ne (hk : x.kind ≠ .pairs) : ¬ w.shift + (after D C (keysAfter D C t xs) t xs).sumAt D t w.su w.use (·.1.1) 0 = keysAfter D C t xs G.key := by
    rwa [← h.trace.sumAt_eq hH hs (h.trace.admitted hs ex ha), H.zero hD hC hk]
  rcases form with ⟨R, rest, rfl, use, -, size⟩ | ⟨o, rfl, use, su, gen, rfl, hk, -, size⟩
  · obtain ⟨kind, e⟩ := bare_true hD hC h h₁ H.adm signed size
    exact (ne (by simp [← H.frame.2.1, kind]) (by rw [use, e, sub_add_cancel])).elim
  have miss : (after D C (keysAfter D C t xs) t xs).miss D (keysAfter D C t xs) t (D.H (.order o), w.shift) ≠ 0 := fun e => ne hk (by
    simp only [State.miss, D.orderOf_H hH, gen, D.keyOf_H hH, su] at e
    rw [use, ← sub_eq_zero.1 e, sub_add_cancel])
  obtain ⟨v, hv, good⟩ := Com.exists_good H.adm size
  obtain ⟨q, -, -, sg⟩ := h.trace.claim_good hH good (signed v hv)
  obtain ⟨y, ys, out, suf, n, sg, c⟩ := after_began (P := fun s => (q, _) ∈ s.logs.sigs) (by simp) sg
  have suf' := (List.suffix_cons ..).trans suf
  obtain ⟨u, nm, sg⟩ := ((Did.of_val c).sigs sg).resolve_left n
  replace nm := hH nm
  dsimp only at sg
  cases sg <;> simp only [hH.eq_iff, reduceCtorEq, Word.claim.injEq, Word.padded.injEq, false_and, and_false, true_and] at nm
  rename_i name sum K' j' l g own sits load last pass
  obtain ⟨-, -, rfl⟩ := nm
  obtain ⟨e', e⟩ := (h.trace.load_born hH (mem suf') _ load).2.1 _ last
  obtain ⟨rfl, -⟩ := Word.chain.inj (hH e)
  obtain ⟨ord, ready⟩ := h.trace.load_ready hH (mem suf') load
  by_cases z : (after D C (keysAfter D C t xs) t xs).check D (keysAfter D C t xs) t (D.H (.order o), w.shift) = 0
  swap
  · obtain ⟨F, a, b, d⟩ := h₁.lies h.trace o
    refine .inr ⟨_, ys, suf, rfl, q, _, sum, l, w.shift, own, ⟨rfl, (keyed_real t suf').1 ▸ load, last, F, ?_⟩, pass, ?_⟩
    · rw [ord, stopped, statesOf_history t _ suf']
      exact ⟨a, b.trans (keys_born suf' ready.2).symm, fun s m => d s (etr ▸ (states_within suf').subset m)⟩
    · rwa [State.check, stop_miss hH suf' ready]
  obtain ⟨y', ys', out', suf₁, n', ⟨l', own', load', last'⟩, c'⟩ := after_began
    (P := fun s => ∃ l own, (s.place q).loads (D.H (.order o)) = some l ∧ l.last = some (D.H (.chain (D.H (.order o)) w.shift), own)) (by simp) ⟨l, own, load, last⟩
  have op : Opens D C (D.H (.order o), w.shift) y' (after D C (keysAfter D C t xs) t ys') := by
    rcases (Did.of_val c').loads load' with a | ⟨-, -, a⟩ | ⟨v, l₀, own, rfl, -, -, rfl⟩
    · exact (n' ⟨_, _, a, last'⟩).elim
    · cases a.symm.trans last'
    · cases (Word.chain.inj (hH (Prod.mk.inj (Option.some.inj last')).1)).2
      exact ⟨rfl, _, .of_val c'⟩
  obtain ⟨y₂, ys₂, suf₂, op, first⟩ := exists_first (Q := fun y ys => Opens D C (D.H (.order o), w.shift) y (after D C (keysAfter D C t xs) t ys))
    ⟨y', ys', suf₁.trans suf', op⟩
  have suf₃ := (List.suffix_cons ..).trans suf₂
  have ready := h.opens_ready hH (mem suf') load (mem suf₃) op
  refine .inl ⟨y₂, ys₂, suf₂, ?_, _, ⟨op.1, fun a ha => ?_⟩, ?_, ?_⟩
  · have := op.1; cases y₂ <;> first | rfl | cases this
  · obtain ⟨zs, b, d⟩ := mem_history.1 ha
    rw [d, (keyed_real t (((List.suffix_cons ..).trans b).trans suf₃)).1]; exact first _ _ b
  · rwa [stop_miss hH suf₃ ready]
  · rwa [State.check, stop_miss hH suf₃ ready]

theorem loads_rare (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {A : Environment T α} (hA : NoDraw A) {q₂ q₃ : ℕ} (h₂ : Law.Calls Act.weighs A q₂)
    (h₃ : Law.Calls Act.tests A q₃) : ∃ I₀, ∀ I, I₀ ⊆ I → eager I (course D C A)
      (fun b t => RowsTrue D C b.2.1.2 (statesOf b) ∧ ¬ LoadsTrue D b.2.1.2 t (statesOf b)) ≤ q₂ * e₂ + q₃ * e₃ := by
  classical
  choose J hJ using fun n => weights_rare (C := C) hD (upTo Act.weighs A n)
  choose J' hJ' using fun n => exists_cover (G := course D C (upTo Act.tests A n)) (serve_noDraw real_keyed_hosts (upTo_noDraw _ hA n) _ _)
  refine ⟨(range q₂).biUnion J ∪ (range q₃).biUnion J', fun I hI => le_trans (eager_mono fun t b e w => ⟨b, e, ?_⟩) ((eager_or _ _).trans (add_le_add
    (stop_rare h₂ fun n hn => hJ n I ((subset_biUnion_of_mem J (mem_range.2 hn)).trans (subset_union_left.trans hI)))
    (stop_rare h₃ fun n hn => blinds_rare hD hC ((hJ' n).mono ((subset_biUnion_of_mem J' (mem_range.2 hn)).trans (subset_union_right.trans hI))))))⟩
  obtain ⟨xs, a, a₁, -, a₂⟩ := course_val e
  rw [a₁, a₂] at w
  rw [a]; simp only [history_acts]
  exact false_shift hD hC w.1 w.2

end KeyMoves
