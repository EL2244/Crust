import Stateless.Steps.Proof.Realizes.Lock.Opener
/-! # Two runs in step: an evaluator checks the two other proofs -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common Eval
open Nunatak.Engine (B64 FinalPair decodeTag)
open Stateless.Sessions (Pieces Book label)

variable {P : Setup} {X : Fix P} {Memo τ : Type} {s : Sess} {mu : Bytes} {y : Place} {slots : ℕ → Slots}
  {D : Recs P} {z : Notes} {a a₁ : St P} {b b₁ : St P × Book} {d : Delivery P} {old old' msg msg' : Msgs P} {w u : Run P Unit}
  {w' u' : Run P Shown} {inbox inbox' : Place → Option (Payload P)}
variable (X) in
/-- The check of the proof of `J` as the other evaluator, on its message `c`. -/
def SawOther (F : Pieces) (σ : St P) (s : Sess) (mu : Bytes) (y : Place) (u : Run P Memo) (c : Body P)
    (v : B64 × FinalPair P.F × Coins P) : Prop := s.party (across y) = X.J →
  X.Viewed σ (across y) (u.views (s.C.E + 1)) (u.views 0) (pairKey s) c.1 v.1 ∧ X.Seconded σ.T (pairKey s) (u.views 0) v.1 c.2.1
    (openerSide₂ s (across y) (X.r F s (label mu)) (u.mine + u.theirs) u.theirs) v.2.1 v.2.2
variable (X) in
/-- The check of the proof of `J` as the dealer, on its message `c`. -/
def SawDealer (F : Pieces) (σ : St P) (s : Sess) (mu : Bytes) (y : Place) (u : Run P Memo) (c : Body P) (VD : B64)
    (v : FinalPair P.F × Coins P) : Prop := s.S.D = X.J →
  if y = 1 then X.Firsted σ.T (.seed s.S.E₂) VD v.2 (dealerSide s true (halfE F X.A s (label mu) y u)) v.1
  else X.Seconded σ.T (.seed s.S.E₁) (u.views 0) VD c.2.1 (dealerSide s false (halfE F X.A s (label mu) y u)) v.1 v.2

section Checks
variable (hX : X.Ok) (h₂ : X.ProofSpecs) (R : X.Ready D z a b s mu y (s.C.E + 2) slots d old old' w w' inbox inbox') (hy : y ≠ 0)
  (c : X.Cars a b.1 s w.views slots y (s.C.E + 2) msg msg')
  (S : Sums X.one.F X.A s (label mu) (X.r X.one.F s (label mu)) y (s.C.E + 2) u msg)
  (S' : Sums X.two.F X.A s (label mu) (X.r X.two.F s (label mu)) y (s.C.E + 2) u' msg')
include hX h₂ R hy c S S'
/-- The second verifier's step on the other evaluator's proof. -/
theorem Ready.checkOther (v : u.views = w.views) (v' : u'.views = w.views) : X.Sync Calm a b
    (core (.secondE (across y) (u.views (s.C.E + 1)) (u.views 0) (pairKey s) (msg (s.C.E + 1) (across y) y).1
      (msg (s.C.E + 1) (across y) y).2.1 (openerSide₂ s (across y) (X.r X.one.F s (label mu)) (u.mine + u.theirs) u.theirs)))
    (core (.secondE (across y) (u'.views (s.C.E + 1)) (u'.views 0) (pairKey s) (msg' (s.C.E + 1) (across y) y).1
      (msg' (s.C.E + 1) (across y) y).2.1 (openerSide₂ s (across y) (X.r X.two.F s (label mu)) (u'.mine + u'.theirs) u'.theirs)))
    fun p p' a' b' => p = p' ∧ X.SawOther X.one.F a' s mu y u (msg (s.C.E + 1) (across y) y) p ∧
      X.SawOther X.two.F b' s mu y u' (msg' (s.C.E + 1) (across y) y) p := by
  have t := R.inv.twins
  have hJ := R.started.honest
  have due : s.Due (s.C.E + 1) (across y) y := Sess.due_one.2 (across_ne y)
  have k := c _ (Nat.lt_succ_self _) _ _ (.inr rfl) due
  unfold SawOther
  rw [v, v']
  by_cases ho : s.party (across y) = X.J
  · obtain ⟨e₁, e₂⟩ := c.held hy ho le_rfl le_rfl
    have p := S.mine
    have p' := S'.mine
    have q := S.theirs
    have q' := S'.theirs
    rw [min_eq_right (by omega), ← Ico_add_one_right_eq_Icc] at p p'
    rw [min_self] at q q'
    rw [← k.2.2.held (holds_iff.2 (.inl ho)), show u'.mine = u.mine from p'.trans (e₁.symm.trans p.symm), show u'.theirs = u.theirs by rw [q, q', e₂],
      show X.r X.two.F s (label mu) = X.r X.one.F s (label mu) from (hX.r_eq (across_ne_zero y) ho).symm]
    exact ((h₂ a b t).otherHeld _ _ _ _ _ _ _ ((pairKey_held hy).2 (.inr ho))).imp fun p p' a' b' went q =>
      ⟨q.1, fun _ => ⟨q.2.1, q.2.2.2⟩, fun _ => ⟨q.2.2.1, went.twins.T ▸ q.2.2.2⟩⟩
  · have hid : ¬ (pairKey s).HeldBy X.J := fun e => ((pairKey_held hy).1 e).elim hJ ho
    obtain ⟨f, f'⟩ := R.inv.carried R.blank R.started.length R.drewA.hist (Nat.le_succ _) due (not_holds ho hJ) k.1 k.2.1
    obtain ⟨VP, _, _, _, e, g⟩ := f.opener R.started.valid hy hJ ho (fun j hj x x' i d => (c j hj x x' i d).1) S
    obtain ⟨VP', _, _, _, e', g'⟩ := f'.opener R.started.valid hy hJ ho (fun j hj x x' i d => (c j hj x x' i d).2.1) S'
    obtain rfl : VP = VP' := by
      rw [Viewed, if_neg hid] at e e'
      exact Option.some.inj (e.1.symm.trans (t.T ▸ e'.1))
    have k := fun i j j' => (h₂ a b t).otherKept (across y) (w.views (s.C.E + 1)) (msg (s.C.E + 1) (across y) y).1
      (msg' (s.C.E + 1) (across y) y).1 _ _ _ i j j' g g'
    exact (k hid rfl rfl e e').imp fun p p' _ _ _ q => ⟨q, (absurd · ho), (absurd · ho)⟩
/-- The step on the dealer's proof, at later states. -/
theorem Ready.checkDealer (dA : X.Drew a s mu y (s.C.E + 2) slots u) (dB : X.Drew b.1 s mu y (s.C.E + 2) slots u')
    (v : u.views = w.views) (v' : u'.views = w.views) (went : X.Went Calm a b a₁ b₁) {VD : B64}
    (e : a₁.T (.pub (.prover 0 (w.views (s.C.E + 1)) none)) = some VD) :
    X.SyncO Calm a₁ b₁ (Eval.checkDealer X.one.F X.A s (label mu) y VD (msg (s.C.E + 1) 0 y) u)
      (Eval.checkDealer X.two.F X.A s (label mu) y VD (msg' (s.C.E + 1) 0 y) u') fun p p' a' b' => p = p' ∧
        X.SawDealer X.one.F a' s mu y u (msg (s.C.E + 1) 0 y) VD p ∧ X.SawDealer X.two.F b' s mu y u' (msg' (s.C.E + 1) 0 y) VD p := by
  have hJ := R.started.honest
  have val := R.started.valid
  have due : s.Due (s.C.E + 1) 0 y := Sess.due_one.2 hy.symm
  have k := (c _ (Nat.lt_succ_self _) _ _ (.inr rfl) due).2.2
  have got := S.got
  have got' := S'.got
  rw [min_eq_right (by omega)] at got got'
  have spec := h₂ a₁ b₁ went.twins
  unfold Eval.checkDealer SawDealer
  rw [v, v']
  by_cases ho : s.party (across y) = X.J
  · have hD := dealer_honest val (across_ne_zero y) ho
    have f (c' : y = 2) (j) (hj : j < s.C.E + 1) := R.dealer c hD (hj.trans (Nat.lt_succ_self _))
      (c' ▸ (Sess.due_low (by omega)).2 (.inl ⟨rfl, rfl⟩))
    obtain ⟨g, g'⟩ := R.dealer c hD (Nat.lt_succ_self _) due
    obtain ⟨⟨VD₁, ms, cs, e₁, p, k₁, k₂⟩, -⟩ := g.dealer hy hJ
    obtain ⟨⟨VD₂, ms', cs', e₂, p', k₁', k₂'⟩, -⟩ := g'.dealer hy hJ
    obtain rfl : VD = VD₁ := Option.some.inj (e.symm.trans (went.one.later.T _ _ e₁))
    obtain rfl : VD = VD₂ := Option.some.inj (e.symm.trans (went.twins.T ▸ went.two.later.T _ _ e₂))
    have hid : ¬ ((KeyName.seed s.S.E₂).HeldBy X.J ∧ (KeyName.seed s.S.E₁).HeldBy X.J) := fun i => by
      rcases place_cases hy with rfl | rfl
      exacts [i.1 ho, i.2 ho]
    obtain ⟨_, q⟩ := (p.mono went.one.later).2.2 hid
    obtain ⟨_, q'⟩ := (p'.mono went.two.later).2.2 hid
    have T (i : Bool) : dealerSide s i (halfE X.one.F X.A s (label mu) y u) =
        dealerSide s i (X.canon X.one.F a.2.S s (label mu) w.views (s.C.E + 1) y) := val.tables_congr fun k i i' => by
      rw [dA.eq_canon (G := X.one) hy (by omega) got (fun c' j hj => v ▸ c' ▸ (f c' j hj).1) i', v]
    have T' (i : Bool) : dealerSide s i (halfE X.two.F X.A s (label mu) y u') =
        dealerSide s i (X.canon X.two.F b.1.2.S s (label mu) w.views (s.C.E + 1) y) := val.tables_congr fun k i i' => by
      rw [dB.eq_canon (G := X.two) hy (by omega) got' (fun c' j hj => v' ▸ c' ▸ (f c' j hj).2) i', v']
    simp only [hD, false_imp_iff, and_true]
    rw [T, T, T', T']
    rcases place_cases hy with rfl | rfl
    · rw [if_pos rfl, if_pos rfl, ← k.coins, k₁ rfl]
      have k := fun i j => spec.firstKept _ _ _ i j q q'
      exact .map ((k (not_not.2 ho) rfl).imp fun _ _ _ _ _ i => by rw [i])
    · rw [if_neg (by decide), if_neg (by decide), k₂ rfl, k₂' rfl]
      have k := fun i j j' => spec.secondKept _ _ _ i j j' q q'
      exact .lift (k (not_not.2 ho) rfl rfl)
  · have both := both_honest hy hJ ho
    rw [← show halfE X.one.F X.A s (label mu) y u = halfE X.two.F X.A s (label mu) y u' from hX.halfE_eq hy ho dA dB (v'.trans v.symm)
      fun i => (got i).trans ((c.dealt both i (by omega) le_rfl).trans (got' i).symm), ← k.coins, ← (k.dealer both.1 both.2 rfl).2.1]
    split_ifs
    · exact .map ((spec.firstHeld (.seed _) _ _ _ both.2).imp fun _ _ _ _ i q => ⟨by rw [q.1], fun _ => q.2, fun _ => i.twins.T ▸ q.2⟩)
    · exact .lift ((spec.secondHeld (.seed _) _ _ _ _ both.1).imp fun _ _ _ _ i q => ⟨q.1, fun _ => q.2, fun _ => i.twins.T ▸ q.2⟩)
end Checks

theorem SawOther.mono {F} {σ σ' : St P} {u : Run P Memo} {c v} (h : X.SawOther F σ s mu y u c v) (l : Later σ σ') :
    X.SawOther F σ' s mu y u c v := fun k => ⟨(h k).1.mono l, (h k).2.mono l.T⟩
theorem SawDealer.mono {F} {σ σ' : St P} {u : Run P Memo} {c VD v} (h : X.SawDealer F σ s mu y u c VD v) (l : Later σ σ') :
    X.SawDealer F σ' s mu y u c VD v := fun k => by
  have := h k
  split_ifs at this ⊢ <;> exact this.mono l.T
theorem shape_told (h : B64) (p : FinalPair P.F) (x : Place) :
    shape s (s.C.E + 2) y x ((0, 0, 0, h, p, 0, 0) : Body P) = (0, 0, 0, h, p, 0, 0) := by simp [shape, funext_iff]
/-- One game's half of the record of reply `E + 2`. -/
theorem Own.of_checks {G : Game P Memo τ} {σ σ' : St P} {u : Run P Memo} {VP VD : B64} {cO cD : Coins P} (v : s.Valid) (hy : y ≠ 0)
    (hJ : s.party y ≠ X.J) (l : Calm σ σ') (S : Sums G.F X.A s (label mu) (X.r G.F s (label mu)) y (s.C.E + 2) u msg)
    (eO : σ'.T (.pub (.verdict VP cO)) = some u.hashO) (kO : X.SawOther G.F σ' s mu y u (msg (s.C.E + 1) (across y) y) (VP, u.pairO, cO))
    (eD : σ'.T (.pub (.prover 0 (u.views (s.C.E + 1)) none)) = some VD) (eU : σ'.T (.pub (.used cD)) = some u.hashD)
    (kD : X.SawDealer G.F σ' s mu y u (msg (s.C.E + 1) 0 y) VD (u.pairD, cD))
    (told : msg (s.C.E + 2) y (across y) = (0, 0, 0, u.hashD, u.pairD, 0, 0))
    (f : s.S.D ≠ X.J → X.From G σ s mu u.views (s.C.E + 1) 0 y (msg (s.C.E + 1) 0 y))
    (mac : u.macD = (msg (s.C.E + 1) 0 y).2.2.2.2.2.1) (tags : u.tags = fun i p =>
      (decodeTag ((msg (s.C.E + 1) 0 y).2.2.2.2.2.2 (Fin.ofNat 64 (s.list.idxOf i)) p)).getD 0) : X.Own G σ' s mu y (s.C.E + 2) u msg := by
  refine ⟨S.got, fun _ => S.theirs, fun _ => S.mine, fun _ => S.shares, (absurd · hy), (absurd · hy), fun _ _ => by omega,
    (absurd · hy), fun _ _ => ⟨VP, cO, eO, kO⟩, fun _ _ => ⟨VD, cD, eD, eU, kD⟩, fun _ _ => told, fun _ _ hD => ?_,
    fun _ _ => by omega, fun _ _ => by omega⟩
  obtain ⟨-, p, q, r⟩ := (f hD).dealer hy hJ
  rw [l.S, l.etas_eq]
  refine ⟨mac.trans p, fun k i hi => funext fun j => ?_, r⟩
  simp only [tags, q, Option.getD_some, k, (v.place hi).1, (v.place hi).2, and_self, if_true]

/-- **Reply `E + 2` of an evaluator.** -/
theorem verifierSpec (hX : X.Ok) (h₁ : X.OpSpecs) (h₂ : X.ProofSpecs) (h₃ : X.CarSpec) : X.VerifierSpec := by
  intro D z a b s mu y n slots d old old' w w' inbox inbox' R ⟨hy, hn⟩ _ _
  subst hn
  have v := R.started.valid
  have hJ := R.started.honest
  unfold speak
  rw [if_neg hy, if_neg hy, if_pos le_rfl, if_pos le_rfl, R.blank]
  change X.SyncO _ a b (early _ _ s _ (X.r X.one.F s (label mu)) y _ inbox w) (early _ _ s _ (X.r X.two.F s (label mu)) y _ inbox' w') _
  unfold early
  rw [if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _), if_neg (by omega), if_neg (by omega), verifier_eq, verifier_eq]
  refine SyncO.moves (R.body _ fun so => R.body _ fun s₀ => ?_)
  have se : Sealed s y (s.C.E + 2) inbox inbox' := fun j x e due => by
    obtain rfl : j = s.C.E + 1 := by omega
    have := Sess.due_one.1 due
    by_cases hx : x = 0
    · exact hx ▸ s₀
    · exact (show x = across y by clear * - hy hx this; revert x y; decide) ▸ so
  have cars (out out') : X.Cars a b.1 s w.views slots y (s.C.E + 2) (extend s old (s.C.E + 2) y inbox out)
      (extend s old' (s.C.E + 2) y inbox' out') := h₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ out out' R se
  have due : s.Due (s.C.E + 1) (across y) y := Sess.due_one.2 (across_ne y)
  have due₀ : s.Due (s.C.E + 1) 0 y := Sess.due_one.2 hy.symm
  have last {σ c} (k : X.Car σ s w.views slots (s.C.E + 1) (across y) y c) : OpensAt s (s.C.E + 1) c.1 :=
    k.shaped ▸ opensAt_shape (across_ne_zero y) (by omega) _
  have S (out) {u : Run P Unit} := @Sums.check _ _ _ _ _ _ _ _ _ u _ (R.sums (out := out) (out' := out) hy).1
    (last (cars out out _ (Nat.lt_succ_self _) _ _ (.inr rfl) due).1)
  have S' (out) {u : Run P Shown} := @Sums.check _ _ _ _ _ _ _ _ _ u _ (R.sums (out := out) (out' := out) hy).2
    (last (cars out out _ (Nat.lt_succ_self _) _ _ (.inr rfl) due).2.1)
  simp only [extend_in] at S S'
  have one := R.checkOther hX h₂ hy (cars inbox inbox)
    (S inbox (u := { w with theirs := w.theirs + (bodyOf (inbox (across y))).1 }) rfl rfl rfl rfl rfl)
    (S' inbox (u := { w' with theirs := w'.theirs + (bodyOf (inbox' (across y))).1 }) rfl rfl rfl rfl rfl) rfl R.views
  have two {a₁ b₁} := @Ready.checkDealer _ _ _ _ _ _ _ _ _ a₁ _ b₁ _ _ _ _ _ _ _ _ _ _ _ hX h₂ R hy (cars inbox inbox)
    (S inbox (u := { w with theirs := w.theirs + (bodyOf (inbox (across y))).1 }) rfl rfl rfl rfl rfl)
    (S' inbox (u := { w' with theirs := w'.theirs + (bodyOf (inbox' (across y))).1 }) rfl rfl rfl rfl rfl)
    ⟨R.drewA.1, R.drewA.2, R.drewA.3⟩ ⟨R.drewB.1, R.drewB.2, R.drewB.3⟩ rfl R.views
  have kO := (cars inbox inbox _ (Nat.lt_succ_self _) _ _ (.inr rfl) due₀).2.2
  have fD (hD : s.S.D ≠ X.J) := R.dealer (cars inbox inbox) hD (Nat.lt_succ_self _) due₀
  rw [extend_in, extend_in] at one kO fD
  simp only [extend_in] at two
  unfold checking
  refine SyncO.bind (.lift one) ?_
  rintro p _ a₁ b₁ w₁ ⟨rfl, sO, sO'⟩
  refine SyncO.bind (.lift ((h₁ _ _ w₁.twins).1.ro _)) ?_
  rintro hashO _ a₂ b₂ w₂ ⟨rfl, eO⟩
  rw [congrFun R.views (s.C.E + 1)]
  refine SyncO.bind (.lift ((h₁ _ _ w₂.twins).1.ro _)) ?_
  rintro VD _ a₃ b₃ w₃ ⟨rfl, eD⟩
  refine SyncO.bind (two (w₁.trans (w₂.trans w₃)) eD) ?_
  rintro q _ a₄ b₄ w₄ ⟨rfl, sD, sD'⟩
  refine SyncO.bind (.lift ((h₁ _ _ w₄.twins).1.ro _)) ?_
  rintro hashD _ a₅ b₅ w₅ ⟨rfl, eU⟩
  refine SyncO.bind (.need w₅.twins ?_) ?_
  · by_cases hD : s.S.D = X.J
    · rw [kO.held (holds_iff.2 (.inl hD))]
    · simp only [((fD hD).1.dealer hy hJ).2.2.1, ((fD hD).2.dealer hy hJ).2.2.1, Option.isSome_some]
  rintro _ _ a₆ b₆ w₆ -
  have k₅ := w₅.trans w₆
  have k₄ := w₄.trans k₅
  have k₃ := w₃.trans k₄
  have k₂ := w₂.trans k₃
  have k₁ := w₁.trans k₂
  have t := w₆.twins
  have told {old inbox} : extend s old (s.C.E + 2) y inbox (toOne (across y) (.sealed (0, 0, 0, hashD, q.1, 0, 0))) (s.C.E + 2) y
      (across y) = (0, 0, 0, hashD, q.1, 0, 0) := by rw [extend_out, toOne, if_pos rfl, bodyOf_sealed, shape_told]
  refine .pure t ⟨⟨rfl, rfl, rfl, Calm.chan_eq k₁.one⟩, ⟨rfl, rfl, rfl, Calm.chan_eq k₁.two⟩, se, fun x => ?_, ⟨rfl, rfl, rfl, rfl⟩,
    .of_checks v hy hJ k₁.one (S _ rfl rfl rfl rfl rfl) (k₃.one.later.T _ _ eO) (by rw [extend_in]; exact sO.mono k₂.one.later)
      (k₄.one.later.T _ _ eD) (w₆.one.later.T _ _ eU) (by rw [extend_in]; exact sD.mono k₅.one.later) told
      (fun hD => by rw [extend_in]; exact (fD hD).1) (by rw [extend_in]) (by rw [extend_in]),
    .of_checks v hy hJ k₁.two (S' _ rfl rfl rfl rfl rfl) (t.T ▸ k₃.one.later.T _ _ eO)
      (by rw [extend_in]; exact sO'.mono k₂.two.later) (t.T ▸ R.views ▸ k₄.one.later.T _ _ eD) (t.T ▸ w₆.one.later.T _ _ eU)
      (by rw [extend_in]; exact sD'.mono k₅.two.later) told (fun hD => by rw [extend_in]; exact R.views ▸ (fD hD).2)
      (by rw [extend_in]) (by rw [extend_in]),
    R.views.symm, fun j hj x k => (cars _ _ j hj _ _ (.inr rfl) k).2.2, fun j hj x k => ?_,
    fun _ _ => ⟨rfl, rfl, rfl, rfl, fun ho => ?_, fun hD => ?_⟩⟩
  · have : s.Due (s.C.E + 2) y x ↔ x = across y := by rw [Sess.due_two]; clear * - hy; revert x y; decide
    simp only [this, Said.only, toOne]
    split_ifs
    exacts [⟨_, _, rfl, rfl⟩, ⟨rfl, rfl⟩]
  · rcases hj.lt_or_eq with lt | rfl
    · exact (cars _ _ j lt _ _ (.inl rfl) k).2.2
    · rw [extend_out, extend_out]; exact .rfl
  · exact (kO.dealer (both_honest hy hJ ho).1 (both_honest hy hJ ho).2 rfl).2.2
  · rw [kO.held (holds_iff.2 (.inl hD))]
end Stateless.Steps.Ops.Fix
