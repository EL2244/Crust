import GyreHelped.Proof.Blame.SimMidJoint
/-! # Public blame, simulation: drawing the rows of the pending attempts

`hEngine` draws an attempt's rows when it prepares the attempt; the joint engine draws them when the wrapped attempt starts.
The kernel `kappa2` draws the rows of the attempts that are still pending. It commutes with each engine call where the
wrapped game answers as the invariant of `SimMidInv` says. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law Plain)
open scoped BigOperators ENNReal

variable {N r : ℕ}

section Fill
variable (A : Mat)

/-- The rows of a new attempt after `D`. -/
def rowsLaw (d : Vec 6 Fq) : PMF (Row → Vec 6 Fq) :=
  (unif (Vec 5 Fq)).bind fun xi => (unif (Vec 6 (ZMod 16))).bind fun u => maskKey.map fun e => drawnRows A d xi u e

/-- Draws the rows of each pending attempt. -/
def fillX : Pending → Hidden → PMF Hidden
  | [], X => PMF.pure X
  | p :: l, X => (fillX l X).bind fun Y => (rowsLaw A p.2).map (update Y p.1)

theorem fillX_update {l : Pending} {id : ℕ × ℕ} (h : id ∉ l.map Prod.fst) (X : Hidden) (ρ : Row → Vec 6 Fq) :
    fillX A l (update X id ρ) = (fillX A l X).map (update · id ρ) := by
  induction l with
  | nil => simp only [fillX, PMF.pure_map]
  | cons p l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [fillX, ih h.2, PMF.bind_map, PMF.map_bind, PMF.map_comp]
    refine congrArg _ (funext fun Y => congrArg (PMF.map · _) (funext fun ρ' => ?_))
    exact update_comm h.1 _ _ _

theorem fillX_pick {l : Pending} (hn : (l.map Prod.fst).Nodup) {id : ℕ × ℕ} {d : Vec 6 Fq} (h : (id, d) ∈ l) (X : Hidden) :
    fillX A l X = (rowsLaw A d).bind fun ρ => (fillX A (l.filter fun p => p.1 ≠ id) X).map (update · id ρ) := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    by_cases e : p.1 = id
    · have hp : p = (id, d) := by
        rcases List.mem_cons.1 h with h | h
        · exact h.symm
        · exact absurd (List.mem_map.2 ⟨_, h, e.symm⟩) hn.1
      subst hp
      have hf : (l.filter fun p => p.1 ≠ id) = l :=
        List.filter_eq_self.2 fun p hp => by
          simp only [ne_eq, decide_eq_true_eq]
          exact fun e' => hn.1 (List.mem_map.2 ⟨p, hp, e'⟩)
      rw [List.filter_cons_of_neg (by simp), hf]
      exact PMF.bind_comm _ _ fun Y ρ => PMF.pure (update Y id ρ)
    · have h' : (id, d) ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd (by rw [← h]) e
        · exact h
      rw [List.filter_cons_of_pos (by simpa using e)]
      simp only [fillX, ih hn.2 h', PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp]
      refine congrArg _ (funext fun ρ => congrArg _ (funext fun Y => congrArg (PMF.map · _) (funext fun ρ' => ?_)))
      exact update_comm (Ne.symm e) _ _ _

theorem fillX_keeps {l : Pending} {id : ℕ × ℕ} (h : id ∉ l.map Prod.fst) (X : Hidden) :
    ∀ Y ∈ (fillX A l X).support, Y id = X id := by
  induction l with
  | nil => intro Y hY; rw [fillX, PMF.mem_support_pure_iff] at hY; rw [hY]
  | cons p l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    intro Y hY
    rw [fillX, PMF.mem_support_bind_iff] at hY
    obtain ⟨Y', hY', hY⟩ := hY
    rw [PMF.mem_support_map_iff] at hY
    obtain ⟨ρ, -, rfl⟩ := hY
    rw [update_of_ne h.1, ih h.2 Y' hY']

/-- **`hEngine`'s state behind the joint engine's**: the pending attempts' rows drawn, and the opened rows. -/
def kappa2 (z : JState) : PMF (Hidden × Opened) := (fillX A z.1.1 z.1.2).map (·, z.2.1.opened)
end Fill

section Calls
variable (expandA : Rho → Mat) (s : Pair) (Γ : Setting N) (held : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)

theorem law_hPrepare (A : Mat) (id : ℕ × ℕ) (B : Batch N r) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r)
    (z : Hidden × Opened) : law ((hEngine (Q := Empty) (R := fun _ => Unit) Γ A held s₁).prepare id B d sg co z) =
      (rowsLaw A d).bind fun ρ => (simPub Γ B sg co).map (·, update z.1 id ρ, z.2) := by
  simp only [hEngine, trueEngine, LowerBounds.Exact.law_bind, LowerBounds.Exact.law_sample, LowerBounds.Exact.law_pure, PMF.bind_bind,
    PMF.pure_bind, rowsLaw, simPub, PMF.bind_map, PMF.map_bind, PMF.map_comp]
  rfl

theorem kcall_prepare (id : ℕ × ℕ) (B : Batch N r) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r)
    (z : JState) : KCall (kappa2 Γ.a.2) (fun e => (hEngine Γ Γ.a.2 held s₁).prepare id B d sg co e)
      ((jEngine Γ.H expandA Γ.a s Γ held).prepare id B d sg co z) z := by
  unfold KCall
  simp only [law_hPrepare, jEngine, kappa2, fillX, LowerBounds.Exact.law_map, LowerBounds.Exact.law_sample, PMF.bind_map,
    PMF.map_bind, PMF.map_comp, Function.comp_def, kPrep]
  rw [PMF.bind_comm (simPub Γ B sg co)]
  refine congrArg _ (funext fun Y => ?_)
  exact PMF.bind_comm _ _ fun ρ p => PMF.pure (p, update Y id ρ, z.2.1.opened)

/-- On the last two rows neither engine learns anything. -/
theorem kcall_late {row : Row} (hrow : row = .rounding ∨ row = .mask) (id : ℕ × ℕ) (B : Batch N r) (t : Attempt N r)
    (j : Fin N) (msg : Bytes) (c : Fin 256 → ℤ) (z : JState) :
    KCall (kappa2 Γ.a.2) (fun e => (hEngine Γ Γ.a.2 held s₁).send id B t j row msg c e)
      ((jEngine Γ.H expandA Γ.a s Γ held).send id B t j row msg c z) z := by
  simp only [hEngine_send]
  refine kcall_sendWith Γ fun _ => ?_
  unfold KCall kappa2
  rcases hrow with rfl | rfl <;>
  · simp only [jOpens, mOpens, learn, openRow, reduceCtorEq, if_false, serve_pure, map_pure, LowerBounds.Exact.law_pure,
      PMF.pure_bind, PMF.bind_map, PMF.map_comp]
    rfl

theorem tryOut_view (H : Bytes → Out) (A : Mat) (d : Vec 6 Fq) (mu : Bytes) (e : Pair) (xi : Vec 5 Fq) (u : Vec 6 (ZMod 16)) :
    (tryOut H A s d mu e xi u).1.1 =
      viewOf A s (image A e) d xi u (Gyre.Online.cOf H mu (rounded d (scaled A xi (image A e) u) u)) := by
  unfold tryOut; dsimp only; split <;> rfl

/-- **The last message of round 1** starts the wrapped attempt, which draws the pending rows. -/
theorem kcall_digits (id : ℕ × ℕ) (B : Batch N r) (t : Attempt N r) (j : Fin N) (msg : Bytes) (c : Fin 256 → ℤ)
    (z : JState) (h : IsLast Γ B t j .digits → (z.1.1.map Prod.fst).Nodup ∧ (id, t.d) ∈ z.1.1 ∧
      ∃ rec, z.2.2.nonces[z.2.1.nonceOf id]? = some rec ∧ rec.k = t.d ∧ rec.spent = false) :
    KCall (kappa2 Γ.a.2) (fun e => (hEngine Γ Γ.a.2 held s₁).send id B t j .digits msg c e)
      ((jEngine Γ.H expandA Γ.a s Γ held).send id B t j .digits msg c z) z := by
  simp only [hEngine_send]
  refine kcall_sendWith Γ fun hl => ?_
  obtain ⟨hn, hp, rec, hrec, hk, hs⟩ := h hl
  have hnot : id ∉ (z.1.1.filter fun p => p.1 ≠ id).map Prod.fst := by simp
  unfold KCall kappa2
  simp only [jOpens, if_true, jStart, hrec, hs, Bool.false_eq_true, if_false, hk, LowerBounds.Exact.law_bind,
    LowerBounds.Exact.law_sample, LowerBounds.Exact.law_pure, PMF.bind_bind, PMF.pure_bind, fillX_update Γ.a.2 hnot,
    fillX_pick Γ.a.2 hn hp, rowsLaw, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, openRow, update_self,
    Option.getD_some, tryOut_view]
  rw [PMF.bind_comm maskKey]
  refine congrArg _ (funext fun xi => ?_)
  rw [PMF.bind_comm maskKey]
  rfl

/-- What the reduction keeps after it opens the wrapped attempt, and the wrapped game's state. -/
theorem law_reveal (id : ℕ × ℕ) (d : Vec 6 Fq) (msg : Bytes) (c : Fin 256 → ℤ) (z : Kept × prep.State)
    {x : prep.AttemptRec} (hx : z.2.attempts[z.1.attemptOf id]? = some x) {rec : prep.NonceRec}
    (hrec : z.2.nonces[x.nonce]? = some rec) (hs : rec.spent = false) (hl : rec.last = some (z.1.attemptOf id)) :
    mOpens Γ.H expandA Γ.a s Γ id d msg c .nonce z = pure (toRow x.view.2.1,
      { z.1 with opened := update z.1.opened id fun
        | .digits => z.1.opened id .digits
        | .nonce => some (toRow x.view.2.1)
        | .rounding => some (x.view.2.2 - 2 • Γ.a.2.app x.view.2.1 + 16 • scale c Γ.t)
        | .mask => x.rel.map fun m => toRow (modq m) },
      { z.2 with
        nonces := z.2.nonces.set x.nonce { rec with spent := true },
        log := (if x.rel.isSome then [(x.msg, x.sig)] else []) ++ z.2.log,
        stopped := z.2.stopped || x.stops }) := by
  unfold mOpens
  simp only [learn, serve_seq, serve_call, wHost, Wrapped.Prep.parties, hx, hrec, hs, hl, and_self, if_true, pure_bind,
    serve_pure, map_pure, update_self, Option.getD_some]
  rfl

theorem add_sub_sub_add {G : Type} [AddCommGroup G] (x y w : G) : x = x + y - w - y + w := by abel

/-- **The last message of round 2** opens the wrapped attempt, whose view gives the rows that were drawn. -/
theorem kcall_nonce (ht : Γ.t = image Γ.a.2 s) (id : ℕ × ℕ) (B : Batch N r) (t : Attempt N r) (j : Fin N) (msg : Bytes)
    (c : Fin 256 → ℤ) (z : JState) (h : IsLast Γ B t j .nonce → id ∉ z.1.1.map Prod.fst ∧
      ∃ rec xi u e m, z.2.2.nonces[z.2.1.nonceOf id]? = some rec ∧ rec.spent = false ∧ rec.last = some (z.2.1.attemptOf id) ∧
        z.1.2 id = drawnRows Γ.a.2 t.d xi u e ∧
        z.2.2.attempts[z.2.1.attemptOf id]? = some ⟨z.2.1.nonceOf id, m, (tryOut Γ.H Γ.a.2 s t.d (Γ.mu m) e xi u).1.1,
          (tryOut Γ.H Γ.a.2 s t.d (Γ.mu m) e xi u).1.2, (tryOut Γ.H Γ.a.2 s t.d (Γ.mu m) e xi u).2, false⟩ ∧
        z.2.1.opened id .digits = some (drawnRows Γ.a.2 t.d xi u e .digits) ∧
        c = Gyre.Online.cOf Γ.H (Γ.mu m) (rounded t.d (scaled Γ.a.2 xi (image Γ.a.2 e) u) u)) :
    KCall (kappa2 Γ.a.2) (fun e => (hEngine Γ Γ.a.2 held (modq s.1)).send id B t j .nonce msg c e)
      ((jEngine Γ.H expandA Γ.a s Γ held).send id B t j .nonce msg c z) z := by
  simp only [hEngine_send]
  refine kcall_sendWith Γ fun hl => ?_
  obtain ⟨hn, rec, xi, u, e, m, hrec, hs, hlast, hX, hx, ho, hc⟩ := h hl
  have hv := view_true Γ ht t.d xi u e c
  rw [trueSum_ne _ _ (row := .digits) (by decide), trueSum_ne _ _ (row := .rounding) (by decide)] at hv
  have hN : truthOf (modq s.1) (drawnRows Γ.a.2 t.d xi u e .nonce) .nonce c = toRow (xi + 8 • scale c (modq s.1)) := by
    rw [truthOf, show rowChal .nonce c = c from if_pos rfl, drawnRows, toRow_add]
  have hview : (tryOut Γ.H Γ.a.2 s t.d (Γ.mu m) e xi u).1.1 = viewOf Γ.a.2 s (image Γ.a.2 e) t.d xi u c := by
    rw [tryOut_view, hc]
  have hrel : (tryOut Γ.H Γ.a.2 s t.d (Γ.mu m) e xi u).1.2 =
      if Passes t.d Γ.t c (viewOf Γ.a.2 s (image Γ.a.2 e) t.d xi u c) then some e.1 else none := by
    rw [ht, hc]; unfold tryOut; dsimp only; split <;> rfl
  have hR : drawnRows Γ.a.2 t.d xi u e .rounding = (viewOf Γ.a.2 s (image Γ.a.2 e) t.d xi u c).2.2 -
      2 • Γ.a.2.app (viewOf Γ.a.2 s (image Γ.a.2 e) t.d xi u c).2.1 + 16 • scale c Γ.t := by
    rw [← hv]
    exact add_sub_sub_add _ _ _
  have hopen : openRow Γ (modq s.1) id t.d c (drawnRows Γ.a.2 t.d xi u e) z.2.1.opened .nonce =
      update z.2.1.opened id fun
        | .digits => z.2.1.opened id .digits
        | .nonce => some (toRow (viewOf Γ.a.2 s (image Γ.a.2 e) t.d xi u c).2.1)
        | .rounding => some ((viewOf Γ.a.2 s (image Γ.a.2 e) t.d xi u c).2.2 -
            2 • Γ.a.2.app (viewOf Γ.a.2 s (image Γ.a.2 e) t.d xi u c).2.1 + 16 • scale c Γ.t)
        | .mask => (if Passes t.d Γ.t c (viewOf Γ.a.2 s (image Γ.a.2 e) t.d xi u c) then some e.1 else none).map
            fun m => toRow (modq m) := by
    refine congrArg (update z.2.1.opened id) (funext fun row => ?_)
    cases row with
    | digits => rfl
    | nonce => exact congrArg some hN
    | rounding => exact congrArg some hR
    | mask =>
      show (if Passes t.d Γ.t c (Γ.view t.d c ((z.2.1.opened id .digits).getD 0) _ _) then _ else _) = _
      rw [ho, Option.getD_some]
      have hv' : Γ.view t.d c (drawnRows Γ.a.2 t.d xi u e .digits)
          (truthOf (modq s.1) (drawnRows Γ.a.2 t.d xi u e .nonce) .nonce c) (drawnRows Γ.a.2 t.d xi u e .rounding) =
          viewOf Γ.a.2 s (image Γ.a.2 e) t.d xi u c := hv
      rw [hv']
      split <;> rfl
  unfold KCall kappa2
  rw [jOpens, if_neg (by decide), law_reveal expandA s Γ id t.d msg c z.2 hx hrec hs hlast]
  simp only [map_pure, LowerBounds.Exact.law_pure, PMF.pure_bind, PMF.bind_map, PMF.map_comp, hview, hrel]
  refine bind_congr_support _ fun Y hY => ?_
  simp only [Function.comp_def, fillX_keeps Γ.a.2 hn z.1.2 Y hY, hX, hopen, update_self, Option.getD_some]
end Calls

end GyreHelped.Blame
