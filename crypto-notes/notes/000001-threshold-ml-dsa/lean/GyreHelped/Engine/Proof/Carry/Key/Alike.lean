import GyreHelped.Engine.Proof.Basic
import GyreHelped.Engine.Proof.Hide.Runs
/-! # Plans that send alike until a take, and steps that agree

A plan reads the values of a take only after the take. `Alike n c c'` says that two plans stand at nodes of one kind with the same
values along any inputs with fewer than `n` takes, so that they send the same (`Alike.sends`). A batch before its first take reads
neither of its tapes, and before its second take not the check's tape (`batch_alike_one`, `batch_alike_two`); key generation reads
the values of each take only after it (`keyPlan_alike`). Two helpers' steps on plans at nodes of one kind that send the same are
one step (`stepPlan_congr`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

variable {κ : ℕ} {S α β γ : Type}

/-! ## Alike until a take -/

/-- The two plans stand at nodes of one kind with the same values along any inputs with fewer than `n` takes. -/
inductive Alike : ℕ → Plan κ S α → Plan κ S β → Prop
  | zero (c : Plan κ S α) (c' : Plan κ S β) : Alike 0 c c'
  | deal {n r k : ℕ} {c : Plan κ S α} {c' : Plan κ S β} : Alike n c c' → Alike n (.deal r k c) (.deal r k c')
  | shows {n : ℕ} {v : List (Show S)} {k : List (Fin κ → Fq) → Plan κ S α} {k' : List (Fin κ → Fq) → Plan κ S β} :
      (∀ o, Alike n (k o) (k' o)) → Alike n (.show v k) (.show v k')
  | echo {n : ℕ} {c : Plan κ S α} {c' : Plan κ S β} : Alike n c c' → Alike n (.echo c) (.echo c')
  | take {n : ℕ} {c : Plan κ S α} {c' : Plan κ S β} : Alike n c c' → Alike (n + 1) (.take c) (.take c')
  | list {n : ℕ} {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α} {k' : List Fq[X] → Plan κ S β} :
      (∀ ps, Alike n (k ps) (k' ps)) → Alike n (.list v k) (.list v k')
  | coin {n : ℕ} {t : Tag} {k : Ext Fq → Plan κ S α} {k' : Ext Fq → Plan κ S β} :
      (∀ r, Alike n (k r) (k' r)) → Alike n (.coin t k) (.coin t k')
  | sealed {n : ℕ} {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α} {k' : List Fq[X] → Plan κ S β} :
      (∀ ps, Alike n (k ps) (k' ps)) → Alike n (.sealed v k) (.sealed v k')
  | pass {n : ℕ} (a : α) (b : β) : Alike n (.pass a) (.pass b)
  | stop {n : ℕ} : Alike n .stop .stop

namespace Alike
variable {n m : ℕ} {c : Plan κ S α} {c' : Plan κ S β}
theorem mono (h : Alike n c c') (hm : m ≤ n) : Alike m c c' := by
  induction h generalizing m with
  | zero => rw [Nat.le_zero.1 hm]; exact .zero _ _
  | deal _ ih => exact .deal (ih hm)
  | shows _ ih => exact .shows fun o => ih o hm
  | echo _ ih => exact .echo (ih hm)
  | take _ ih =>
    cases m with
    | zero => exact .zero _ _
    | succ m => exact .take (ih (by omega))
  | list _ ih => exact .list fun o => ih o hm
  | coin _ ih => exact .coin fun o => ih o hm
  | sealed _ ih => exact .sealed fun o => ih o hm
  | pass => exact .pass _ _
  | stop => exact .stop
theorem refl (n : ℕ) (c : Plan κ S α) : Alike n c c := by
  induction c generalizing n with
  | deal r k c ih => exact .deal (ih n)
  | «show» v k ih => exact .shows fun o => ih o n
  | echo c ih => exact .echo (ih n)
  | take c ih =>
    cases n with
    | zero => exact .zero _ _
    | succ n => exact .take (ih n)
  | list v k ih => exact .list fun o => ih o n
  | coin t k ih => exact .coin fun o => ih o n
  | sealed v k ih => exact .sealed fun o => ih o n
  | pass a => exact .pass _ _
  | stop => exact .stop
theorem after (h : Alike n c c') (i : Input κ) : Alike (n - takesIn [i]) (c.after i) (c'.after i) := by
  cases h with
  | zero => rw [Nat.zero_sub]; exact .zero _ _
  | deal h => cases i <;> first | exact h | exact .stop
  | shows h =>
    cases i <;> try exact .stop
    simp only [Plan.after]; split_ifs
    exacts [h _, .stop]
  | echo h => cases i <;> first | exact h | exact .stop
  | take h => cases i <;> first | exact h | exact .stop
  | list h =>
    cases i <;> try exact .stop
    simp only [Plan.after]; split_ifs
    exacts [h _, .stop]
  | coin h => cases i <;> first | exact h _ | exact .stop
  | sealed h =>
    cases i <;> try exact .stop
    simp only [Plan.after]; split_ifs
    exacts [h _, .stop]
  | pass => cases i <;> exact .stop
  | stop => cases i <;> exact .stop
/-- Along any inputs, the plans stay alike for the takes that are left. -/
theorem run (h : Alike n c c') (W : List (Input κ)) : Alike (n - takesIn W) (c.run W) (c'.run W) := by
  induction W generalizing n c c' with
  | nil => exact h
  | cons i W ih =>
    have e : n - takesIn (i :: W) = (n - takesIn [i]) - takesIn W := by
      cases i <;> simp [takesIn] <;> omega
    rw [e]
    exact ih (h.after i)
/-- At a sealed list, the other plan stands at a sealed list of the same values. -/
theorem sealed_eq (h : Alike n c c') {W : List (Input κ)} (hW : takesIn W < n) {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α}
    (hc : c.run W = .sealed v k) : ∃ k', c'.run W = .sealed v k' := by
  have h' := h.run W
  obtain ⟨m, hm⟩ : ∃ m, n - takesIn W = m + 1 := ⟨n - takesIn W - 1, by omega⟩
  rw [hm, hc] at h'
  generalize c'.run W = d at h'
  cases h' with
  | sealed => exact ⟨_, rfl⟩
end Alike

/-- Plans that are alike send the same, with the same covers. -/
theorem Alike.sends {n : ℕ} {c : Plan κ Fq α} {c' : Plan κ Fq β} (h : Alike n c c') {W : List (Input κ)} (hW : takesIn W < n)
    (cv : ℕ → ℕ → Fq) : Hide.sends c cv W = Hide.sends c' cv W := by
  have h' := h.run W
  obtain ⟨m, hm⟩ : ∃ m, n - takesIn W = m + 1 := ⟨n - takesIn W - 1, by omega⟩
  rw [hm] at h'
  unfold Hide.sends
  generalize c.run W = d at h'
  generalize c'.run W = d' at h'
  cases h' <;> rfl

/-- The plan passes only after `m` takes or more. -/
inductive Needs : ℕ → Plan κ S α → Prop
  | zero (c : Plan κ S α) : Needs 0 c
  | deal {m r k : ℕ} {c : Plan κ S α} : Needs m c → Needs m (.deal r k c)
  | shows {m : ℕ} {v : List (Show S)} {k : List (Fin κ → Fq) → Plan κ S α} : (∀ o, Needs m (k o)) → Needs m (.show v k)
  | echo {m : ℕ} {c : Plan κ S α} : Needs m c → Needs m (.echo c)
  | take {m : ℕ} {c : Plan κ S α} : Needs m c → Needs (m + 1) (.take c)
  | list {m : ℕ} {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α} : (∀ ps, Needs m (k ps)) → Needs m (.list v k)
  | coin {m : ℕ} {t : Tag} {k : Ext Fq → Plan κ S α} : (∀ r, Needs m (k r)) → Needs m (.coin t k)
  | sealed {m : ℕ} {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α} : (∀ ps, Needs m (k ps)) → Needs m (.sealed v k)
  | stop {m : ℕ} : Needs m .stop

theorem Needs.mono {m m' : ℕ} {c : Plan κ S α} (h : Needs m c) (hm : m' ≤ m) : Needs m' c := by
  induction h generalizing m' with
  | zero => rw [Nat.le_zero.1 hm]; exact .zero _
  | deal _ ih => exact .deal (ih hm)
  | shows _ ih => exact .shows fun o => ih o hm
  | echo _ ih => exact .echo (ih hm)
  | take _ ih =>
    cases m' with
    | zero => exact .zero _
    | succ m' => exact .take (ih (by omega))
  | list _ ih => exact .list fun o => ih o hm
  | coin _ ih => exact .coin fun o => ih o hm
  | sealed _ ih => exact .sealed fun o => ih o hm
  | stop => exact .stop
theorem needs_bind_any {m : ℕ} (c : Plan κ S α) {k : α → Plan κ S β} (hk : ∀ a, Needs m (k a)) : Needs m (c.bind k) := by
  induction c with
  | deal r n c ih => exact .deal ih
  | «show» v c ih => exact .shows ih
  | echo c ih => exact .echo ih
  | take c ih => exact (Needs.take ih).mono (Nat.le_succ m)
  | list v c ih => exact .list ih
  | coin t c ih => exact .coin ih
  | sealed v c ih => exact .sealed ih
  | pass a => exact hk a
  | stop => exact .stop
theorem Needs.bind {m m' : ℕ} {c : Plan κ S α} (h : Needs m c) {k : α → Plan κ S β} (hk : ∀ a, Needs m' (k a)) :
    Needs (m' + m) (c.bind k) := by
  induction h with
  | zero c => exact needs_bind_any c hk
  | deal _ ih => exact .deal ih
  | shows _ ih => exact .shows ih
  | echo _ ih => exact .echo ih
  | take _ ih => exact .take ih
  | list _ ih => exact .list ih
  | coin _ ih => exact .coin ih
  | sealed _ ih => exact .sealed ih
  | stop => exact .stop
/-- A plan that needs `m` takes has made them where it passes. -/
theorem Needs.takes {m : ℕ} {c : Plan κ S α} (h : Needs m c) {W : List (Input κ)} {a : α} (hW : c.run W = .pass a) :
    m ≤ takesIn W := by
  have step : ∀ {m : ℕ} {c : Plan κ S α}, Needs m c → ∀ i, Needs (m - takesIn [i]) (c.after i) := fun h i => by
    cases h with
    | zero => rw [Nat.zero_sub]; exact .zero _
    | deal h => cases i <;> first | exact h | exact .stop
    | shows h =>
      cases i <;> try exact .stop
      simp only [Plan.after]; split_ifs
      exacts [h _, .stop]
    | echo h => cases i <;> first | exact h | exact .stop
    | take h => cases i <;> first | exact h | exact .stop
    | list h =>
      cases i <;> try exact .stop
      simp only [Plan.after]; split_ifs
      exacts [h _, .stop]
    | coin h => cases i <;> first | exact h _ | exact .stop
    | sealed h =>
      cases i <;> try exact .stop
      simp only [Plan.after]; split_ifs
      exacts [h _, .stop]
    | stop => cases i <;> exact .stop
  induction W generalizing m c with
  | nil =>
    obtain rfl : c = .pass a := hW
    cases h
    exact le_rfl
  | cons i W ih =>
    have := ih (step h i) hW
    have e : takesIn (i :: W) = takesIn [i] + takesIn W := by cases i <;> simp [takesIn] <;> omega
    omega

theorem alike_bind_same {n : ℕ} (c : Plan κ S α) {k : α → Plan κ S β} {k' : α → Plan κ S γ} (hk : ∀ a, Alike n (k a) (k' a)) :
    Alike n (c.bind k) (c.bind k') := by
  induction c generalizing n with
  | deal r m c ih => exact .deal (ih hk)
  | «show» v c ih => exact .shows fun o => ih o hk
  | echo c ih => exact .echo (ih hk)
  | take c ih =>
    cases n with
    | zero => exact .zero _ _
    | succ n => exact .take (ih fun a => (hk a).mono (Nat.le_succ n))
  | list v c ih => exact .list fun o => ih o hk
  | coin t c ih => exact .coin fun o => ih o hk
  | sealed v c ih => exact .sealed fun o => ih o hk
  | pass a => exact hk a
  | stop => exact .stop
/-- A plan that passes only after `m` takes, followed by plans that are alike for `n - m` takes. -/
theorem Needs.alike_bind {m n : ℕ} {c : Plan κ S α} (h : Needs m c) {k : α → Plan κ S β} {k' : α → Plan κ S γ}
    (hk : ∀ a, Alike (n - m) (k a) (k' a)) : Alike n (c.bind k) (c.bind k') := by
  induction h generalizing n with
  | zero c => exact alike_bind_same c hk
  | deal _ ih => exact .deal (ih hk)
  | shows _ ih => exact .shows fun o => ih o hk
  | echo _ ih => exact .echo (ih hk)
  | take _ ih =>
    cases n with
    | zero => exact .zero _ _
    | succ n => exact .take (ih fun a => by simpa using hk a)
  | list _ ih => exact .list fun o => ih o hk
  | coin _ ih => exact .coin fun o => ih o hk
  | sealed _ ih => exact .sealed fun o => ih o hk
  | stop => exact .stop

section Batch
variable [AddCommGroup S] [Module Fq S] (g : Geometry) (pub pub₁ : (Fin g.κ → Fq) →ₗ[Fq] S) (n nC : ℕ) (τ τ' τ₁ τ₁' : ℕ → S)
/-- A batch passes only after its two takes. -/
theorem needs_batch (c : Circ g.κ S α) : Needs 2 (batch g pub n nC τ τ' c) := by
  unfold batch
  split_ifs
  · exact .stop
  refine .deal (.take ?_)
  generalize ([] : List (Show S × (Fin g.κ → Fq))) = log
  induction c generalizing log with
  | ret a =>
    show Needs 1 (check g pub n τ τ' log (.pass a))
    simp only [check_to]
    unfold checkTo
    dsimp only
    split_ifs
    · exact .stop
    · exact .deal (.echo (.take (.zero _)))
  | ask v c ih => exact .shows fun o => ih o _
/-- Before its first take a batch reads nothing that it holds. -/
theorem batch_alike_one (c : Circ g.κ S α) (c₁ : Circ g.κ S β) {α' β' : Type} (k : α → Plan g.κ S α') (k₁ : β → Plan g.κ S β') :
    Alike 1 ((batch g pub n nC τ τ' c).bind k) ((batch g pub₁ n nC τ₁ τ₁' c₁).bind k₁) := by
  unfold batch
  split_ifs
  · exact .stop
  · exact .deal (.take (.zero _ _))
/-- Before its second take a batch does not read the check's tape. -/
theorem batch_alike_two (c : Circ g.κ S α) {α' β' : Type} (k : α → Plan g.κ S α') (k₁ : α → Plan g.κ S β') :
    Alike 2 ((batch g pub n nC τ τ' c).bind k) ((batch g pub n nC τ τ₁' c).bind k₁) := by
  unfold batch
  split_ifs
  · exact .stop
  refine .deal (.take ?_)
  generalize ([] : List (Show S × (Fin g.κ → Fq))) = log
  induction c generalizing log with
  | ret a =>
    show Alike 1 ((check g pub n τ τ' log (.pass a)).bind k) ((check g pub n τ τ₁' log (.pass a)).bind k₁)
    simp only [check_to]
    unfold checkTo
    dsimp only
    split_ifs
    · exact .stop
    · exact .deal (.echo (.take (.zero _ _)))
  | ask v c ih => exact .shows fun o => ih o _
omit [AddCommGroup S] [Module Fq S] in
theorem bind_pass_self (c : Plan κ S α) : c.bind .pass = c := by
  induction c with
  | deal r m c ih => exact congrArg _ ih
  | «show» v c ih => exact congrArg _ (funext ih)
  | echo c ih => exact congrArg _ ih
  | take c ih => exact congrArg _ ih
  | list v c ih => exact congrArg _ (funext ih)
  | coin t c ih => exact congrArg _ (funext ih)
  | sealed v c ih => exact congrArg _ (funext ih)
  | pass a => rfl
  | stop => rfl
/-- A batch on tapes that agree on the takes among the first `t`: alike for `t + 1` takes. -/
theorem batch_alike (t : ℕ) (c : (ℕ → S) → Circ g.κ S α) (h0 : 1 ≤ t → τ = τ₁) (h1 : 2 ≤ t → τ' = τ₁') :
    Alike (t + 1) (batch g pub n nC τ τ' (c τ)) (batch g pub n nC τ₁ τ₁' (c τ₁)) := by
  rw [← bind_pass_self (batch g pub n nC τ τ' (c τ)), ← bind_pass_self (batch g pub n nC τ₁ τ₁' (c τ₁))]
  rcases t with _ | _ | t
  · exact batch_alike_one g pub pub n nC τ τ' τ₁ τ₁' _ _ _ _
  · rw [← h0 le_rfl]; exact batch_alike_two g pub n nC τ τ' τ₁' _ _ _
  · rw [← h0 (by omega), ← h1 (by omega)]; exact .refl _ _
end Batch

/-- Key generation on values that agree on the takes among the first `t` is alike for `t + 1` takes. -/
theorem keyPlan_alike [AddCommGroup S] [Module Fq S] {L : Layer.LockField} (sl : Key.Slots L) (N M h : ℕ) (levels : List ℕ)
    (expandA : Rho → Mat) (pub : (Fin 1 → Fq) →ₗ[Fq] S) (F F' : Key.Forms S N M L.ℓ sl.d) (τ τ' : ℕ → ℕ → S) (t : ℕ)
    (hF : 1 ≤ t → F = F') (hτ : ∀ k, k < t → τ k = τ' k) :
    Alike (t + 1) (.deal 0 0 <| Key.plan sl N M h levels expandA pub F (τ 1) (τ 2) (τ 3) (τ 4))
      (.deal 0 0 <| Key.plan sl N M h levels expandA pub F' (τ' 1) (τ' 2) (τ' 3) (τ' 4)) := by
  unfold Key.plan
  refine .deal (.take ?_)
  rcases t with _ | _ | _ | t
  · exact .zero _ _
  · exact batch_alike_one _ _ _ _ _ _ _ _ _ _ _ _ _
  · rw [← hτ 1 (by omega)]; exact batch_alike_two _ _ _ _ _ _ _ _ _ _
  rw [← hτ 1 (by omega), ← hτ 2 (by omega), ← hF (by omega)]
  refine (needs_batch _ _ _ _ _ _ _).alike_bind fun o => ?_
  cases o with
  | none => exact .stop
  | some o =>
    unfold Key.rest Key.formPlan
    refine .list fun _ => .coin fun δ => .echo <| .list fun ps => ?_
    split_ifs
    swap
    · exact .stop
    refine .sealed fun pr => ?_
    split_ifs
    swap
    · exact .stop
    refine .sealed fun pt => ?_
    rcases t with _ | _ | t
    · exact batch_alike_one _ _ _ _ _ _ _ _ _ _ _ _ _
    · rw [← hτ 3 (by omega)]; exact batch_alike_two _ _ _ _ _ _ _ _ _ _
    · rw [← hτ 3 (by omega), ← hτ 4 (by omega)]; exact .refl _ _

/-- Key generation passes only after its five takes. -/
theorem needs_keyPlan [AddCommGroup S] [Module Fq S] {L : Layer.LockField} (sl : Key.Slots L) (N M h : ℕ) (levels : List ℕ)
    (expandA : Rho → Mat) (pub : (Fin 1 → Fq) →ₗ[Fq] S) (F : Key.Forms S N M L.ℓ sl.d) (τ₁ τ₁' τ₂ τ₂' : ℕ → S) :
    Needs 5 (.deal 0 0 <| Key.plan sl N M h levels expandA pub F τ₁ τ₁' τ₂ τ₂') := by
  unfold Key.plan
  refine .deal (.take ((needs_batch _ _ _ _ _ _ _).bind (m' := 2) fun o => ?_))
  cases o with
  | none => exact .stop
  | some o =>
    unfold Key.rest Key.formPlan
    refine .list fun _ => .coin fun δ => .echo <| .list fun ps => ?_
    split_ifs
    swap
    · exact .stop
    refine .sealed fun pr => ?_
    split_ifs
    swap
    · exact .stop
    exact .sealed fun pt => (needs_batch _ _ _ _ _ _ _).bind (m' := 0) fun _ => .zero _

/-! ## Steps that agree -/

/-- **One step.** Two plans at nodes of one kind, which send the same at a round of shows and at a list, whose dealings are the
same, and whose own values at a sealed list are sent the same (or, when a sealed list arrives, lack an honest helper's entry),
make the same step. -/
theorem stepPlan_congr {p : Setup} {L : Layer.LockField} {Q : Type} {R : Q → Type} (mk : Marks p κ)
    (own : List (Input κ) → List Fq → List Fq) (j : Fin p.M) (cv cv' : ℕ → ℕ → Fq)
    (sent sent' : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) {c : Plan κ Fq α} {c' : Plan κ Fq β} (mv : Move p L)
    (x : Proc p κ) (said : Log p) (hs : Hide.Same c c')
    (hshow : ∀ v k v' k', c = .show v k → c' = .show v' k' →
      (v.mapIdx fun i y => y.value - cv (takesIn x.view - 1) (coversUsed x.view + i)) =
        v'.mapIdx fun i y => y.value - cv' (takesIn x.view - 1) (coversUsed x.view + i))
    (hlist : ∀ v k v' k', c = .list v k → c' = .list v' k' → v.map (·.1) = v'.map (·.1))
    (hdeal : ∀ r k d nm, c = .deal r k d → sent x.dealNamed.length nm ⟨r, k⟩ = sent' x.dealNamed.length nm ⟨r, k⟩)
    (hsend : ∀ v k v' k' m, c = .sealed v k → c' = .sealed v' k' → mv = .send m → x.halted = false →
      mk.ownSend x.view (v.map (·.1)) = own x.view (v'.map (·.1)))
    (hacc : ∀ v k v' k' m Ls, c = .sealed v k → c' = .sealed v' k' → mv = .sealed m Ls →
      mk.ownSend x.view (v.map (·.1)) = own x.view (v'.map (·.1)) ∨
        ∀ f, mk.sealOf = some f → ¬ ∀ a, a ∉ p.Ch → (a, f x.view (Ls a)) ∈ said) :
    stepPlan (Q := Q) (R := R) mk j cv sent c mv x said = stepPlan { mk with ownSend := own } j cv' sent' c' mv x said := by
  unfold stepPlan
  dsimp only
  by_cases hh : x.halted = true
  · rw [if_pos hh, if_pos hh]
  rw [if_neg hh, if_neg hh]
  have hf : x.halted = false := by simpa using hh
  cases c <;> cases c' <;> simp only [Hide.Same] at hs
  case deal.deal r k d r' k' d' =>
    obtain ⟨rfl, rfl⟩ := hs
    cases mv <;> try rfl
    dsimp only
    rw [hdeal r k d _ rfl]
  case show.show v k v' k' =>
    cases mv <;> try rfl
    · dsimp only; rw [hshow v k v' k' rfl rfl]
    · dsimp only; rw [hs]
  case echo.echo => cases mv <;> rfl
  case take.take => cases mv <;> rfl
  case list.list v k v' k' =>
    have e : v = v' := by rw [← zip_unzip_map v, ← zip_unzip_map v', hlist v k v' k' rfl rfl, hs]
    subst e
    cases mv <;> rfl
  case coin.coin t k t' k' =>
    subst hs
    cases mv <;> rfl
  case sealed.sealed v k v' k' =>
    have hl : v.length = v'.length := by simpa using congrArg List.length hs
    cases mv <;> try rfl
    · dsimp only; rw [hsend v k v' k' _ rfl rfl rfl hf]
    · rename_i m Ls
      dsimp only
      rcases hacc v k v' k' m Ls rfl rfl rfl with e | e
      · rw [e, hs, hl]
      · cases hm : mk.sealOf with
        | none => rfl
        | some f => simp only [if_neg fun h : _ ∧ _ => e f hm h.2]
  case pass.pass => cases mv <;> rfl
  case stop.stop => cases mv <;> rfl
end GyreHelped.Engine
