import MoulinUnaided.Proof.Core.Commit
import MoulinUnaided.Proof.Core.Check
/-! # The test at loading -/
noncomputable section
namespace MoulinUnaided.Core
open Common Moulin Finset Classical Function
open scoped ENNReal
variable {O : Table} {Q : Caps} {J : Joint} {sid : ℕ} {D : Auth} {dw : Slot → Fin 768 → Fp} {τ : Finset F}
  {old : ℕ} {k : Size} {pub : Slot → Digits}

/-- The state after the test, where the batch is at the stage `st`. -/
def Joint.loaded (J : Joint) (sid old : ℕ) (k : Size) (pub : Slot → Digits) (st : BatchStage) (x : Auth) : Joint :=
  ⟨J.p.setBatch sid (old, k, pub, st), J.n.guess x, J.s, J.box⟩
section
variable (hb : J.p.batch sid = some (old, k, pub, .started)) (st : BatchStage) (x : Auth)
include hb
theorem Joint.size_loaded (i : ℕ) : (J.loaded sid old k pub st x).size i = J.size i := by
  by_cases e : i = sid
  · subst e; rw [Joint.size_of hb]; exact Joint.size_of (update_self ..)
  · simp only [Joint.size, Joint.loaded, Public.setBatch, update_of_ne e]
theorem Joint.held_loaded : (J.loaded sid old k pub st x).held = J.held := by
  funext i a; rw [Joint.held, Joint.size_loaded hb]; rfl
theorem Joint.plus_loaded : (J.loaded sid old k pub st x).plus O = J.plus O := by
  have c : (J.loaded sid old k pub st x).Clean = J.Clean := by
    funext i a; rw [Joint.Clean, Joint.size_loaded hb, Joint.held_loaded hb]; rfl
  have e : (J.loaded sid old k pub st x).keys = J.keys := by funext i a K; rw [Joint.keys, c]; rfl
  have b : (J.loaded sid old k pub st x).batch O = J.batch O := by
    funext χ i Δ; rw [Joint.batch, e, Joint.held_loaded hb]; rfl
  funext χ ν; rw [Joint.plus, b, Joint.held_loaded hb]; rfl
theorem Joint.fits_loaded : (J.loaded sid old k pub st x).Fits O = J.Fits O := by
  have v : (J.loaded sid old k pub st x).trueV = J.trueV := by
    funext i a c; rw [Joint.trueV, Joint.size_loaded hb, Joint.held_loaded hb]; rfl
  funext i a w p; rw [Joint.Fits, v, Joint.held_loaded hb]; rfl
theorem Joint.Facts.loaded (F : J.Facts O Q) (hst : st = .ended ∨ ∃ dw, st = .ready (J.n.ref sid).1 dw) :
    (J.loaded sid old k pub st x).Facts O Q ∧ budget Q (J.loaded sid old k pub st x).p + (Q.names + 1) ≤ budget Q J.p := by
  have fresh := F.idle sid (by rw [hb]; nofun)
  have some' (i) : ((J.loaded sid old k pub st x).p.batch i).isSome = (J.p.batch i).isSome := by
    by_cases e : i = sid
    · subst e; rw [hb]; simp only [Joint.loaded, Public.setBatch, update_self]; rfl
    · exact congrArg _ (update_of_ne e ..)
  refine ⟨{ F with
    blocks := ⟨F.blocks.1, fun y hy => by simp only [some']; exact F.blocks.2 y hy⟩
    idle := fun i h a => ?_, batch := fun i old' k' pub' st' h => ?_
    log := ⟨F.log.1, by simp only [Public.unopened, some']; exact F.log.2⟩ }, ?_⟩
  · by_cases e : i = sid
    · subst e; exact fresh a
    · exact F.idle i (fun _ _ _ _ _ c => h _ _ _ _ _ ((update_of_ne e ..).trans c)) a
  · rw [Joint.held_loaded hb, Joint.fits_loaded hb]
    by_cases e : i = sid
    · subst e
      cases (update_self ..).symm.trans h
      obtain ⟨h1, h2, h3, -⟩ := F.batch _ _ _ _ _ hb
      refine ⟨h1, h2, fun _ => h3 rfl, fun d dw c => ⟨?_, fun a => ?_⟩⟩
      · rcases hst with rfl | ⟨_, rfl⟩ <;> cases c; rfl
      · simp only [Joint.Fits, fresh a]; exact h3 rfl a
    · exact F.batch _ _ _ _ _ ((update_of_ne e ..).symm.trans h)
  · rw [budget, budget, add_assoc]
    refine add_le_add le_rfl ((tsum_le_of_at sid (d := 0) (fun j hj => ?_) ?_).trans_eq (add_zero _))
    · simp only [batchCredit, Joint.loaded, Public.setBatch, update_of_ne hj]; rfl
    · have : st ≠ .started := by rcases hst with rfl | ⟨_, rfl⟩ <;> nofun
      simp only [batchCredit, Joint.loaded, Public.setBatch, update_self, hb, this, if_false, if_true, zero_add, add_zero]
      exact (add_comm _ _).le
end
/-- After the test the keys of the key rows are dead. -/
theorem agree_rows (J : Joint) {p : Public} {st} (h : p.batch sid = some (old, k, pub, st)) (hst : st ≠ .started) (χ : F) (ν : ℕ → Noise)
    (a Δ Δ' b) : Agree p (J.plus O χ (update ν sid (a, Δ, b))) (J.plus O χ (update ν sid (a, Δ', b))) := by
  have one (j) : (update ν sid (a, Δ, b) j).1 = (update ν sid (a, Δ', b) j).1 ∧
      (update ν sid (a, Δ, b) j).2.2 = (update ν sid (a, Δ', b) j).2.2 := by
    by_cases e : j = sid
    · subst e; simp only [update_self, and_self]
    · simp only [update_of_ne e, and_self]
  refine { s := rfl, wide := fun _ _ _ => rfl, keying := fun j x _ => ?_, batch := fun j x hx => ⟨rfl, fun c => ?_, rfl, fun a => ?_⟩ }
  · simp only [Joint.plus, (one j).1]; exact .rfl' ..
  · have : j ≠ sid := by rintro rfl; cases h.symm.trans hx; exact hst c
    simp only [Joint.plus, update_of_ne this]
  · simp only [Joint.plus, Joint.batch, (one j).2]; exact .rfl' ..

theorem loaded_refused {p : Public} (h : ¬ ∃ old k pub, p.batch sid = some (old, k, pub, .started)) :
    (∀ u, real O Q (.loaded sid D dw τ) (p, u) = PMF.pure (none, p, u)) ∧
      (∀ n, simulate Q (.loaded sid D dw τ) (p, n) = pure (none, p, n)) ∧ cost Q p (.loaded sid D dw τ) = 0 := by
  refine ⟨fun u => ?_, fun n => ?_, ?_⟩
  · simp only [real, answer, fix_pure]; split
    · exact absurd ⟨_, _, _, ‹_›⟩ h
    · rfl
  · simp only [simulate]; split
    · exact absurd ⟨_, _, _, ‹_›⟩ h
    · rfl
  · simp only [cost]; split
    · exact absurd ⟨_, _, _, ‹_›⟩ h
    · rfl
theorem real_loaded {p : Public} (hb : p.batch sid = some (old, k, pub, .started)) (u : Secrets) :
    let δ := ∑ j, (u.batch sid).Δ j * keyError (u.batch sid).M D j
    real O Q (.loaded sid D dw τ) (p, u) =
      PMF.pure (some δ, p.setBatch sid (old, k, pub, if Cancels Q τ δ then .ready D.1 dw else .ended), u) := by
  simp only [real, answer, hb, fix_pure, Batch.check_total]
theorem both_loaded (hb : J.p.batch sid = some (old, k, pub, .started)) :
    both O Q (.loaded sid D dw τ) J = (@ite _ (D = J.n.ref sid) (propDecidable _) (PMF.pure 0) (unif F)).map fun δ => (some δ, J.loaded sid old k pub
      (if D = J.n.ref sid ∧ Cancels Q τ 0 then .ready D.1 dw else .ended) (D - J.n.ref sid)) := by
  rw [both_eq]
  simp only [simulate, hb]
  rw [srv_bind, srv_checkValue, PMF.bind_map, PMF.map_bind]
  generalize (@ite _ (D = J.n.ref sid) (propDecidable _) (PMF.pure 0) (unif F)) = m
  rw [← PMF.bind_pure_comp]
  exact congrArg _ (funext fun y => by rw [comp_apply, srv_pure, PMF.pure_map]; rfl)
/-- The noise with the keys of the key rows first. -/
def rowsFirst : F × (Fin 982 → F) × KeyingKeys × (Slot → Keys AttemptRow) ≃ F × Noise :=
  ⟨fun e => (e.1, e.2.2.1, e.2.1, e.2.2.2), fun e => (e.1, e.2.2.1, e.2.1, e.2.2.2), fun _ => rfl, fun _ => rfl⟩

theorem step_loaded (sid D dw τ) : Step (.loaded sid D dw τ) := fun O Q => by
  refine ⟨fun J F ν G hG => ?_, fun J F => ?_, fun p u u' h G hG => ?_⟩
  · by_cases c : ∃ old k pub, J.p.batch sid = some (old, k, pub, .started)
    · obtain ⟨old, k, pub, hb⟩ := c
      have M (χ ν) : ((J.plus O χ ν).batch sid).M = authOf J.s χ - J.n.ref sid := rfl
      rw [both_loaded hb, mean_map, show cost Q J.p (.loaded sid D dw τ) = Q.names + 1 by simp only [cost, hb]]
      simp only [real_loaded hb, mean_pure, M, show Call.sid (.loaded sid D dw τ) = sid from rfl]
      by_cases ok : D = J.n.ref sid
      · simp only [ok, keyError_true, mul_zero, sum_const_zero, if_true, true_and, mean_pure]
        refine le_trans (le_of_eq ?_) ((le_after O hG ν sid _).trans le_self_add)
        simp only [Joint.plus_loaded hb]; rfl
      simp only [ok, if_false, false_and]
      by_cases found : (J.loaded sid old k pub .ended (D - J.n.ref sid)).Found
      · simp only [after, found, if_true, mean_const]
        exact (mean_le_one _ fun _ => hG.le _).trans le_self_add
      refine le_trans ?_ (add_le_add (mean_mono _ fun δ _ => le_after O hG ν sid (some δ, _)) le_rfl)
      simp only [Joint.plus_loaded hb, ← mean_unif_congr rowsFirst]
      have one (a b : Moulin.F) (ha : ∀ j, keyError (authOf J.s a - J.n.ref sid) D j = 0)
          (hb' : ∀ j, keyError (authOf J.s b - J.n.ref sid) D j = 0) : a = b := by
        simp only [keyError_ref] at ha hb'
        by_cases z : (D - J.n.ref sid).1 = 0
        · rw [z] at ha
          have key : keyVec J.s = fun j => (D - J.n.ref sid).2.2 j / (D - J.n.ref sid).2.1 := (Cover.loading _ (keyVec J.s)).2.2 a _ _ (fun e => ok (sub_eq_zero.1 (Prod.ext z e))) ha
          refine absurd ⟨_, F.kept_key (F.batch _ _ _ _ _ hb).1, _, List.mem_cons_self, ?_⟩ found
          rw [← key, pair_keyVec F.short]; exact ⟨F.short, rfl⟩
        · exact (Cover.loading _ (keyVec J.s)).2.1 _ _ _ z a b ha hb'
      have dead {χ a Δ Δ' b δ} : G (some δ, J.p.setBatch sid (old, k, pub, .ended), J.plus O χ (update ν sid (a, Δ, b))) =
          G (some δ, J.p.setBatch sid (old, k, pub, .ended), J.plus O χ (update ν sid (a, Δ', b))) :=
        hG.agree _ _ _ _ (agree_rows J (st := .ended) (update_self ..) nofun χ ν a Δ Δ' b)
      refine (false_check τ (fun χ Δ => ∑ j, Δ j * keyError (authOf J.s χ - J.n.ref sid) D j)
        (fun χ a b => by simp only [Pi.add_apply, add_mul, sum_add_distrib])
        (fun χ c a => by simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc])
        (fun χ => ∀ j, keyError (authOf J.s χ - J.n.ref sid) D j = 0) (fun χ n => ?_) _ (fun _ => hG.le _)
        (fun δ χ ρ => G (some δ, J.p.setBatch sid (old, k, pub, .ended), J.plus O χ (update ν sid (ρ.1, 0, ρ.2))))
        (fun _ _ _ => hG.le _) (fun χ a ρ n => ?_) (mean_one_key _ one)).trans (add_le_add (le_of_eq ?_) (le_of_eq (by ring)))
      · obtain ⟨j, hj⟩ := not_forall.1 n
        exact ⟨Pi.single j 1, by simpa [Pi.single_apply] using hj⟩
      · have e1 : ((J.plus O χ (update ν sid (ρ.1, a, ρ.2))).batch sid).Δ = a := by
          simp only [Joint.plus, Joint.batch, update_self]
        simp only [rowsFirst, Equiv.coe_fn_mk, e1, if_neg n]
        exact dead
      · exact congrArg _ (funext fun δ => congrArg _ (funext fun e => dead))
    · have hb : both O Q (.loaded sid D dw τ) J = PMF.pure (none, J) := by
        rw [both_eq, (loaded_refused (O := O) c).2.1, srv_pure, PMF.pure_map]
      exact couples_of_refused O Q J ν hG none (loaded_refused c).1 hb
  · by_cases c : ∃ old k pub, J.p.batch sid = some (old, k, pub, .started)
    · obtain ⟨old, k, pub, hb⟩ := c
      intro r hr
      rw [both_loaded hb, PMF.mem_support_map_iff] at hr
      obtain ⟨y, -, rfl⟩ := hr
      rw [show cost Q J.p (.loaded sid D dw τ) = Q.names + 1 by simp only [cost, hb]]
      refine F.loaded hb _ _ ?_
      split_ifs with e
      · exact .inr ⟨dw, by rw [e.1]⟩
      · exact .inl rfl
    · exact keeps_of_refused F (by rw [both_eq, (loaded_refused (O := O) c).2.1, srv_pure, PMF.pure_map])
        (loaded_refused (O := O) c).2.2
  · by_cases c : ∃ old k pub, p.batch sid = some (old, k, pub, .started)
    · obtain ⟨old, k, pub, hb⟩ := c
      obtain ⟨h1, h2, h3, h4⟩ := h.batch sid _ hb
      rw [real_loaded hb, real_loaded hb, mean_pure, mean_pure, h1, h2 rfl]
      refine hG.agree _ _ _ _ { h with batch := fun j g hg => ?_, wide := fun j g hg => ?_ }
      · by_cases e : j = sid
        · subst e; exact ⟨h1, fun _ => h2 rfl, h3, h4⟩
        · exact h.batch j g ((update_of_ne e ..).symm.trans hg)
      · by_cases e : j = sid
        · subst e; cases (update_self ..).symm.trans hg; exact h.wide j (old, k, pub, .started) hb
        · exact h.wide j g ((update_of_ne e ..).symm.trans hg)
    · rw [(loaded_refused c).1, (loaded_refused c).1, mean_pure, mean_pure]; exact hG.agree _ _ _ _ h
end MoulinUnaided.Core
