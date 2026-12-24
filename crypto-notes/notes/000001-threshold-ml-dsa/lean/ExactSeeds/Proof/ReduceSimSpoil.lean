import ExactSeeds.Proof.ReduceSimRel
import ExactSeeds.Proof.ReduceRecord
/-! # A spoiled batch shows the same values under the simulator -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open LowerBounds.Exact (plainWorld)
open scoped ENNReal
variable {X : Ctx}

section Draws
variable {Q σ α : Type} {R : Q → Type} (g : (y : Q) → σ → PMF (R y × σ)) (s : σ)
theorem lawWith_several (n : ℕ) (l : PMF α) (d : α) : lawWith g (several n l d) s = (severalP n l d).map (·, s) := by
  rw [severalP, ← lawWith_via_empty g _ (fun x => x.elim)]
  simp only [several, via_map, via_each, via_sample]
theorem lawWith_masks {N : ℕ} (σ' : Slots) (r : BatchReq N) :
    lawWith g (masks σ' r) s = (LowerBounds.Exact.law (masks σ' r)).map (·, s) := by
  rw [← lawWith_via_empty g _ (fun x => x.elim)]
  simp only [masks, uniformSlots, several, via_map, via_each, via_sample, via_bind, via_pure]
end Draws

/-- Spoiling ready attempts one after the other shows their nonces and closes them. -/
theorem spoil_each (e : Rho → Mat) {n : ℕ} (idx : Fin n → ℕ) (inj : Injective idx) (h : Fin n → Online.Truth)
    (msg : Fin n → Bytes) (o : Online.State Online.Truth) (q : ∀ i, o.attempts[idx i]? = some ⟨h i, .ready, msg i⟩) :
    ∃ o', lawWith X.online (each (β := Option (Vec 5 ℤ)) n fun i => ask (plainWorld X.H e) (.spoil (idx i))) o =
        .pure (fun i => some (h i).y, o') ∧
      o'.log = o.log ∧ o'.attempts.length = o.attempts.length ∧
      (∀ i, o'.attempts[idx i]? = some ⟨h i, .closed, msg i⟩) ∧ ∀ j, (∀ i, idx i ≠ j) → o'.attempts[j]? = o.attempts[j]? := by
  induction n generalizing o with
  | zero => exact ⟨o, congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) rfl), rfl, rfl, fun i => i.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    have ne : ∀ i : Fin n, idx 0 ≠ idx i.succ := fun i c => Fin.succ_ne_zero i (inj c).symm
    obtain ⟨o', e1, e2, e3, e4, e5⟩ := ih (fun i => idx i.succ) (fun i j c => Fin.succ_injective _ (inj c))
      (fun i => h i.succ) (fun i => msg i.succ) (o.put (idx 0) ⟨h 0, .closed, msg 0⟩)
      fun i => (List.getElem?_set_ne (ne i)).trans (q i.succ)
    refine ⟨o', ?_, e2, e3.trans List.length_set, fun i => ?_, fun j hj => ?_⟩
    · rw [each_succ]
      refine (lawWith_call_seq X.online (.inr (.spoil (idx 0))) _ o).trans ?_
      rw [online_spoil (q 0), PMF.pure_bind, lawWith_seq, e1, PMF.pure_bind]
      refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) rfl)
      cases i using Fin.cases <;> rfl
    · cases i using Fin.cases with
      | zero => exact (e5 _ fun i => (ne i).symm).trans (List.getElem?_set_self (List.getElem?_eq_some_iff.1 (q 0)).1)
      | succ i => exact e4 i
    · exact (e5 j fun i => hj i.succ).trans (List.getElem?_set_ne (hj 0))

/-- The attempts of a batch that is neither used nor spoiled are ready. -/
theorem stage_ready {L : Ledger X} (w : L.Wf) {a : Name} (ha : L.Att a) (s : L.spoils a.1 = none) (u : ¬ L.used a.1) :
    L.stage a = .ready := by
  have m : ∀ side, L.mark a side = none := fun _ => w.unused_mark u rfl
  have r : L.response a = none := not_not.1 fun h => (w.response a h).1.mark (m true)
  have l : L.low a = none := not_not.1 fun h => w.low_settled h (w.unused_settled u rfl)
  simp [Ledger.stage, s, w.owns_of_unused ha u, r, l, m, w.unused_settled u rfl]

theorem simStep_spoil (e : Rho → Mat) (b : ℕ) (r : BatchReq X.Γ.N) : SimStep X e (.spoil b r) := by
  rintro L ⟨y, m⟩ ⟨x, o⟩ w al R
  obtain ⟨hr, hs, hu⟩ := al
  obtain ⟨z, named, hb⟩ := Ledger.req_eq_some.1 hr
  have att (i : Fin r.attempts.length) : L.Att (b, i) := ⟨r, hr, i.2⟩
  choose ct c msg q q' using fun i => R.entry _ (att i)
  obtain ⟨o', e1, e2, e3, e4, e5⟩ := spoil_each (X := X) e (fun i : Fin r.attempts.length => x.index (b, i))
    (fun i j c => Fin.ext (congrArg Prod.snd (R.inj _ _ (att i) (att j) c))) (fun i => ⟨y (b, i), ct i, c i⟩) msg o
    fun i => by rw [← stage_ready w (att i) hs hu]; exact q i
  have rel (out : Option X.ρ.Spoils) : SimRel (L.record (.spoil b r) out) y m x o' := by
    refine ⟨R.next.trans e3.symm, R.inj, fun a ha => ?_, R.owner, R.z, R.named, R.top, R.shifted, R.marked, R.marks, R.shut,
      R.opened, R.shown, R.whole, R.response, e2 ▸ R.log⟩
    have ha' : L.Att a := ha
    by_cases p : a.1 = b
    · obtain ⟨a1, a2⟩ := a
      obtain rfl : a1 = b := p
      obtain ⟨r', h1, h2⟩ := ha'
      obtain rfl : r' = r := Option.some.inj (h1.symm.trans hr)
      refine ⟨ct ⟨a2, h2⟩, c ⟨a2, h2⟩, msg ⟨a2, h2⟩, (e4 ⟨a2, h2⟩).trans ?_, q' ⟨a2, h2⟩⟩
      simp [Ledger.stage, Ledger.record]
    · obtain ⟨ct', c', msg', t, t'⟩ := R.entry a ha'
      refine ⟨ct', c', msg', (e5 _ fun i c => p (congrArg Prod.fst (R.inj _ _ (att i) ha' c)).symm).trans (t.trans ?_), t'⟩
      simp only [Ledger.stage, Ledger.record, update_of_ne p]
      rfl
  have hz : x.z b = some z := by rw [R.z, hb]; rfl
  intro F F' _ hF
  simp only [eager, mid, hb, Option.elim, opOf, rawOp, simValues, hz, one_mul, add_zero, mean_map, mean_bind', mean_pure',
    mean_lawWith_seq, e1, mean_pure, lawWith_several, lawWith_masks, mean_lawWith_sample, mean_lawWith_pure, Option.getD_some]
  refine mean_mono _ fun k _ => mean_mono _ fun f _ => mean_mono _ fun g _ => mean_mono _ fun ω _ => mean_mono _ fun ζ _ => ?_
  exact hF _ _ ⟨rfl, rel _⟩
end ExactSeeds.Proof.Reduce
