import MoulinCores.Witness.Wire.Run.Mirror
import MoulinCores.Witness.Wire.Rings
import MoulinCores.Witness.Rows
import MoulinCores.Proof.Rate
import MoulinCores.Proof.Honest.Run
import Common.KeyOnly.Proof.Whole

/-! # Honest parties sign on messages -/
noncomputable section
namespace MoulinCores.Wire.Witness
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile}

namespace Run
theorem map_mapM {ι α β : Type} (f : ι → Adversary p α) (π : α → β) (l : List ι) : l.mapM (fun j => π <$> f j) = List.map π <$> l.mapM f := by
  induction l with
  | nil => simp; rfl
  | cons j l ih => simp only [List.mapM_cons, ih, _root_.map_bind, bind_map_left, map_pure, List.map_cons]
theorem Hashes.bind {α β : Type} {m : Adversary p α} {f : α → Adversary p β} (h : Hashes m) (h' : ∀ a, Hashes (f a)) : Hashes (m >>= f) := by
  induction m with
  | ret a => exact h' a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r => ih r (h r)
    · exact h.elim

/-- The clerk can serve the coordinator. -/
theorem fine (v : Choices p) (msg : Bytes) : Fine v.crew (2, 0) (· ≠ none) (coordinate v msg) := by
  let ask (x : Call p) : Adversary p x.Reply := call (R := Two (fun _ => Out) Call.Reply) (.inr x)
  have drop (x : Call p) (hx : Permits v.crew (2, 0) x) : Calm v.crew (2, 0) (ask x >>= fun _ => pure ()) := ⟨hx, fun _ => ⟨rfl, trivial⟩⟩
  have all (n) (x : p.Party → Act p) (hx : ∀ j, Permits v.crew (2, 0) (.act n (x j))) :
      Calm v.crew (2, 0) ((p.signers v.crew).toList.forM fun j => ask (.act n (x j)) >>= fun _ => pure ()) := .forM (fun j => drop _ (hx j)) _
  have one {α : Type} {Good : α → Prop} (x : Call p) (hx : Permits v.crew (2, 0) x) {f : Adversary p α} (hf : Fine v.crew (2, 0) Good f) :
      Fine v.crew (2, 0) Good (ask x >>= fun _ => f) := .inl ⟨hx, fun _ => ⟨rfl, hf⟩⟩
  have stage : Calm v.crew (2, 0) (do
      let r ← (p.signers v.crew).toList.mapM fun j => (·.getD (0, none)) <$> ask (.act 2 (.open 0 j (0, 0)))
      (p.signers v.crew).toList.forM fun j =>
        ask (.act 2 (.tell 0 j (r.map (·.1)).sum ((r.getLastD (0, none)).2.elim 0 (·.1)))) >>= fun _ => pure ()) := by
    let π (r : Vec 6 Fq × Option (Fp × Prop × Option Dither)) : Vec 6 Fq × Fp := (r.1, r.2.elim 0 (·.1))
    have := (Calm.mapM (c := v.crew) (a₀ := (2, 0)) (f := fun j => π <$> (·.getD (0, none)) <$> ask (.act 2 (.open 0 j (0, 0))))
      (fun j => ⟨trivial, fun r => ⟨by rcases r with _ | ⟨ψ, _ | _⟩ <;> rfl, trivial⟩⟩) (p.signers v.crew).toList).bind fun r =>
        all 2 (.tell 0 · (r.map (·.1)).sum (r.getLastD (π (0, none))).2) fun _ => trivial
    have e (r : List (Vec 6 Fq × Option (Fp × Prop × Option Dither))) : (r.map π).map (·.1) = r.map (·.1) ∧
        (r.map π).getLastD (π (0, none)) = π (r.getLastD (0, none)) := ⟨List.map_map, List.getLastD_map⟩
    simp only [map_mapM, bind_map_left] at this
    refine cast (congrArg (Calm v.crew (2, 0)) (congrArg _ (funext fun r => ?_))) this
    erw [(e r).1, (e r).2]
  unfold coordinate
  refine .inl ⟨trivial, fun k => ⟨rfl, ?_⟩⟩
  rcases k with _ | k
  · trivial
  simp only [LawfulMonad.bind_assoc]
  refine one _ (by exact rfl) ((all _ _ fun _ => by exact trivial).fine fun _ => one _ (by exact trivial) ((all _ _ fun _ => by exact trivial).fine fun _ => ?_))
  refine one _ (by exact rfl) ((all _ _ fun _ => by exact trivial).fine fun _ => one _ (by exact trivial) ((all _ _ fun _ => by exact trivial).fine fun _ => ?_))
  refine one _ (by exact rfl) ((all _ _ fun _ => by exact trivial).fine fun _ => (Calm.forM (fun _ => drop _ (by exact trivial)) _).fine fun _ => one _ (by exact trivial) ?_)
  refine (Calm.mapM (fun _ => .call (by exact trivial) fun _ => by exact rfl) _).fine fun d => one _ (by exact trivial) ((all _ _ fun _ => by exact trivial).fine fun _ => ?_)
  refine (Calm.mapM (fun _ => .call (by exact trivial) fun _ => by exact rfl) _).fine fun w => (all _ _ fun _ => by exact trivial).fine fun _ => ?_
  refine (Calm.forM (fun _ => stage) _).fine fun _ => (all _ _ fun _ => by exact rfl).fine fun _ => .inr ⟨trivial, fun r => ?_, fun r hr => ?_⟩
  · rcases r with _ | _ | z
    · trivial
    · trivial
    · simp only [digest, challengeOf, accepts, verify, recompute, LawfulMonad.bind_assoc, pure_bind]
      exact fun _ _ _ _ _ _ _ _ => trivial
  · rcases r with _ | _ | z
    exacts [⟨none, rfl, not_not.2 rfl⟩, ⟨none, rfl, not_not.2 rfl⟩, (hr trivial).elim]

theorem joint {R : Rings p} {ε : ℝ} {C' : Finset p.Party} (H : Bytes → Out) (g : (z : Table R) → z.Val) (key : Key) {N : Counts} (v : Choices p)
    (named marks) (msg : Bytes) (ok : p.Ok) (hR : R.Ok ε) (hC : #C' = p.f) (hN : 1 ≤ N.tests) :
    Joint (fun r r' => (r.1.1 ≠ none → r'.1 = r.1.1) ∧ r'.2.2.1 = r.2 ∧ r'.2.1.book.signed = r.1.2.signed) (honestRun H key N v msg)
      (fixed (oracles H g) (played C' N key (onMessages v named marks msg))) := by
  rw [honestRun_eq, onMessages, played_eq]
  exact .map _ _ (joint_runs (fine v msg) ok hR hC hN)
end Run

theorem asOften : AsOften := fun _ _ _ _ H g key _ v named marks msg _ ok hR hC hN =>
  (Run.joint H g key v named marks msg ok hR hC hN).event fun _ _ ⟨a, b, c⟩ ⟨σ, e, h⟩ => ⟨σ, (a (e ▸ nofun)).trans e, b ▸ c ▸ h⟩

theorem signsOnMessages : SignsOnMessages := fun p _ _ _ H g key N v named marks msg hv hR hC h5 h13 r hr => by
  obtain ⟨u, hu, a, b, c⟩ := (Run.joint H g key v named marks msg hv.1 hR hC hv.2.2.1).right hr
  have := signsWhen p H key N v msg hv h5 h13 u hu
  simp only [b, c]
  exact ⟨this.1, fun t₁ t₂ t₃ t₄ t₅ t₆ => let ⟨e, va⟩ := this.2 t₁ t₂ t₃ t₄ t₅ t₆; ⟨(a (e ▸ nofun)).trans e, va⟩⟩

namespace Run
variable {R : Rings p} {α : Type}
/-- The code with the function `H` in place of the hash. -/
def onTables (H : Bytes → Out) (m : With (R := R) Bytes (fun _ => Out) α) : Prog (Table R) Table.Val α :=
  m.via fun | .inl z => pure (H z) | .inr z => call z
theorem fixed_onTables (H : Bytes → Out) (g) (m : With (R := R) Bytes (fun _ => Out) α) : fixed g (onTables H m) = fixed (oracles H g) m := by
  induction m with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => rcases x with x | x <;> exact ih _
theorem fixed_keeps (H : Bytes → Out) (m : With (R := R) Bytes (fun _ => Out) α) (T) :
    fixed (V := fun _ => Out) H (Prod.fst <$> m.serve (keeps Table.law) T) = lazy Table.law (onTables H m) T := by
  induction m generalizing T with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T)
  | ask x k ih =>
    rcases x with x | x
    · exact ih _ T
    · show fixed H (Prod.fst <$> (keeps Table.law (.inr x) T >>= fun r => (k r.1).serve (keeps Table.law) r.2)) = lazy _ (.ask x fun r => onTables H (k r)) T
      rw [lazy, keeps]
      cases T x with
      | none => exact congrArg (Table.law x).bind (funext fun v => ih v _)
      | some v => exact ih v T
instance (z : Table R) : Countable z.Val := match z with
  | .hash (.weights ..) | .hash (.wrap ..) | .hash (.lock ..) | .pads (.top ..) | .pads (.stage ..) | .pads (.release ..) | .secrets .. => inferInstance
end Run

/-- **Beside random oracles, messages sign at least as often as the ideal steps.** -/
theorem atRandom : AtRandom := fun p R ε C' N v named marks msg ok hR hC hN => by
  have no {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) : lazy ν (pure False) (fun _ => none) True = 0 :=
    PMF.pure_apply_of_ne _ _ (by simp)
  have no' {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : fixed g (pure False) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  have h := Whole.lift (fun _ : Bytes => unif Out) (signs N v msg) (signsBy C' N v named marks msg) (pure False) (pure False) 1 0 fun H => by
    simp only [no', add_zero, one_mul, signs, signsBy, Threshold.Witness.fixed_bind, ← mean_ind_true, mean_bind]
    refine mean_mono _ fun key _ => ?_
    let c := played C' N key (onMessages v named marks (msg key.pub))
    have := Whole.lift Table.law (sample ((honestRun H key N v (msg key.pub)).map (·.1.1 ≠ none))) ((·.1 ≠ none) <$> Run.onTables H c)
      (pure False) (pure False) 1 0 fun g => by
      simp only [no', add_zero, one_mul, Threshold.Witness.fixed_map, Run.fixed_onTables]
      rw [show fixed g (sample _) = _ from PMF.bind_pure _, ← mean_ind_true, ← mean_ind_true, mean_map, mean_map, mean_ind, mean_ind]
      exact (Run.joint H g key v named marks _ ok hR hC hN).event fun _ _ ⟨a, _⟩ e => (a e).symm ▸ e
    simp only [no, add_zero, one_mul] at this
    rw [show lazy Table.law (sample _) _ = _ from PMF.bind_pure _, show (·.1 ≠ none) <$> Run.onTables H c = Run.onTables H ((·.1 ≠ none) <$> c) from
      (via_map ..).symm, ← Run.fixed_keeps, serve_map, Functor.map_map, Threshold.Witness.fixed_map, ← mean_ind_true, ← mean_ind_true, mean_map,
      mean_map] at this
    simp only [aside, Threshold.Witness.fixed_map, mean_map]
    refine le_trans (le_of_eq (mean_congr _ fun _ _ => mean_pure ..)) (this.trans (le_of_eq (mean_congr _ fun _ _ => (mean_pure ..).symm)))
  simp only [no, add_zero, one_mul] at h
  simp only [← Common.law_eq_lazy] at h
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) h

/-- **The rate on messages.** At the row 17 of 25 beside 8 the bound of `Rate` holds for the run on messages. -/
theorem rateOnMessages : RateOnMessages := fun p R ε C' N v named marks msg ok hR hC pr t t' u b row =>
  ((rate p N v msg ok pr t t' u b).1 row).trans (atRandom p R ε C' N v named marks msg ok hR hC t')

/-- **The bound on the rate holds on the row 17 of 25 beside 8,** for some rings in bounds and some signer set. -/
theorem inRuns_rate : ∃ R : Rings MoulinCores.Witness.inRuns, R.Ok (bits 252) ∧ ∃ (C' : Finset (Fin 25)) (v : Choices MoulinCores.Witness.inRuns),
    #C' = 8 ∧ ∀ (named : ℕ → R.Holds) marks msg, 0.16 * keyShare * challengeShare - bits 20 ≤ Pr (signsBy C' ⟨1, 1⟩ v named marks msg) := by
  obtain ⟨ok, ⟨R, hR, -⟩, -⟩ := inRuns_rings.1
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 17) (by simp)
  obtain ⟨C', -, hC⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 8) (by simp)
  obtain ⟨j, hj⟩ : S.Nonempty := card_pos.1 (by omega)
  exact ⟨R, hR, C', ⟨⟨S, hS⟩, 0, 0, ⟨Pi.single j 1, 0⟩, ()⟩, hC, fun named marks msg => rateOnMessages _ R _ C' _ _ named marks msg ok hR hC
    ⟨rfl, rfl, Rate.least_priced rfl, fun _ => le_rfl⟩ le_rfl le_rfl ((sum_pi_single' ..).trans (if_pos hj)) (by simp) ⟨rfl, rfl, rfl⟩⟩

end MoulinCores.Wire.Witness
