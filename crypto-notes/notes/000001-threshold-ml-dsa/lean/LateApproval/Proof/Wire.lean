import LateApproval.Proof.Games
import MoulinTables.Proof.Wire.Whole
import MoulinTables.Proof.Sampled.Wire

/-! # From messages to the ideal steps in three rounds, for each test on views -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Costs costs_iff)
open MoulinCores.Wire.Relay (both byG mean_aside fixed_true spent_zero)
open scoped ENNReal

theorem calls_prefix {Q α β : Type} {R : Q → Type} {o : Q → Bool} {x : Prog Q R α} {f : α → Prog Q R β} {n} (h : Law.Calls o (x >>= f) n) :
    Law.Calls o x n := by
  induction x generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- The last part of a program may be changed for one with no counted call. -/
theorem calls_swap {Q α β γ K : Type} {R : Q → Type} {o : Q → Bool} {μ : PMF K} {x : K → Prog Q R α} {f : K → α → Prog Q R β} {f' : K → α → Prog Q R γ} {n}
    (h : Law.Calls o (sample μ >>= fun k => x k >>= f k) n) (z : ∀ k a, Law.Calls o (f' k a) 0) : Law.Calls o (sample μ >>= fun k => x k >>= f' k) n :=
  fun k hk => show Law.Calls o (x k >>= f' k) n from
    costs_iff.1 ((costs_iff.2 (calls_prefix (x := x k) (h k hk))).bind (b := 0) (fun a => costs_iff.2 (z k a)) le_rfl)

namespace Three.Wire
open MoulinTables MoulinTables.Wire MoulinTables.Wire.Ends
variable {p : Profile} {R : Rings p} (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (E : Book p → Bytes → Prop)
/-- The last test. -/
def won (key : Key) (a : Bytes × Sig) (B : Book p) : P Prop := (fun b => b ∧ B.key ≠ none ∧ ¬ E B a.1) <$> accepts call 55 key.pub.pk a.1 a.2
def last (key : Key) (a : Bytes × Sig) (B : Book p) : ℝ≥0∞ := fixed (V := fun _ => Out) g (won E key a B) True
/-- The game as a caller of the board. -/
def outer (A : Player R (Bytes × Sig)) : Caller R Prop := do
  let key ← sample (ideal Stock.key); let r ← A.serve (outerHost C C' Q key) {}; (won E key r.1 r.2.desk.book).via fun z => post (.inl z)
theorem but_eq (A : Player R (Bytes × Sig)) : but C C' Q E A = (do
    let key ← sample (ideal Stock.key); let r ← aside Table.law (A.serve (Real.wireHost C C' Q key) ({}, {})); won E key r.1 r.2.1.book) := by
  unfold but Clerk.played
  refine congrArg _ (funext fun key => congrArg₂ _ (by congr 2) (funext fun r => ?_))
  rw [won, ← bind_pure_comp]

theorem counts (A : Player R (Bytes × Sig)) {h h' m} (hA : A.Calls h h' m) : (outer C C' Q E A).Calls h' m := by
  have one {o : Bytes ⊕ Post R → Bool} (z : ∀ z, o (.inl z) = false) {n} (c : Law.Calls o (Ends.outer C C' Q A) n) : Law.Calls o (outer C C' Q E A) n := by
    rw [outer_eq] at c
    have b (y : Bytes) : Costs (fun x => (o x).toNat) (post (R := R) (.inl y)) 0 := Costs.call (by rw [z]; rfl)
    exact calls_swap c fun key r => costs_iff.1 (Costs.via (c := fun _ => 0) b (Costs.zero _ 0))
  exact ⟨one (fun _ => rfl) (partCounts p R C C' Q A h h' m hA).1, one (fun _ => rfl) (partCounts p R C C' Q A h h' m hA).2⟩

theorem real_left (A : Player R (Bytes × Sig)) : fixed (V := fun _ => Out) g (but C C' Q E A) True = mean (ideal Stock.key) fun key =>
    mean (lawWith (Real.plain g C C' Q key) A (({}, {}), fun _ => none, ())) fun r => last g E key r.1 r.2.1.1.book := by
  rw [fixed_true, but_eq, mean_lawWith_sample_seq]
  refine mean_congr _ fun key _ => ?_
  rw [mean_lawWith_seq, mean_aside]
  refine (mean_lawWith_serve (Real.low g) (Real.wireHost C C' Q key) A _ _ _).trans (mean_congr _ fun r _ => ?_)
  rw [last, fixed_true]
theorem real_right (A : Player R (Bytes × Sig)) : fixed (V := fun _ => Out) g (run (realBoard C C') (outer C C' Q E A)) True = mean (ideal Stock.key) fun key =>
    mean (lawWith (Real.above g C C' Q key) A ({}, {}, fun _ => none, ())) fun r => last g E key r.1 r.2.1.desk.book := by
  have e : run (realBoard C C') (outer C C' Q E A) = Prod.fst <$> aside Table.law ((outer C C' Q E A).serve (Real.boardHost (realBoard C C')) {}) := by
    unfold run; congr 3
  rw [fixed_true, e, mean_lawWith_map, mean_aside, mean_lawWith_serve, outer, mean_lawWith_sample_seq]
  refine mean_congr _ fun key _ => ?_
  rw [mean_lawWith_seq]
  refine (mean_lawWith_serve (Real.below g C C') (outerHost C C' Q key) A _ _ _).trans (mean_congr _ fun r _ => ?_)
  refine (congrArg (mean · _) (Real.law_hashes g (Real.below_hash g C C') _ _)).trans ?_
  rw [mean_map, last, ← mean_ind_true]
theorem real_le {ε} (hR : R.Ok ε) (A : Player R (Bytes × Sig)) : Pr (but C C' Q E A) ≤ Pr (run (realBoard C C') (outer C C' Q E A)) := by
  have := MoulinCores.Profiles.lift_sum (ι := Unit) (but C C' Q E A) (fun _ => run (realBoard C C') (outer C C' Q E A)) fun g => by
    simp only [Fintype.sum_unique, real_left, real_right]
    refine mean_mono _ fun key _ => ?_
    have K := partKeeps p R C C' Q g key
    rw [Real.plain_soon hR K A _ fun r => last g E key r.1 r.2.1.book]
    have c := Coupled.run (Inv := fun _ => Real.Rel g C key) (c := fun _ => 0) (κ := 1) (δ := 0) le_rfl
      (fun x s t n _ r => (Real.step K x s t r).mono (fun _ _ e => e) (by simp) (by simp)) (p := A) (n := 0) (spent_zero A)
      (s := ((({}, {}), fun _ => none, ()), 0)) (t := ({}, {}, fun _ => none, ())) ⟨rfl, K.first, rfl⟩
    have := c (fun r => last g E key r.1 r.2.1.1.1.book) (fun r => last g E key r.1 r.2.1.desk.book) (fun _ => PMF.coe_le_one _ _)
      fun r r' ⟨e, _, i⟩ => by simp only [e, i.1, le_refl]
    rwa [pow_zero, one_mul, mul_zero, add_zero] at this
  simpa using this

theorem relay_left (A : Player R (Bytes × Sig)) : fixed (V := fun _ => Out) g (run (lockBoard C C') (outer C C' Q E A)) True = mean (ideal Stock.key) fun key =>
    mean (lawWith (Relay.hostL g C C' Q key) A ({}, {}, fun _ => none, ())) fun r => last g E key r.1 r.2.1.desk.book := by
  have e : run (lockBoard C C') (outer C C' Q E A) =
      Prod.fst <$> aside Table.law ((outer C C' Q E A).serve (Relay.boardHost (lockBoard C C')) {}) := by
    unfold run; congr 3
  rw [fixed_true, e, mean_lawWith_map, mean_aside, mean_lawWith_serve, outer, mean_lawWith_sample_seq]
  refine mean_congr _ fun key _ => ?_
  rw [mean_lawWith_seq]
  refine (mean_lawWith_serve (Relay.below g C C') (outerHost C C' Q key) A _ _ _).trans (mean_congr _ fun r _ => ?_)
  refine (congrArg (mean · _) (Relay.lawWith_onHash g C C' _ _)).trans ?_
  rw [mean_map, last, ← mean_ind_true]
theorem relay_right (A : Player R (Bytes × Sig)) : fixed (V := fun _ => Out) g (Three.but C C' Q E (translate C C' Q A)) True = mean (ideal Stock.key) fun key =>
    mean (lawWith (Relay.hostR g C C' Q key) A (({}, {}), fun _ => none, {}, {})) fun r => last g E key r.1 r.2.2.2.1 := by
  have e : translate C C' Q A = Prod.fst <$> aside Table.law (A.serve (Relay.relayHost C C' Q) ({}, {})) := by
    unfold MoulinTables.Wire.translate; congr 3
  have w (B : Adversary p (Bytes × Sig)) : Three.but C C' Q E B = (do
      let key ← sample (ideal Stock.key); let r ← (around C C' Q B).serve (keeper key) {}; won E key r.1.1 r.1.2) := rfl
  rw [w]
  simp only [fixed_bind, fixed_sample, bind_true]
  refine mean_congr _ fun key _ => ?_
  rw [fixed_lawWith, Relay.keeper_eq, MoulinTables.around, mean_lawWith_serve]
  have h : under (Ends.beside g (Vault.answer key)) (fun (x : Bytes ⊕ Call p) B => match x, B with
      | .inl x, B => (·, B) <$> MoulinTables.hash x | .inr x, B => Book.step C C' Q x B) = Relay.ideal' g C C' Q key := by
    funext x u
    rcases x with x | x
    · simp only [under, MoulinTables.hash, lawWith_map, lawWith_call, Ends.beside, PMF.pure_map, Relay.ideal']
    · rfl
  refine (congrArg (fun h => mean (lawWith h _ _) _) h).trans ?_
  rw [e, mean_lawWith_map, mean_aside, mean_lawWith_serve]
  rfl
theorem relay_le (hE : Reads E) (ok : p.Ok) (hC : C ⊆ C') (hf : #C' = p.f) (A : Player R (Bytes × Sig)) :
    Pr (run (lockBoard C C') (outer C C' Q E A)) ≤ Pr (Three.but C C' Q E (translate C C' Q A)) := by
  have := MoulinCores.Profiles.lift_sum (ι := Unit) (run (lockBoard C C') (outer C C' Q E A)) (fun _ => Three.but C C' Q E (translate C C' Q A)) fun g => by
    simp only [Fintype.sum_unique, relay_left, relay_right]
    refine mean_mono _ fun key _ => ?_
    have K := partKeeps p R C C' Q g key
    have c := Coupled.run (Inv := fun _ => Relay.Rel g C C' key) (c := fun _ => 0) (κ := 1) (δ := 0) le_rfl
      (fun x s t n _ r => (Relay.step ok hC hf.le K x s t r).mono (fun _ _ e => e) (by simp) (by simp)) (p := A) (n := 0) (spent_zero A)
      (s := ({}, {}, fun _ => none, ())) (t := (({}, {}), fun _ => none, {}, {}))
      ⟨rfl, rfl, rfl, K.first, ⟨_, rfl, fun _ => Iff.rfl⟩, .first ok hC hf.le, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨nofun, nofun⟩, nofun⟩
    have := c (fun r => last g E key r.1 r.2.1.desk.book) (fun r => last g E key r.1 r.2.2.2.1) (fun _ => PMF.coe_le_one _ _)
      fun r r' ⟨e, _, i⟩ => by
        obtain ⟨ρ, b, -⟩ := i.2.2.2.book
        simp only [last, won, e, hE r.2.1.desk.book r'.2.2.2.1 (by rw [b]; rfl), show r.2.1.desk.book.key = r'.2.2.2.1.key by rw [b]; rfl, le_refl]
    rwa [pow_zero, one_mul, mul_zero, add_zero] at this
  simpa using this

theorem translates : Translates := fun p R C C' Q E A h h' m ε hE ok hR hC hf calls => by
  linarith [real_le C C' Q E hR A, stepPads p R C C' ε (outer C C' Q E A) ok hR hC hf,
    stepLocks p R C C' ε (outer C C' Q E A) h' m ok hR hC hf (counts C C' Q E A calls), relay_le C C' Q E hE ok hC hf A]

/-! ## With a sampler and the masked values -/
open SampledWire Sampled
open MoulinCores.Joined (Below aside_sample)
theorem aside_won (key : Key) (c : Run R ((Bytes × Sig) × Both R)) : (aside Table.law c >>= fun r => won E key r.1 r.2.1.book) =
    aside Table.law ((fun r => (r.1, r.2.1.book)) <$> c) >>= fun r => won E key r.1 r.2 := by
  simp only [aside, serve_map, bind_map_left]
theorem shown (h₁ : KeyRatio) : Shown := by
  intro p R C C' Q E s μ F A _ under
  have a (A : Player R (Bytes × Sig)) : but C C' Q E A = sample (ideal Stock.key) >>= fun key => aside Table.law
      ((fun r => (r.1, r.2.1.book)) <$> A.serve (hostOf (Wire.move C C' Q key)) ({}, {})) >>= fun r => won E key r.1 r.2 := by
    rw [but]
    refine congrArg _ (funext fun key => Eq.trans ?_ (aside_won E key _))
    refine congrArg₂ _ (congrArg (fun g => aside Table.law (Prog.serve g A _)) (funext₂ ?_)) rfl
    rintro (x | x) s <;> rfl
  have b : butShown C C' Q s E A = sample (ideal Stock.key) >>= fun key => sample (maskedKey key.2) >>= fun w => aside Table.law
      ((fun r => (r.1, r.2.1.book)) <$> (A w).serve (hostOf (moveWith s C C' Q key)) ({}, {})) >>= fun r => won E key r.1 r.2 := by
    rw [butShown]
    refine congrArg _ (funext fun key => congrArg _ (funext fun w => Eq.trans ?_ (aside_won E key _)))
    refine congrArg₂ _ (congrArg (fun g => aside Table.law (Prog.serve g (A w) _)) (funext₂ ?_)) rfl
    rintro (x | x) s <;> rfl
  have F0 : 0 ≤ F := zero_le_one.trans (ENNReal.one_le_ofReal.1 (Under.one_le under))
  refine Below.pr (by positivity) ?_
  rw [a, b, ← factor_eq F0, moving_eq, via_feigning]
  simp only [serve_feigning, _root_.map_bind, aside_sample, ← moving_eq]
  exact below_shown h₁ fun key w => (((below C C' Q key under (A w)).serve _ _).map _).left _

end Three.Wire
end LateApproval
