import KeyMoves.Proof.EngineOne
import MoulinTables.Proof.Wire.Whole

/-! # From messages to the ideal steps, for a fixed key, a fixed hash and any last test -/
noncomputable section
namespace KeyMoves.OnEngine.WireAt
open Common Common.KeyOnly Finset Function Classical
open MoulinTables MoulinTables.Wire MoulinTables.Wire.Ends
open MoulinCores (Costs costs_iff)
open MoulinCores.Wire.Relay (both byG mean_aside fixed_true spent_zero)
open scoped ENNReal
variable {p : Profile} {R : Wire.Rings p} (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (key : KeyOnly.Key) {α : Type}

theorem law_quiet {c : P α} (h : Costs (fun _ => 1) c 0) (T) : law c T = fixed (V := fun _ => Out) g c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact bind_congr_support _ fun b hb => ih b (h b hb)
  | ask x k ih => exact absurd h.1 (by simp)
/-- The hash is answered by the function. -/
def byHash : (x : Bytes ⊕ Post R) → Caller R (Two (fun _ => Out) Post.Reply x)
  | .inl z => pure (g z)
  | .inr x => post (.inr x)
/-- The preparers as a caller of a board, with the last test. -/
def caller (A : Player R α) (φ : α → List Bytes → Prop) : Caller R Prop :=
  ((fun r => φ r.1 r.2.desk.book.signed) <$> A.serve (outerHost C C' Q key) {}).via (byHash g)
theorem pr_board (h : Host R) (quiet : ∀ x B, Costs (Sum.elim (fun _ => 1) fun _ => 0) (h x B) 0) (A : Player R α) (φ) :
    Pr (run h (caller g C C' Q key A φ)) = (mean (lawWith (under (under (both Table.law (byG g)) (Relay.boardHost h)) (outerHost C C' Q key)) A
      ({}, {}, fun _ => none, ())) fun r => ind (φ r.1 r.2.1.desk.book.signed)).toReal := by
  have e : run h (caller g C C' Q key A φ) = Prod.fst <$> aside Table.law ((caller g C C' Q key A φ).serve (Relay.boardHost h) {}) := by
    unfold run; congr 3
  have q : Costs (fun _ => 1) (run h (caller g C C' Q key A φ)) 0 := by
    rw [e]
    refine Costs.map (costs_aside (Costs.serve (c := Sum.elim (fun _ => 1) fun _ => 0) ?_ (Costs.via (c := fun _ => 0) ?_ (Costs.zero _ 0)) _))
    · rintro (z | x) B
      exacts [(Costs.call le_rfl).map, quiet x B]
    · rintro (z | x)
      exacts [trivial, Costs.call le_rfl]
  rw [Common.Pr, law_quiet g q, fixed_true, e, mean_lawWith_map, mean_aside, mean_lawWith_serve, caller, lawWith_via]
  have same : (fun x s => lawWith (under (both Table.law (byG g)) (Relay.boardHost h)) (byHash g x) s) =
      under (both Table.law (byG g)) (Relay.boardHost h) := by
    funext x s
    rcases x with z | x
    · simp only [byHash, lawWith_pure, under, Relay.boardHost, lawWith_map, lawWith_call, both, byG, PMF.pure_map]
    · exact lawWith_call ..
  rw [same, mean_lawWith_map, mean_lawWith_serve]

theorem board_quiet {f k} (hf : ∀ j l J M, Costs (Sum.elim (fun _ => 1) fun _ => 0) (f j l J M) 0) (x : Post R) (B) :
    Costs (Sum.elim (fun _ => 1) fun _ => 0) (board C C' f k x B) 0 := by
  unfold board
  refine Costs.ite ?_ trivial
  cases x with
  | hash z =>
    refine Costs.map ?_
    cases B.set z
    exacts [costs_look _, trivial]
  | send j l J => exact (hf ..).map
  | «show» j v i k => exact (costs_look _).map
theorem real_quiet (x : Post R) (B) : Costs (Sum.elim (fun _ => 1) fun _ => 0) (realBoard C C' x B) 0 :=
  board_quiet C C' (fun j l J _ => Costs.map ((costs_secrets l).bind (b := 0) (fun s => (costs_look _).bind (b := 0) (fun _ =>
    (costs_locked C' ..).bind (b := 0) (fun _ => (costs_streams C' ..).bind (b := 0) (fun _ => by trivial) le_rfl) le_rfl) le_rfl) le_rfl)) x B
theorem lock_quiet (x : Post R) (B) : Costs (Sum.elim (fun _ => 1) fun _ => 0) (lockBoard C C' x B) 0 := by
  refine board_quiet C C' (fun j l J M => (costs_fake C C' ..).bind (b := 0) (fun o => ?_) le_rfl) x B
  cases l with
  | step v =>
    exact Costs.bind (a := 0) (b := 0) ((costs_foldlM (a := 0) (fun _ _ => Costs.ite (costs_unlock C C' ..) (by trivial)) _ _).le (by simp))
      (fun _ => by trivial) le_rfl
  | _ => trivial

theorem costs_caller {c : Bytes ⊕ Post R → ℕ} {c' : Bytes ⊕ Move R → ℕ} (h₀ : ∀ z, c (.inl z) = 0) (h₁ : ∀ j l J, c (.inr (.send j l J)) = 0)
    (h₂ : ∀ z, c (.inr (.hash z)) ≤ c' (.inr (.hash z))) (h₃ : ∀ j v i k n i', c (.inr (.show j v i k)) ≤ c' (.inr (.show j n i' k)))
    {A : Player R α} {n} (hA : Costs c' A n) (φ) : Costs c (caller g C C' Q key A φ) n := by
  have hz (z) : Costs c (post (R := R) (.inl z)) 0 := Costs.call (h₀ z).le
  have hs (j l J) : Costs c (post (R := R) (.inr (.send j l J))) 0 := Costs.call (h₁ ..).le
  refine Costs.via (c := c) (by rintro (z | x); exacts [trivial, Costs.call le_rfl]) (Costs.map (Costs.serve ?_ hA _))
  rintro (z | z | ⟨j, a⟩ | ⟨j, n, i, k⟩ | ⟨x, named⟩) s
  · exact (hz z).map.le (Nat.zero_le _)
  · exact (Costs.call (h₂ z)).map
  · refine Costs.le (a := 0) (Costs.ite ((costs_early hz key _ _).bind (b := 0) (fun o => Costs.ite ?_ trivial) le_rfl) trivial) (Nat.zero_le _)
    have tail (y : Name → p.Party → Pair) (f : _ → (Move.commit (R := R) j a).Reply × Ends.State R) :
        Costs c (post (R := R) (.inr (.send j (.commit a) (commitJob s.desk s.vault (y a) a))) >>= fun u => pure (f u)) 0 :=
      (hs ..).bind (b := 0) (fun _ => trivial) le_rfl
    exact Costs.ite (tail ..) ((Costs.sample _ 0).map.bind (b := 0) (fun _ => tail ..) le_rfl)
  · simp only [outerHost, outerMove]
    cases s.desk.kitAt j n i with
    | none => trivial
    | some κ =>
      cases s.body j n i with
      | none => trivial
      | some v => exact (Costs.call (h₃ ..)).bind (b := 0) (fun _ => Costs.ite (costs_early hz key _ _).map trivial) le_rfl
  · refine Costs.le (a := 0) (Costs.ite ((costs_early hz key _ _).bind (b := 0) (fun o => ?_) le_rfl) trivial) (Nat.zero_le _)
    dsimp only
    cases (s.desk.note named o.1.2 x o.1.1).2 with
    | none => trivial
    | some m => exact (hs ..).map
theorem caller_calls {A : Player R α} {h h' m} (hA : A.Calls h h' m) (φ) : (caller g C C' Q key A φ).Calls h' m := by
  refine ⟨costs_iff.1 (costs_caller g C C' Q key ?_ ?_ ?_ ?_ (costs_iff.2 hA.2.1) φ), costs_iff.1 (costs_caller g C C' Q key ?_ ?_ ?_ ?_ (costs_iff.2 hA.2.2) φ)⟩
  all_goals intros; rfl

/-- The game on messages is the caller beside the real board. -/
theorem to_real {ε : ℝ} (hR : R.Ok ε) (A : Player R α) (φ : α → List Bytes → Prop) :
    mean (lawWith (Real.plain g C C' Q key) A (({}, {}), fun _ => none, ())) (fun r => ind (φ r.1 r.2.1.1.book.signed)) ≤
      mean (lawWith (Real.above g C C' Q key) A ({}, {}, fun _ => none, ())) fun r => ind (φ r.1 r.2.1.desk.book.signed) := by
  have K := partKeeps p R C C' Q g key
  rw [Real.plain_soon hR K A _ fun r => ind (φ r.1 r.2.1.book.signed)]
  have c := Coupled.run (Inv := fun _ => Real.Rel g C key) (c := fun _ => 0) (κ := 1) (δ := 0) le_rfl
    (fun x s t n _ r => (Real.step K x s t r).mono (fun _ _ e => e) (by simp) (by simp)) (p := A) (n := 0) (spent_zero A)
    (s := ((({}, {}), fun _ => none, ()), 0)) (t := ({}, {}, fun _ => none, ())) ⟨rfl, K.first, rfl⟩
  have := c (fun r => ind (φ r.1 r.2.1.1.1.book.signed)) (fun r => ind (φ r.1 r.2.1.desk.book.signed)) (fun _ => ind_le_one _)
    fun r r' ⟨e, _, i⟩ => by simp only [e, i.1, le_refl]
  rwa [pow_zero, one_mul, mul_zero, add_zero] at this
/-- Beside the last board the caller reads only what the ideal steps show. -/
theorem from_lock (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (A : Player R α) (φ : α → List Bytes → Prop) :
    mean (lawWith (Relay.hostL g C C' Q key) A ({}, {}, fun _ => none, ())) (fun r => ind (φ r.1 r.2.1.desk.book.signed)) ≤
      mean (lawWith (Relay.hostR g C C' Q key) A (({}, {}), fun _ => none, {}, {})) fun r => ind (φ r.1 r.2.2.2.1.signed) := by
  have K := partKeeps p R C C' Q g key
  have c := Coupled.run (Inv := fun _ => Relay.Rel g C C' key) (c := fun _ => 0) (κ := 1) (δ := 0) le_rfl
    (fun x s t n _ r => (Relay.step ok hC hf K x s t r).mono (fun _ _ e => e) (by simp) (by simp)) (p := A) (n := 0) (spent_zero A)
    (s := ({}, {}, fun _ => none, ())) (t := (({}, {}), fun _ => none, {}, {}))
    ⟨rfl, rfl, rfl, K.first, ⟨_, rfl, fun _ => Iff.rfl⟩, .first ok hC hf, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨nofun, nofun⟩, nofun⟩
  have := c (fun r => ind (φ r.1 r.2.1.desk.book.signed)) (fun r => ind (φ r.1 r.2.2.2.1.signed)) (fun _ => ind_le_one _)
    fun r r' ⟨e, _, i⟩ => by obtain ⟨ρ, b, -⟩ := i.2.2.2.book; rw [e, b]; exact le_rfl
  rwa [pow_zero, one_mul, mul_zero, add_zero] at this
/-- The game on ideal steps as a run beside one host. -/
theorem ideal_eq (A : Adversary p α) (φ : α → List Bytes → Prop) :
    fixed (V := fun _ => Out) g (do let r ← (around C C' Q A).serve (keeper key) {}; pure (φ r.1.1 r.1.2.signed)) True =
      mean (lawWith (Relay.ideal' g C C' Q key) A ({}, {})) fun r => ind (φ r.1 r.2.1.signed) := by
  rw [bind_pure_comp, fixed_true, mean_lawWith_map, mean_lawWith_serve, MoulinTables.around, mean_lawWith_serve]
  have k : under (byG g) (keeper (p := p) key) = fun x u => (Ends.beside g (Vault.answer key) x u.1).map fun r => (r.1, r.2, ()) := by
    funext x u
    rcases x with x | x
    · simp only [under, keeper, lawWith_map, lawWith_call, byG, PMF.pure_map, Ends.beside]
    · simp only [under, keeper, lawWith_sample, PMF.map_comp, Ends.beside]; rfl
  have b {β : Type} (c : MoulinTables.Code p β) (V) : lawWith (under (byG g) (keeper key)) c (V, ()) =
      (lawWith (Ends.beside g (Vault.answer key)) c V).map fun r => (r.1, r.2, ()) :=
    (lawWith_abs (fun V => (V, ())) (fun x V => by rw [k]) c V).symm
  rw [← mean_map (f := fun r : α × Book p × Vault p × Unit => (r.1, r.2.1, r.2.2.1)) (g := fun r => ind (φ r.1 r.2.1.signed)),
    lawWith_abs (fun u : Book p × Vault p × Unit => (u.1, u.2.1)) (h' := Relay.ideal' g C C' Q key)]
  rintro (x | x) ⟨B, V, ⟨⟩⟩
  · rw [under, b]
    simp only [MoulinTables.hash, lawWith_map, lawWith_call, Ends.beside, PMF.pure_map, Relay.ideal']
  · rw [under, b]
    simp only [PMF.map_comp, Relay.ideal']; rfl
end WireAt
open Common Common.KeyOnly MoulinTables MoulinTables.Wire MoulinTables.Wire.Ends WireAt
open MoulinCores.Wire.Relay (mean_aside fixed_true)

theorem wireToIdeal : WireToIdeal := fun t Q key g α P φ k ε h h' m J hP => by
  have pos : 0 ≤ ε := le_trans (by positivity) J.rings.large.1
  have a := stepPads _ _ t.C t.C'.1 ε (caller g t.C t.C'.1 Q key P φ) J.profile J.rings J.sets.2 t.C'.2
  have b := stepLocks _ _ t.C t.C'.1 ε (caller g t.C t.C'.1 Q key P φ) h' m J.profile J.rings J.sets.2 t.C'.2 (caller_calls g _ _ Q key hP φ)
  have c := a.trans b
  rw [pr_board g _ _ Q key _ (real_quiet _ _), pr_board g _ _ Q key _ (lock_quiet _ _)] at c
  have l : t.onWire Q key g P φ = mean (lawWith (Real.plain g t.C t.C'.1 Q key) P (({}, {}), fun _ => none, ()))
      fun r => ind (φ r.1 r.2.1.1.book.signed) := by
    rw [Team.onWire, bind_pure_comp, fixed_true, mean_lawWith_map, mean_aside]
    refine Eq.trans ?_ (mean_lawWith_serve (Real.low g) (Real.wireHost t.C t.C'.1 Q key) P ({}, {}) (fun _ => none, ())
      fun r => ind (φ r.1.1 r.1.2.1.book.signed))
    congr 3
    funext x s; cases x <;> rfl
  have r : t.onIdeal Q key g (Wire.translate t.C t.C'.1 Q P) φ = mean (lawWith (Relay.hostR g t.C t.C'.1 Q key) P (({}, {}), fun _ => none, {}, {}))
      fun r => ind (φ r.1 r.2.2.2.1.signed) := by
    have e : Wire.translate t.C t.C'.1 Q P = Prod.fst <$> aside Table.law (P.serve (Relay.relayHost t.C t.C'.1 Q) ({}, {})) := by
      unfold Wire.translate; congr 3
    rw [Team.onIdeal, ideal_eq, e, mean_lawWith_map, mean_aside, mean_lawWith_serve]
    rfl
  rw [l, r]
  refine (to_real g _ _ Q key J.rings P φ).trans (le_trans ?_ (add_le_add (from_lock g _ _ Q key J.profile J.sets.2 t.C'.2.le P φ) le_rfl))
  rw [← ENNReal.ofReal_toReal (mean_ind_ne_top (lawWith (Relay.hostL g t.C t.C'.1 Q key) P _) _), ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
  exact (ENNReal.ofReal_toReal (mean_ind_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal c)

end KeyMoves.OnEngine
