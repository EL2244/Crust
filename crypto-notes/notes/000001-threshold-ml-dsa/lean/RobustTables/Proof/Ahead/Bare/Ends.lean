import RobustTables.Proof.Ahead.Bare.Counts

/-! # Both games are the caller beside the store on values -/
noncomputable section
namespace RobustTables.Bare
open Common Common.KeyOnly MoulinTables Function Classical
open MoulinCores (coupled_maps)
open scoped ENNReal
variable {p : Profile} {α β : Type}

section Beside
variable {Q Z σ : Type} {A : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (G : (x : Q) → σ → PMF (A x × σ))
/-- A host for one family of calls, beside random oracles. -/
def beside : (x : Q ⊕ Z) → Tab V × σ → PMF (Two A V x × Tab V × σ)
  | .inl x, u => (G x u.2).map fun r => (r.1, u.1, r.2)
  | .inr z, u => (ro ν z u.1).map fun r => (r.1, r.2, u.2)
theorem under_keeps : under G (keeps ν) = beside ν G := by
  funext x u
  rcases x with x | z
  · simp only [under, keeps, beside, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · simp only [under, keeps, beside]
    cases e : u.1 z with
    | some v => rw [ro_some ν e]; simp only [lawWith_pure, PMF.pure_map]
    | none => rw [ro_none ν e]; simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem mean_aside (c : Prog (Q ⊕ Z) (Two A V) α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith G (aside ν c) s) φ = mean (lawWith (beside ν G) c (fun _ => none, s)) fun r => φ (r.1, r.2.2) := by
  rw [aside, mean_lawWith_map, mean_lawWith_serve, under_keeps]
theorem ends_seq {P : β → Prop} (c : Prog Q A α) {f : α → Prog Q A β} (h : ∀ a, Leaves P (f a)) : Leaves P (c >>= f) := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem ends_ite {P : α → Prop} {c : Prop} [Decidable c] {a b : Prog Q A α} (h : Leaves P a) (h' : Leaves P b) : Leaves P (if c then a else b) := by
  split_ifs; exacts [h, h']
theorem ends_elim {P : α → Prop} {o : Option β} {a : Prog Q A α} {f : β → Prog Q A α} (h : Leaves P a) (h' : ∀ b, Leaves P (f b)) :
    Leaves P (o.elim a f) := by cases o; exacts [h, h' _]
end Beside

/-! ## Runs beside the hash -/
theorem pr_eq (c : P Prop) : Pr c = (mean (lawWith hashes c fun _ => none) fun r => ind r.1).toReal := by
  rw [Common.Pr, law_eq_lazy, MoulinCores.Blur.lazy_ro, ← mean_ind_true, mean_map]
variable (key : Key)
theorem under_keeper : under hashes (keeper (p := p) key) = below key := by
  funext x u
  rcases x with z | x
  · simp only [under, keeper, below, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · simp only [under, keeper, below, lawWith_sample, PMF.map_comp]; rfl
theorem law_keeper (c : Code p α) (V : Vault p) (H : Hashes) :
    lawWith hashes (c.serve (keeper key) V) H = (lawWith (below key) c (V, H)).map fun r => ((r.1, r.2.1), r.2.2) :=
  ext_mean fun φ => by rw [mean_lawWith_serve, under_keeper, mean_map]
theorem real_low (b : Bool) (z : Bytes ⊕ Ask p) (s) :
    lawWith (real key b) (op (.low z)) s = (below key z s.1).map fun r => (r.1, r.2, s.2) := lawWith_call ..
theorem real_emb (b : Bool) (c : Code p α) (s) :
    lawWith (real key b) (emb c) s = (lawWith (below key) c s.1).map fun r => (r.1, r.2, s.2) := by
  unfold emb
  induction c using Prog.induction_do generalizing s with
  | hp a => simp only [via_pure, lawWith_pure, PMF.pure_map]
  | hs β l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, PMF.map_bind, ih]
  | hc z k ih =>
    rw [via_bind, via_call, lawWith_seq, real_low, lawWith_call_seq, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 _)
theorem below_hash (c : P α) (s : Vault p × Hashes) :
    lawWith (below key) (c.via MoulinTables.hash) s = (lawWith hashes c s.2).map fun r => (r.1, s.1, r.2) := by
  induction c using Prog.induction_do generalizing s with
  | hp a => simp only [via_pure, lawWith_pure, PMF.pure_map]
  | hs β l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, PMF.map_bind, ih]
  | hc z k ih =>
    have e : lawWith (below key) (MoulinTables.hash (p := p) z) s = (hashes z s.2).map fun r => (r.1, s.1, r.2) := lawWith_call ..
    rw [via_bind, via_call, lawWith_seq, e, lawWith_call_seq, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 _)
/-- The chance of the last test. -/
def last (B : Book p) (y : Bytes × Sig) (H : Hashes) : ℝ≥0∞ := mean (lawWith hashes (Firm.forged key B y) H) fun r => ind r.1
variable (C C' : Finset p.Party) (Q : ℕ)
theorem win_caller (b : Bool) (A : BasePlayer p (Bytes × Sig)) : winReal key b (caller C C' Q key A) =
    mean (lawWith (under (real key b) (front C C' Q)) A ((({}, fun _ => none), {}), ({}, fun _ => none), fun _ => none))
      fun r => last key r.2.1.2 r.1 r.2.2.1.2 := by
  rw [winReal, caller, mean_lawWith_seq, mean_lawWith_serve]
  refine congrArg _ (funext fun r => ?_)
  rw [real_emb, mean_map, below_hash, mean_map, last]

/-! ## The base game -/
def baseHost : (x : Bytes ⊕ Base p) → Kept × Book p × Vault p → P (Two (fun _ => Out) Base.Reply x × Kept × Book p × Vault p)
  | .inl z, s => (·, s) <$> call z
  | .inr x, s => baseMove C C' Q key x s
theorem baseRun_eq (A : BasePlayer p α) : baseRun C C' Q key A = A.serve (baseHost key C C' Q) (({}, fun _ => none), {}, {}) := by
  unfold baseRun; congr 1

theorem left : Left := fun p C C' Q key A => by
  rw [pr_eq, win_caller, baseRun_eq, mean_lawWith_seq, mean_lawWith_serve]
  refine le_of_eq (congrArg ENNReal.toReal ?_)
  have := lawWith_abs (h := under hashes (baseHost key C C' Q)) (h' := under (real key false) (front C C' Q))
    (fun s => ((s.1.1, s.1.2.1), (s.1.2.2, s.2), fun _ => none)) ?_ A ((({}, fun _ => none), {}, {}), fun _ => none)
  · rw [← this, mean_map]; rfl
  rintro x ⟨⟨⟨U, said⟩, B, V⟩, H⟩
  rcases x with z | x | y | n
  · simp only [under, baseHost, front, lawWith_map, lawWith_call, op, real, below, PMF.map_comp]; rfl
  · simp only [under, baseHost, baseMove, front]
    split_ifs
    · simp only [lawWith_map, law_keeper, real_emb, PMF.map_comp]; rfl
    · simp only [lawWith_pure, PMF.pure_map]
  · simp only [under, baseHost, baseMove, front, Spare.reveal]
    split_ifs
    · simp only [lawWith_map, op, lawWith_call, real, lawWith_pure, PMF.pure_map, Bool.false_eq_true, if_false]
    · simp only [lawWith_map, op, lawWith_call, real, lawWith_pure, PMF.pure_map, Bool.false_eq_true, if_false]
  · simp only [under, baseHost, baseMove, front, lawWith_pure, PMF.pure_map]

/-! ## The game on the ideal steps -/
/-- The two sets hold the same nonces and kits. -/
def Agree (made M : Set Item) : Prop := ∀ y, (∀ n, y ≠ .coin n) → (y ∈ made ↔ y ∈ M)
theorem made_step (x : Call p) (B : Book p) {made : Set Item} (h : Agree made B.made) :
    Leaves (fun r => Agree (madeBy made x r.1) r.2.made) (Book.step C C' Q x B) := by
  have grow (z : Item) : Agree (insert z made) (insert z B.made) := fun y hy => by simp only [Set.mem_insert_iff, h y hy]
  unfold Book.step
  split
  · cases x <;> simp only [Book.act]
    case key | take | close | restart => first | exact h | (split_ifs <;> exact h)
    case nonce | kit => split_ifs; exacts [h, fun _ => grow _]
    case coin n =>
      split_ifs
      · exact h
      · exact fun _ y hy => (h y hy).trans ⟨Set.mem_insert_of_mem _, fun m => m.resolve_left (hy n)⟩
    case commit => split_ifs; exacts [fun _ => h, h]
    case plus => exact fun _ => h
    case hold => split_ifs <;> exact h
    case list => split_ifs; exacts [fun _ => h, h, h]
    case step j n toss reply more =>
      exact ends_elim h fun o => ends_ite (ends_seq _ fun picks => ends_ite h (ends_elim h fun r => ends_ite (ends_seq _ fun _ => h) h)) h
    case ask n =>
      refine ends_elim h fun r => ?_
      split
      · exact ends_ite (fun _ => h) h
      · exact h
    case reclaim => split; (· split_ifs <;> exact h); exact h
    case spend => split <;> exact h
  · cases x <;> first | exact h | skip
    dsimp only
    split_ifs; exacts [h, fun _ => h]
def aroundHost : (x : Bytes ⊕ Call p) → Book p → Code p (Two (fun _ => Out) Call.Reply x × Book p)
  | .inl x, B => (·, B) <$> MoulinTables.hash x
  | .inr x, B => Book.step C C' Q x B
theorem around_eq (A : Adversary p α) : around C C' Q A = A.serve (aroundHost C C' Q) {} := by unfold around; congr 1
/-- What answers the calls of the host inside `bare`. -/
abbrev outer := beside Hidden.law (under (below key) (aroundHost C C' Q))
theorem outer_lift (x : Bytes ⊕ Call p) (u) : lawWith (outer key C C' Q) (lift (call (R := Two (fun _ => Out) Call.Reply) x)) u =
    (lawWith (below key) (aroundHost C C' Q x u.2.1) u.2.2).map fun r => (r.1.1, u.1, r.1.2, r.2) := by
  simp only [lift, via_call, lawWith_call, beside, under, PMF.map_comp]; rfl

theorem right : Right := fun p C C' Q key A => by
  rw [pr_eq, win_caller, mean_lawWith_seq, law_keeper, mean_map, around_eq, mean_lawWith_serve, bare_eq, mean_lawWith_map, mean_aside,
    mean_lawWith_serve]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_ind_le_one _ _)) ?_
  have sim : MoulinCores.Sim (fun t u => t = ((u.1.1, u.2.2.1), u.2.2.2, u.2.1) ∧ Agree u.1.2 u.2.2.1.made)
      (under (real key true) (front C C' Q)) (under (outer key C C' Q) bareHost) := by
    rintro x _ ⟨⟨⟨U, said⟩, made⟩, T, B, V, H⟩ ⟨rfl, h⟩
    rcases x with z | x | y | n
    · simp only [under, front, bareHost, lawWith_map]
      erw [real_low, outer_lift]
      simp only [aroundHost, MoulinTables.hash, lawWith_map, lawWith_call, below, PMF.map_comp]
      exact coupled_maps _ fun _ _ => ⟨rfl, rfl, h⟩
    · simp only [under, front, bareHost]
      split_ifs
      · simp only [lawWith_map, real_emb]
        erw [outer_lift]
        simp only [aroundHost, PMF.map_comp]
        exact coupled_maps _ fun r hr => ⟨rfl, rfl, lawWith_leaves (made_step C C' Q x B h) _ r hr⟩
      · simp only [lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, rfl, h⟩
    · have e : (y ∈ made ∧ y ∉ U.used ∧ ∀ n, y ≠ .coin n) ↔ (y ∈ B.made ∧ y ∉ U.used ∧ ∀ n, y ≠ .coin n) :=
        and_congr_left fun c => h y c.2
      simp only [under, front, bareHost, Spare.reveal, e]
      split_ifs <;>
      · simp only [lawWith_map, op, own, lawWith_call, real, beside, if_true, PMF.map_comp]
        exact coupled_maps _ fun _ _ => ⟨rfl, rfl, h⟩
    · simp only [under, front, bareHost, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, rfl, h⟩
  have := sim.run A (s := ((({}, fun _ => none), {}), ({}, fun _ => none), fun _ => none))
    (t := ((({}, fun _ => none), ∅), fun _ => none, {}, {}, fun _ => none)) ⟨rfl, fun _ _ => Iff.rfl⟩
    (fun r => last key r.2.1.2 r.1 r.2.2.1.2) (fun r => last key r.2.2.2.1 r.1 r.2.2.2.2.2) (fun _ => mean_ind_le_one _ _)
    fun r r' c => by rw [c.1, c.2.1]
  rw [one_mul, add_zero] at this
  exact this

end RobustTables.Bare
