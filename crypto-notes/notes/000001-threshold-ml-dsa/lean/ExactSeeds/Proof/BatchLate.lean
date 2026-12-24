import ExactSeeds.Proof.BatchHost
import ExactSeeds.Proof.BatchKernel
import ExactSeeds.Proof.BatchSpoil
/-! # The game with batches in rounds, seen from the simulation

A state of the simulation fixes a distribution on states of the game: the hidden values of each batch that has begun and not yet
gone on are drawn given all its openings. -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Function Common ExactSeeds.Protocol ExactSeeds.Batch
open scoped ENNReal

section Under
variable {N : ℕ} {G : Program N} {Δ : Dealing G} {Q₀ Q Q' σ τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {R' : Q' → Type}
/-- What stands behind the steps, with its calls answered by a host. -/
def below (back : Back Δ R₀ R σ) (k : (y : Q) → τ → Prog Q' R' (R y × τ)) : Back Δ R₀ R' (σ × τ) where
  base x u := (fun r => (r.1.1, r.1.2, r.2)) <$> (back.base x u.1).serve k u.2
  start b r u := (back.start b r u.1).serve k u.2
  opened z u := back.opened z u.1
section
variable (A : Mat) (back : Back Δ R₀ R σ) (d : Desk Δ) (s : σ)
def passing (x : Ask N Δ.rule) : Prog Q R (Shown Δ × Desk Δ × σ) := (fun a => (.inl a.1, d, a.2)) <$> back.base (.inr x) s
def opening (z : Note Δ) : Prog Q R (Shown Δ × Desk Δ × σ) := pure (.inr ((back.opened z s).upTo z.Has),
  { d with note := update d.note z.b (some { z with seen := (back.opened z s).upTo z.Has }) }, s)
def going (z : Note Δ) (spoil : Bool) : Prog Q R (Shown Δ × Desk Δ × σ) :=
  back.base (.inr (.go z.b (z, z.seen) (Δ.known z.pieces).named)) s >>= fun a =>
    if a.1 = .done then (if spoil then passing back { d with gone := update d.gone z.b true } a.2 (.spoil z.b)
      else pure (.inl .done, { d with gone := update d.gone z.b true }, a.2)) else pure (.inl a.1, d, a.2)
def living (b : ℕ) (k : Note Δ → Prog Q R (Shown Δ × Desk Δ × σ)) : Prog Q R (Shown Δ × Desk Δ × σ) :=
  if d.gone b then pure (.inl .refused, d, s) else (d.note b).elim (pure (.inl .refused, d, s)) k
/-- The steps, with their parts named. -/
def moving : Move Δ → Prog Q R (Shown Δ × Desk Δ × σ)
  | .outer (.go ..) => pure (.inl .refused, d, s)
  | .outer (.spoil b) => if d.gone b then passing back d s (.spoil b) else living d s b (going back d s · true)
  | .outer x => passing back { d with reqs := grown d.reqs x } s x
  | .begin b p => d.reqs[b]?.elim (pure (.inl .refused, d, s)) fun r =>
    if d.note b = none ∧ ∀ k, ∀ x ∈ partsOf r k, x.1 ≠ b → d.gone x.1 then
      back.start b r s >>= fun s => opening back d s ⟨A, b, r, p, fun _ => none, .blank⟩
    else pure (.inl .refused, d, s)
  | .enter b F y given => living d s b fun z =>
    if z.Has F ∨ (F = .round ∧ ¬ z.Has .nonce) then pure (.inl .refused, d, s)
    else if given = z.seen ∧ Δ.Tie z.r z.pieces F y (if F = .round then z.seen.diff else 0) then
      opening back d s { z with named := update z.named F (some y) }
    else going back d s z true
  | .finish b given => living d s b fun z => if given ≠ z.seen then going back d s z true
    else if ∀ F, z.Has F then going back d s z false else pure (.inl .refused, d, s)
theorem steps_inr (m : Move Δ) : steps A back (.inr m) (d, s) = moving A back d s m := by
  rcases m with x | ⟨b, p⟩ | ⟨b, F, y, given⟩ | ⟨b, given⟩
  · cases x
    case spoil b =>
      refine if_congr Iff.rfl rfl (if_congr Iff.rfl rfl (congrArg _ (funext fun z => ?_)))
      exact congrArg _ (funext fun ⟨a, s⟩ => by cases a <;> simp [passing])
    all_goals rfl
  · rfl
  · refine if_congr Iff.rfl rfl (congrArg _ (funext fun z => if_congr Iff.rfl rfl (if_congr Iff.rfl rfl ?_)))
    exact congrArg _ (funext fun ⟨a, s⟩ => by cases a <;> simp [passing])
  · refine if_congr Iff.rfl rfl (congrArg _ (funext fun z => if_congr Iff.rfl ?_ (if_congr Iff.rfl ?_ rfl)))
    all_goals exact congrArg _ (funext fun ⟨a, s⟩ => by cases a <;> simp [passing])
end
theorem steps_serve (A : Mat) (back : Back Δ R₀ R σ) (k : (y : Q) → τ → Prog Q' R' (R y × τ)) (x : Q₀ ⊕ Move Δ)
    (d : Desk Δ) (s : σ) (t : τ) : (steps A back x (d, s)).serve k t =
      (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$> steps A (below back k) x (d, s, t) := by
  have pass (d s t x) : (passing back d s x).serve k t =
      (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$> passing (below back k) d (s, t) x := by
    simp [passing, below, Functor.map_map]
  have go (z spoil) : (going back d s z spoil).serve k t =
      (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$> going (below back k) d (s, t) z spoil := by
    simp only [going, serve_seq, map_bind]
    rw [below, bind_map_left]
    refine congrArg _ (funext fun ⟨⟨a, s⟩, t⟩ => ?_)
    split_ifs
    exacts [pass .., rfl, rfl]
  have live (b) {f f'} (h : ∀ z, (f z).serve k t = (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$> f' z) :
      (living d s b f).serve k t = (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$> living (R := R') d (s, t) b f' := by
    unfold living
    split_ifs
    · rfl
    · cases d.note b
      exacts [rfl, h _]
  rcases x with y | m
  · simp [steps, below, Functor.map_map]
  rw [steps_inr, steps_inr]
  rcases m with x | ⟨b, p⟩ | ⟨b, F, y, given⟩ | ⟨b, given⟩
  · cases x
    case go => rfl
    case spoil b =>
      simp only [moving]
      split_ifs
      exacts [pass .., live b fun z => go z true]
    all_goals exact pass ..
  · simp only [moving]
    cases d.reqs[b]? <;> simp only [Option.elim]
    · rfl
    · split_ifs
      · rw [serve_seq, map_bind]; rfl
      · rfl
  · refine live b fun z => ?_
    split_ifs
    all_goals first | exact go .. | rfl
  · refine live b fun z => ?_
    split_ifs
    exacts [go .., go .., rfl]
end Under

variable {N : ℕ} {G : Program N} {Δ : Dealing G}
/-- The hidden values of all batches. -/
abbrev Hid (Δ : Dealing G) := ℕ → Option (Residues × Δ.Rest)
/-- A state of the simulation, with the bits of `w₁` and the hidden values of batches that have gone on. -/
structure Late (Δ : Dealing G) where
  (d : Desk Δ) (os : ℕ → Option Opened) (st : State N (Held Δ.rule)) (w1 : Name → Option Tops) (γ : Hid Δ)
/-- The hidden values of one batch, given all its openings. -/
def hiddenLaw (z : Note Δ) (h : Held Δ.rule) (o : Opened) : PMF (Option (Residues × Δ.Rest)) :=
  (after (z.start (heldParts h z.r)) o).bind fun y => (Δ.rest z.r).map fun κ => some (y.2, κ)
def Late.coord (t : Late Δ) (b : ℕ) : Option (PMF (Option (Residues × Δ.Rest))) :=
  if t.d.gone b then none else (t.d.note b).bind fun z => (t.os b).map (hiddenLaw z t.st.values)
def Late.hid (t : Late Δ) : PMF (Hid Δ) := redo t.coord t.γ t.d.reqs.length
def Late.store (t : Late Δ) (v : Hid Δ) : State N (Store Δ) := lifted (·, t.w1, v) t.st
/-- The named numbers meet their ties, and the note fits the openings `o`. -/
structure Fit (z : Note Δ) (o : Opened) : Prop where
  ties : ∀ F y, z.named F = some y → Δ.Tie z.r z.pieces F y (if F = .round then z.seen.diff else 0)
  round : z.Has .round → z.Has .nonce ∧ z.seen.diff = o.diff
structure Noted (A : Mat) (t : Late Δ) (b : ℕ) (z : Note Δ) : Prop where
  (A : z.A = A) (index : z.b = b) (req : t.d.reqs[b]? = some z.r)
  (carried : ∀ k, ∀ x ∈ partsOf z.r k, x.1 ≠ b → t.d.gone x.1)
  (opened : ∃ o, t.os b = some o ∧ o ∈ (openings G z.r).support ∧ z.seen = o.upTo z.Has ∧ Fit z o)
structure Inv (A : Mat) (t : Late Δ) : Prop where
  reqs : reqs t.st = t.d.reqs
  note : ∀ b z, t.d.note b = some z → Noted A t b z
  gone : ∀ b, t.d.gone b → t.d.note b ≠ none
  tops : ∀ a w, t.w1 a = some w → w = tops (A.app (modq (t.st.values.nonce a))) ∧
    t.d.gone a.1 ∧ t.d.gone (t.st.values.parts a).1.1 ∧ t.d.gone (t.st.values.parts a).2.1
theorem Noted.lt {A : Mat} {t : Late Δ} {b : ℕ} {z : Note Δ} (h : Noted A t b z) : b < t.d.reqs.length :=
  (List.getElem?_eq_some_iff.1 h.req).1

/-- The families that are entered have true ties. -/
theorem run_true (hG : G.Sound) {z : Note Δ} {o : Opened} (h : Fit z o) {y : ℕ → Vec 5 ℤ} {ξ : Residues} (κ : Δ.Rest)
    (e : openedBy (z.start y) ξ = o) (F : Family) (hF : z.Has F) : (z.run y ξ κ).True F := by
  have base (F : Family) (hF : z.Has F) : (z.run y ξ κ).T.True z.r ξ z.seen.diff F := by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hF
    exact Δ.sound _ _ _ _ _ _ F v hv (h.ties F v hv)
  cases F with
  | round =>
    have := base .round hF
    rw [(h.round hF).2, ← e] at this
    rw [Run.True, diff_eq (x := z.run y ξ κ) hG (base .nonce (h.round hF).1)]
    exact this
  | nonce | digit | mask => exact base _ hF

section Tied
variable {Q E α : Type} {R : Q → Type} (A : Mat) (g : (x : Q) → E → PMF (R x × E))
/-- States of the game and of the simulation. -/
abbrev Left (Δ : Dealing G) := Desk Δ × State N (Store Δ)
abbrev Right (Δ : Dealing G) := Desk Δ × (ℕ → Option Opened) × State N (Held Δ.rule)
/-- Two tests agree under the kernel. -/
def Agree (F : (α × Left Δ) × E → ℝ≥0∞) (F' : (α × Right Δ) × E → ℝ≥0∞) : Prop :=
  ∀ a (t : Late Δ) e, Inv A t → (mean t.hid fun v => F ((a, t.d, t.store v), e)) = F' ((a, t.d, t.os, t.st), e)
/-- Two programs carry tests that agree to equal means. -/
def Tied (t : Late Δ) (p : Hid Δ → Prog Q R (α × Left Δ)) (p' : Prog Q R (α × Right Δ)) : Prop :=
  ∀ F F', Agree A F F' → ∀ e, (mean t.hid fun v => mean (lawWith g (p v) e) F) = mean (lawWith g p' e) F'
variable {A g}
theorem tied_pure {t : Late Δ} (h : Inv A t) (a : α) :
    Tied A g t (fun v => pure (a, t.d, t.store v)) (pure (a, t.d, t.os, t.st)) := fun F F' hF e => by
  simpa only [mean_lawWith_pure] using hF a t e h
theorem Tied.congr {t t' : Late Δ} {p p₁ : Hid Δ → Prog Q R (α × Left Δ)} {p' : Prog Q R (α × Right Δ)} (h : Tied A g t' p₁ p')
    (e : t'.hid = t.hid) (e' : ∀ v ∈ t.hid.support, p v = p₁ v) : Tied A g t p p' := fun F F' hF s => by
  rw [← h F F' hF s, e]
  exact mean_congr _ fun v hv => by rw [e' v hv]
/-- A program that reads no hidden value may run first. -/
theorem tied_seq {β : Type} {t : Late Δ} (m : Prog Q R β) {P : β → Prop} (hm : Leaves P m)
    {p : β → Hid Δ → Prog Q R (α × Left Δ)} {p' : β → Prog Q R (α × Right Δ)} (h : ∀ b, P b → Tied A g t (p b) (p' b)) :
    Tied A g t (fun v => m >>= fun b => p b v) (m >>= p') := fun F F' hF e => by
  simp only [mean_lawWith_seq]
  rw [mean_comm]
  exact mean_congr _ fun r hr => h r.1 (lawWith_leaves hm e r hr) F F' hF r.2
end Tied
end ExactSeeds.Proof.Batch
