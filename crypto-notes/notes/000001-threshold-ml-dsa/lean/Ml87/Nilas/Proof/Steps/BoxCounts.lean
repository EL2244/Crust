import Ml87.Nilas.Proof.Steps.Plan
import Ml87.Nilas.Proof.Labels
import Ml87.Nilas.Proof.LowCalls
-- A copy of `Nilas.Proof.Steps.BoxCounts` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The counts of the layer into the box of many hidden openings

An oracle call of the adversary is one call of the box's oracle or one private call. The layer itself never calls the box's
oracle (its own reads are looks), and a move of the adversary makes at most `T + 1` looks, notes and commitments. -/
noncomputable section
namespace Nilas.Steps
open Common Common.Hop ShortLived Classical Function Nilas.Plan
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {α : Type}

/-- A mark on the box's messages and the private calls that weighs a look, a note or a commitment at most `k`, and nothing
else. -/
structure BoxMarks (c : BoxCall P U ⊕ Point I.PK P.b → Bool) (k : ℕ) : Prop where
  look : ∀ x n, (c (.inl (.look x n))).toNat ≤ k
  note : ∀ x d, (c (.inl (.note x d))).toNat ≤ k
  commit : ∀ h x p f, (c (.inl (.commit h x p f))).toNat ≤ k
  «show» : ∀ h, c (.inl (.show h)) = false
  side : ∀ z, c (.inr z) = false
variable {c : BoxCall P U ⊕ Point I.PK P.b → Bool} {k : ℕ}

theorem calls_routeOwn (m : BoxMarks c k) (x : Point I.PK P.b) : (routeOwn P I U x).Calls c (k * (isCommit x).toNat) := by
  cases x with
  | share h i op => exact (Prog.Calls.call (o := c) _).mono (by simpa [isCommit] using m.look _ _)
  | nonce kid i op => exact (Prog.Calls.call (o := c) _).mono (by simpa [isCommit] using m.look _ _)
  | _ => exact (Prog.Calls.call (o := c) _).mono (by simp [m.side])
theorem calls_viaOwn (m : BoxMarks c k) {p : Code I.PK P.b α} {j : ℕ} (h : p.Calls isCommit j) :
    (p.via (routeOwn P I U)).Calls c (k * j) := Prog.Calls.via (calls_routeOwn m) h
theorem calls_showAt (m : BoxMarks c k) (ℓ j : ℕ) : (showAt P I U ℓ j).Calls c 0 := by
  unfold showAt; split
  · exact (Prog.Calls.call (o := c) _).mono (by simp [m.show])
  · trivial
theorem calls_commitAt (m : BoxMarks c k) (ℓ j x p f) : (commitAt P I U ℓ j x p f).Calls c k := by
  unfold commitAt; split
  · exact (Prog.Calls.call (o := c) _).mono (m.commit ..)
  · trivial
theorem calls_forM {Q : Type} {R : Q → Type} {o : Q → Bool} {β : Type} (f : β → Prog Q R PUnit) (h : ∀ x, (f x).Calls o k) :
    ∀ l : List β, (l.forM f).Calls o (k * l.length)
  | [] => trivial
  | x :: l => by
    show (f x >>= fun _ => l.forM f).Calls o _
    exact Prog.Calls.bind_le (h x) (fun _ => calls_forM f h l) (by simp [Nat.mul_succ]; omega)
theorem calls_notes (m : BoxMarks c k) (label : ℕ → Label) (S : List ℕ) (ds : List Dig) :
    (notes P I U label S ds).Calls c (k * ds.length) :=
  (calls_forM _ (fun _ => (Prog.Calls.call (o := c) _).mono (m.note ..)) _).mono
    (Nat.mul_le_mul_left _ (by simp))

/-- Open and Reveal call no point of a commitment, and pass only with as many digests as parties. -/
theorem commit_open (S ds salt sum terms) (r : Run I.PK P.b) : («open» P S ds salt sum terms r).Calls isCommit 0 := by
  unfold «open»
  split_ifs
  any_goals trivial
  exact Prog.Calls.bind (b := 0) (calls_G (by rfl)) fun _ => Prog.Calls.bind (b := 0) (calls_G (by rfl)) fun _ => trivial
theorem ok_open (S ds salt sum terms) (r : Run I.PK P.b) :
    Leaves (fun x : Result I.PK P.b Seed => (∃ z, x.1 = .ok z) → ds.length = P.T) («open» P S ds salt sum terms r) := by
  unfold «open»
  split_ifs with h1 h2
  all_goals first
    | exact fun h => absurd h (by simp)
    | exact Hop.leaves_bind (P := fun _ => True) (Hop.leaves_true _) fun _ _ =>
        Hop.leaves_bind (P := fun _ => True) (Hop.leaves_true _) fun _ _ => fun _ => h2.2
theorem commit_reveal (a : Rho × Mat) (n salt ds sum ctx M) (r : Run I.PK P.b) :
    (reveal P a n salt ds sum ctx M r).Calls isCommit 0 := by
  unfold reveal; split
  · split_ifs
    any_goals trivial
    exact Prog.Calls.bind (b := 0) ((Prog.Calls.digest marks_commit.hash _ _).mono (by simp))
      fun _ => Prog.Calls.bind (b := 0) (calls_G (by rfl)) fun _ => trivial
  · trivial
theorem ok_reveal (a : Rho × Mat) (n salt ds sum ctx M) (r : Run I.PK P.b) :
    Leaves (fun x : Result I.PK P.b Seed => (∃ z, x.1 = .ok z) → ds.length = P.T) (reveal P a n salt ds sum ctx M r) := by
  unfold reveal; split
  · split_ifs with h1
    all_goals first
      | exact fun h => absurd h (by simp)
      | exact Hop.leaves_bind (P := fun _ => True) (Hop.leaves_true _) fun _ _ =>
          Hop.leaves_bind (P := fun _ => True) (Hop.leaves_true _) fun _ _ => fun _ => by simpa using h1
  · exact fun h => absurd h (by simp)

variable (m : BoxMarks (P := P) (I := I) (U := U) c k) {qI : ℕ} (hI : Bounded I qI)
include m hI
theorem calls_plain {x : Move P I} (hx : ¬ x.isOracle) (s : Held P I) : (plain P I U x s).Calls c ((P.T + 1) * k) := by
  have e : cost P.T 0 1 0 + 0 * qI = P.T + 1 := by simp [cost]
  exact (calls_viaOwn m (calls_step marks_commit hI hx s)).mono (by rw [e, Nat.mul_comm])
omit m hI in
theorem calls_foldl_box {Q : Type} {R : Q → Type} {o : Q → Bool} {β γ : Type} (f : γ → β → Prog Q R γ)
    (h : ∀ s x, (f s x).Calls o 0) : ∀ (l : List β) (s : γ), (l.foldlM f s).Calls o 0
  | [], _ => trivial
  | x :: l, s => by
    show (f s x >>= fun s' => l.foldlM f s').Calls o _
    exact Prog.Calls.bind (b := 0) (h s x) fun s' => calls_foldl_box f h l s'
omit hI in
theorem calls_showShareBox (ℓ r s) : (showShareBox P I U ℓ r s).Calls c 0 :=
  Prog.Calls.bind (b := 0) (calls_showAt m ..) fun _ => trivial
omit hI in
theorem calls_showNonceBox (ℓ r j e s) : (showNonceBox P I U ℓ r j e s).Calls c 0 :=
  Prog.Calls.bind (b := 0) (calls_showAt m ..) fun _ => trivial
omit hI in
theorem calls_showRunBox (s ℓ) : (showRunBox P I U s ℓ).Calls c 0 := by
  unfold showRunBox
  split
  · trivial
  · split
    · exact (calls_showShareBox m ..).map
    · refine calls_foldl_box _ (fun s j => ?_) _ _
      split
      · split
        · split_ifs
          · trivial
          · exact (calls_showNonceBox m ..).map
        · trivial
      · trivial
/-- A move of the adversary makes at most `T + 1` marked calls. -/
theorem calls_boxHost {x : Move P I} (hx : ¬ x.isOracle) (s : Held P I) :
    (boxHost P I U x s).Calls c ((P.T + 1) * k) := by
  have pl := calls_plain m hI hx s
  cases x with
  | point x => exact (hx rfl).elim
  | offer p L i =>
    simp only [boxHost]
    split
    · split_ifs
      · refine Prog.Calls.bind_le (a := 0) (b := k) ((calls_routeOwn m _).mono (by simp [isCommit]))
          (fun _ => Prog.Calls.bind_le (a := k) (b := 0) (calls_commitAt m ..) (fun v => ?_) le_rfl) (by nlinarith)
        split <;> trivial
      · trivial
    · trivial
  | «open» ℓ S ds salt sum terms =>
    simp only [boxHost]
    split
    · split_ifs
      · trivial
      · refine (calls_bind_leaves (c := k * P.T) ((calls_viaOwn m (commit_open ..)).mono (Nat.zero_le _))
          (Nilas.Plan.leaves_via (ok_open ..) _) fun y hy => ?_).mono (by nlinarith)
        split
        · next z e =>
          rw [← hy ⟨z, e⟩]
          exact Prog.Calls.bind_le (calls_notes m ..) (fun _ => (calls_showShareBox m ..).map) (by simp)
        · trivial
    · trivial
  | commit ℓ =>
    simp only [boxHost]
    split
    · split_ifs
      · trivial
      · split
        · refine Prog.Calls.bind_le (a := k) (b := 0) (calls_commitAt m ..) (fun v => ?_) (by nlinarith)
          split <;> trivial
        · trivial
      · split <;> trivial
    · trivial
  | reveal ℓ n salt ds sum ctx M =>
    simp only [boxHost]
    split
    · split_ifs
      · trivial
      · refine (calls_bind_leaves (c := k * P.T) ((calls_viaOwn m (commit_reveal ..)).mono (Nat.zero_le _))
          (Nilas.Plan.leaves_via (ok_reveal ..) _) fun y hy => ?_).mono (by nlinarith)
        split
        · next z o e h1 h2 h3 =>
          rw [← hy ⟨z, h1⟩]
          exact Prog.Calls.bind_le (calls_notes m ..) (fun _ => (calls_showNonceBox m ..).map) (by simp)
        · trivial
    · trivial
  | corrupt p =>
    simp only [boxHost]
    exact Prog.Calls.bind_le (a := 0) (b := (P.T + 1) * k) (calls_foldl_box _ (calls_showRunBox m) _ _)
      (fun _ => calls_plain m hI hx _) (by simp)
  | finish => exact pl
  | answer => exact pl
  | other => exact pl
omit m hI in
/-- The verdict calls no point of a commitment. -/
theorem commit_verdict (runs : Finset ℕ) (out : Output I) (s : Held P I) : (verdict P I U runs out s).Calls isCommit 0 := by
  have hash := (marks_commit (IK := I.PK) (b := P.b)).hash
  refine Prog.Calls.map (Prog.Calls.bind (b := 0) (Prog.Calls.bind (b := 0)
    ((calls_mapM (c := 0) fun _ _ => (Prog.Calls.accepts hash ..).mono (by simp)).mono (by simp)) fun _ => trivial) fun _ =>
    Prog.Calls.bind (b := 0) (calls_certVouch marks_commit ..) fun _ => Prog.Calls.bind (b := 0)
      ((calls_mapM (c := 0) fun _ _ => ((Prog.Calls.recompute hash ..).mono (by simp)).map).mono (by simp)) fun _ =>
      Prog.Calls.bind (b := 0) (Prog.Calls.bind (b := 0) ((calls_apart marks_commit ..).mono (by simp)) fun _ => trivial)
        fun _ => trivial)
omit m hI in
theorem marks_ask : BoxMarks (P := P) (I := I) (U := U) (onBelow Veiled.Call.isAsk) 0 := by
  constructor <;> intros <;> rfl
omit m hI in
theorem marks_counts : BoxMarks (P := P) (I := I) (U := U) (onBelow Veiled.Call.counts) 1 := by
  constructor <;> intros <;> rfl

omit m hI in
theorem boxCounts : BoxCounts := by
  intro P I n qS U w qI 𝒜 runs giv
  have fst : (first P I n).Calls isCommit 0 := (calls_first marks_commit giv.1 n).mono (by simp)
  refine ⟨fun x s hx => ?_, ?_, ?_⟩
  · cases x with
    | point x =>
      refine ⟨route P I U x, rfl, fun k => ?_⟩
      cases x <;> first | exact weigh_side _ (le_max_right ..) | exact weigh_below rfl (le_max_left ..)
    | _ => cases hx
  · have sends : Sends Move.isOracle 𝒜 qS := fun i => (giv.2 i).1.law
    obtain ⟨own, -, -⟩ := owns _ _ _ _ _ _ _ _ (toBox P I U n runs) Move.isOracle (onBelow Veiled.Call.isAsk) 𝒜 qS sends
    simpa using own (fun _ => True) 0 ⟨fun _ => spends_of (calls_viaOwn marks_ask fst).law (leaves_true _),
      fun x s hx _ => spends_of (calls_boxHost marks_ask giv.1 hx s).law (leaves_true _),
      fun a s _ => (calls_viaOwn marks_ask (commit_verdict runs a s)).law⟩
  · refine Prog.Calls.law (calls_aside _ ?_)
    refine Prog.Calls.bind_le (a := 0) (b := (P.T + 1) * qS) (calls_viaOwn marks_counts fst) (fun y => ?_) (by simp)
    refine Prog.Calls.bind_le (a := (P.T + 1) * qS) (b := 0) (Prog.Calls.serve (o := fun x => !x.isOracle)
      (fun x s => ?_) (giv.2 y.1).1 y.2) (fun r => calls_viaOwn marks_counts (commit_verdict runs r.1 r.2)) le_rfl
    by_cases hx : x.isOracle
    · cases x with
      | point x => refine Prog.Calls.map ?_; cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
      | _ => cases hx
    · exact (calls_boxHost marks_counts giv.1 hx s).mono (by simp [hx])
end Nilas.Steps
