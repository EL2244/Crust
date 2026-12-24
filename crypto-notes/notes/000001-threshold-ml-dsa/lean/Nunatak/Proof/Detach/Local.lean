import Nunatak.Proof.Detach.Defer
/-! # Steps of the first phase

The stops of a game change only the flag (`unstop_mean`). A value that only attempt τ reads may be drawn at that attempt
(`mix_run`). On a true sample of the masks' problem, the distinguisher's own attempt shows what a true attempt shows
(`real_erase`); on a uniform sample it shows a uniform view, whatever the nonce (`uniform_erase`, from `Hides`). -/
noncomputable section
namespace Nunatak.Detach
open Classical Finset Function Common Cut
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-! ## Stops -/

/-- The state with every stop taken out. -/
def unstop (s : St) : St :=
  { s with
    attempts := s.attempts.map fun t => { t with stops := false }
    stopped := false }
/-- A kernel whose answers stop the run at attempt `j` if `stop j`. -/
def withStops (stop : ℕ → Bool) (k : Kern) : Kern := fun j J X prev P msg mu =>
  (k j J X prev P msg mu).map fun g => { g with stops := stop j }

theorem host_unstop (mu : Bytes → Bytes) (k : Kern) (stop : ℕ → Bool) (x : Empty ⊕ Ask) (s : St) :
    (Cut.host false mu (withStops stop k) x s).map (fun r => (r.1, unstop r.2)) =
      Cut.host false mu (withStops (fun _ => false) k) x (unstop s) := by
  rcases x with y | x; · exact y.elim
  rcases x with ⟨J, X⟩ | ⟨n, P, msg⟩ | a
  · simp only [Cut.host, PMF.map_comp]; rfl
  · simp only [Cut.host]
    rcases h : s.nonces[n]? with _ | nr
    · simp only [unstop, h, PMF.pure_map]
    · have h' : (unstop s).nonces[n]? = some nr := h
      simp only [h']
      by_cases hs : nr.spent = true
      · simp only [hs, if_true, PMF.pure_map]
      · have hl : (unstop s).attempts.length = s.attempts.length := by simp [unstop]
        simp only [hs, Bool.false_eq_true, if_false, withStops, PMF.map_comp, hl]
        refine congrArg (PMF.map · _) (funext fun g => ?_)
        simp [unstop, St.addAttempt]
  · simp only [Cut.host]
    have ha : (unstop s).attempts[a]? = (s.attempts[a]?).map fun t => { t with stops := false } := by
      simp [unstop]
    rw [ha]
    rcases h : s.attempts[a]? with _ | t
    · simp only [Option.map_none, PMF.pure_map]
    · simp only [Option.map_some]
      have h2' : ∀ m : ℕ, (unstop s).nonces[m]? = s.nonces[m]? := fun m => rfl
      rw [h2']
      rcases h2 : s.nonces[t.nonce]? with _ | nr
      · simp only [PMF.pure_map]
      · by_cases hc : nr.spent = false ∧ nr.last = some a
        · simp only [if_pos hc, Bool.false_and, Bool.false_eq_true, if_false, PMF.pure_map]
          simp [unstop, St.reveal]
        · simp only [if_neg hc, PMF.pure_map]

/-- A game whose answers stop the run at some attempts has, with the flag read as not stopped, the law of the game with no
stops. -/
theorem unstop_mean (mu : Bytes → Bytes) (k : Kern) (stop : ℕ → Bool) (F : (Bytes × Sig) × St → ℝ≥0∞) (p : Run) :
    mean (lawWith (Cut.host false mu (withStops (fun _ => false) k)) p St.empty) F =
      mean (lawWith (Cut.host false mu (withStops stop k)) p St.empty) (fun r => F (r.1, unstop r.2)) := by
  have e := lawWith_abs unstop (host_unstop mu k stop) p St.empty
  rw [show unstop St.empty = St.empty from rfl] at e
  rw [← e, mean_map]

/-! ## A value that attempt τ alone reads -/

/-- A mixture of kernels. -/
def Kern.mix {β : Type} (ν : PMF β) (k : β → Kern) : Kern := fun j J X prev P msg mu =>
  ν.bind fun b => k b j J X prev P msg mu

theorem host_mix {β : Type} (quiet : Bool) (mu : Bytes → Bytes) (ν : PMF β) (k : β → Kern) (x : Empty ⊕ Ask) (s : St) :
    ν.bind (fun b => Cut.host quiet mu (k b) x s) = Cut.host quiet mu (Kern.mix ν k) x s := by
  rcases x with y | x; · exact y.elim
  rcases x with ⟨J, X⟩ | ⟨n, P, msg⟩ | a
  · exact PMF.bind_const _ _
  · simp only [Cut.host]
    rcases h : s.nonces[n]? with _ | nr
    · exact PMF.bind_const _ _
    · dsimp only
      by_cases hs : nr.spent = true
      · simp only [hs, if_true]; exact PMF.bind_const _ _
      · simp only [hs, Bool.false_eq_true, if_false, Kern.mix, PMF.map_bind]
  · exact PMF.bind_const _ _

theorem attempts_grow {quiet : Bool} {mu : Bytes → Bytes} {k : Kern} {x : Empty ⊕ Ask} {s : St} :
    ∀ r ∈ (Cut.host quiet mu k x s).support, s.attempts.length ≤ r.2.attempts.length := by
  intro r hr
  rcases host_step hr with e | ⟨J, X', e⟩ | ⟨n, nr, P, msg, g, -, -, -, e⟩ | ⟨a, t, nr, -, -, -, -, ⟨-, e⟩ | e⟩ <;>
    rw [e] <;> simp [St.addNonce, St.addAttempt, St.revealQuiet, St.reveal]

/-- **A value that attempt τ alone reads** may be drawn at that attempt. -/
theorem mix_run {β : Type} (quiet : Bool) (mu : Bytes → Bytes) (ν : PMF β) (k : β → Kern) (τ : ℕ)
    (hk : ∀ b b' j J X prev P msg mu, j ≠ τ → k b j J X prev P msg mu = k b' j J X prev P msg mu) (p : Run) (s : St) :
    ν.bind (fun b => lawWith (Cut.host quiet mu (k b)) p s) = lawWith (Cut.host quiet mu (Kern.mix ν k)) p s := by
  have same : ∀ b x (s : St), s.attempts.length ≠ τ → Cut.host quiet mu (k b) x s = Cut.host quiet mu (Kern.mix ν k) x s :=
    fun b x s hs => host_kern fun n P msg nr _ _ _ => by
      simp only [Kern.mix]
      rw [show (fun b' => k b' s.attempts.length nr.J nr.X nr.last P msg (mu msg)) =
        fun _ => k b s.attempts.length nr.J nr.X nr.last P msg (mu msg) from funext fun b' => hk b' b _ _ _ _ _ _ _ hs]
      exact (PMF.bind_const _ _).symm
  refine lawWith_mix ν (Used := fun s : St => τ < s.attempts.length) (fun x s b hs => same b x s (by omega))
    (fun x s hs r hr => lt_of_lt_of_le hs (attempts_grow r hr)) (fun x s hs => ?_) p s
  by_cases hj : s.attempts.length = τ
  · by_cases hx : ∃ n P msg nr, x = .inr (.attempt n P msg) ∧ s.nonces[n]? = some nr ∧ nr.spent = false
    · obtain ⟨n, P, msg, nr, rfl, h, hsp⟩ := hx
      refine Or.inr ⟨host_mix quiet mu ν k _ s, fun b r hr => ?_⟩
      simp only [Cut.host, h, hsp, Bool.false_eq_true, if_false, PMF.mem_support_map_iff] at hr
      obtain ⟨g, -, rfl⟩ := hr
      simp [St.addAttempt, hj]
    · exact Or.inl fun b => host_kern fun n P msg nr hxe h hsp => absurd ⟨n, P, msg, nr, hxe, h, hsp⟩ hx
  · exact Or.inl fun b => same b x s hj

/-! ## The distinguisher's own attempt -/

theorem settleVal_view (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (mu : Bytes) : (settleVal H A s J X P mu).1.1 =
      viewOf H A s X (fun K => maskImage A (P K)) (fun K => dither'Of (P K)) mu := by
  simp only [settleVal]; split_ifs <;> rfl

/-- What the distinguisher's own attempt gives, once what opening it would show is taken out, from the value `b` in place
of the hidden piece's `A m - m'` and the dither `u`. -/
def shownAt (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece)
    (mu : Bytes) (bu : Vec 6 Fq × Vec 6 (Fin 16)) : Gives :=
  ⟨X, ((viewOf H A s X (update (fun K => maskImage A (P K)) J bu.1) (update (fun K => dither'Of (P K)) J bu.2) mu).1,
    (viewOf H A s X (update (fun K => maskImage A (P K)) J bu.1) (update (fun K => dither'Of (P K)) J bu.2) mu).2.1),
    0, none, none, true⟩

theorem erase_probe (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (b : Vec 6 Fq) (p : AttemptPiece) (mu : Bytes) :
    Gives.erase (probeGives H A s J X P b p mu) = shownAt H A s J X P mu (b, dither'Of p) := by
  simp [Gives.erase, probeGives, shownAt]

theorem erase_true (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (p : AttemptPiece) (mu : Bytes) :
    Gives.erase (trueGives H A s J X P p mu true) = shownAt H A s J X P mu (maskImage A p, dither'Of p) := by
  have e1 : (fun K => maskImage A (update P J p K)) = update (fun K => maskImage A (P K)) J (maskImage A p) :=
    funext fun K => Function.apply_update (fun _ => maskImage A) P J p K
  have e2 : (fun K => dither'Of (update P J p K)) = update (fun K => dither'Of (P K)) J (dither'Of p) :=
    funext fun K => Function.apply_update (fun _ => dither'Of) P J p K
  simp only [Gives.erase, trueGives, if_true, shownAt, settleVal_view, e1, e2]

/-- The masks and the dither of a uniform attempt piece have the law of a sample of the masks' problem beside the dither of
another uniform attempt piece. -/
theorem real_split (A : Mat) {γ : Type} (Ψ : Vec 6 Fq × Vec 6 (Fin 16) → γ) :
    (maskKey.map (Common.image A)).bind (fun b => (unif AttemptPiece).map fun p => Ψ (b, dither'Of p)) =
      (unif AttemptPiece).map fun p => Ψ (maskImage A p, dither'Of p) := by
  refine ext_mean fun φ => ?_
  simp only [mean_bind, mean_map, maskKey, mean_map', mean_unif_prod, mean_const, maskImage, dither'Of]
  rfl

/-- A uniform value in place of the masks, beside the dither of a uniform attempt piece, is a uniform pair. -/
theorem uniform_split {γ : Type} (Ψ : Vec 6 Fq × Vec 6 (Fin 16) → γ) :
    (unif (Vec 6 Fq)).bind (fun b => (unif AttemptPiece).map fun p => Ψ (b, dither'Of p)) =
      (unif (Vec 6 Fq × Vec 6 (Fin 16))).map Ψ := by
  refine ext_mean fun φ => ?_
  simp only [mean_bind, mean_map, mean_unif_prod, mean_const, dither'Of]

/-- **On a true sample** the distinguisher's own attempt gives what a true attempt that stops the run gives, once what
opening it would show is taken out. -/
theorem real_erase (H : Bytes → Out) (A : Mat) (s : Pair) (d τ : ℕ) :
    Kern.erase (Kern.mix (maskKey.map (Common.image A)) fun b => pK H A s d τ b) =
      Kern.erase (gK H A s d fun j => decide (j = τ)) := by
  funext j J X prev P msg mu
  refine ext_mean fun φ => ?_
  simp only [Kern.erase, Kern.mix, pK, gK, mean_map, mean_bind]
  by_cases hj : j = τ
  · subst hj
    simp only [if_true, decide_true, mean_map]
    rw [mean_comm]
    refine congrArg _ (funext fun X' => ?_)
    simp only [erase_probe, erase_true]
    have := congrArg (mean · φ) (real_split A (shownAt H A s J X' P mu))
    simp only [mean_bind, mean_map] at this
    exact this
  · simp only [hj, if_false, decide_false, mean_const, mean_map]

/-- The kernel of the game with a uniform sample at attempt τ, once what opening it would show is taken out: attempt τ
shows a uniform view. -/
def uK (H : Bytes → Out) (A : Mat) (s : Pair) (τ : ℕ) (cond : Option ℕ → Bool) : Kern := fun j J X prev P _ mu =>
  (freshIf cond J X prev).bind fun X =>
    if j = τ then (unif (Vec 6 (ZMod 16) × Vec 6 Fq)).map fun v => ⟨X, v, 0, none, none, true⟩
    else (unif AttemptPiece).map fun p => trueGives H A s J X P p mu false

/-- **On a uniform sample** the distinguisher's own attempt shows a uniform view, whatever the nonce (`Hides`). -/
theorem uniform_erase (hH : Hides) (H : Bytes → Out) (A : Mat) (s : Pair) (d τ : ℕ) :
    Kern.erase (Kern.mix (unif (Vec 6 Fq)) fun b => pK H A s d τ b) = uK H A s τ (below d) := by
  funext j J X prev P msg mu
  refine ext_mean fun φ => ?_
  simp only [Kern.erase, Kern.mix, pK, uK, fresh, mean_map, mean_bind]
  by_cases hj : j = τ
  · subst hj
    simp only [if_true, mean_map]
    rw [mean_comm]
    refine congrArg _ (funext fun X' => ?_)
    simp only [erase_probe]
    have h1 := congrArg (mean · φ) (uniform_split (shownAt H A s J X' P mu))
    simp only [mean_bind, mean_map] at h1
    rw [h1]
    have h2 := hH H A s J X' (fun K => maskImage A (P K)) (fun K => dither'Of (P K)) 0 mu
    simp only [outcome_fixed, Gyre.Online.law_pure, PMF.pure_map, add_zero] at h2
    have h3 := congrArg (mean · fun v => φ ⟨X', v, 0, none, none, true⟩) h2
    simp only [mean_bind, mean_pure] at h3
    exact h3
  · simp only [hj, if_false, mean_const, mean_map, Gives.erase, trueGives, Bool.false_eq_true]

/-! ## Conditions of the deferral for these kernels -/

/-- The previous attempts that the lazy game redraws at: none, or at most τ. -/
def star (τ : ℕ) (prev : Option ℕ) : Bool := prev.elim true fun p => decide (p ≤ τ)

theorem uK_K1 (H : Bytes → Out) (A : Mat) (s : Pair) {τ d : ℕ} (hd : d = τ ∨ d = τ + 1) :
    ∀ j J X p P msg mu, p ≠ τ → uK H A s τ (below d) j J X (some p) P msg mu = uK H A s τ (star τ) j J X (some p) P msg mu := by
  intro j J X p P msg mu hp
  have e : below d (some p) = star τ (some p) := by
    simp only [below, star, Option.elim_some, decide_eq_decide]
    rcases hd with rfl | rfl <;> omega
  simp only [uK, freshIf, e]

theorem uK_K2 (H : Bytes → Out) (A : Mat) (s : Pair) (τ d : ℕ) :
    ∀ j J X prev P msg mu, (prev = none ∨ prev = some τ) →
      (redrawn J X).bind (fun x => uK H A s τ (below d) j J (update X J x) prev P msg mu) =
        uK H A s τ (star τ) j J X prev P msg mu := by
  intro j J X prev P msg mu hprev
  have hs : star τ prev = true := by rcases hprev with rfl | rfl <;> simp [star]
  refine ext_mean fun φ => ?_
  by_cases hb : below d prev = true
  · simp only [uK, freshIf, hs, hb, if_true, mean_bind, mean_map]
    have key : ∀ x ∈ (redrawn J X).support, (mean (redrawn J (update X J x)) fun a =>
        mean (if j = τ then (unif (Vec 6 (ZMod 16) × Vec 6 Fq)).map (fun v => ⟨update (update X J x) J a, v, 0, none, none, true⟩)
          else (unif AttemptPiece).map fun p => trueGives H A s J (update (update X J x) J a) P p mu false) φ) =
        mean (redrawn J X) fun a =>
          mean (if j = τ then (unif (Vec 6 (ZMod 16) × Vec 6 Fq)).map (fun v => ⟨update X J a, v, 0, none, none, true⟩)
            else (unif AttemptPiece).map fun p => trueGives H A s J (update X J a) P p mu false) φ := fun x hx => by
      rw [redrawn_same hx]; simp only [update_idem]
    rw [mean_congr _ key, mean_const]
  · simp only [uK, freshIf, hs, hb, if_true, Bool.false_eq_true, if_false, mean_bind, mean_map, mean_pure]

theorem uK_K3 (H : Bytes → Out) (A : Mat) (s : Pair) (τ : ℕ) :
    ∀ J X (prev : Option ℕ) P msg mu, prev.elim True (· ≤ τ) →
      (uK H A s τ (star τ) τ J X prev P msg mu).bind (fun g => (redrawn J g.X).map fun x => { g with X := update g.X J x }) =
        uK H A s τ (star τ) τ J X prev P msg mu := by
  intro J X prev P msg mu hprev
  have hs : star τ prev = true := by
    rcases prev with _ | p
    · rfl
    · simpa [star] using hprev
  refine ext_mean fun φ => ?_
  simp only [uK, freshIf, hs, if_true, mean_bind, mean_map]
  have key : ∀ x ∈ (redrawn J X).support, ∀ v : Vec 6 (ZMod 16) × Vec 6 Fq,
      (mean (redrawn J (update X J x)) fun a => φ ⟨update (update X J x) J a, v, 0, none, none, true⟩) =
        mean (redrawn J X) fun a => φ ⟨update X J a, v, 0, none, none, true⟩ := fun x hx v => by
    rw [redrawn_same hx]; simp only [update_idem]
  rw [mean_congr _ fun x hx => mean_congr _ fun v _ => key x hx v, mean_const]
  exact mean_comm _ _ _
end Nunatak.Detach
