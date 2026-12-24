import Nunatak.Proof.Wrapped
import Common.Tools.Same
import Wrapped.Main
/-! # The second phase from the wrapped claim

The two-of-three signer's game is an instance of the wrapped game of `Wrapped`: a forger of the one is a forger of the
other, a nonce naming its hidden piece with zero in that place, and the state of the one read through a map that keeps the
rounding in place of the hidden piece is the state of the other. Once every attempt draws its hidden nonce piece at its message
(`capAll`, `defers`), the games, the distinguishers and the reductions of the two agree step by step, so `MaskPhase` follows from
`Wrapped.Claim` and the four properties of `prep`. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-! ## Hosts read through a map of states, up to their laws -/

theorem serve_abs_same {Q Q' σ τ α : Type} {R : Q → Type} {R' : Q' → Type} (abs : σ → τ)
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (e : ∀ x s, ((fun r => (r.1, abs r.2)) <$> h x s).Same (h' x (abs s))) (p : Prog Q R α) (s : σ) :
    ((fun r => (r.1, abs r.2)) <$> p.serve h s).Same (p.serve h' (abs s)) := by
  induction p generalizing s with
  | ret a => exact Prog.Same.of_eq rfl
  | draw l k ih =>
    show (sample l >>= fun b => (fun r => (r.1, abs r.2)) <$> (k b).serve h s).Same (sample l >>= fun b => (k b).serve h' (abs s))
    exact Prog.Same.right _ fun b => ih b s
  | ask x k ih =>
    show (((h x s).bind fun r => (k r.1).serve h r.2).bind fun r => Prog.ret (r.1, abs r.2)).Same
      ((h' x (abs s)).bind fun r => (k r.1).serve h' r.2)
    rw [Law.bind_assoc]
    refine (Prog.Same.right (h x s) fun r => ih r.1 r.2).trans ?_
    have : ((h x s).bind fun r => (k r.1).serve h' (abs r.2)) =
        ((fun r => (r.1, abs r.2)) <$> h x s) >>= fun r => (k r.1).serve h' r.2 := by
      rw [Law.map_eq, bind_eq, Law.bind_assoc]; rfl
    exact (Prog.Same.of_eq this).trans (Prog.Same.left (e x s) _)

/-- A program with no calls, drawn at once. -/
theorem lawWith_closed {σ α : Type} {R : Empty → Type} (h : (x : Empty) → σ → PMF (R x × σ)) (p : Prog Empty R α) (s : σ) :
    lawWith h p s = (lawWith (fun x _ => x.elim) p ()).map fun r => (r.1, s) := by
  induction p with
  | ret a => simp [lawWith, PMF.pure_map]
  | draw l k ih => simp only [lawWith, PMF.map_bind, ih]
  | ask x k ih => exact x.elim

theorem closed_same {α : Type} (p : Closed α) : p.Same (sample (law p)) := by
  intro σ h s
  rw [lawWith_closed, lawWith_sample]
  simp only [LowerBounds.Exact.law, Env.law, Env.closed, Env.fixed, PMF.pure_bind, PMF.map_comp]
  congr 1
  exact congrArg (fun g => lawWith g p ()) (funext fun x => x.elim)

/-! ## Forgers, states and answers of the two games -/

/-- How an ask of the online game is asked in the wrapped game: a nonce names zero in its hidden piece's place. -/
def trAsk : (x : Empty ⊕ Ask) →
    Prog (Empty ⊕ prep.Ask) (Two (fun _ : Empty => Unit) Wrapped.Prep.Ask.Reply) (Two (fun _ : Empty => Unit) Ask.Reply x)
  | .inl y => y.elim
  | .inr (.nonce J X) => call (R := Two (fun _ : Empty => Unit) Wrapped.Prep.Ask.Reply)
      (Sum.inr (Wrapped.Prep.Ask.nonce (P := prep) (J, update X J 0)))
  | .inr (.attempt n P msg) => call (R := Two (fun _ : Empty => Unit) Wrapped.Prep.Ask.Reply)
      (Sum.inr (Wrapped.Prep.Ask.attempt (P := prep) n P msg))
  | .inr (.reveal i) => call (R := Two (fun _ : Empty => Unit) Wrapped.Prep.Ask.Reply)
      (Sum.inr (Wrapped.Prep.Ask.reveal (P := prep) i))
/-- A forger of the online game as a forger of the wrapped game. -/
def trForger (H : Bytes → Out) (expandA : Rho → Mat) (B : Forger (.plain H expandA)) : prep.Forger H expandA :=
  fun pk => (B pk).via trAsk

/-- A nonce, with zero in its hidden piece's place and its rounding beside. -/
def projN (r : NonceRec) : prep.NonceRec := ⟨(r.J, update r.X r.J 0), gOf r.X, r.spent, r.last⟩
/-- An attempt, without the pieces that it used. -/
def projA (t : AttemptRec) : prep.AttemptRec := ⟨t.nonce, t.msg, t.view, t.rel, t.sig, t.stops⟩
/-- The state of the online game read as a state of the wrapped game. -/
def projS (s : State) : prep.State := ⟨s.nonces.map projN, s.attempts.map projA, s.log, s.stopped⟩

/-- Two answers that show the same and keep the nonce's pieces up to the hidden one and the rounding. -/
def AnsMatch {Q : Type} {R : Q → Type} (ansG : Answer Q R) (ansP : prep.Answer Q R) : Prop :=
  ∀ j J X prev P msg mu,
    ((fun res : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool =>
      ((res.2.2.1, res.2.2.2), update res.1 J 0, gOf res.1)) <$> ansG j J X prev P msg mu).Same
    ((fun r : (View × Option Rel) × Option Sig × Bool => (((r.1, r.2.1), r.2.2), update X J 0, gOf X)) <$>
      ansP j (J, update X J 0) (gOf X) P msg mu)

theorem prep_parties_attempt {Q : Type} {R : Q → Type} (up : (y : Empty) → Prog Q R Unit) (hash : Bytes → Prog Q R Out)
    (pk : PK) (ans : prep.Answer Q R) (n : ℕ) (P : Piece → AttemptPiece) (msg : Bytes) (st : prep.State)
    (r : prep.NonceRec) (hr : st.nonces[n]? = some r) (hs : r.spent = false) :
    prep.parties up hash pk ans (.inr (.attempt n P msg)) st = digest hash pk msg >>= fun mu =>
      ans st.attempts.length r.k r.pub P msg mu >>= fun res =>
      pure (some (res.1.1.1, res.1.1.2.1), { st with
        nonces := st.nonces.set n { r with last := some st.attempts.length },
        attempts := st.attempts ++ [⟨n, msg, res.1.1, res.1.2, res.2.1, res.2.2⟩],
        log := (msg, none) :: st.log }) := by
  simp only [Wrapped.Prep.parties, hr, hs, Bool.false_eq_true, if_false]

theorem serve_call' {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q)
    (s : σ) : (call x : Prog Q R (R x)).serve h s = h x s := by
  show (h x s).bind (fun r => Prog.ret (r.1, r.2)) = h x s
  exact bind_ret (h x s)

theorem parties_same {Q : Type} {R : Q → Type} (up : (y : Empty) → Prog Q R Unit) (hash : Bytes → Prog Q R Out)
    (pk : PK) {ansG : Answer Q R} {ansP : prep.Answer Q R} (hm : AnsMatch ansG ansP) (x : Empty ⊕ Ask) (st : State) :
    ((fun r => (r.1, projS r.2)) <$> parties up hash pk ansG x st).Same
      ((trAsk x).serve (prep.parties up hash pk ansP) (projS st)) := by
  rcases x with y | a; · exact y.elim
  cases a with
  | nonce J X =>
    simp only [trAsk, serve_call', parties, Wrapped.Prep.parties]
    refine (Prog.Same.of_eq ?_).trans (Prog.Same.sample_map _ _ _).symm
    simp only [Law.map_eq, bind_eq, Law.bind_assoc]
    refine congrArg _ (funext fun x => ?_)
    refine congrArg Prog.ret (Prod.ext (by simp only [update_idem]) ?_)
    simp only [projS, projN, List.map_append, List.map_cons, List.map_nil, update_idem]
  | reveal i =>
    simp only [trAsk, serve_call']
    refine Prog.Same.of_eq ?_
    simp only [parties, Wrapped.Prep.parties]
    have ea : (projS st).attempts[i]? = st.attempts[i]?.map projA := List.getElem?_map ..
    rw [ea]
    rcases st.attempts[i]? with _ | t
    · rfl
    · have en : (projS st).nonces[t.nonce]? = st.nonces[t.nonce]?.map projN := List.getElem?_map ..
      simp only [Option.map_some]
      rw [show (projA t).nonce = t.nonce from rfl, en]
      rcases st.nonces[t.nonce]? with _ | r
      · rfl
      · simp only [Option.map_some]
        by_cases hc : r.spent = false ∧ r.last = some i
        · have hc' : (projN r).spent = false ∧ (projN r).last = some i := hc
          rw [if_pos hc, if_pos hc']
          refine congrArg Prog.ret (Prod.ext rfl ?_)
          simp only [projS, projN, projA, List.map_set]
          rfl
        · have hc' : ¬ ((projN r).spent = false ∧ (projN r).last = some i) := hc
          rw [if_neg hc, if_neg hc']
          rfl
  | attempt n P msg =>
    simp only [trAsk, serve_call']
    have en : (projS st).nonces[n]? = st.nonces[n]?.map projN := List.getElem?_map ..
    rcases hr : st.nonces[n]? with _ | r
    · rw [hr] at en
      simp only [parties, Wrapped.Prep.parties, hr, en, Option.map_none]
      exact Prog.Same.of_eq rfl
    · rw [hr] at en
      by_cases hs : r.spent = true
      · simp only [parties, Wrapped.Prep.parties, hr, en, Option.map_some, hs, if_true]
        have hs' : (projN r).spent = true := hs
        simp only [hs', if_true]
        exact Prog.Same.of_eq rfl
      have hs' : r.spent = false := by simpa using hs
      rw [parties_attempt up hash pk ansG n P msg st r hr hs',
        prep_parties_attempt up hash pk ansP n P msg (projS st) (projN r) en hs']
      simp only [Law.map_eq, bind_eq, Law.bind_assoc]
      refine Prog.Same.right _ fun mu => ?_
      set F : ((Shown × Option Sig) × Bool) × (Piece → NoncePiece) × Vec 5 (ZMod 8) →
          Option (Vec 6 (ZMod 16) × Vec 6 Fq) × prep.State := fun z =>
        (some (z.1.1.1.1.1, z.1.1.1.1.2.1), ⟨(st.nonces.map projN).set n ⟨(r.J, z.2.1), z.2.2, r.spent, some st.attempts.length⟩,
          st.attempts.map projA ++ [⟨n, msg, z.1.1.1.1, z.1.1.1.2, z.1.1.2, z.1.2⟩], (msg, none) :: st.log, st.stopped⟩)
      have h := (hm st.attempts.length r.J r.X r.last P msg mu).map F
      refine (Prog.Same.of_eq ?_).trans (h.trans (Prog.Same.of_eq ?_))
      · simp only [Law.map_eq, Law.bind_assoc]
        congr 1
        funext res
        show Prog.ret _ = Prog.ret _
        congr 1
        simp only [F, projS, projN, projA, List.map_set, List.map_append, List.map_cons, List.map_nil]
      · have hl : (projS st).attempts.length = st.attempts.length := List.length_map ..
        rw [hl]
        simp only [Law.map_eq, Law.bind_assoc]
        congr 1

theorem run_same {Q : Type} {R : Q → Type} (up : (y : Empty) → Prog Q R Unit) (hash : Bytes → Prog Q R Out) (pk : PK)
    {ansG : Answer Q R} {ansP : prep.Answer Q R} (hm : AnsMatch ansG ansP) {α : Type}
    (p : Prog (Empty ⊕ Ask) (Two (fun _ : Empty => Unit) Ask.Reply) α) (st : State) :
    ((fun r => (r.1, projS r.2)) <$> p.serve (parties up hash pk ansG) st).Same
      ((p.via trAsk).serve (prep.parties up hash pk ansP) (projS st)) := by
  rw [serve_via]
  exact serve_abs_same projS (fun x s => parties_same up hash pk hm x s) p st

/-- A program with no calls, run inside any host, has its own law. -/
theorem via_closed_same {Q : Type} {R : Q → Type} {α : Type} (q : Closed α) (g : (x : Empty) → Prog Q R Unit) :
    (q.via g).Same (sample (law q)) := by
  intro σ h s
  rw [lawWith_via, lawWith_closed, lawWith_sample]
  simp only [LowerBounds.Exact.law, Env.law, Env.closed, Env.fixed, PMF.pure_bind, PMF.map_comp]
  congr 1
  exact congrArg (fun g => lawWith g q ()) (funext fun x => x.elim)

/-- The stock signer's forgers of the two games act alike. -/
theorem simulated_same (H : Bytes → Out) {Q : Type} {R : Q → Type} (g : (x : Empty) → Prog Q R Unit) (L : ℕ) (A : Mat)
    (t : Vec 6 Fq) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (signer : Prog Q R (Option Sig))
    (mu : Bytes) : (simulated (fun x => (fixedHash H x).via g) L A t J X P signer mu).Same
      (prep.simulated H L A t (J, update X J 0) (gOf X) P signer mu) := by
  have eP : prep.simulated H L A t (J, update X J 0) (gOf X) P signer mu = Gyre.Online.asks (fun x => pure (H x)) L t mu >>=
      fun a => (if a then signer else pure none) >>= fun sg =>
        (sg.elim (pure none) (fun σ => sample (prep.fit H A t (J, update X J 0) (gOf X) P σ)) >>= fun sh =>
          sh.elim ((·, none) <$> prep.failing H (J, update X J 0) (gOf X) t mu 128) pure >>= fun v => pure (v, sg)) := by
    unfold Wrapped.Prep.simulated
    refine congrArg _ (funext fun a => ?_)
    split_ifs <;> rfl
  rw [simulated_eqG, eP]
  refine Prog.Same.right _ fun a => Prog.Same.right _ fun sg => Prog.Same.bind ?_ fun sh => Prog.Same.of_eq rfl
  cases sg with
  | none => exact Prog.Same.refl _
  | some sg =>
    show (fit (fun x => (fixedHash H x).via g) A t J X (gOf X) P sg).Same
      (sample (law (fit (fixedHash H) A t J (update X J 0) (gOf X) P sg)))
    rw [fit_update (fixedHash H) A t J X 0 (gOf X) P, ← via_fitG]
    exact via_closed_same _ g

/-- The stock signer's forgers of the two games act alike. -/
theorem toStock_same (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ) (B : Forger (.plain H expandA))
    (pk : (Rho × Mat) × Vec 6 Fq) : (toStock (.plain H expandA) L B pk).Same (prep.toStock H expandA L (trForger H expandA B) pk) := by
  unfold toStock Wrapped.Prep.toStock trForger
  dsimp only
  have hm : AnsMatch (Q := Empty ⊕ Bytes) (R := Two (fun _ : Empty => Unit) fun _ => Option Sig)
      (fun _ J X _ P msg mu => do
        pure (X, P, ← simulated (fun x => LowerBounds.Exact.up (.plain H expandA) ((World.plain H expandA).hash x)) L pk.1.2 pk.2 J X P
          (call (R := Two (fun _ : Empty => Unit) fun _ => Option Sig) (Sum.inr msg)) mu, false))
      (fun _ k g a msg mu => do
        let r ← prep.simulated H L pk.1.2 pk.2 k g a (call (R := Two (fun _ : Empty => Unit) fun _ => Option Sig) (Sum.inr msg)) mu
        pure (r.1, r.2, false)) := by
    intro j J X prev P msg mu
    simp only [Law.map_eq, bind_eq, Law.bind_assoc]
    exact Prog.Same.bind (simulated_same H (fun y => call (Sum.inl y)) L _ _ J X P _ mu) fun r => Prog.Same.of_eq rfl
  have h := (run_same (fun y => call (R := Two (fun _ : Empty => Unit) fun _ => Option Sig) (Sum.inl y))
    (fun x => LowerBounds.Exact.up (.plain H expandA) ((World.plain H expandA).hash x)) (.of pk.1 pk.2) hm (B pk) State.empty).map Prod.fst
  simp only [Functor.map_map] at h
  exact h

/-! ## The answers of the two games match -/

theorem attempt_redrawn (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (mu : Bytes) : attempt (fixedHash H) A s J (update X J 0) (gOf X) P mu =
      sample (redrawn J X) >>= fun x => sample (unif AttemptPiece) >>= fun p =>
        settle (fixedHash H) A s J (update X J x) (update P J p) mu := by
  simp only [attempt, redrawn, update_idem]

theorem real_match (H : Bytes → Out) (A : Mat) (s : Pair) :
    AnsMatch (Q := Empty) (R := fun _ => Unit) (lazy (realBody H A s)) (prep.trueAnswer H A s) := by
  intro j J X prev P msg mu
  have eL : ((fun res : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool =>
      ((res.2.2.1, res.2.2.2), update res.1 J 0, gOf res.1)) <$> lazy (realBody H A s) j J X prev P msg mu) =
      sample (redrawn J X) >>= fun x => sample (unif AttemptPiece) >>= fun p =>
        settle (fixedHash H) A s J (update X J x) (update P J p) mu >>= fun r =>
          pure ((r, false), update (update X J x) J 0, gOf (update X J x)) := by
    simp only [lazy, realBody, Law.map_eq, bind_eq, Law.bind_assoc]
    rfl
  have eR : ((fun r : (View × Option Rel) × Option Sig × Bool => (((r.1, r.2.1), r.2.2), update X J 0, gOf X)) <$>
      prep.trueAnswer H A s j (J, update X J 0) (gOf X) P msg mu) =
      sample (law (attempt (fixedHash H) A s J (update X J 0) (gOf X) P mu)) >>= fun r =>
        pure ((r, false), update X J 0, gOf X) := by
    simp only [Wrapped.Prep.trueAnswer, Law.map_eq, bind_eq, Law.bind_assoc]
    rfl
  rw [eL, eR]
  refine Prog.Same.trans ?_ ((closed_same _).left _)
  rw [attempt_redrawn]
  simp only [bind_eq, Law.bind_assoc]
  refine Prog.Same.sample_right _ fun x hx => ?_
  rw [gOf_of_redrawn hx, update_idem]

theorem sim_match (H : Bytes → Out) (L : ℕ) (a : Rho × Mat) (s : Pair) :
    AnsMatch (Q := Empty) (R := fun _ => Unit) (lazy (simBody H L a s)) (fun _ k g x msg mu => do
      let r ← prep.simulated H L a.2 (image a.2 s) k g x (Stock.sign (fixedHash H) 55 L a s msg) mu
      pure (r.1, r.2, false)) := by
  intro j J X prev P msg mu
  have eL : ((fun res : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool =>
      ((res.2.2.1, res.2.2.2), update res.1 J 0, gOf res.1)) <$> lazy (simBody H L a s) j J X prev P msg mu) =
      sample (redrawn J X) >>= fun x =>
        simulated (fixedHash H) L a.2 (image a.2 s) J (update X J x) P (Stock.sign (fixedHash H) 55 L a s msg) mu >>= fun r =>
          pure ((r, false), update (update X J x) J 0, gOf (update X J x)) := by
    simp only [lazy, simBody, Law.map_eq, bind_eq, Law.bind_assoc]
    rfl
  rw [eL]
  simp only [Law.map_eq, bind_eq, Law.bind_assoc]
  set Y := simulated (fixedHash H) L a.2 (image a.2 s) J X P (Stock.sign (fixedHash H) 55 L a s msg) mu >>=
    fun r => pure ((r, false), update X J 0, gOf X) with hY
  refine (Prog.Same.sample_right (f' := fun _ => Y) _ fun x hx => ?_).trans ((Prog.Same.sample_const _ Y).trans ?_)
  · rw [hY, simulated_update _ _ _ _ _ _ _ _ _ _ (gOf_of_redrawn hx), gOf_of_redrawn hx, update_idem]
    exact Prog.Same.refl _
  · exact (simulated_same H (fun e => e.elim) L a.2 (image a.2 s) J X P _ mu).left _

theorem failing_eq (H : Bytes → Out) (k : prep.Kn) (g : prep.Pub) (t : Vec 6 Fq) (mu : Bytes) (n : ℕ) :
    prep.failing H k g t mu n = failing (fixedHash H) t mu n := rfl
theorem outcome_pure (H : Bytes → Out) (A : Mat) (s : Pair) (X : Piece → NoncePiece) (b : Piece → Vec 6 Fq)
    (u : Piece → Vec 6 (Fin 16)) (mu : Bytes) : outcome (fixedHash H) A s X b u mu =
      pure ((w1Of (x's A X b u), psi'Of (x's A X b u) (cOf H mu (w1Of (x's A X b u))) s,
        psiOf X (cOf H mu (w1Of (x's A X b u))) s), ctOf H mu (w1Of (x's A X b u)), cOf H mu (w1Of (x's A X b u))) := rfl

theorem lawWith_closed' {σ α : Type} (h : (x : Empty) → σ → PMF ((fun _ : Empty => Unit) x × σ)) (p : Closed α) (s : σ) :
    lawWith h p s = (law p).map fun a => (a, s) := by
  rw [lawWith_closed]
  simp only [LowerBounds.Exact.law, Env.law, Env.closed, Env.fixed, PMF.pure_bind, PMF.map_comp]
  congr 1
  exact congrArg (fun g => lawWith g p ()) (funext fun x => x.elim)

theorem same_of_law {α : Type} {p q : Closed α} (h : law p = law q) : p.Same q := fun σ g s => by
  rw [lawWith_closed', lawWith_closed', h]

theorem drawnTo_eq (J : Piece) (X : Piece → NoncePiece) : drawnTo J (update X J 0) (gOf X) = redrawn J X := by
  simp only [drawnTo, redrawn, update_idem]

theorem probe_match (H : Bytes → Out) (A : Mat) (s : Pair) (b : Vec 6 Fq) :
    AnsMatch (Q := Empty) (R := fun _ => Unit) (lazy (probeBody H true A s b)) (fun _ k g x _ mu => prep.probe H A s k g x mu b) := by
  intro j J X prev P msg mu
  set o : NoncePiece → AttemptPiece → View × Bytes × (Fin 256 → ℤ) := fun x p =>
    ((w1Of (x's A (update X J x) (update (fun K => maskImage A (P K)) J b) (update (fun K => dither'Of (P K)) J (dither'Of p))),
      psi'Of (x's A (update X J x) (update (fun K => maskImage A (P K)) J b) (update (fun K => dither'Of (P K)) J (dither'Of p)))
        (cOf H mu (w1Of (x's A (update X J x) (update (fun K => maskImage A (P K)) J b)
          (update (fun K => dither'Of (P K)) J (dither'Of p))))) s,
      psiOf (update X J x) (cOf H mu (w1Of (x's A (update X J x) (update (fun K => maskImage A (P K)) J b)
        (update (fun K => dither'Of (P K)) J (dither'Of p))))) s),
     ctOf H mu (w1Of (x's A (update X J x) (update (fun K => maskImage A (P K)) J b) (update (fun K => dither'Of (P K)) J (dither'Of p)))),
     cOf H mu (w1Of (x's A (update X J x) (update (fun K => maskImage A (P K)) J b) (update (fun K => dither'Of (P K)) J (dither'Of p))))) with ho
  set Kv : View → Closed (((Shown × Option Sig) × Bool) × (Piece → NoncePiece) × Vec 5 (ZMod 8)) := fun v =>
    if Passes (image A s) (cOf H mu v.1) v then failing (fixedHash H) (image A s) mu 127 >>= fun d =>
      pure ((((d, none), none), false), update X J 0, gOf X)
    else pure ((((v, none), none), false), update X J 0, gOf X) with hK
  set M := sample (redrawn J X) >>= fun x => sample (unif AttemptPiece) >>= fun p => Kv (o x p).1 with hM
  refine Prog.Same.trans (p' := M) ?_ ?_
  · simp only [lazy, probeBody, probe, hM, map_bind]
    refine Prog.Same.sample_right _ fun x hx => Prog.Same.right _ fun p => Prog.Same.of_eq ?_
    simp only [outcome_pure, pure_bind, if_true, hK, ho]
    split_ifs with hp
    · simp only [map_bind, map_pure, gOf_of_redrawn hx, update_idem]
    · simp only [map_pure, gOf_of_redrawn hx, update_idem]
  · refine Prog.Same.symm ?_
    simp only [Wrapped.Prep.probe, map_bind, hM]
    change (sample ((drawnTo J (update X J 0) (gOf X)).bind fun x => (unif AttemptPiece).bind fun p =>
      (law (outcome (fixedHash H) A s (update (update X J 0) J x) (update (fun K => maskImage A (P K)) J b)
        (update (fun K => dither'Of (P K)) J (dither'Of p)) mu)).map Prod.fst) >>= _).Same _
    rw [drawnTo_eq]
    refine (Prog.Same.sample_bind _ _ _).trans (Prog.Same.right _ fun x => ?_)
    refine (Prog.Same.sample_bind _ _ _).trans (Prog.Same.right _ fun p => ?_)
    refine (Prog.Same.sample_map _ _ _).trans ?_
    refine ((closed_same _).symm.left _).trans (Prog.Same.of_eq ?_)
    rw [update_idem, outcome_pure, pure_bind]
    simp only [hK, ho, failing_eq]
    split_ifs with h1 h2 h3
    · simp only [map_bind, map_pure]
    · exact (h2 h1).elim
    · exact (h1 h3).elim
    · rfl

/-- The answer of the wrapped distinguisher for attempt `τ`. -/
def testAns (H : Bytes → Out) (expandA : Rho → Mat) (L τ : ℕ) (a : Rho × Mat) (s : Pair) (b : Vec 6 Fq) :
    prep.Answer Empty fun _ => Unit := fun j k g x msg mu =>
  if j < τ then do
    let r ← prep.simulated H L a.2 (image a.2 s) k g x (Stock.sign (World.plain H expandA).hash 55 L a s msg) mu
    pure (r.1, r.2, false)
  else if j = τ then prep.probe H a.2 s k g x mu b
  else prep.trueAnswer H a.2 s j k g x msg mu

theorem test_match (H : Bytes → Out) (expandA : Rho → Mat) (L τ : ℕ) (a : Rho × Mat) (s : Pair) (b : Vec 6 Fq) :
    AnsMatch (Q := Empty) (R := fun _ => Unit) (lazy (testBody H L τ a s b)) (testAns H expandA L τ a s b) := by
  intro j J X prev P msg mu
  by_cases h1 : j < τ
  · rw [lazy_congr (F' := simBody H L a s) (by simp only [testBody, h1, if_true])]
    simp only [testAns, h1, if_true]
    exact sim_match H L a s j J X prev P msg mu
  · by_cases h2 : j = τ
    · subst h2
      rw [lazy_congr (F' := probeBody H true a.2 s b) (by simp only [testBody, lt_irrefl, if_false, if_true])]
      simp only [testAns, lt_irrefl, if_false, if_true]
      exact probe_match H a.2 s b j J X prev P msg mu
    · rw [lazy_congr (F' := realBody H a.2 s) (by simp only [testBody, h1, h2, if_false])]
      simp only [testAns, h1, h2, if_false]
      exact real_match H a.2 s j J X prev P msg mu

/-- With matching answers, a run of the online game and of the wrapped game give one win. -/
theorem play_match (H : Bytes → Out) (expandA : Rho → Mat) (B : Forger (.plain H expandA)) (a : Rho × Mat) (s : Pair)
    {F : Body} {ans : prep.Answer Empty fun _ => Unit} (hm : AnsMatch (lazy F) ans) :
    law (play (.plain H expandA) false B a s (lazy F)) True =
      law (prep.play H expandA (trForger H expandA B) a s ans) True := by
  set pk := PK.of a (image a.2 s)
  set X := (B (a, image a.2 s)).serve (parties (fun y => call y) (fixedHash H) pk (lazy F)) State.empty
  set Y := ((B (a, image a.2 s)).via trAsk).serve (prep.parties (fun y => call y) (fixedHash H) pk ans) (projS State.empty)
  set g : (Bytes × Sig) × prep.State → Closed Prop := fun r => do
    pure ((← accepts (fixedHash H) 55 pk r.1.1 r.1.2) ∧ r.1.1 ∉ r.2.log.map Prod.fst ∧ r.2.stopped = false)
  have h := run_same (fun y => call y) (fixedHash H) pk hm (B (a, image a.2 s)) State.empty
  have e1 : play (.plain H expandA) false B a s (lazy F) = ((fun r => (r.1, projS r.2)) <$> X) >>= g := by
    rw [bind_map_left]; rfl
  have e2 : prep.play H expandA (trForger H expandA B) a s ans = Y >>= g := rfl
  rw [e1, e2]
  exact congrArg (fun q => q True) ((h.left g).env_law Env.closed)

/-! ## The second phase from the wrapped claim -/

theorem trForger_starts (H : Bytes → Out) (expandA : Rho → Mat) (B : Forger (.plain H expandA)) (N : ℕ)
    (hN : Starts _ B N) : prep.Starts H expandA (trForger H expandA B) N := by
  intro pk
  have h := Prog.Calls.via (o := Sum.elim (fun _ => false) Ask.isAttempt)
    (o' := Sum.elim (fun _ => false) Wrapped.Prep.Ask.isAttempt) (k := 1) (g := trAsk) (fun x => ?_) (hN pk)
  · show ((B pk).via trAsk).Calls (Sum.elim (fun _ => false) Wrapped.Prep.Ask.isAttempt) N
    simpa using h
  · rcases x with y | a; · exact y.elim
    cases a <;> exact ⟨by simp [Ask.isAttempt, Wrapped.Prep.Ask.isAttempt], fun _ => trivial⟩

theorem detached_eq (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) (B : Forger (.plain H expandA)) (hN : Starts _ B N) :
    (World.plain H expandA).Pr (detachedGame (.plain H expandA) N B) =
      (World.plain H expandA).Pr (prep.game H expandA (trForger H expandA B)) := by
  refine congrArg ENNReal.toReal ?_
  refine (mean_ind_true _).symm.trans ((Gyre.Online.law_matrix H expandA _ _).trans ?_)
  refine Eq.trans ?_ ((Gyre.Online.law_matrix H expandA _ _).symm.trans (mean_ind_true _))
  refine congrArg _ (funext fun rho => ?_)
  refine (Gyre.Online.law_sample_mean _ _ _).trans (Eq.trans ?_ (Gyre.Online.law_sample_mean _ _ _).symm)
  refine congrArg _ (funext fun s => ?_)
  rw [mean_ind_true, mean_ind_true]
  show law (play (.plain H expandA) false B (rho, expandA rho) s (eager N (realBody H (expandA rho) s))) True =
    law (prep.play H expandA (trForger H expandA B) (rho, expandA rho) s (prep.trueAnswer H (expandA rho) s)) True
  rw [play_lazy H expandA B hN, runWin, ← play_eq]
  exact play_match H expandA B _ s (real_match H _ s)

theorem test_eq (H : Bytes → Out) (expandA : Rho → Mat) (L N τ : ℕ) (B : Forger (.plain H expandA)) (hN : Starts _ B N)
    (a : Rho × Mat) (b : Vec 6 Fq) : law (maskTest (.plain H expandA) L N B τ a b) True =
      law (prep.test H expandA L (trForger H expandA B) τ a b) True := by
  refine (mean_ind_true _).symm.trans ((Gyre.Online.law_sample_mean _ _ _).trans
    (Eq.trans ?_ ((Gyre.Online.law_sample_mean _ _ _).symm.trans (mean_ind_true _))))
  refine congrArg _ (funext fun s => ?_)
  rw [mean_ind_true, mean_ind_true]
  show law (play (.plain H expandA) false B a s _) True =
    law (prep.play H expandA (trForger H expandA B) a s (testAns H expandA L τ a s b)) True
  refine (congrArg (fun ans => law (play (.plain H expandA) false B a s ans) True)
    (maskTest_answer H L N τ a s b)).trans ?_
  rw [play_lazy H expandA B hN, runWin, ← play_eq]
  exact play_match H expandA B a s (test_match H expandA L τ a s b)

theorem mlwe_congr (H : Bytes → Out) (expandA : Rho → Mat) (χ : PMF Pair)
    {D1 D2 : (World.plain H expandA).Distinguisher (Vec 6 Fq)} (h : ∀ a b, law (D1 a b) True = law (D2 a b) True) :
    (World.plain H expandA).mlwe χ D1 = (World.plain H expandA).mlwe χ D2 := by
  unfold World.mlwe lwe
  refine congrArg₂ (fun x y : ℝ => x - y) ?_ ?_
  · refine congrArg ENNReal.toReal ?_
    refine (mean_ind_true _).symm.trans ((Gyre.Online.law_matrix H expandA _ _).trans ?_)
    refine Eq.trans ?_ ((Gyre.Online.law_matrix H expandA _ _).symm.trans (mean_ind_true _))
    refine congrArg _ (funext fun rho => ?_)
    refine (Gyre.Online.law_sample_mean _ _ _).trans (Eq.trans ?_ (Gyre.Online.law_sample_mean _ _ _).symm)
    refine congrArg _ (funext fun e => ?_)
    rw [mean_ind_true, mean_ind_true]
    exact h _ _
  · refine congrArg ENNReal.toReal ?_
    refine (mean_ind_true _).symm.trans ((Gyre.Online.law_matrix H expandA _ _).trans ?_)
    refine Eq.trans ?_ ((Gyre.Online.law_matrix H expandA _ _).symm.trans (mean_ind_true _))
    refine congrArg _ (funext fun rho => ?_)
    refine (Gyre.Online.law_sample_mean _ _ _).trans (Eq.trans ?_ (Gyre.Online.law_sample_mean _ _ _).symm)
    refine congrArg _ (funext fun b => ?_)
    rw [mean_ind_true, mean_ind_true]
    exact h _ _

theorem mlwe_eq_wrapped (H : Bytes → Out) (expandA : Rho → Mat) (L N τ : ℕ) (B : Forger (.plain H expandA))
    (hN : Starts _ B N) : (World.plain H expandA).mlwe maskKey (maskTest _ L N B τ) =
      (World.plain H expandA).mlwe prep.masks (prep.test H expandA L (trForger H expandA B) τ) :=
  mlwe_congr H expandA maskKey fun a b => test_eq H expandA L N τ B hN a b

theorem euf_eq_wrapped (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ) (B : Forger (.plain H expandA)) :
    (World.plain H expandA).euf65 true L (toStock _ L B) =
      (World.plain H expandA).euf65 true L (prep.toStock H expandA L (trForger H expandA B)) := by
  unfold World.euf65 SigScheme.euf
  refine Prog.Same.pr ?_ _
  exact Prog.Same.right _ fun k => Prog.Same.left (Prog.Same.serve (toStock_same H expandA L B k.1) _ _) _

/-- **The second phase as an instance of the wrapped claim.** The two-of-three signer's game is the wrapped game of its
preprocessing (`prep`), once every attempt draws its hidden nonce piece at its message, so `MaskPhase` follows from
`Wrapped.Claim`, `OneLaw` and `UniformView`. -/
theorem maskPhase_of_wrapped (hc : Wrapped.Claim) (ho : OneLaw) (hu : UniformView) : MaskPhase := by
  intro H expandA N L B hN hL
  have main := hc prep prep_masks (prep_uniform hu) (prep_fit ho) prep_rare H expandA N L (trForger H expandA B)
    (trForger_starts H expandA B N hN) hL
  dsimp only at main ⊢
  rw [detached_eq H expandA N B hN, euf_eq_wrapped H expandA L B,
    Finset.sum_congr rfl fun τ _ => mlwe_eq_wrapped H expandA L N τ B hN]
  exact main

/-- **The second phase**, by the wrapped claim. -/
theorem maskPhase' (ho : OneLaw) (hu : UniformView) : MaskPhase := maskPhase_of_wrapped Wrapped.claim ho hu

end Nunatak
