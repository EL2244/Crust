import ExactSeeds.Proof.Plan
import ExactSeeds.Proof.FactorTools
import LowerBounds.Exact.Proof.Game
/-! # The simulated attempts above a signing oracle

The reduction answers attempts by programs that may call the stock signer. All steps but the one that takes a message are
programs with no call, which the signing oracle lets pass with no change of its log. -/
noncomputable section
namespace ExactSeeds.Proof.Last
open Classical Finset Common ExactSeeds.Online
open LowerBounds.Exact (law fixedHash Plain)

section Via
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (hash : Bytes → Prog Q R Out)
  (S : Setting) (t : Vec 6 Fq) (mu : Bytes)

theorem via_simulate : (LowerBounds.Exact.simulate hash t mu).via g = LowerBounds.Exact.simulate (fun x => (hash x).via g) t mu := by
  simp only [LowerBounds.Exact.simulate, via_bind, via_sample, via_challengeOf', via_pure]
theorem via_allFail (n : ℕ) :
    (LowerBounds.Exact.allFail hash t mu n).via g = LowerBounds.Exact.allFail (fun x => (hash x).via g) t mu n := by
  simp only [LowerBounds.Exact.allFail, via_map, via_firstSome, via_simulate]
theorem via_round (L : ℕ) :
    (LowerBounds.Exact.round hash L t mu).via g = LowerBounds.Exact.round (fun x => (hash x).via g) L t mu := by
  simp only [LowerBounds.Exact.round, via_bind, via_sample, via_ite, via_map, via_allFail, via_pure]
theorem via_refusedRound : (refusedRound hash S t mu).via g = refusedRound (fun x => (hash x).via g) S t mu := by
  simp only [refusedRound, via_bind, via_sample, via_challengeOf', via_pure]
theorem via_refused : (refused hash S t mu).via g = refused (fun x => (hash x).via g) S t mu := by
  simp only [refused, via_map, via_firstSome, via_refusedRound]
theorem via_accepted (A : Mat) (σ : Sig) : (accepted hash A t σ).via g = accepted (fun x => (hash x).via g) A t σ := by
  simp only [accepted, via_bind, via_pure]
theorem via_opening (w1 : Tops) (c : Chal) (u : Vec 6 ℤ) (clear : Bool) (named : Vec 6 ℤ) :
    (opening (Q := Q) (R := R) S t w1 c u clear named).via g = opening S t w1 c u clear named := by
  simp only [opening, via_bind, via_sample, via_pure]

/-- The steps other than the one that takes a message, under a host with no state. -/
theorem via_host {Q₀ δ : Type} {R₀ : Q₀ → Type} {up : (y : Q₀) → Prog Q R (R₀ y)} {up' : (y : Q₀) → Prog Q' R' (R₀ y)}
    {c : Core Q R δ} {c' : Core Q' R' δ} (h1 : ∀ j o, c'.make j o = (c.make j o).via g)
    (h2 : ∀ h, c'.spoil h = (c.spoil h).via g) (h3 : ∀ h l, c'.low h l = (c.low h l).via g)
    (h4 : ∀ h b l, c'.nonce h b l = (c.nonce h b l).via g) (h5 : ∀ h b l, c'.window h b l = (c.window h b l).via g)
    (h6 : ∀ h, c'.release h = c.release h) (x : Ask) (hx : ∀ i m, x ≠ .top i m) (st : State δ) :
    host S up' c' (.inr x) st = (host S up c (.inr x) st).via g := by
  cases x with
  | top i m => exact absurd rfl (hx i m)
  | attempt o =>
    cases o with
    | none => simp only [host, h1, via_bind, via_pure]
    | some i =>
      simp only [host]
      cases st.attempts[i]? with
      | none => rfl
      | some r => simp only [h1, via_ite, via_bind, via_pure]
  | spoil i =>
    simp only [host]
    rcases st.attempts[i]? with _ | ⟨h, stage, m⟩
    · rfl
    · cases stage <;> simp only [h2, via_bind, via_pure]
  | low i lie =>
    simp only [host]
    rcases st.attempts[i]? with _ | ⟨h, stage, m⟩
    · rfl
    · cases stage <;> simp only [h3, via_bind, via_pure]
  | nonce i lie =>
    simp only [host]
    rcases st.attempts[i]? with _ | ⟨h, stage, m⟩
    · rfl
    · cases stage <;> simp only [h4, via_bind, via_pure]
  | window i named =>
    simp only [host]
    rcases st.attempts[i]? with _ | ⟨h, stage, m⟩
    · rfl
    · rcases stage with _ | _ | _ | ⟨_ | _, b⟩ | _ | _ <;> simp only [h5, via_bind, via_pure, via_ite]
  | release i =>
    simp only [host]
    rcases st.attempts[i]? with _ | ⟨h, stage, m⟩
    · rfl
    · rcases stage with _ | _ | _ | _ | ⟨_ | _⟩ | _ <;> simp only [h6, via_pure]
end Via

/-- The answers to a program that may call the signer. -/
abbrev Signed := Two (fun _ : Empty => Unit) fun _ : Bytes => Option Sig
/-- A program with no call, as one that may call the signer. -/
def raise {α : Type} (p : Plain α) : Prog (Empty ⊕ Bytes) Signed α := p.via fun y => call (R := Signed) (.inl y)
theorem raise_serve {α σ : Type} (p : Plain α) (h : (x : Empty ⊕ Bytes) → σ → Plain (Signed x × σ)) (l : σ) :
    (raise p).serve h l = (·, l) <$> p := by
  rw [raise, serve_via, LowerBounds.Exact.serve_empty]

variable (H : Bytes → Out) (S : Setting) (L : ℕ) (a : Rho × Mat) (s : Pair)
/-- The simulated answers, with calls to the signer. -/
def asking : Core (Empty ⊕ Bytes) Signed Plan :=
  simulated (fun x => raise (fixedHash H x)) S L a (image a.2 s) fun m => call (R := Signed) (.inr m)
/-- The host of the reduction. -/
def above : (x : Empty ⊕ Ask) → State Plan → Prog (Empty ⊕ Bytes) Signed (Two (fun _ => Unit) Ask.Reply x × State Plan) :=
  host S (fun y => call (R := Signed) (.inl y)) (asking H S L a s)
/-- The host with the stock signer written in. -/
def inline : (x : Empty ⊕ Ask) → State Plan → Plain (Two (fun _ => Unit) Ask.Reply x × State Plan) :=
  host S (fun y => call y) (signed H S L a s)

theorem asking_low (p : Plan) (lie : Option Chal) : (asking H S L a s).low p lie = raise ((signed H S L a s).low p lie) := by
  simp only [asking, signed, simulated, raise, via_ite, via_map, via_sample, via_pure]
theorem asking_nonce (p : Plan) (c : Bool) (lie : Option Chal) :
    (asking H S L a s).nonce p c lie = raise ((signed H S L a s).nonce p c lie) := by
  simp only [asking, signed, simulated, raise, via_ite, via_map, via_sample, via_pure]
theorem asking_window (p : Plan) (c : Bool) (named : Vec 6 ℤ) :
    (asking H S L a s).window p c named = raise ((signed H S L a s).window p c named) := by
  simp only [asking, signed, simulated, raise, via_bind, via_ite, via_sample, via_pure, via_opening]

/-- All steps but the one that takes a message make no call. -/
theorem above_eq (x : Ask) (hx : ∀ i m, x ≠ .top i m) (st : State Plan) :
    above H S L a s (.inr x) st = raise (inline H S L a s (.inr x) st) :=
  via_host _ S (fun _ _ => rfl) (fun _ => rfl) (asking_low H S L a s) (asking_nonce H S L a s) (asking_window H S L a s)
    (fun _ => rfl) x hx st

/-- The step that takes a message, above a signing oracle with its log. -/
def topLogged (m : Bytes) (log : Log) : Plain ((Tops × Plan) × Log) := do
  let t := image a.2 s
  let mu ← digest (fixedHash H) (.of a t) m
  let zero ← firstSome (LowerBounds.Exact.round (fixedHash H) L t mu) 300
  let al ← if zero = some true then (fun x => (x, (m, x) :: log)) <$> Stock.sign (fixedHash H) 55 (L + 1) a s m
    else pure (none, log)
  let p ← al.1.elim (refused (fixedHash H) S t mu) (accepted (fixedHash H) a.2 t)
  pure ((p.w1, p), al.2)

theorem asking_top (p : Plan) (m : Bytes) : (asking H S L a s).top p m = (do
    let t := image a.2 s
    let mu ← raise (digest (fixedHash H) (.of a t) m)
    let zero ← raise (firstSome (LowerBounds.Exact.round (fixedHash H) L t mu) 300)
    let answer ← if zero = some true then call (R := Signed) (.inr m) else pure none
    let p ← raise (answer.elim (refused (fixedHash H) S t mu) (accepted (fixedHash H) a.2 t))
    pure (p.w1, p)) := by
  simp only [asking, simulated, raise, via_digest', via_firstSome, via_round]
  refine congrArg _ (funext fun mu => congrArg _ (funext fun zero => ?_))
  have key : ∀ answer : Option Sig, answer.elim (refused (fun x => (fixedHash H x).via fun y => call (R := Signed) (.inl y))
      S (image a.2 s) mu) (accepted (fun x => (fixedHash H x).via fun y => call (R := Signed) (.inl y)) a.2 (image a.2 s)) =
      (answer.elim (refused (fixedHash H) S (image a.2 s) mu) (accepted (fixedHash H) a.2 (image a.2 s))).via
        fun y => call (R := Signed) (.inl y) := fun answer => by
    cases answer <;> simp only [Option.elim, via_refused, via_accepted]
  simp only [key]

theorem oracle_inr (e : Rho → Mat) (m : Bytes) (log : Log) : LowerBounds.Exact.stockOracle H e L a s (.inr m) log =
    (fun x => (x, (m, x) :: log)) <$> Stock.sign (fixedHash H) 55 (L + 1) a s m := rfl
theorem top_served (e : Rho → Mat) (p : Plan) (m : Bytes) (log : Log) :
    ((asking H S L a s).top p m).serve (LowerBounds.Exact.stockOracle H e L a s) log = topLogged H S L a s m log := by
  rw [asking_top]
  simp only [topLogged, serve_seq, raise_serve, bind_map_left]
  refine congrArg _ (funext fun mu => congrArg _ (funext fun zero => ?_))
  split
  · simp only [serve_seq, serve_call, raise_serve, bind_map_left, serve_pure, oracle_inr]
  · simp only [serve_seq, raise_serve, bind_map_left, serve_pure, pure_bind]

theorem topLogged_fst (p : Plan) (m : Bytes) (log : Log) :
    Prod.fst <$> topLogged H S L a s m log = (signed H S L a s).top p m := by
  simp only [topLogged, signed, simulated, map_bind]
  refine congrArg _ (funext fun mu => congrArg _ (funext fun zero => ?_))
  split <;> simp only [map_bind, bind_map_left, map_pure, pure_bind]

/-- The signer's log gains at most this message, and a signature in it is the one of the plan. -/
theorem topLogged_leaves (m : Bytes) (log : Log) :
    Leaves (fun r => r.2 = log ∨ r.2 = (m, none) :: log ∨ ∃ σ, r.2 = (m, some σ) :: log ∧ r.1.2.sig = some σ)
      (topLogged H S L a s m log) := by
  unfold topLogged
  generalize Stock.sign (fixedHash H) 55 (L + 1) a s m = sg
  refine leaves_seq _ fun mu => leaves_seq _ fun zero => ?_
  dsimp only
  split
  · rw [bind_map_left]
    refine leaves_seq _ fun x => ?_
    cases x with
    | none => exact leaves_seq _ fun p => leaves_pure (.inr (.inl rfl))
    | some σ => exact leaves_pure (.inr (.inr ⟨σ, rfl, rfl⟩))
  · rw [pure_bind]
    exact leaves_seq _ fun p => leaves_pure (.inl rfl)
end ExactSeeds.Proof.Last
