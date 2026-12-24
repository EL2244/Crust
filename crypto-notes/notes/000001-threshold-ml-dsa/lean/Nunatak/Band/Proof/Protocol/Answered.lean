import Nunatak.Band.Proof.Protocol.Kept
import Nunatak.Band.Proof.Bound
/-! # The dealer's keys and words are uniform values

The game's dealer draws the keys and words of an answer at points that hold the true parts of pieces `A` and `B` at the
challenge of the request's `c~`, which read the key and the nonce piece that `P*` lacks. No step changes an attempt's roles,
rounding, nonce pieces or dithers, so within a run the parts of an attempt at a given `c~` never change, and adding them to a
point changes no equality between points. The game's values therefore have the law of values drawn lazily at the points
without the parts. Those are the reduction's (`answers`), so the game is the game of the parties alone against the forger whose
keys and words the reduction draws. It is an equality of programs. The test of a request, and what its words open, belong
to the parties. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)

section Leaves
variable {Q : Type} {R : Q → Type} {α β : Type}
theorem bind_congr_leaves {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) {f g : α → Prog Q R β}
    (h : ∀ a, P a → f a = g a) : p >>= f = p >>= g := by
  induction p with
  | ret a => exact h a hp
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun v => ih v (hp v))
theorem map_congr_leaves {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) {f g : α → β}
    (h : ∀ a, P a → f a = g a) : f <$> p = g <$> p := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact bind_congr_leaves hp fun a ha => by rw [h a ha]
theorem leaves_bind_dep {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} (hp : Leaves P p) {f : α → Prog Q R β}
    (h : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact h a hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun v => ih v (hp v)
end Leaves

/-- A host may be read through a map of states that commutes with its answers on the states of an invariant that it keeps. -/
theorem serve_abs_inv {Q Q' σ τ α : Type} {R : Q → Type} {R' : Q' → Type} (abs : σ → τ) (I : σ → Prop)
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (hI : ∀ x s, I s → Leaves (fun r => I r.2) (h x s))
    (e : ∀ x s, I s → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s)) (p : Prog Q R α) (s : σ) (hs : I s) :
    (fun r => (r.1, abs r.2)) <$> p.serve h s = p.serve h' (abs s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih _ _ hs]
  | hc x k ih =>
    rw [serve_seq, serve_call, serve_seq, serve_call, ← e x s hs, map_bind, bind_map_left]
    exact bind_congr_leaves (hI x s hs) fun r hr => ih r.1 r.2 hr

/-! ## A lazily drawn function read at a one-to-one map of its points -/

theorem lazyAt_abs {Q P P' β γ : Type} {R : Q → Type} (f : P' → P) (hf : Injective f) (G : (P → Option Word) → γ)
    (D : P → Option Word) (q : P') (K : Word × (P → Option Word) → Prog Q R (β × (P → Option Word)))
    (K' : Word × (P' → Option Word) → Prog Q R (β × γ))
    (hK : ∀ w D', (fun r => (r.1, G r.2)) <$> K (w, D') = K' (w, fun q' => D' (f q'))) :
    (fun r => (r.1, G r.2)) <$> (lazyAt D (f q) >>= K) = lazyAt (fun q' => D (f q')) q >>= K' := by
  rw [map_bind]
  unfold lazyAt
  cases h : D (f q) with
  | some w => simp only [h, pure_bind]; exact hK w D
  | none =>
    simp only [h, bind_map_left]
    refine congrArg _ (funext fun w => ?_)
    rw [hK]
    congr 2
    exact update_comp_eq_of_injective D hf q (some w)

/-- A lazily drawn function calls nothing, so a host serves it with its state unchanged. -/
theorem serve_lazyAt_bind {Q Q' P σ β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (D : P → Option Word) (p : P) (K : Word × (P → Option Word) → Prog Q R β) (s : σ) :
    (lazyAt D p >>= K).serve h s = lazyAt D p >>= fun x => (K x).serve h s := by
  unfold lazyAt
  split
  · simp only [pure_bind]
  · simp only [bind_map_left, serve_seq, serve_sample]

theorem valuesAt_abs {Q P P' : Type} {R : Q → Type} (f : P' → P) (hf : Injective f) (r : DealerRequest)
    (point : Fin 4 → Places → P') (D : P → Option Word) :
    (fun x => (x.1, fun q => x.2 (f q))) <$> valuesAt (R := R) r (fun k π => f (point k π)) D =
      valuesAt r point fun q => D (f q) := by
  unfold valuesAt
  refine lazyAt_abs f hf (fun D' q => D' (f q)) D _ _ _ fun w D1 => ?_
  refine lazyAt_abs f hf (fun D' q => D' (f q)) D1 _ _ _ fun w' D2 => ?_
  dsimp only
  split
  · refine lazyAt_abs f hf (fun D' q => D' (f q)) D2 _ _ _ fun w'' D3 => ?_
    exact lazyAt_abs f hf (fun D' q => D' (f q)) D3 _ _ _ fun w''' D4 => rfl
  · rfl

/-- The keys and words call nothing, so a host serves them with its state unchanged. -/
theorem serve_valuesAt {Q Q' P σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (r : DealerRequest) (point : Fin 4 → Places → P) (D : P → Option Word) (s : σ) :
    (valuesAt r point D).serve h s = (·, s) <$> valuesAt r point D := by
  unfold valuesAt
  rw [serve_lazyAt_bind, map_bind]
  refine congrArg _ (funext fun x => ?_)
  dsimp only
  rw [serve_lazyAt_bind, map_bind]
  refine congrArg _ (funext fun y => ?_)
  split
  · rw [serve_lazyAt_bind, map_bind]
    refine congrArg _ (funext fun z => ?_)
    try dsimp only
    rw [serve_lazyAt_bind, map_bind]
    rfl
  · rfl

variable {M : Mac}

/-! ## What the dealer reads of an attempt never changes -/

/-- What the dealer's answers read of an attempt: its roles, rounding, nonce pieces and dithers. -/
def AttemptRec.info (t : AttemptRec M) : Roles × Vec 5 (ZMod 8) × (Piece → NoncePiece) × (Piece → Dither) :=
  (t.roles, t.g, t.X, t.u)

theorem truthAt_info {A : Mat} {piece : Party → ModPair} {t t' : AttemptRec M} (h : t'.info = t.info)
    (ch : Fin 256 → ℤ) : truthAt A piece t' ch = truthAt A piece t ch := by
  simp only [AttemptRec.info, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [truthAt, partAt, h1, h2, h3, h4]

/-- The attempts of `st` keep in `st'` what the dealer reads of them. -/
def Grows (st st' : State M) : Prop :=
  ∃ l : List (Roles × Vec 5 (ZMod 8) × (Piece → NoncePiece) × (Piece → Dither)),
    st'.attempts.map AttemptRec.info = st.attempts.map AttemptRec.info ++ l

theorem grows_same {st st' : State M} (e : st'.attempts = st.attempts) : Grows st st' := ⟨[], by rw [e, List.append_nil]⟩

theorem grows_set {st st' : State M} {j : ℕ} {t t' : AttemptRec M} (h : st.attempts[j]? = some t)
    (e : st'.attempts = st.attempts.set j t') (hi : t'.info = t.info) : Grows st st' := by
  refine ⟨[], ?_⟩
  rw [e, List.append_nil, List.map_set, hi]
  refine List.ext_getElem? fun i => ?_
  by_cases hij : j = i
  · subst hij
    rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 h).1), List.getElem?_map, h]
    rfl
  · rw [List.getElem?_set_ne hij]

theorem grows_append {st st' : State M} {t : AttemptRec M} (e : st'.attempts = st.attempts ++ [t]) : Grows st st' :=
  ⟨[t.info], by rw [e, List.map_append]; rfl⟩

section Steps
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- Each step of the parties keeps what the dealer reads of the attempts. -/
theorem parties_grows (x : Ask M) (st : State M) :
    Leaves (fun r => Grows st r.2) (parties W c a s piece (.inr x) st) := by
  cases x <;> simp only [parties]
  all_goals repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure (grows_same rfl)
      | exact leaves_pure (grows_append rfl)
      | exact leaves_pure (grows_set (by assumption) (by rfl) (by rfl)))

/-- The dealer answers only requests for attempts that exist. -/
theorem parties_answered (x : Ask M) (st : State M) :
    Leaves (fun y => ∀ r, x.answered y.1 = some r → ∃ t, y.2.attempts[r.attempt]? = some t)
      (parties W c a s piece (.inr x) st) := by
  cases x
  case request r =>
    simp only [parties]
    split
    · exact leaves_pure fun _ h => by cases h
    · rename_i t ht
      refine leaves_bind _ fun o => leaves_pure fun r' h => ?_
      cases o with
      | none => cases h
      | some o => cases h; exact ⟨t, ht⟩
  all_goals exact leaves_of_forall _ fun _ _ h => by cases h
end Steps

theorem leaves_both {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h1 : Leaves P p) (h2 : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h1, h2⟩
  | draw q k ih => exact fun b => ih b (h1 b) (h2 b)
  | ask x k ih => exact fun v => ih v (h1 v) (h2 v)

theorem leaves_map_dep {Q α β : Type} {R : Q → Type} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} (hp : Leaves P p)
    {f : α → β} (h : ∀ a, P a → P' (f a)) : Leaves P' (f <$> p) := by
  rw [← bind_pure_comp]
  exact leaves_bind_dep hp fun a ha => leaves_pure (h a ha)

/-! ## The game's answers and the reduction's -/

section Answer
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- The true parts at the point of a request, or zero where its attempt does not exist. -/
def truthOf (l : List (AttemptRec M)) (p : RequestPoint) : ModPair × ModPair :=
  match l[p.2.2.1]? with
  | some t => truthAt a.2 piece t (sampleInBall (H p.2.2.2.1))
  | none => 0

/-- The dealer's point of the point of a request: the same point with the true parts. -/
def pointIn (l : List (AttemptRec M)) (p : RequestPoint) : DealerPoint :=
  (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, truthOf H a piece l p)

theorem pointIn_injective (l : List (AttemptRec M)) : Injective (pointIn H a piece l) := by
  intro p q h
  simp only [pointIn, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 h5)))

/-- The reduction's state that a state of the game stands for: the dealer's values read at the points with the true parts. -/
def absOf (u : State M × (DealerPoint → Option Word)) : (RequestPoint → Option Word) × State M :=
  (fun p => u.2 (pointIn H a piece u.1.attempts p), u.1)

/-- The dealer has values only at attempts that exist. -/
def DealtInv (u : State M × (DealerPoint → Option Word)) : Prop :=
  ∀ p : DealerPoint, u.2 p ≠ none → p.2.2.1 < u.1.attempts.length

theorem read_grows {st st' : State M} {D : DealerPoint → Option Word} (hu : DealtInv (st, D)) (hg : Grows st st') :
    (fun p => D (pointIn H a piece st'.attempts p)) = fun p => D (pointIn H a piece st.attempts p) := by
  obtain ⟨l, hl⟩ := hg
  funext p
  by_cases hj : p.2.2.1 < st.attempts.length
  · obtain ⟨t, ht⟩ : ∃ t, st.attempts[p.2.2.1]? = some t := ⟨_, List.getElem?_eq_getElem hj⟩
    have h' : (st'.attempts.map AttemptRec.info)[p.2.2.1]? = some t.info := by
      rw [hl, List.getElem?_append_left (by simpa using hj), List.getElem?_map, ht]; rfl
    rw [List.getElem?_map] at h'
    obtain ⟨t', ht', hi⟩ := Option.map_eq_some_iff.1 h'
    simp only [pointIn, truthOf, ht, ht', truthAt_info hi]
  · have e1 : D (pointIn H a piece st.attempts p) = none := by
      by_contra hne; exact hj (hu _ hne)
    have e2 : D (pointIn H a piece st'.attempts p) = none := by
      by_contra hne; exact hj (hu _ hne)
    rw [e1, e2]

theorem grows_length {st st' : State M} (hg : Grows st st') : st.attempts.length ≤ st'.attempts.length := by
  obtain ⟨l, hl⟩ := hg
  have := congrArg List.length hl
  simp only [List.length_map, List.length_append] at this
  omega

theorem lazyAt_inv {Q : Type} {R : Q → Type} {n : ℕ} {D : DealerPoint → Option Word} {p : DealerPoint}
    (hD : ∀ q : DealerPoint, D q ≠ none → q.2.2.1 < n) (hp : p.2.2.1 < n) :
    Leaves (fun r => ∀ q : DealerPoint, r.2 q ≠ none → q.2.2.1 < n) (lazyAt (R := R) D p) := by
  unfold lazyAt
  split
  · exact leaves_pure hD
  · refine leaves_map _ fun w q hq => ?_
    by_cases e : q = p
    · rw [e]; exact hp
    · exact hD q (by simpa [Function.update_apply, e] using hq)

theorem pw_hash (x : Bytes) : (PW H E).hash x = pure (H x) := rfl

theorem valuesAt_inv {Q : Type} {R : Q → Type} {n : ℕ} {D : DealerPoint → Option Word} (r : DealerRequest)
    {point : Fin 4 → Places → DealerPoint} (hD : ∀ q : DealerPoint, D q ≠ none → q.2.2.1 < n)
    (hp : ∀ k π, (point k π).2.2.1 < n) :
    Leaves (fun x => ∀ q : DealerPoint, x.2 q ≠ none → q.2.2.1 < n) (valuesAt (R := R) r point D) := by
  unfold valuesAt
  exact leaves_bind_dep (lazyAt_inv hD (hp _ _)) fun x hx => leaves_bind_dep (lazyAt_inv hx (hp _ _)) fun y hy => by
    dsimp only
    split
    · exact leaves_bind_dep (lazyAt_inv hy (hp _ _)) fun z hz => leaves_bind_dep (lazyAt_inv hz (hp _ _)) fun z' hz' =>
        leaves_pure hz'
    · exact leaves_pure hy

/-- Each step of the game's host keeps the dealer's values at attempts that exist. -/
theorem withDealer_inv (x : (PW H E).Q ⊕ Ask M) (u : State M × (DealerPoint → Option Word)) (hu : DealtInv u) :
    Leaves (fun r => DealtInv r.2) (withDealer (PW H E) c a s piece x u) := by
  obtain ⟨st, D⟩ := u
  rcases x with y | x
  · exact y.elim
  simp only [withDealer]
  refine leaves_bind_dep (parties_grows (PW H E) c a s piece x st) fun y hy => ?_
  have hD : ∀ q : DealerPoint, D q ≠ none → q.2.2.1 < y.2.attempts.length := fun q hq =>
    lt_of_lt_of_le (hu q hq) (grows_length hy)
  refine leaves_bind_dep (P := fun v : Option Values × (DealerPoint → Option Word) =>
    ∀ q : DealerPoint, v.2 q ≠ none → q.2.2.1 < y.2.attempts.length) ?_ fun v hv => leaves_pure hv
  rcases x.answered y.1 with _ | r
  · exact leaves_pure hD
  simp only [dealt]
  split
  · exact leaves_pure hD
  · rename_i t ht
    simp only [pw_hash, pure_bind]
    exact valuesAt_inv r hD fun _ _ => (List.getElem?_eq_some_iff.1 ht).1

/-- **Each step of the game's host is the reduction's values above the parties**, read through `absOf`. -/
theorem withDealer_abs (x : (PW H E).Q ⊕ Ask M) (u : State M × (DealerPoint → Option Word)) (hu : DealtInv u) :
    (fun r => (r.1, absOf H a piece r.2)) <$> withDealer (PW H E) c a s piece x u =
      (fun r => (r.1.1, r.1.2, r.2)) <$>
        (answers x (absOf H a piece u).1).serve (parties (PW H E) c a s piece) (absOf H a piece u).2 := by
  obtain ⟨st, D⟩ := u
  rcases x with y | x
  · exact y.elim
  simp only [withDealer, answers, serve_seq, serve_call, map_bind, absOf]
  refine bind_congr_leaves (leaves_both (parties_grows (PW H E) c a s piece x st)
    (parties_answered (PW H E) c a s piece x st)) fun y hy => ?_
  rw [← read_grows H a piece hu hy.1]
  rcases hr : x.answered y.1 with _ | r
  · rfl
  obtain ⟨t, ht⟩ := hy.2 r hr
  have hP : ∀ (k : Fin 4) (π : Places), ((k, r.signer, r.attempt, r.ct, π, truthAt a.2 piece t (sampleInBall (H r.ct))) :
      DealerPoint) = pointIn H a piece y.2.attempts (k, r.signer, r.attempt, r.ct, π) := fun k π => by
    simp [pointIn, truthOf, ht]
  simp only [dealt, ht, pw_hash, pure_bind, hP, Option.elim_some, serve_valuesAt, bind_map_left]
  rw [← valuesAt_abs (pointIn H a piece y.2.attempts) (pointIn_injective H a piece _), bind_map_left]
  rfl

/-- **The game's run is the run of the forger whose keys and words the reduction draws.** -/
theorem real_answered {α : Type} (p : Prog ((PW H E).Q ⊕ Ask M) (Two (PW H E).R Ask.Full) α) :
    (answered p).serve (parties (PW H E) c a s piece) ⟨fun _ => none, [], []⟩ =
      (fun r => (r.1, r.2.1)) <$> p.serve (withDealer (PW H E) c a s piece) (⟨fun _ => none, [], []⟩, fun _ => none) := by
  have h := serve_abs_inv (absOf H a piece) DealtInv
    (h' := fun x v => (fun r => (r.1.1, r.1.2, r.2)) <$> (answers x v.1).serve (parties (PW H E) c a s piece) v.2)
    (withDealer_inv H E c a s piece) (withDealer_abs H E c a s piece) p (⟨fun _ => none, [], []⟩, fun _ => none)
    (fun q hq => (hq rfl).elim)
  unfold answered
  rw [serve_map, serve_serve_pair, Functor.map_map]
  have e0 : absOf H a piece ((⟨fun _ => none, [], []⟩ : State M), (fun _ => none : DealerPoint → Option Word)) =
      (fun _ => none, ⟨fun _ => none, [], []⟩) := rfl
  rw [e0] at h
  rw [← h, Functor.map_map]
  rfl
end Answer
end Nunatak.Band.Protocol
