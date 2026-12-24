import Stateless.Proof.Draw
import Stateless.Proof.Listed.Run
import Common.Tools.Given
import Nunatak.Proof.Mask.Defer
/-! # A lacking nonce piece drawn afresh given its rounding

A nonce's lacking piece that the run has read only through the nonce's rounding `g` may be drawn afresh given `g`. This file
gives the general step. A predicate `Op` on a nonce, read at whether a lower nonce of its message has signed, at its newest
attempt and at its first passing attempt, marks the nonces whose lacking piece is so hidden. The redraw draws afresh, given
the rounding, the lacking piece of each such nonce, over the list of places that the host keeps (`redrawAll`). If a redraw
of the attempted nonce followed by an attempt answered by one kernel has the law of an attempt answered by a second kernel
followed by a redraw of that nonce, then the two kernels give one value to a run (`val_defer`). -/
noncomputable section
namespace Stateless.Listed
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open Nunatak (NoncePiece View cOf)
open scoped BigOperators ENNReal

/-! ## The skeleton of a state -/

/-- The state with the pieces of the nonce at `k` replaced by `X'`. -/
def setX (k : Key) (X' : Party → NoncePiece) (s : St) : St :=
  ({ s.1 with nonces := update s.1.nonces k ((s.1.nonces k).map fun r => { r with X := X' }) }, s.2)

theorem setX_self (k : Key) (X' : Party → NoncePiece) (s : St) :
    (setX k X' s).1.nonces k = (s.1.nonces k).map fun r => { r with X := X' } := by
  simp [setX]

theorem setX_ne {k k' : Key} (h : k' ≠ k) (X' : Party → NoncePiece) (s : St) : (setX k X' s).1.nonces k' = s.1.nonces k' := by
  simp [setX, update_of_ne h]

theorem setX_some {k : Key} {s : St} {r : NonceRec} (hr : s.1.nonces k = some r) (X' : Party → NoncePiece) :
    setX k X' s = ({ s.1 with nonces := update s.1.nonces k (some { r with X := X' }) }, s.2) := by
  simp [setX, hr]

theorem setX_none {k : Key} {s : St} (hr : s.1.nonces k = none) (X' : Party → NoncePiece) : setX k X' s = s := by
  obtain ⟨st, ks⟩ := s
  simp only at hr
  have e : update st.nonces k ((st.nonces k).map fun r => { r with X := X' }) = st.nonces := by
    rw [hr, Option.map_none, ← hr, update_eq_self]
  simp only [setX]; rw [e]

theorem setX_comm {k k' : Key} (h : k ≠ k') (X X' : Party → NoncePiece) (s : St) :
    setX k X (setX k' X' s) = setX k' X' (setX k X s) := by
  simp only [setX, update_of_ne h, update_of_ne (Ne.symm h)]
  rw [update_comm h]

theorem setX_same (k : Key) (X X' : Party → NoncePiece) (s : St) : setX k X (setX k X' s) = setX k X s := by
  have e : ((s.1.nonces k).map fun r => ({ r with X := X' } : NonceRec)).map (fun r => ({ r with X := X } : NonceRec)) =
      (s.1.nonces k).map fun r => { r with X := X } := by
    rw [Option.map_map]; rfl
  simp only [setX, update_self, update_idem, e]

/-- Two states whose nonces differ at most in their pieces. -/
def SameSkel (st st' : State) : Prop :=
  ∀ k, (st.nonces k).map (fun r => (r.count, r.last, r.found)) = (st'.nonces k).map fun r => (r.count, r.last, r.found)

theorem SameSkel.symm {st st' : State} (h : SameSkel st st') : SameSkel st' st := fun k => (h k).symm

theorem SameSkel.get {st st' : State} (h : SameSkel st st') {k : Key} {r : NonceRec} (hr : st.nonces k = some r) :
    ∃ r', st'.nonces k = some r' ∧ r'.count = r.count ∧ r'.last = r.last ∧ r'.found = r.found := by
  have e := h k
  rw [hr] at e
  rcases e' : st'.nonces k with _ | r'
  · rw [e'] at e; simp at e
  · rw [e'] at e
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨r', rfl, e.1.symm, e.2.1.symm, e.2.2.symm⟩

theorem signed_skel {st st' : State} (h : SameSkel st st') (mu : Bytes) (ν : ℕ) :
    st.SignedBelow mu ν ↔ st'.SignedBelow mu ν := by
  constructor
  · rintro ⟨ν', hν, r, hr, hf⟩
    obtain ⟨r', e, -, -, e3⟩ := h.get hr
    exact ⟨ν', hν, r', e, e3 ▸ hf⟩
  · rintro ⟨ν', hν, r, hr, hf⟩
    obtain ⟨r', e, -, -, e3⟩ := h.symm.get hr
    exact ⟨ν', hν, r', e, e3 ▸ hf⟩

theorem resolved_skel {st st' : State} (h : SameSkel st st') (mu : Bytes) (ν : ℕ) :
    st.ResolvedBelow mu ν ↔ st'.ResolvedBelow mu ν := by
  constructor
  · intro hr ν' hν
    obtain ⟨r, hr, hf⟩ := hr ν' hν
    obtain ⟨r', e, e1, -, e3⟩ := h.get hr
    exact ⟨r', e, by rw [e1, e3]; exact hf⟩
  · intro hr ν' hν
    obtain ⟨r, hr, hf⟩ := hr ν' hν
    obtain ⟨r', e, e1, -, e3⟩ := h.symm.get hr
    exact ⟨r', e, by rw [e1, e3]; exact hf⟩

theorem skel_setX (k : Key) (X' : Party → NoncePiece) (s : St) : SameSkel (setX k X' s).1 s.1 := by
  intro k'
  by_cases h : k' = k
  · subst h; rw [setX_self, Option.map_map]; rfl
  · rw [setX_ne h]

/-! ## The invariant of a run -/

/-- The first passing attempt after an attempt with view `v` on a nonce with record `r`, as `next` records it. -/
def foundAfter (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) (r : NonceRec) (v : View) : Option Bool :=
  if r.found = none ∧ PassesLow t (cOf H mu v.1) v.1 v.2.1 then some (decide (∀ i, InResponseWindow (v.2.2 i))) else r.found

theorem next_nonces (H : Bytes → Out) (t : Vec 6 Fq) (st : State) (mu : Bytes) (ν : ℕ) (r : NonceRec) (late : Prop)
    [Decidable late] (res : Res) : (next H t st mu ν r late res).nonces =
      update st.nonces (mu, ν) (some ⟨res.1, r.count + 1, some st.settled, foundAfter H t mu r res.2.1.1.1⟩) := rfl

theorem foundAfter_of_isSome (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) {r : NonceRec} (h : r.found.isSome) (v : View) :
    foundAfter H t mu r v = r.found := by
  unfold foundAfter
  rw [if_neg]
  rintro ⟨e, -⟩
  rw [e] at h; exact Bool.false_ne_true h

/-- The invariant of a run of the host: the places are listed once each, and they are the places of the nonces; a nonce's
newest attempt is an earlier attempt of the run; a nonce with an attempt has every lower nonce of its message resolved; and a
nonce with no attempt has not found its first passing attempt. -/
def Good (s : St) : Prop :=
  s.2.Nodup ∧ (∀ k, (s.1.nonces k).isSome ↔ k ∈ s.2) ∧
  ∀ k r, s.1.nonces k = some r → (∀ p, r.last = some p → p < s.1.settled) ∧ (r.last ≠ none → s.1.ResolvedBelow k.1 k.2) ∧
    (r.last = none → r.found = none)

theorem good_empty : Good (State.empty, []) := by
  refine ⟨List.nodup_nil, fun k => ?_, fun k r hr => ?_⟩
  · simp [State.empty]
  · simp [State.empty] at hr

theorem good_setX {s : St} (hs : Good s) (k : Key) (X' : Party → NoncePiece) : Good (setX k X' s) := by
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨h1, fun k' => ?_, fun k' r hr => ?_⟩
  · by_cases h : k' = k
    · subst h; rw [setX_self, Option.isSome_map]; exact h2 k'
    · rw [setX_ne h]; exact h2 k'
  · obtain ⟨r', e, -, e2, e3⟩ := (skel_setX k X' s).get hr
    obtain ⟨a, b, c⟩ := h3 k' r' e
    refine ⟨fun p hp => a p (by rw [e2]; exact hp), fun hl => (resolved_skel (skel_setX k X' s) _ _).2 (b (by rw [e2]; exact hl)),
      fun hl => by rw [← e3]; exact c (by rw [e2]; exact hl)⟩

theorem resolved_mono {st st' : State}
    (h : ∀ k r, st.nonces k = some r → (r.found.isSome ∨ r.count = 1024) →
      ∃ r', st'.nonces k = some r' ∧ (r'.found.isSome ∨ r'.count = 1024)) {mu : Bytes} {ν : ℕ}
    (hr : st.ResolvedBelow mu ν) : st'.ResolvedBelow mu ν := fun ν' hν => by
  obtain ⟨r, e, hf⟩ := hr ν' hν
  obtain ⟨r', e', hf'⟩ := h _ r e hf
  exact ⟨r', e', hf'⟩

theorem signed_congr {st st' : State} {mu : Bytes} {ν : ℕ}
    (h : ∀ ν' < ν, (∃ r ∈ st.nonces (mu, ν'), r.found = some true) ↔ ∃ r ∈ st'.nonces (mu, ν'), r.found = some true) :
    st.SignedBelow mu ν ↔ st'.SignedBelow mu ν := by
  constructor
  · rintro ⟨ν', hν, hr⟩; exact ⟨ν', hν, (h ν' hν).1 hr⟩
  · rintro ⟨ν', hν, hr⟩; exact ⟨ν', hν, (h ν' hν).2 hr⟩

section Steps
variable (H : Bytes → Out) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq)

/-- The state after an attempt on a nonce whose count is below the cap keeps every resolved nonce resolved. -/
theorem resolved_next {st : State} {mu : Bytes} {ν : ℕ} {r0 : NonceRec} (h0 : st.nonces (mu, ν) = some r0)
    (hc : r0.count < 1024) (a : List Bytes) (late : Prop) [Decidable late] (res : Res) {mu' : Bytes} {ν' : ℕ}
    (hr : st.ResolvedBelow mu' ν') : (next H t { st with approved := a } mu ν r0 late res).ResolvedBelow mu' ν' := by
  refine resolved_mono (fun k r e hf => ?_) hr
  rw [next_nonces]
  by_cases hk : k = (mu, ν)
  · subst hk
    rw [h0] at e; cases e
    have hs : r0.found.isSome := by rcases hf with hf | hf; exact hf; omega
    refine ⟨_, update_self _ _ _, Or.inl ?_⟩
    show (foundAfter H t mu r0 res.2.1.1.1).isSome
    rw [foundAfter_of_isSome H t mu hs]; exact hs
  · exact ⟨r, by rw [update_of_ne hk]; exact e, hf⟩

/-- An attempt leaves the nonces that sign below a nonce with an attempt as they were. -/
theorem signed_next {s : St} (hs : Good s) {mu : Bytes} {ν : ℕ} {r0 : NonceRec} (h0 : s.1.nonces (mu, ν) = some r0)
    (hc : r0.count < 1024) (a : List Bytes) (late : Prop) [Decidable late] (res : Res) {k : Key} {r : NonceRec}
    (hr : s.1.nonces k = some r) (hl : r.last ≠ none) :
    (next H t { s.1 with approved := a } mu ν r0 late res).SignedBelow k.1 k.2 ↔ s.1.SignedBelow k.1 k.2 := by
  refine signed_congr fun ν' hν => ?_
  rw [next_nonces]
  by_cases hk : (k.1, ν') = (mu, ν)
  · obtain ⟨r1, e1, hf⟩ := (hs.2.2 k r hr).2.1 hl ν' hν
    have e1' : s.1.nonces (mu, ν) = some r1 := by rw [← hk]; exact e1
    rw [h0] at e1'; cases e1'
    have hsm : r0.found.isSome := by rcases hf with hf | hf; exact hf; omega
    rw [hk, update_self]
    constructor
    · rintro ⟨r', e', hf'⟩
      cases e'
      refine ⟨r0, h0, ?_⟩
      rw [← foundAfter_of_isSome H t mu hsm res.2.1.1.1]; exact hf'
    · rintro ⟨r', e', hf'⟩
      have e'' : r' = r0 := by rw [h0] at e'; exact (Option.some.inj e').symm
      subst e''
      refine ⟨_, rfl, ?_⟩
      show foundAfter H t mu r' res.2.1.1.1 = some true
      rw [foundAfter_of_isSome H t mu hsm]; exact hf'
  · rw [update_of_ne hk]

/-- An attempt leaves the nonces that sign below the attempted nonce as they were. -/
theorem signed_next_self (st : State) (mu : Bytes) (ν : ℕ) (r0 : NonceRec) (a : List Bytes) (late : Prop) [Decidable late]
    (res : Res) : (next H t { st with approved := a } mu ν r0 late res).SignedBelow mu ν ↔ st.SignedBelow mu ν := by
  refine signed_congr fun ν' hν => ?_
  rw [next_nonces, update_of_ne (by intro e; cases e; omega)]

theorem good_step (k : Kern) {x : Ask} {s : St} (hs : Good s) : ∀ r ∈ (kHost H J N pk t k x s).support, Good r.2 := by
  intro r hr
  obtain ⟨st, ks⟩ := s
  obtain ⟨h1, h2, h3⟩ := hs
  cases x with
  | nonce msg ν X =>
    simp only [kHost] at hr
    split_ifs at hr with hc
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      have hkn : (muOf H pk msg, ν) ∉ ks := fun m => by
        have := (h2 _).2 m; rw [hc.2] at this; exact Bool.false_ne_true this
      refine ⟨List.nodup_append_comm.2 (by rw [List.singleton_append]; exact List.nodup_cons.2 ⟨hkn, h1⟩),
        fun k' => ?_, fun k' r' hr' => ?_⟩
      · by_cases h : k' = (muOf H pk msg, ν)
        · subst h; simp [made, update_self]
        · simp only [made, update_of_ne h, List.mem_append, List.mem_singleton, h, or_false]; exact h2 k'
      · by_cases h : k' = (muOf H pk msg, ν)
        · subst h
          simp only [made, update_self, Option.some.injEq] at hr'
          subst hr'
          refine ⟨fun p hp => by simp at hp, fun hl => absurd rfl hl, fun _ => rfl⟩
        · simp only [made, update_of_ne h] at hr'
          obtain ⟨a, b, c⟩ := h3 k' r' hr'
          refine ⟨a, fun hl => resolved_mono (fun k r e hf => ⟨r, ?_, hf⟩) (b hl), c⟩
          simp only [made]
          rw [update_of_ne]; exact e
          rintro rfl; rw [hc.2] at e; cases e
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨h1, h2, h3⟩
  | attempt msg ν P =>
    simp only [kHost] at hr
    rcases hn : st.nonces (muOf H pk msg, ν) with _ | r0
    · rw [hn] at hr; rw [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨h1, h2, h3⟩
    · rw [hn] at hr
      dsimp only at hr
      by_cases hc : st.settled < N ∧ r0.count < 1024 ∧ st.ResolvedBelow (muOf H pk msg) ν
      · rw [if_pos hc] at hr
        obtain ⟨res, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        refine ⟨h1, fun k' => ?_, fun k' r' hr' => ?_⟩
        · dsimp only
          rw [next_nonces]
          by_cases h : k' = (muOf H pk msg, ν)
          · subst h; rw [update_self, ← h2, hn]; rfl
          · rw [update_of_ne h]; exact h2 k'
        · dsimp only at hr' ⊢
          rw [next_nonces] at hr'
          have hres := fun {mu' ν'} (hh : st.ResolvedBelow mu' ν') =>
            resolved_next H t hn hc.2.1 (msg :: st.approved) (r0.found.isSome ∨ st.SignedBelow (muOf H pk msg) ν) res hh
          by_cases h : k' = (muOf H pk msg, ν)
          · subst h
            rw [update_self, Option.some.injEq] at hr'
            subst hr'
            refine ⟨fun p hp => ?_, fun _ => hres hc.2.2, fun hl => by simp at hl⟩
            simp only [Option.some.injEq] at hp; subst hp
            show st.settled < st.settled + 1; omega
          · rw [update_of_ne h] at hr'
            obtain ⟨a, b, c⟩ := h3 k' r' hr'
            refine ⟨fun p hp => ?_, fun hl => hres (b hl), c⟩
            have : p < st.settled := a p hp
            show p < st.settled + 1; omega
      · rw [if_neg hc, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨h1, h2, h3⟩
end Steps

/-! ## Redraws -/

theorem drawGiven_update (J : Party) (X : Party → NoncePiece) (y : NoncePiece) (g : Vec 5 (ZMod 8)) :
    drawGiven J (update X J y) g = drawGiven J X g := by
  simp only [drawGiven_given, update_idem]

theorem gOf_drawGiven {J : Party} {X : Party → NoncePiece} {x : NoncePiece} (hx : x ∈ (drawGiven J X (gOf X)).support) :
    gOf (update X J x) = gOf X := by
  have hz : (unif NoncePiece).toOuterMeasure {y | gOf (update X J y) = gOf X} ≠ 0 :=
    event_ne_zero_iff.2 ⟨X J, by simp, by simp⟩
  rw [drawGiven_given] at hx
  exact given_passes hz hx

/-- A fresh draw given the rounding, after a fresh draw, is a fresh draw. -/
theorem drawGiven_again {J : Party} {X : Party → NoncePiece} {x : NoncePiece} (hx : x ∈ (drawGiven J X (gOf X)).support) :
    drawGiven J (update X J x) (gOf (update X J x)) = drawGiven J X (gOf X) := by
  rw [drawGiven_update, gOf_drawGiven hx]

/-- A draw, with a fresh draw given its value under `f`, has the law of the draw alone. -/
theorem bayes_given {β γ : Type} (p : PMF β) (f : β → γ) (φ : γ → β → ℝ≥0∞) :
    mean p (fun x => mean (given p fun y => f y = f x) fun y => φ (f x) y) = mean p fun x => φ (f x) x := by
  have h1 : mean p (fun x => mean (given p fun y => f y = f x) fun y => φ (f x) y) =
      mean p (fun x => mean (given p fun y => f y = f x) fun y => φ (f y) y) := mean_congr _ fun x hx => by
    refine mean_congr _ fun y hy => ?_
    have hz : p.toOuterMeasure {y | f y = f x} ≠ 0 := event_ne_zero_iff.2 ⟨x, rfl, hx⟩
    rw [given_passes hz hy]
  have key := Nunatak.bind_given_fiber p f
  rw [h1]
  have h2 : mean p (fun x => mean (given p fun y => f y = f x) fun y => φ (f y) y) =
      mean ((p.map f).bind fun v => given p fun y => f y = v) fun y => φ (f y) y := by
    rw [mean_bind, mean_map]
  rw [h2, key]

section Redraw
variable (J : Party) (Op : Prop → Option ℕ → Option Bool → Prop)

/-- Whether the nonce at `k` with record `r` has its lacking piece drawn afresh: `Op` read at whether a lower nonce of its
message signed, at its newest attempt and at its first passing attempt. -/
def OpAt (st : State) (k : Key) (r : NonceRec) : Prop := Op (st.SignedBelow k.1 k.2) r.last r.found

/-- The pieces of the nonce at `k` after a redraw: the lacking piece is drawn afresh given the rounding if `OpAt` holds. -/
def pieceAt (k : Key) (s : St) : PMF (Party → NoncePiece) :=
  match s.1.nonces k with
  | some r => if OpAt Op s.1 k r then (drawGiven J r.X (gOf r.X)).map (update r.X J) else PMF.pure r.X
  | none => PMF.pure fun _ => 0

/-- The redraw of the nonce at `k`. -/
def redrawAt (k : Key) (s : St) : PMF St := (pieceAt J Op k s).map fun X => setX k X s

/-- The redraws of the nonces at the places of a list, one after another. -/
def redrawKeys : List Key → St → PMF St
  | [], s => PMF.pure s
  | k :: l, s => (redrawAt J Op k s).bind (redrawKeys l)

/-- The redraw of every nonce that the host has listed. -/
def redrawAll (s : St) : PMF St := redrawKeys J Op s.2 s

theorem pieceAt_some {k : Key} {s : St} {r : NonceRec} (hr : s.1.nonces k = some r) :
    pieceAt J Op k s = if OpAt Op s.1 k r then (drawGiven J r.X (gOf r.X)).map (update r.X J) else PMF.pure r.X := by
  simp only [pieceAt, hr]

theorem mean_redrawAt (k : Key) (s : St) (f : St → ℝ≥0∞) :
    mean (redrawAt J Op k s) f = mean (pieceAt J Op k s) fun X => f (setX k X s) := mean_map _ _ _

theorem pieceAt_skel {k : Key} {s s' : St} (h : SameSkel s'.1 s.1) (e : s'.1.nonces k = s.1.nonces k) :
    pieceAt J Op k s' = pieceAt J Op k s := by
  unfold pieceAt
  rw [e]
  rcases s.1.nonces k with _ | r
  · rfl
  · dsimp only
    have e' : OpAt Op s'.1 k r = OpAt Op s.1 k r := by unfold OpAt; rw [propext (signed_skel h _ _)]
    rw [e']

theorem pieceAt_setX {k k' : Key} (hne : k' ≠ k) (X : Party → NoncePiece) (s : St) :
    pieceAt J Op k' (setX k X s) = pieceAt J Op k' s := pieceAt_skel J Op (skel_setX k X s) (setX_ne hne X s)

theorem redrawAt_comm {k k' : Key} (hne : k ≠ k') (s : St) (f : St → ℝ≥0∞) :
    mean (redrawAt J Op k s) (fun s1 => mean (redrawAt J Op k' s1) f) =
      mean (redrawAt J Op k' s) fun s1 => mean (redrawAt J Op k s1) f := by
  simp only [mean_redrawAt, pieceAt_setX J Op hne, pieceAt_setX J Op (Ne.symm hne)]
  rw [mean_comm]
  exact congrArg _ (funext fun X' => congrArg _ (funext fun X => by rw [setX_comm hne]))

theorem mean_redrawKeys_cons (k : Key) (l : List Key) (s : St) (f : St → ℝ≥0∞) :
    mean (redrawKeys J Op (k :: l) s) f = mean (redrawAt J Op k s) fun s1 => mean (redrawKeys J Op l s1) f := by
  simp only [redrawKeys, mean_bind]

/-- The redraw of a listed place may come first. -/
theorem redrawKeys_split {k : Key} {l : List Key} (hk : k ∈ l) (s : St) (f : St → ℝ≥0∞) :
    mean (redrawKeys J Op l s) f = mean (redrawAt J Op k s) fun s1 => mean (redrawKeys J Op (l.erase k) s1) f := by
  induction l generalizing s with
  | nil => simp at hk
  | cons a l ih =>
    by_cases ha : a = k
    · subst ha
      rw [List.erase_cons_head, mean_redrawKeys_cons]
    · have hk' : k ∈ l := by simpa [Ne.symm ha] using hk
      rw [List.erase_cons_tail (by simpa using ha), mean_redrawKeys_cons]
      simp only [ih hk', mean_redrawKeys_cons]
      exact redrawAt_comm J Op ha s _

theorem redrawKeys_support {l : List Key} {s t : St} (h : t ∈ (redrawKeys J Op l s).support) :
    SameSkel t.1 s.1 ∧ t.2 = s.2 ∧ t.1.settled = s.1.settled ∧ t.1.approved = s.1.approved ∧ t.1.given = s.1.given ∧
      t.1.stopped = s.1.stopped ∧ (Good s → Good t) := by
  induction l generalizing s with
  | nil =>
    simp only [redrawKeys, PMF.support_pure, Set.mem_singleton_iff] at h; subst h
    exact ⟨fun k => rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  | cons k l ih =>
    simp only [redrawKeys, PMF.mem_support_bind_iff] at h
    obtain ⟨s1, hs1, ht⟩ := h
    obtain ⟨X, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs1
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ih ht
    exact ⟨fun k' => (a1 k').trans (skel_setX k X s k'), a2, a3, a4, a5, a6, fun hs => a7 (good_setX hs k X)⟩

/-- **A step that the redraws of a list pass.** If the step commutes with a change of the pieces at each listed place, and
leaves the redraw at each listed place as it was, then redraws of the list before the step are redraws after it. -/
theorem redrawKeys_pass {β : Type} (g : St → PMF (β × St)) (C : St → Prop) (l : List Key)
    (hC : ∀ s, C s → ∀ k ∈ l, ∀ X ∈ (pieceAt J Op k s).support, C (setX k X s))
    (hg : ∀ s, C s → ∀ k ∈ l, ∀ X ∈ (pieceAt J Op k s).support, ∀ φ : β × St → ℝ≥0∞,
      mean (g (setX k X s)) φ = mean (g s) fun r => φ (r.1, setX k X r.2))
    (hp : ∀ s, C s → ∀ k ∈ l, ∀ r ∈ (g s).support, pieceAt J Op k r.2 = pieceAt J Op k s)
    (s : St) (hs : C s) (φ : β × St → ℝ≥0∞) :
    mean ((redrawKeys J Op l s).bind g) φ = mean (g s) fun r => mean (redrawKeys J Op l r.2) fun t => φ (r.1, t) := by
  induction l generalizing s with
  | nil => simp only [redrawKeys, PMF.pure_bind, mean_pure]
  | cons k l ih =>
    have ih' := ih (fun s hs k hk => hC s hs k (List.mem_cons_of_mem _ hk))
      (fun s hs k hk => hg s hs k (List.mem_cons_of_mem _ hk)) (fun s hs k hk => hp s hs k (List.mem_cons_of_mem _ hk))
    rw [mean_bind]
    simp only [mean_redrawKeys_cons, mean_redrawAt]
    calc _ = mean (pieceAt J Op k s) (fun X => mean ((redrawKeys J Op l (setX k X s)).bind g) φ) := by
            simp only [mean_bind]
      _ = mean (pieceAt J Op k s) (fun X => mean (g s) fun r =>
            mean (redrawKeys J Op l (setX k X r.2)) fun t => φ (r.1, t)) := mean_congr _ fun X hX => by
            rw [ih' _ (hC s hs k List.mem_cons_self X hX), hg s hs k List.mem_cons_self X hX]
      _ = mean (g s) (fun r => mean (pieceAt J Op k s) fun X =>
            mean (redrawKeys J Op l (setX k X r.2)) fun t => φ (r.1, t)) := mean_comm _ _ _
      _ = _ := mean_congr _ fun r hr => by rw [hp s hs k List.mem_cons_self r hr]
end Redraw

/-! ## Answers that the host reads alike, and steps of the host beside a change of pieces -/
section Host
variable (H : Bytes → Out) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq)

/-- Two answers that the host reads alike: the same nonce pieces, `w₁`, `ψ'` and stop; the same `ψ` if the attempt opens
it; and if the attempt is not late the same release, and the same signature where something is released. -/
def Same (mu : Bytes) (r : NonceRec) (late : Prop) (z z' : Res) : Prop :=
  z.1 = z'.1 ∧ z.2.1.1.1.1 = z'.2.1.1.1.1 ∧ z.2.1.1.1.2.1 = z'.2.1.1.1.2.1 ∧
    (r.found = none ∧ PassesLow t (cOf H mu z.2.1.1.1.1) z.2.1.1.1.1 z.2.1.1.1.2.1 → z.2.1.1.1.2.2 = z'.2.1.1.1.2.2) ∧
    z.2.2 = z'.2.2 ∧ (¬ late → z.2.1.1.2 = z'.2.1.1.2 ∧ (z.2.1.1.2 ≠ none → z.2.1.2 = z'.2.1.2))

theorem opened_same (mu : Bytes) (r : NonceRec) (late : Prop) {z z' : Res} (h : Same H t mu r late z z') :
    (if r.found = none ∧ PassesLow t (cOf H mu z.2.1.1.1.1) z.2.1.1.1.1 z.2.1.1.1.2.1 then some z.2.1.1.1.2.2 else none) =
      if r.found = none ∧ PassesLow t (cOf H mu z'.2.1.1.1.1) z'.2.1.1.1.1 z'.2.1.1.1.2.1 then some z'.2.1.1.1.2.2 else none := by
  obtain ⟨-, h2, h3, h4, -, -⟩ := h
  by_cases hc : r.found = none ∧ PassesLow t (cOf H mu z.2.1.1.1.1) z.2.1.1.1.1 z.2.1.1.1.2.1
  · rw [if_pos hc, if_pos (by rw [← h2, ← h3]; exact hc), h4 hc]
  · rw [if_neg hc, if_neg (by rw [← h2, ← h3]; exact hc)]

theorem foundAfter_same (mu : Bytes) (r : NonceRec) (late : Prop) {z z' : Res} (h : Same H t mu r late z z') :
    foundAfter H t mu r z.2.1.1.1 = foundAfter H t mu r z'.2.1.1.1 := by
  obtain ⟨-, h2, h3, h4, -, -⟩ := h
  unfold foundAfter
  by_cases hc : r.found = none ∧ PassesLow t (cOf H mu z.2.1.1.1.1) z.2.1.1.1.1 z.2.1.1.1.2.1
  · rw [if_pos hc, if_pos (by rw [← h2, ← h3]; exact hc), h4 hc]
  · rw [if_neg hc, if_neg (by rw [← h2, ← h3]; exact hc)]

theorem shown_same (mu : Bytes) (r : NonceRec) (late : Prop) [Decidable late] {z z' : Res} (h : Same H t mu r late z z') :
    shownOf H t mu r late z = shownOf H t mu r late z' := by
  have e := opened_same H t mu r late h
  obtain ⟨-, h2, h3, -, -, h6⟩ := h
  unfold shownOf
  rw [e, h2, h3]
  by_cases hl : late
  · simp only [hl, if_true]
  · simp only [hl, if_false, (h6 hl).1]

theorem next_eq (st : State) (mu : Bytes) (ν : ℕ) (r : NonceRec) (late : Prop) [Decidable late] (z : Res) :
    next H t st mu ν r late z = { st with
      nonces := update st.nonces (mu, ν) (some ⟨z.1, r.count + 1, some st.settled, foundAfter H t mu r z.2.1.1.1⟩)
      settled := st.settled + 1
      given := (if late ∨ z.2.1.1.2 = none then [] else z.2.1.2.toList.map (mu, ·)) ++ st.given
      stopped := st.stopped || z.2.2 } := rfl

theorem next_same (st : State) (mu : Bytes) (ν : ℕ) (r : NonceRec) (late : Prop) [Decidable late] {z z' : Res}
    (h : Same H t mu r late z z') : next H t st mu ν r late z = next H t st mu ν r late z' := by
  have hf := foundAfter_same H t mu r late h
  obtain ⟨h1, -, -, -, h5, h6⟩ := h
  have hg : (if late ∨ z.2.1.1.2 = none then [] else z.2.1.2.toList.map (mu, ·)) =
      (if late ∨ z'.2.1.1.2 = none then [] else z'.2.1.2.toList.map (mu, ·)) := by
    by_cases hl : late
    · simp only [hl, true_or, if_true]
    · obtain ⟨e1, e2⟩ := h6 hl
      by_cases hn : z.2.1.1.2 = none
      · rw [if_pos (Or.inr hn), if_pos (Or.inr (e1 ▸ hn))]
      · rw [if_neg (by simp [hl, hn]), if_neg (by rw [← e1]; simp [hl, hn]), e2 hn]
  rw [next_eq, next_eq, h1, hf, hg, h5]

/-- The pieces of the attempted nonce, put back after the attempt, are the answer's pieces. -/
theorem setX_next (st : State) (ks : List Key) (mu : Bytes) (ν : ℕ) (r : NonceRec) (late : Prop) [Decidable late] (z : Res)
    (X : Party → NoncePiece) : setX (mu, ν) X (next H t st mu ν r late z, ks) = (next H t st mu ν r late (X, z.2), ks) := by
  rw [setX_some (by rw [next_nonces, update_self])]
  simp only [next_eq, update_idem]

/-- An attempt on a nonce read after a change of the pieces at another place. -/
theorem next_setX {k : Key} {mu : Bytes} {ν : ℕ} (hk : k ≠ (mu, ν)) (X : Party → NoncePiece) (s : St) (a : List Bytes)
    (r : NonceRec) (late : Prop) [Decidable late] (z : Res) :
    (next H t { (setX k X s).1 with approved := a } mu ν r late z, s.2) =
      setX k X (next H t { s.1 with approved := a } mu ν r late z, s.2) := by
  simp only [setX, next_eq, update_of_ne hk]
  rw [update_comm hk]

theorem host_setX_nonce (k' : Kern) (msg : Bytes) (ν : ℕ) (X0 : Party → NoncePiece) {k : Key} {s : St} {r0 : NonceRec}
    (hr0 : s.1.nonces k = some r0) (X : Party → NoncePiece) (φ : Option (Vec 5 (ZMod 8)) × St → ℝ≥0∞) :
    mean (kHost H J N pk t k' (.nonce msg ν X0) (setX k X s)) φ =
      mean (kHost H J N pk t k' (.nonce msg ν X0) s) fun r => φ (r.1, setX k X r.2) := by
  obtain ⟨st, ks⟩ := s
  simp only at hr0
  have e0 : ∀ k'', ((setX k X (st, ks)).1.nonces k'' = none ↔ st.nonces k'' = none) := fun k'' => by
    by_cases h : k'' = k
    · subst h; rw [setX_self]; simp [hr0]
    · rw [setX_ne h]
  simp only [kHost]
  by_cases hc : ν < 1024 ∧ st.nonces (muOf H pk msg, ν) = none
  · have hc' : ν < 1024 ∧ (setX k X (st, ks)).1.nonces (muOf H pk msg, ν) = none := ⟨hc.1, (e0 _).2 hc.2⟩
    have hne : k ≠ (muOf H pk msg, ν) := by rintro rfl; rw [hr0] at hc; exact Option.some_ne_none _ hc.2
    rw [if_pos hc', if_pos hc, mean_map, mean_map]
    refine congrArg _ (funext fun x => ?_)
    congr 2
    simp only [setX, made, update_of_ne hne]
    rw [update_comm hne]
  · have hc' : ¬ (ν < 1024 ∧ (setX k X (st, ks)).1.nonces (muOf H pk msg, ν) = none) := by rwa [e0]
    rw [if_neg hc', if_neg hc, mean_pure, mean_pure]
    rfl

theorem host_setX_attempt (k' : Kern) (msg : Bytes) (ν : ℕ) (P : Party → AttemptPiece) {k : Key}
    (hk : k ≠ (muOf H pk msg, ν)) (X : Party → NoncePiece) (s : St) (φ : Option Shown × St → ℝ≥0∞) :
    mean (kHost H J N pk t k' (.attempt msg ν P) (setX k X s)) φ =
      mean (kHost H J N pk t k' (.attempt msg ν P) s) fun r => φ (r.1, setX k X r.2) := by
  obtain ⟨st, ks⟩ := s
  have sk := skel_setX k X (st, ks)
  simp only [kHost]
  rw [setX_ne (Ne.symm hk)]
  rcases hn : st.nonces (muOf H pk msg, ν) with _ | r0
  · simp only [mean_pure]; rfl
  · dsimp only
    have eR : (setX k X (st, ks)).1.ResolvedBelow (muOf H pk msg) ν = st.ResolvedBelow (muOf H pk msg) ν :=
      propext (resolved_skel sk _ _)
    have eS : (setX k X (st, ks)).1.SignedBelow (muOf H pk msg) ν = st.SignedBelow (muOf H pk msg) ν :=
      propext (signed_skel sk _ _)
    have eT : (setX k X (st, ks)).1.settled = st.settled := rfl
    rw [eR, eS, eT]
    by_cases hc : st.settled < N ∧ r0.count < 1024 ∧ st.ResolvedBelow (muOf H pk msg) ν
    · rw [if_pos hc, if_pos hc, mean_map, mean_map]
      refine congrArg _ (funext fun z => ?_)
      exact congrArg (fun u => φ (_, u)) (next_setX H t hk X (st, ks) _ r0 _ z)
    · rw [if_neg hc, if_neg hc, mean_pure, mean_pure]
      rfl

theorem host_setX_idle (k' : Kern) (msg : Bytes) (ν : ℕ) (P : Party → AttemptPiece) (k : Key) (X : Party → NoncePiece)
    (s : St) (hi : ∀ r0, s.1.nonces (muOf H pk msg, ν) = some r0 →
      ¬ (s.1.settled < N ∧ r0.count < 1024 ∧ s.1.ResolvedBelow (muOf H pk msg) ν)) (φ : Option Shown × St → ℝ≥0∞) :
    mean (kHost H J N pk t k' (.attempt msg ν P) (setX k X s)) φ =
      mean (kHost H J N pk t k' (.attempt msg ν P) s) fun r => φ (r.1, setX k X r.2) := by
  by_cases hk : k = (muOf H pk msg, ν)
  swap
  · exact host_setX_attempt H J N pk t k' msg ν P hk X s φ
  subst hk
  obtain ⟨st, ks⟩ := s
  simp only [kHost]
  rw [setX_self]
  rcases hn : st.nonces (muOf H pk msg, ν) with _ | r0
  · simp only [Option.map_none, mean_pure]; rfl
  · have hc := hi r0 hn
    simp only at hc
    have eT : (setX (muOf H pk msg, ν) X (st, ks)).1.settled = st.settled := rfl
    have sk := skel_setX (muOf H pk msg, ν) X (st, ks)
    have eR : (setX (muOf H pk msg, ν) X (st, ks)).1.ResolvedBelow (muOf H pk msg) ν = st.ResolvedBelow (muOf H pk msg) ν :=
      propext (resolved_skel sk _ _)
    simp only [Option.map_some]
    rw [eR, eT, if_neg hc, mean_pure, if_neg hc, mean_pure]
    rfl
end Host

/-! ## Deferred pieces over a whole run -/
section Defer
variable (H : Bytes → Out) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq) (Op : Prop → Option ℕ → Option Bool → Prop)

/-- The pieces of a nonce after a redraw, where a lower nonce of its message has signed if `sb`. -/
def piecesOf (sb : Prop) (last : Option ℕ) (found : Option Bool) (X : Party → NoncePiece) : PMF (Party → NoncePiece) :=
  if Op sb last found then (drawGiven J X (gOf X)).map (update X J) else PMF.pure X

theorem pieceAt_eq {k : Key} {s : St} {r : NonceRec} (hr : s.1.nonces k = some r) :
    pieceAt J Op k s = piecesOf J Op (s.1.SignedBelow k.1 k.2) r.last r.found r.X := by
  rw [pieceAt_some J Op hr]; rfl

theorem piecesOf_congr {sb sb' : Prop} {last : Option ℕ} {found : Option Bool} (h : Op sb last found ↔ Op sb' last found)
    (X : Party → NoncePiece) : piecesOf J Op sb last found X = piecesOf J Op sb' last found X := by
  unfold piecesOf; rw [propext h]

/-- **The hypothesis on one attempt.** For an attempt of index `j` on a nonce with record `r`, where a lower nonce of its
message has signed if `sb`: a redraw of the nonce followed by the first kernel has the law of the second kernel followed by a
redraw of the nonce with its new record, for every value that the host reads alike. -/
def DeferCore (k1 k2 : Kern) : Prop :=
  ∀ (j : ℕ) (sb : Prop) (r : NonceRec) (P : Party → AttemptPiece) (msg mu : Bytes), j < N → (∀ p, r.last = some p → p < j) →
    (r.last = none → r.found = none) → ∀ Ψ : Res → ℝ≥0∞, (∀ z z', Same H t mu r (r.found.isSome ∨ sb) z z' → Ψ z = Ψ z') →
    mean (piecesOf J Op sb r.last r.found r.X) (fun X => mean (k1 j (r.found.isSome ∨ sb) { r with X := X } P msg mu) Ψ) =
      mean (k2 j (r.found.isSome ∨ sb) r P msg mu) fun z =>
        mean (piecesOf J Op sb (some j) (foundAfter H t mu r z.2.1.1.1) z.1) fun X => Ψ (X, z.2)

theorem SameSkel.trans {a b c : State} (h1 : SameSkel a b) (h2 : SameSkel b c) : SameSkel a c := fun k => (h1 k).trans (h2 k)

theorem pieceAt_of {k : Key} {s s' : St} (he : s'.1.nonces k = s.1.nonces k)
    (hop : ∀ r, s.1.nonces k = some r → (Op (s'.1.SignedBelow k.1 k.2) r.last r.found ↔ Op (s.1.SignedBelow k.1 k.2) r.last r.found)) :
    pieceAt J Op k s' = pieceAt J Op k s := by
  rcases hr : s.1.nonces k with _ | r
  · unfold pieceAt; rw [he, hr]
  · rw [pieceAt_eq J Op hr, pieceAt_eq J Op (he.trans hr), piecesOf_congr J Op (hop r hr)]

/-- An attempt or a new nonce leaves the redraw of the nonce at another place as it was. -/
theorem pieceAt_step (hOp : ∀ sb sb' f, Op sb none f ↔ Op sb' none f) (k' : Kern) (x : Ask) {s : St} (hs : Good s) {k : Key}
    {r0 : NonceRec} (hk : s.1.nonces k = some r0) (hx : ∀ msg ν P, x = .attempt msg ν P → k ≠ (muOf H pk msg, ν)) :
    ∀ r ∈ (kHost H J N pk t k' x s).support, pieceAt J Op k r.2 = pieceAt J Op k s := by
  intro r hr
  have hop : ∀ {s' : St}, s'.1.nonces k = s.1.nonces k → (r0.last ≠ none → (s'.1.SignedBelow k.1 k.2 ↔ s.1.SignedBelow k.1 k.2)) →
      pieceAt J Op k s' = pieceAt J Op k s := fun he hsb => pieceAt_of J Op he fun r e => by
    rw [hk] at e; cases e
    by_cases hl : r0.last = none
    · rw [hl]; exact hOp _ _ _
    · rw [propext (hsb hl)]
  obtain ⟨st, ks⟩ := s
  simp only at hk
  cases x with
  | nonce msg ν X =>
    simp only [kHost] at hr
    split_ifs at hr with hc
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      have hne : k ≠ (muOf H pk msg, ν) := by rintro rfl; rw [hk] at hc; exact Option.some_ne_none _ hc.2
      refine hop (by simp only [made]; rw [update_of_ne hne]) fun _ => signed_congr fun ν' hν => ?_
      simp only [made]
      by_cases h : (k.1, ν') = (muOf H pk msg, ν)
      · rw [h, update_self, hc.2]
        simp
      · rw [update_of_ne h]
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
  | attempt msg ν P =>
    have hne := hx msg ν P rfl
    simp only [kHost] at hr
    rcases hn : st.nonces (muOf H pk msg, ν) with _ | r1
    · rw [hn] at hr; rw [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
    · rw [hn] at hr
      dsimp only at hr
      by_cases hc : st.settled < N ∧ r1.count < 1024 ∧ st.ResolvedBelow (muOf H pk msg) ν
      · rw [if_pos hc] at hr
        obtain ⟨res, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact hop (by dsimp only; rw [next_nonces, update_of_ne hne])
          (fun hl => signed_next H t hs hn hc.2.1 _ _ res hk hl)
      · rw [if_neg hc, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl

/-- The state with its approved messages replaced. -/
def withA (a : List Bytes) (s : St) : St := ({ s.1 with approved := a }, s.2)

theorem redrawKeys_withA (l : List Key) (a : List Bytes) (s : St) (f : St → ℝ≥0∞) :
    mean (redrawKeys J Op l (withA a s)) f = mean (redrawKeys J Op l s) fun u => f (withA a u) := by
  induction l generalizing s with
  | nil => simp only [redrawKeys, mean_pure]
  | cons k l ih =>
    simp only [mean_redrawKeys_cons, mean_redrawAt]
    have e1 : pieceAt J Op k (withA a s) = pieceAt J Op k s := rfl
    rw [e1]
    refine congrArg _ (funext fun X => ?_)
    have e2 : setX k X (withA a s) = withA a (setX k X s) := rfl
    rw [e2, ih]

theorem host_nonce_idle (k' : Kern) {msg : Bytes} {ν : ℕ} {X0 : Party → NoncePiece} {u : St}
    (hc : ¬ (ν < 1024 ∧ u.1.nonces (muOf H pk msg, ν) = none)) :
    kHost H J N pk t k' (.nonce msg ν X0) u = PMF.pure (none, withA (msg :: u.1.approved) u) := by
  obtain ⟨st, ks⟩ := u
  simp only [kHost]
  rw [if_neg hc]; rfl

theorem host_attempt_idle (k' : Kern) {msg : Bytes} {ν : ℕ} {P : Party → AttemptPiece} {u : St}
    (hi : ∀ r0, u.1.nonces (muOf H pk msg, ν) = some r0 →
      ¬ (u.1.settled < N ∧ r0.count < 1024 ∧ u.1.ResolvedBelow (muOf H pk msg) ν)) :
    kHost H J N pk t k' (.attempt msg ν P) u = PMF.pure (none, withA (msg :: u.1.approved) u) := by
  obtain ⟨st, ks⟩ := u
  simp only [kHost]
  rcases hn : st.nonces (muOf H pk msg, ν) with _ | r0
  · rfl
  · dsimp only
    rw [if_neg (hi r0 hn)]; rfl

theorem host_create (k' : Kern) {msg : Bytes} {ν : ℕ} {X0 : Party → NoncePiece} {s : St}
    (hc : ν < 1024 ∧ s.1.nonces (muOf H pk msg, ν) = none) :
    kHost H J N pk t k' (.nonce msg ν X0) s = (unif NoncePiece).map fun x => (some (gOf (update X0 J x)),
      (made { s.1 with approved := msg :: s.1.approved } (muOf H pk msg, ν) (update X0 J x), s.2 ++ [(muOf H pk msg, ν)])) := by
  obtain ⟨st, ks⟩ := s
  simp only [kHost]
  rw [if_pos hc]

/-- A step of the host that only records the message, after redraws. -/
theorem defer_idle (l : List Key) (s : St) {β : Type} (y : β) (a : List Bytes) (φ : β × St → ℝ≥0∞) :
    mean ((redrawKeys J Op l s).bind fun u => PMF.pure (y, withA a u)) φ =
      mean (PMF.pure (y, withA a s)) fun r => mean (redrawKeys J Op l r.2) fun u => φ (r.1, u) := by
  rw [mean_bind, mean_pure, redrawKeys_withA]
  simp only [mean_pure]

/-- The class of states that the redraws of a step reach. -/
def Near (s u : St) : Prop := Good u ∧ u.2 = s.2 ∧ SameSkel u.1 s.1 ∧ u.1.settled = s.1.settled ∧ u.1.approved = s.1.approved

theorem near_setX {s u : St} (h : Near s u) (k : Key) (X : Party → NoncePiece) : Near s (setX k X u) :=
  ⟨good_setX h.1 k X, h.2.1, (skel_setX k X u).trans h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem near_redraw {s u : St} (hs : Good s) {l : List Key} (h : u ∈ (redrawKeys J Op l s).support) : Near s u := by
  obtain ⟨a1, a2, a3, a4, -, -, a7⟩ := redrawKeys_support J Op h
  exact ⟨a7 hs, a2, a1, a3, a4⟩

theorem near_self {s : St} (hs : Good s) : Near s s := ⟨hs, rfl, fun _ => rfl, rfl, rfl⟩

theorem host_reach (k' : Kern) {msg : Bytes} {ν : ℕ} {P : Party → AttemptPiece} {s : St} {r0 : NonceRec}
    (hn : s.1.nonces (muOf H pk msg, ν) = some r0)
    (hc : s.1.settled < N ∧ r0.count < 1024 ∧ s.1.ResolvedBelow (muOf H pk msg) ν) :
    kHost H J N pk t k' (.attempt msg ν P) s =
      (k' s.1.settled (r0.found.isSome ∨ s.1.SignedBelow (muOf H pk msg) ν) r0 P msg (muOf H pk msg)).map fun z =>
        (some (shownOf H t (muOf H pk msg) r0 (r0.found.isSome ∨ s.1.SignedBelow (muOf H pk msg) ν) z),
          (next H t { s.1 with approved := msg :: s.1.approved } (muOf H pk msg) ν r0
            (r0.found.isSome ∨ s.1.SignedBelow (muOf H pk msg) ν) z, s.2)) := by
  obtain ⟨st, ks⟩ := s
  simp only at hn hc
  simp only [kHost, hn]
  rw [if_pos hc]

theorem host_setX_self (k' : Kern) {msg : Bytes} {ν : ℕ} {P : Party → AttemptPiece} {s : St} {r0 : NonceRec}
    (hn : s.1.nonces (muOf H pk msg, ν) = some r0)
    (hc : s.1.settled < N ∧ r0.count < 1024 ∧ s.1.ResolvedBelow (muOf H pk msg) ν) (X : Party → NoncePiece)
    (ψ : Option Shown × St → ℝ≥0∞) :
    mean (kHost H J N pk t k' (.attempt msg ν P) (setX (muOf H pk msg, ν) X s)) ψ =
      mean (k' s.1.settled (r0.found.isSome ∨ s.1.SignedBelow (muOf H pk msg) ν) { r0 with X := X } P msg (muOf H pk msg))
        fun z => ψ (some (shownOf H t (muOf H pk msg) r0 (r0.found.isSome ∨ s.1.SignedBelow (muOf H pk msg) ν) z),
          (next H t { s.1 with approved := msg :: s.1.approved } (muOf H pk msg) ν r0
            (r0.found.isSome ∨ s.1.SignedBelow (muOf H pk msg) ν) z, s.2)) := by
  have sk := skel_setX (muOf H pk msg, ν) X s
  have hn' : (setX (muOf H pk msg, ν) X s).1.nonces (muOf H pk msg, ν) = some { r0 with X := X } := by
    rw [setX_self, hn]; rfl
  have hc' : (setX (muOf H pk msg, ν) X s).1.settled < N ∧ ({ r0 with X := X } : NonceRec).count < 1024 ∧
      (setX (muOf H pk msg, ν) X s).1.ResolvedBelow (muOf H pk msg) ν :=
    ⟨hc.1, hc.2.1, (resolved_skel sk _ _).2 hc.2.2⟩
  rw [host_reach H J N pk t k' hn' hc', mean_map]
  have eS : (setX (muOf H pk msg, ν) X s).1.SignedBelow (muOf H pk msg) ν = s.1.SignedBelow (muOf H pk msg) ν :=
    propext (signed_skel sk _ _)
  simp only [eS]
  refine congrArg _ (funext fun z => ?_)
  congr 3
  simp only [next_eq, setX, update_idem]
  rfl

/-- **A new nonce.** Its lacking piece is uniform; with a fresh draw given its rounding it has the same law. -/
theorem defer_create (hOp : ∀ sb sb' f, Op sb none f ↔ Op sb' none f) (hNew : ∀ sb, Op sb none none) (k1 k2 : Kern)
    {msg : Bytes} {ν : ℕ} {X0 : Party → NoncePiece} {s : St} (hs : Good s)
    (hc : ν < 1024 ∧ s.1.nonces (muOf H pk msg, ν) = none) (φ : Option (Vec 5 (ZMod 8)) × St → ℝ≥0∞) :
    mean ((redrawAll J Op s).bind (kHost H J N pk t k1 (.nonce msg ν X0))) φ =
      mean (kHost H J N pk t k2 (.nonce msg ν X0) s) fun r => mean (redrawAll J Op r.2) fun u => φ (r.1, u) := by
  have hkn : (muOf H pk msg, ν) ∉ s.2 := fun m => by
    have := (hs.2.1 _).2 m; rw [hc.2] at this; exact Bool.false_ne_true this
  unfold redrawAll
  have hpass := redrawKeys_pass J Op (kHost H J N pk t k1 (.nonce msg ν X0)) (Near s) s.2
    (fun u hu k _ X _ => near_setX hu k X)
    (fun u hu k hk X _ φ => by
      obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.1 ((hu.1.2.1 k).2 (hu.2.1 ▸ hk))
      exact host_setX_nonce H J N pk t k1 msg ν X0 hr0 X φ)
    (fun u hu k hk r hr => by
      obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.1 ((hu.1.2.1 k).2 (hu.2.1 ▸ hk))
      exact pieceAt_step H J N pk t Op hOp k1 _ hu.1 hr0 (fun _ _ _ h => by cases h) r hr)
    s (near_self hs) φ
  rw [hpass, host_create H J N pk t k1 hc, host_create H J N pk t k2 hc, mean_map, mean_map]
  have he : (s.2 ++ [(muOf H pk msg, ν)]).erase (muOf H pk msg, ν) = s.2 := by
    rw [List.erase_append_right _ hkn]; simp
  set st' : State := { s.1 with approved := msg :: s.1.approved }
  have key : ∀ x, mean (redrawKeys J Op (s.2 ++ [(muOf H pk msg, ν)])
      (made st' (muOf H pk msg, ν) (update X0 J x), s.2 ++ [(muOf H pk msg, ν)])) (fun u => φ (some (gOf (update X0 J x)), u)) =
      mean (given (unif NoncePiece) fun y => gOf (update X0 J y) = gOf (update X0 J x)) fun y =>
        mean (redrawKeys J Op s.2 (made st' (muOf H pk msg, ν) (update X0 J y), s.2 ++ [(muOf H pk msg, ν)]))
          fun u => φ (some (gOf (update X0 J x)), u) := fun x => by
    rw [redrawKeys_split J Op (List.mem_append_right _ (List.mem_singleton_self _)), he, mean_redrawAt,
      pieceAt_eq J Op (r := ⟨update X0 J x, 0, none, none⟩) (by simp [made, update_self])]
    unfold piecesOf
    rw [if_pos (hNew _), mean_map, drawGiven_update, drawGiven_given]
    refine mean_congr _ fun y _ => ?_
    congr 2
    simp only [setX, made, update_self, update_idem, Option.map_some]
  simp only [key]
  exact (bayes_given (unif NoncePiece) (fun y => gOf (update X0 J y)) fun g y =>
    mean (redrawKeys J Op s.2 (made st' (muOf H pk msg, ν) (update X0 J y), s.2 ++ [(muOf H pk msg, ν)]))
      fun u => φ (some g, u)).symm

/-- **An attempt.** The redraw of the attempted nonce moves across the attempt by the hypothesis on one attempt, and the
redraws of the other nonces pass it. -/
theorem defer_reach (hOp : ∀ sb sb' f, Op sb none f ↔ Op sb' none f) {k1 k2 : Kern} (hcore : DeferCore H J N t Op k1 k2)
    {msg : Bytes} {ν : ℕ} {P : Party → AttemptPiece} {s : St} (hs : Good s) {r0 : NonceRec}
    (hn : s.1.nonces (muOf H pk msg, ν) = some r0)
    (hc : s.1.settled < N ∧ r0.count < 1024 ∧ s.1.ResolvedBelow (muOf H pk msg) ν) (φ : Option Shown × St → ℝ≥0∞) :
    mean ((redrawAll J Op s).bind (kHost H J N pk t k1 (.attempt msg ν P))) φ =
      mean (kHost H J N pk t k2 (.attempt msg ν P) s) fun r => mean (redrawAll J Op r.2) fun u => φ (r.1, u) := by
  have hk0 : (muOf H pk msg, ν) ∈ s.2 := (hs.2.1 _).1 (by rw [hn]; rfl)
  unfold redrawAll
  set φ' : Option Shown × St → ℝ≥0∞ := fun r => mean (redrawKeys J Op (s.2.erase (muOf H pk msg, ν)) r.2) fun u => φ (r.1, u)
    with hφ'
  have hpass : ∀ s1, Near s s1 → mean (redrawKeys J Op (s.2.erase (muOf H pk msg, ν)) s1)
      (fun u => mean (kHost H J N pk t k1 (.attempt msg ν P) u) φ) = mean (kHost H J N pk t k1 (.attempt msg ν P) s1) φ' :=
    fun s1 h1 => by
    rw [← mean_bind]
    refine redrawKeys_pass J Op _ (Near s) _ (fun u hu k _ X _ => near_setX hu k X) (fun u hu k hk X _ φ => ?_)
      (fun u hu k hk r hr => ?_) s1 h1 φ
    · have hk' := (List.Nodup.mem_erase_iff hs.1).1 hk
      exact host_setX_attempt H J N pk t k1 msg ν P hk'.1 X u φ
    · have hk' := (List.Nodup.mem_erase_iff hs.1).1 hk
      obtain ⟨r1, hr1⟩ := Option.isSome_iff_exists.1 ((hu.1.2.1 k).2 (hu.2.1 ▸ hk'.2))
      exact pieceAt_step H J N pk t Op hOp k1 (.attempt msg ν P) hu.1 hr1
        (fun m' ν' P' h => by obtain ⟨rfl, rfl, -⟩ := Ask.attempt.inj h; exact hk'.1) r hr
  rw [mean_bind, redrawKeys_split J Op hk0, mean_redrawAt]
  simp only [hpass _ (near_setX (near_self hs) _ _)]
  simp only [host_setX_self H J N pk t k1 hn hc, host_reach H J N pk t k2 hn hc, mean_map]
  rw [pieceAt_eq J Op hn]
  have hR : ∀ z : Res, mean (redrawKeys J Op s.2 (next H t { s.1 with approved := msg :: s.1.approved } (muOf H pk msg) ν r0
      (r0.found.isSome ∨ s.1.SignedBelow (muOf H pk msg) ν) z, s.2))
        (fun u => φ (some (shownOf H t (muOf H pk msg) r0 (r0.found.isSome ∨ s.1.SignedBelow (muOf H pk msg) ν) z), u)) =
      mean (piecesOf J Op (s.1.SignedBelow (muOf H pk msg) ν) (some s.1.settled)
        (foundAfter H t (muOf H pk msg) r0 z.2.1.1.1) z.1) fun X =>
        φ' (some (shownOf H t (muOf H pk msg) r0 (r0.found.isSome ∨ s.1.SignedBelow (muOf H pk msg) ν) (X, z.2)),
          (next H t { s.1 with approved := msg :: s.1.approved } (muOf H pk msg) ν r0
            (r0.found.isSome ∨ s.1.SignedBelow (muOf H pk msg) ν) (X, z.2), s.2)) := fun z => by
    rw [redrawKeys_split J Op hk0, mean_redrawAt,
      pieceAt_eq J Op (r := ⟨z.1, r0.count + 1, some s.1.settled, foundAfter H t (muOf H pk msg) r0 z.2.1.1.1⟩)
        (by rw [next_nonces, update_self])]
    rw [piecesOf_congr J Op (by rw [propext (signed_next_self H t s.1 _ ν r0 _ _ z)])]
    refine mean_congr _ fun X _ => ?_
    rw [setX_next]
    rfl
  simp only [hR]
  exact hcore s.1.settled _ r0 P msg (muOf H pk msg) hc.1 (fun p hp => (hs.2.2 _ r0 hn).1 p hp) (hs.2.2 _ r0 hn).2.2 _
    fun z z' h => by rw [shown_same H t _ r0 _ h, next_same H t _ _ ν r0 _ h]

theorem near_nonces {s u : St} (h : Near s u) (k : Key) :
    (u.1.nonces k = none ↔ s.1.nonces k = none) ∧ ∀ r', u.1.nonces k = some r' → ∃ r, s.1.nonces k = some r ∧ r.count = r'.count := by
  refine ⟨⟨fun e => ?_, fun e => ?_⟩, fun r' e => ?_⟩
  · rcases e' : s.1.nonces k with _ | r
    · rfl
    · obtain ⟨r', e'', -⟩ := h.2.2.1.symm.get e'; rw [e] at e''; cases e''
  · rcases e' : u.1.nonces k with _ | r
    · rfl
    · obtain ⟨r', e'', -⟩ := h.2.2.1.get e'; rw [e] at e''; cases e''
  · obtain ⟨r, e'', e1, -⟩ := h.2.2.1.get e
    exact ⟨r, e'', e1⟩

/-- **One step.** A redraw followed by a step with the first kernel has the law of a step with the second followed by a
redraw. -/
theorem step_defer (hOp : ∀ sb sb' f, Op sb none f ↔ Op sb' none f) (hNew : ∀ sb, Op sb none none) {k1 k2 : Kern}
    (hcore : DeferCore H J N t Op k1 k2) (x : Ask) (s : St) (hs : Good s) :
    (redrawAll J Op s).bind (kHost H J N pk t k1 x) =
      (kHost H J N pk t k2 x s).bind fun r => (redrawAll J Op r.2).map fun u => (r.1, u) := by
  refine ext_mean fun φ => ?_
  rw [mean_bind (kHost H J N pk t k2 x s)]
  simp only [mean_map]
  cases x with
  | nonce msg ν X0 =>
    by_cases hc : ν < 1024 ∧ s.1.nonces (muOf H pk msg, ν) = none
    · exact defer_create H J N pk t Op hOp hNew k1 k2 hs hc φ
    · rw [host_nonce_idle H J N pk t k2 hc, mean_bind]
      have e : ∀ u ∈ (redrawAll J Op s).support, kHost H J N pk t k1 (.nonce msg ν X0) u =
          PMF.pure (none, withA (msg :: s.1.approved) u) := fun u hu => by
        have hu' := near_redraw J Op hs hu
        rw [host_nonce_idle H J N pk t k1 (by rwa [(near_nonces hu' _).1]), hu'.2.2.2.2]
      rw [mean_congr _ fun u hu => congrArg (mean · φ) (e u hu), ← mean_bind]
      unfold redrawAll
      rw [defer_idle J Op s.2 s _ _ φ, mean_pure, mean_pure]
      rfl
  | attempt msg ν P =>
    by_cases hr : ∃ r0, s.1.nonces (muOf H pk msg, ν) = some r0 ∧
        (s.1.settled < N ∧ r0.count < 1024 ∧ s.1.ResolvedBelow (muOf H pk msg) ν)
    · obtain ⟨r0, hn, hc⟩ := hr
      exact defer_reach H J N pk t Op hOp hcore hs hn hc φ
    · have hi : ∀ r0, s.1.nonces (muOf H pk msg, ν) = some r0 →
          ¬ (s.1.settled < N ∧ r0.count < 1024 ∧ s.1.ResolvedBelow (muOf H pk msg) ν) := fun r0 hn hc => hr ⟨r0, hn, hc⟩
      rw [host_attempt_idle H J N pk t k2 hi, mean_bind]
      have e : ∀ u ∈ (redrawAll J Op s).support, kHost H J N pk t k1 (.attempt msg ν P) u =
          PMF.pure (none, withA (msg :: s.1.approved) u) := fun u hu => by
        have hu' := near_redraw J Op hs hu
        rw [host_attempt_idle H J N pk t k1 (fun r' hn' hc' => ?_), hu'.2.2.2.2]
        obtain ⟨r0, hn0, e0⟩ := (near_nonces hu' _).2 r' hn'
        exact hi r0 hn0 ⟨hu'.2.2.2.1 ▸ hc'.1, e0 ▸ hc'.2.1, (resolved_skel hu'.2.2.1 _ _).1 hc'.2.2⟩
      rw [mean_congr _ fun u hu => congrArg (mean · φ) (e u hu), ← mean_bind]
      unfold redrawAll
      rw [defer_idle J Op s.2 s _ _ φ, mean_pure, mean_pure]
      rfl

/-- **Deferred pieces.** Two kernels that meet the hypothesis on one attempt give one value to a run, for a last value that
reads only the approved messages, the signatures given and whether the run has stopped. -/
theorem val_defer (hOp : ∀ sb sb' f, Op sb none f ↔ Op sb' none f) (hNew : ∀ sb, Op sb none none) {k1 k2 : Kern}
    (hcore : DeferCore H J N t Op k1 k2) {last : Bytes × Sig → St → ℝ≥0∞}
    (hlast : ∀ o (u u' : St), u'.1.approved = u.1.approved → u'.1.given = u.1.given → u'.1.stopped = u.1.stopped →
      last o u' = last o u) (p : Run) :
    val H J N pk t k1 last p (State.empty, []) = val H J N pk t k2 last p (State.empty, []) := by
  unfold val
  refine Nunatak.mean_lawWith_defer (redrawAll J Op) (Inv := Good)
    (fun x s hs => step_defer H J N pk t Op hOp hNew hcore x s hs) (fun x s hs r hr => good_step H J N pk t k2 hs r hr) p
    good_empty rfl _ fun o u => ?_
  rw [mean_congr _ fun u' hu' => ?_, mean_const]
  obtain ⟨-, -, -, a4, a5, a6, -⟩ := redrawKeys_support J Op hu'
  exact hlast o u u' a4 a5 a6

theorem wins_redraw (H : Bytes → Out) (pk : PK) (o : Bytes × Sig) (u u' : St) (h1 : u'.1.approved = u.1.approved)
    (h2 : u'.1.given = u.1.given) (h3 : u'.1.stopped = u.1.stopped) : wins H pk o u' = wins H pk o u := by
  simp only [wins, h1, h2, h3]
end Defer
end Stateless.Listed
