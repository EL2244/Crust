import Refine.AllLive.Statement.Headed
import Refine.AllLive.Proof.Game.Top
/-! # The relation between the game with heads and the game without them -/
noncomputable section
namespace AllLive.Tie.Heads
open Classical Function Aeneas Aeneas.Std Result Rust all_live
open Common hiding fixed
open AllLive (Row Record Signer Ora Room rows)
variable {Y : Setup} {α : Type}

/-- The host of Game at one instance. -/
def hostAt [all_live.Ext] (g : Y.Tables) (seeds : Y.r.Party → Dig) (coins : Dig) :
    (y : Ora Y.r Y.φ.kem ⊕ Move Y) → Play Y → PMF (Replies Y y × Play Y)
  | .inl z, s => .pure (g z, s)
  | .inr y, s => (fun fresh : Seed => (returned (serve seeds coins fresh y s)).getD (.away, { s with broke := true })) <$> unif Seed
section
variable [all_live.Ext] {g : Y.Tables} {seeds : Y.r.Party → Dig} {coins : Dig} {y : Move Y} {s : Play Y}
theorem law_then {w : Seed → Said × Play Y} (h : ∀ f, serve seeds coins f y s = ok (w f)) (k : Said → Inner Y α) :
    lawWith (hostAt g seeds coins) (move y >>= k) s = (unif Seed).bind fun f => lawWith (hostAt g seeds coins) (k (w f).1) (w f).2 := by
  show (hostAt g seeds coins (.inr y) s).bind (fun r => lawWith _ (k r.1) r.2) = _
  rw [hostAt, PMF.monad_map_eq_map, PMF.bind_map]
  simp only [comp_def, h, returned_ok, Option.getD_some]
theorem law_move {w : Seed → Said × Play Y} (h : ∀ f, serve seeds coins f y s = ok (w f)) (F : Said → α) :
    lawWith (hostAt g seeds coins) (F <$> move y) s = (unif Seed).map fun f => (F (w f).1, (w f).2) := law_then h fun r => pure (F r)
theorem law_once {said s'} (h : ∀ f, serve seeds coins f y s = ok (said, s')) (F : Said → α) :
    lawWith (hostAt g seeds coins) (F <$> move y) s = PMF.pure (F said, s') := (law_move h F).trans (unread _)
end

variable (O : Oracles) (R : Links Y.r)
/-- The signer x is party i's, under the noted record. -/
def Holds (o : Option (Record Y.r × Dig)) (i : Y.r.Party) (x : party.Signer) (a : Signer Y.r) : Prop :=
  R.signer x a ∧ a.i = i ∧ ∃ rec, o = some (rec, gidOf Y.φ O rec) ∧ a.g = ⟨gidOf Y.φ O rec, pkOf O rec, tOf rec⟩
def Noted (a : Signer Y.r) (nm : Array U8 64#usize) : Held → Dig → Prop
  | .committed c, d => ∃ m, R.committed c a m ∧ d = m.cm
  | .revealed v, d => (∃ z, R.revealed v a z) ∧ d = dig v.session
  | .flagged f, d => (∃ z, R.flagged f a z) ∧ d = dig nm
  | .spent, _ => True
structure Inv (s : Table Y) (t : Seen Y.r) : Prop where
  early : s.1.asked = false → s.1.record = none
  dealt : Option.Rel (fun b d => bytes b.val = recordBytes Y.r d.1 ∧ Fits d.1.toHead ∧ d.2 = gidOf Y.φ O d.1) s.1.record t.dealt
  signers : ∀ i x, s.1.signers i = some x → ∃ a, Holds O R t.dealt i x a
  loaded : ∀ i, t.loaded i = (s.1.signers i).isSome
  length : t.states.length = s.1.states.length
  states : ∀ (n : ℕ) i x u, s.1.states[n]? = some (i, x, u) → ∃ a d, t.states[n]? = some (i, d) ∧ Holds O R t.dealt i x a ∧ Noted R a (s.2 n) u d
theorem Inv.start : Inv O R .start .start := ⟨fun _ => rfl, .none, nofun, fun _ => rfl, rfl, nofun⟩
variable {O R}
/-- A step on state n. -/
theorem Inv.step {s : Play Y} {nm t} (h : Inv O R (s, nm) t) {n : ℕ} {i x u₀ a} (e : s.states[n]? = some (i, x, u₀))
    (hx : Holds O R t.dealt i x a) {u d bound} {nm' : ℕ → Array U8 64#usize} (same : ∀ k ≠ n, nm' k = nm k) (here : Noted R a (nm' n) u d) :
    Inv O R ({ s with states := s.states.set n (i, x, u), bound := bound }, nm') { t with states := t.states.set n (i, d) } :=
  ⟨h.early, h.dealt, h.signers, h.loaded, by simpa using h.length, fun k j y v ek => by
    obtain ⟨_, _, e', -⟩ := h.states n i x u₀ e
    by_cases c : k = n
    · subst c
      cases (set_here e _).symm.trans ek
      exact ⟨a, d, set_here e' _, hx, here⟩
    · obtain ⟨b, d', k1, k2, k3⟩ := h.states k j y v ((set_other _ n _ k c).symm.trans ek)
      exact ⟨b, d', (set_other _ n _ k c).trans k1, k2, by simpa only [same k c] using k3⟩⟩
/-- The same if the note stays. -/
theorem Inv.keep {s : Play Y} {nm t} (h : Inv O R (s, nm) t) {n : ℕ} {i x u₀ a d} (e : s.states[n]? = some (i, x, u₀))
    (e' : t.states[n]? = some (i, d)) (hx : Holds O R t.dealt i x a) {u} {nm' : ℕ → Array U8 64#usize} (same : ∀ k ≠ n, nm' k = nm k)
    (here : Noted R a (nm' n) u d) : Inv O R ({ s with states := s.states.set n (i, x, u) }, nm') t := by
  have := h.step e hx (bound := s.bound) same here
  obtain ⟨l, e'⟩ := List.getElem?_eq_some_iff.1 e'
  rwa [← e', List.set_getElem_self] at this
theorem Inv.none {s t} (h : Inv O R s t) {n : ℕ} (e : t.states[n]? = none) : s.1.states[n]? = none := by
  rwa [List.getElem?_eq_none_iff, ← h.length, ← List.getElem?_eq_none_iff]
theorem Inv.some {s t} (h : Inv O R s t) {n : ℕ} {i d} (e : t.states[n]? = some (i, d)) :
    ∃ x u a, s.1.states[n]? = some (i, x, u) ∧ Holds O R t.dealt i x a ∧ Noted R a (s.2 n) u d := by
  rcases e1 : s.1.states[n]? with _ | ⟨j, x, u⟩
  · rw [List.getElem?_eq_none_iff, ← h.length, ← List.getElem?_eq_none_iff, e] at e1; cases e1
  · obtain ⟨a, d', k1, k2, k3⟩ := h.states n j x u e1
    cases e.symm.trans k1
    exact ⟨x, u, a, rfl, k2, k3⟩

variable (O R)
/-- On the same fresh bytes the host with heads, and the host without them behind the player, give the same reply and the same play. -/
def Tracks [all_live.Ext] (g : Y.Tables) (seeds : Y.r.Party → Dig) (coins : Dig) (y : Move Y × Slice U8) : Prop :=
  ∀ s t, Inv O R s t → ∃ b : Seed → Said × Table Y × Seen Y.r,
    lawWith (hostAt g seeds coins) (strip (.inr y) t) s.1 = (unif Seed).map (fun f => (((b f).1, (b f).2.2), (b f).2.1.1)) ∧
    ∀ f, serveHeads seeds coins f y s = ok ((b f).1, (b f).2.1) ∧ Inv O R (b f).2.1 (b f).2.2
/-- The same for a move that reads no fresh bytes. -/
def Fixes [all_live.Ext] (g : Y.Tables) (seeds : Y.r.Party → Dig) (coins : Dig) (y : Move Y × Slice U8) (s : Table Y) (t : Seen Y.r) : Prop :=
  ∃ said s' t', lawWith (hostAt g seeds coins) (strip (.inr y) t) s.1 = PMF.pure ((said, t'), s'.1) ∧
    (∀ f, serveHeads seeds coins f y s = ok (said, s')) ∧ Inv O R s' t'
variable {O R}
theorem tracks_of [all_live.Ext] {g : Y.Tables} {seeds coins y} (h : ∀ s nm t, Inv O R (s, nm) t → Fixes O R g seeds coins y (s, nm) t) :
    Tracks O R g seeds coins y := fun s t hs => by
  obtain ⟨said, s', t', e1, e2, e3⟩ := h s.1 s.2 t hs
  exact ⟨fun _ => (said, s', t'), e1.trans (unread _).symm, fun f => ⟨e2 f, e3⟩⟩
end AllLive.Tie.Heads
