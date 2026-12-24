import Graupel.Keygen.Whole.Witness.RelayPath
import Graupel.Keygen.Whole.Proof.Step
import Graupel.Keygen.Whole.Proof.Front
import Graupel.Witness.RunBase
/-! # Key generation: one round of the coordinator, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Keygen.Whole.Relay
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind)
open _root_.Graupel.Keygen.Whole.Control _root_.Graupel.Keygen.Whole.Order
open Graupel.Release (Entry)

/-- A loop under a host: I holds before each pass, and P ties a result to all later states. -/
theorem sure_each {Q Z α σ : Type} {R : Q → Type} {V : Z → Type} {g : (z : Z) → V z} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {n : ℕ} {f : Fin n → Prog Q R α} {I : ℕ → σ → Prop} {P : Fin n → α → σ → Prop}
    (step : ∀ (i : Fin n) s, I i s → Sure g ((f i).serve h s) fun r =>
      I (i + 1) r.2 ∧ P i r.1 r.2 ∧ ∀ j a, j ≠ i → P j a s → P j a r.2) {s : σ} (hs : I 0 s) :
    Sure g ((each n f).serve h s) fun r => I n r.2 ∧ ∀ i, P i (r.1 i) r.2 := by
  induction n generalizing I s with
  | zero => exact ⟨hs, fun i => i.elim0⟩
  | succ n ih =>
    refine sure_serve_bind.2 ((step 0 s hs).mono fun r u => sure_serve_bind.2 ?_)
    refine (ih (I := fun k s => I (k + 1) s ∧ P 0 r.1 s) (P := fun i => P i.succ) (fun i s hs => (step i.succ s hs.1).mono
      fun y v => ⟨⟨v.1, v.2.2 0 _ (Fin.succ_ne_zero i).symm hs.2⟩, v.2.1, fun j a l => v.2.2 j.succ a (l ∘ Fin.succ_inj.1)⟩)
      ⟨u.1, u.2.1⟩).mono fun y v => ?_
    exact ⟨v.1.1, fun i => Fin.cases v.1.2 v.2 i⟩
theorem sure_pos {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {c : Prop} {_ : Decidable c} {p q : Prog Z V α} {P} (h : c)
    (hp : Sure g p P) : Sure g (ite c p q) P := by rwa [if_pos h]
theorem sure_neg {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {c : Prop} {_ : Decidable c} {p q : Prog Z V α} {P} (h : ¬ c)
    (hp : Sure g q P) : Sure g (ite c p q) P := by rwa [if_neg h]

/-! ## Single answers -/
variable {T N : ℕ} {C : Finset Party} {E : Evaluator} {F : Primitives E} {tests : Tests} {w : Held}
  {g : (z : Oracle ⊕ Stream) → Two Oracle.Ans Stream.Ans z}
variable (T N F) in
abbrev State := Bool × Run × Config (scheme F T N) × List Entry
variable (T N C F tests w) in
/-- The game's answers for the sum w of all shares. -/
def answers : (x : Call T N F ⊕ Names) → State T N F → Code (Tamper.Named (Call.Ans T N F) Names x × State T N F) :=
  Early.known N C (Control.under T N C F tests) w
theorem sure_asks {α : Type} {p : Code α} {P : α → Prop} (h : Sure g p P) (u : State T N F) :
    Sure g ((asks T N F p).serve (answers T N C F tests w) u) fun y => P y.1 ∧ y.2 = u := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih =>
    rcases z with z | z
    exacts [sure_bind.2 (sure_map.2 (sure_pos trivial (ih _ h))), ih _ h]
variable {s : Run} {i : Party} {x : Reply} {ι : ℕ} {v v' : View} {b : Bool} {c : Config (scheme F T N)} {l : List Entry}
theorem sure_other {P} (hi : i ∉ honest N C) (h : P (none, b, s, c, l)) :
    Sure g (answers T N C F tests w (.inl (.inr (.inr (i, x)))) (b, s, c, l)) P := sure_map.2 (sure_pos hi h)
/-- The reply x to round ι moves the view from v to v'. -/
def Moves (g : (z : Oracle ⊕ Stream) → Two Oracle.Ans Stream.Ans z) (v : View) (ι : ℕ) (x : Reply) (v' : View) : Prop :=
  ∃ p, v.take ι x = some p ∧ Sure g p (· = v')
theorem sure_step {P} (hi : i ∈ honest N C) (hr : s.round i = ι) (hv : s.view i = v) (hx : Moves g v ι x v') (ht : tests s i v v' ι)
    (sends : ι ≠ 31 → ∀ u, let y := (s.note i x).send T N C i (ι + 1) v' u; P (some y.1, b, y.2, c, l))
    (stores : ι = 31 → let p := (s.note i x).secrets T N C i v'
      P (none, b, { s.note i x with round := update (s.note i x).round i 32 },
        ⟨{ c.log with pub := p.table }, update c.state i ⟨p, fun _ => .idle, fun _ => none⟩, ()⟩, l)) :
    Sure g (answers T N C F tests w (.inl (.inr (.inr (i, x)))) (b, s, c, l)) P := by
  obtain ⟨p, e, hp⟩ := hx
  refine sure_map.2 (sure_neg (not_not.2 hi) (sure_map.2 ?_))
  unfold Control.step
  simp only [hr, hv, e]
  refine hp.next (sure_neg (not_not.2 ht) ?_)
  by_cases h : ι = 31
  exacts [sure_pos h (stores h), sure_neg h fun u _ => sends h u]

/-! ## What a message holds -/
variable (T N C) in
/-- The parts of the message of party i in round ι that are not padded. -/
structure Said (b : Run) (ι : ℕ) (v : View) (i : Party) (m : Message) : Prop where
  rows : m.rows = if ι = 24 ∧ i ∈ uploaders T N C then (b.draws i).rows v.table else 0
  points : ∀ c, m.points c =
    if (ι = 24 ∧ i ∈ uploaders T N C) ∧ c ∈ C ∧ c.val < N ∧ c ∉ follows T N i then b.dealing T N C i c else 0
  shown : m.shown = if ι = 26 ∧ i ∈ uploaders T N C then (b.draws i).projected v.bits else 0
  list : m.list = if ι = 29 ∧ i ∈ honest N C then v.list (b.points T N C i) else 0
theorem said_send (hi : i ∈ honest N C) (u) : Said T N C s ι v i (s.send T N C i ι v u).1 := by
  have e : i ∈ uploaders T N C ↔ i.val < T := mem_uploaders.trans (and_iff_right hi)
  unfold Run.send
  dsimp only
  split_ifs with h₁ h₂ h₃ <;> constructor <;> simp_all [Run.dealing, Run.points]
theorem said_none (hi : i ∉ honest N C) : Said T N C s ι v i ⟨0, 0, 0, 0, 0⟩ := by
  constructor <;> simp [mem_uploaders, hi]

/-! ## The state between two rounds -/
/-- The states have the same draws, streams, keys and shares. -/
structure Like (b s : Run) : Prop where
  (draws : s.draws = b.draws) (streams : s.streams = b.streams) (keys : s.keys = b.keys) (held : s.held = b.held)
  (named : s.named = b.named)
variable {a : Run}
theorem Like.share (h : Like a s) : s.share T = a.share T := by
  funext j v; unfold Run.share; rw [h.draws, h.held]
theorem Like.dealing (h : Like a s) : s.dealing T N C = a.dealing T N C := by
  funext j k; simp only [Run.dealing, h.draws, h.streams, h.named]
theorem Like.points (h : Like a s) (e : s.extra i = a.extra i) : s.points T N C i = a.points T N C i := by
  simp only [Run.points, h.dealing, e]
theorem Said.like {m} (h : Said T N C s ι v i m) (e : Like a s) (e' : 24 < ι → i ∈ honest N C → s.extra i = a.extra i) :
    Said T N C a ι v i m :=
  ⟨e.draws ▸ h.rows, e.dealing (T := T) (N := N) (C := C) ▸ h.points, e.draws ▸ h.shown,
    h.list.trans (if_ctx_congr .rfl (fun u => by rw [e.points (e' (by omega) u.2)]) fun _ => rfl)⟩
variable (T N C) in
/-- What the tests on the reply to round ι may read, where all honest parties have sent in round ι on the view v. -/
structure Mid (a : Run) (ι : ℕ) (v : View) (s : Run) : Prop extends Like a s where
  echo : ι ≠ 22 → s.Echo N C ι v
  pads : ι ≠ 22 → ∑ j ∈ honest N C, s.pads j ι = ∑ j ∈ honest N C, a.share T j v ι
  extra : 24 < ι → ∀ j ∈ honest N C, s.extra j = a.extra j
variable (T N C) in
/-- All honest parties wait for the reply to round ι. -/
structure Ready (a : Run) (ι : ℕ) (v : View) (s : Run) : Prop extends Mid T N C a ι v s where
  wait : ∀ j ∈ honest N C, s.round j = ι ∧ s.view j = v
/-- The reply names no streams but those of a, and the reply to round 24 alone names the value added to the points. -/
def Notes (a : Run) (ι : ℕ) (i : Party) (x : Reply) : Prop := ∀ s : Run, s.named = a.named →
  (s.note i x).named = a.named ∧ (s.note i x).extra = if ι = 24 then update s.extra i (a.extra i) else s.extra
theorem Mid.note (h : Mid T N C a ι v s) (n : Notes a ι i x) : Mid T N C a ι v (s.note i x) :=
  ⟨⟨by simpa using h.draws, by simpa using h.streams, by simpa using h.keys, by simpa using h.held, (n s h.named).1⟩,
    fun e => by simpa [Run.Echo] using h.echo e, fun e => by simpa using h.pads e,
    fun e => by rw [(n s h.named).2, if_neg (by omega)]; exact h.extra e⟩
theorem Mid.send (h : Mid T N C a ι v s) (u) : Mid T N C a ι v (s.send T N C i (ι + 1) v' u).2 := by
  refine ⟨⟨h.draws, h.streams, h.keys, h.held, h.named⟩, fun e j m => ?_, fun e => (sum_congr rfl fun j _ => ?_).trans (h.pads e), h.extra⟩
  · rw [← h.echo e j m, send_sent]
    by_cases u : j = i
    · rw [u, update_self, update_of_ne (by omega)]
    · rw [update_of_ne u]
  · rw [send_pads]
    by_cases u : j = i
    · rw [u, update_self, update_of_ne (by omega)]
    · rw [update_of_ne u]
/-- The last message of a round makes the sum right. -/
theorem pads_last (hi : i ∈ honest N C) (h : ∀ j ∈ honest N C, j ≠ i → s.sent j ι = some v) (u) :
    ∑ j ∈ honest N C, (s.send T N C i ι v u).2.pads j ι = ∑ j ∈ honest N C, s.share T j v ι := by
  rw [← add_sum_erase _ _ hi, send_pads, update_self, update_self, Order.padded, if_pos fun j m => ?_,
    sub_add_eq_add_sub, sub_eq_iff_eq_add]
  · exact congrArg _ (sum_congr rfl fun j m => by rw [update_of_ne (ne_of_mem_erase m)])
  by_cases e : j = i
  · rw [e, update_self, update_self]; rfl
  · rw [update_of_ne e, h j m e]; rfl

/-! ## A round -/
variable {r : Party → Reply}
theorem sure_view {P} (h : Moves g v ι x v') (u : State T N F) (m : Party → Message) (hP : P ((v', m), u)) :
    Sure g ((asks T N F ((v.take ι x).getD (pure v)) >>= fun y => pure (y, m)).serve (answers T N C F tests w) u) P := by
  obtain ⟨p, e, hp⟩ := h
  rw [e]
  exact sure_serve_bind.2 ((sure_asks hp u).mono fun y e => by rw [e.1, e.2]; exact hP)
/-- All honest parties take their replies and send in the next round. -/
theorem sure_round (fit : Fit T N C) (hι : ι ≠ 31) (hs : Ready T N C a ι v s) (moves : ∀ j, Moves g v ι (r j) v')
    (notes : ∀ j, Notes a ι j (r j)) (pass : ∀ s, Mid T N C a ι v s → ∀ j ∈ honest N C, tests s j v v' ι) :
    Sure g ((deliver T N F ι v r).serve (answers T N C F tests w) (b, s, c, l)) fun y => ∃ s' m, y = ((v', m), b, s', c, l) ∧
      Ready T N C a (ι + 1) v' s' ∧ ∑ j, (m j).padded = ∑ j ∈ honest N C, a.share T j v' (ι + 1) ∧
      ∀ j, Said T N C a (ι + 1) v' j (m j) := by
  let I (k : ℕ) (u : State T N F) : Prop := ∃ s, u = (b, s, c, l) ∧ Mid T N C a ι v s ∧
    (∀ j ∈ honest N C, if j.val < k then s.round j = ι + 1 ∧ s.sent j (ι + 1) = some v' ∧ (ι = 24 → s.extra j = a.extra j)
      else s.round j = ι ∧ s.view j = v) ∧
    ((∀ j ∈ honest N C, j.val < k) → ∑ j ∈ honest N C, s.pads j (ι + 1) = ∑ j ∈ honest N C, a.share T j v' (ι + 1))
  let P (i : Party) (m : Option Message) (u : State T N F) : Prop := Said T N C a (ι + 1) v' i (m.getD ⟨0, 0, 0, 0, 0⟩) ∧
    (m.getD ⟨0, 0, 0, 0, 0⟩).padded = if i ∈ honest N C then u.2.1.pads i (ι + 1) else 0
  refine sure_serve_bind.2 ((sure_each (I := I) (P := P) ?_
    ⟨s, rfl, hs.toMid, hs.wait, fun h => absurd (h _ fit.lead_mem) (Nat.not_lt_zero _)⟩).mono ?_)
  · rintro i _ ⟨s, rfl, mid, now, sum⟩
    rw [serve_call]
    by_cases hi : i ∈ honest N C
    swap
    · have e (j) (m : j ∈ honest N C) : j.val < i.val + 1 ↔ j.val < i.val := by
        have : j.val ≠ i.val := fun e => hi (Fin.ext e ▸ m)
        omega
      exact sure_other hi ⟨⟨s, rfl, mid, fun j m => by simpa only [e j m] using now j m, fun h => sum fun j m => (e j m).1 (h j m)⟩,
        ⟨said_none hi, (if_neg hi).symm⟩, fun _ _ _ => id⟩
    have me := now i hi
    rw [if_neg (lt_irrefl _)] at me
    have mid' := mid.note (notes i)
    have extra := (notes i s mid.named).2
    refine sure_step hi me.1 me.2 (moves i) (pass s mid i hi) (fun _ u => ⟨⟨_, rfl, mid'.send u, fun j m => ?_, fun h => ?_⟩,
      ⟨(said_send hi u).like mid'.toLike fun h _ => ?_, ?_⟩, fun j m ne h => ⟨h.1, ?_⟩⟩) fun e => absurd e hι
    · by_cases e : j = i
      · subst e
        rw [if_pos (Nat.lt_succ_self _), send_round, send_sent, send_extra, extra, update_self, update_self, update_self]
        exact ⟨rfl, rfl, fun h => by rw [if_pos h, update_self]⟩
      · have : j.val < i.val + 1 ↔ j.val < i.val := by have := Fin.val_ne_of_ne e; omega
        have was := now j m
        simp only [this, Run.view, send_round, send_sent, send_extra, extra, update_of_ne e, note_round, note_sent] at was ⊢
        split_ifs at was ⊢ <;> first | exact was | simp_all
    · refine (pads_last hi (fun j m ne => ?_) u).trans (by rw [mid'.share])
      have was := now j m
      rw [if_pos (by have := h j m; have := Fin.val_ne_of_ne ne; omega)] at was
      rw [note_sent, was.2.1]
    · by_cases e : ι = 24
      · rw [extra, if_pos e, update_self]
      · exact mid'.extra (by omega) i hi
    · rw [if_pos hi, send_pads, update_self, update_self]; exact send_padded ..
    · rw [h.2, send_pads, update_of_ne ne, note_pads]
  rintro ⟨m, _⟩ ⟨⟨s', rfl, mid, now, sum⟩, said⟩
  have now (j) (h : j ∈ honest N C) := (if_pos j.isLt).mp (now j h)
  have sum := sum fun j _ => j.isLt
  refine sure_view (moves 0) _ _ ⟨s', _, rfl, ⟨⟨mid.toLike, fun _ j h => (now j h).2.1, fun _ => sum, fun h j u => ?_⟩, fun j h => ?_⟩, ?_,
    fun j => (said j).1⟩
  · by_cases e : ι = 24
    exacts [(now j u).2.2 e, mid.extra (by omega) j u]
  · exact ⟨(now j h).1, by rw [Run.view, (now j h).1, (now j h).2.1]; rfl⟩
  · rw [← sum, sum_congr rfl fun j _ => (said j).2, sum_ite_mem, univ_inter]
/-- All honest parties take the last reply and store. -/
theorem sure_store (fit : Fit T N C) (hs : Ready T N C a 31 v s) (pass : ∀ s, Mid T N C a 31 v s → ∀ j ∈ honest N C, tests s j v v 31) :
    Sure g ((deliver T N F 31 v fun _ => .store 0 0).serve (answers T N C F tests w) (b, s, c, l)) fun y =>
      y.1.1 = v ∧ y.2.2.1.stored.isSome ∧ y.2.2.2.1.log = { c.log with pub := v.table } ∧ y.2.2.2.2 = l ∧ ∀ j ∈ honest N C,
        y.2.2.1.round j = 32 ∧ (State.secrets (y.2.2.2.1.state j)).share =
          coefficientElement fun k => v.opened (.ok k) + (a.points T N C j).1 k := by
  let I (k : ℕ) (u : State T N F) : Prop := Mid T N C a 31 v u.2.1 ∧ u.2.2.1.log.events = c.log.events ∧ u.2.2.2 = l ∧
    ∀ j ∈ honest N C, if j.val < k then u.2.1.stored.isSome ∧ u.2.2.1.log.pub = v.table ∧ u.2.1.round j = 32 ∧
      (State.secrets (u.2.2.1.state j)).share = coefficientElement fun k => v.opened (.ok k) + (a.points T N C j).1 k
      else u.2.1.round j = 31 ∧ u.2.1.view j = v
  have moves : Moves g v 31 (.store 0 0) v := ⟨_, rfl, rfl⟩
  refine sure_serve_bind.2 ((sure_each (I := I) (P := fun _ _ _ => True) ?_ (s := (b, s, c, l))
    ⟨hs.toMid, rfl, rfl, fun j m => (if_neg (Nat.not_lt_zero _)).mpr (hs.wait j m)⟩).mono ?_)
  · rintro i ⟨b, s, c', l'⟩ ⟨mid, events, rfl, now⟩
    rw [serve_call]
    by_cases hi : i ∈ honest N C
    swap
    · refine sure_other hi ⟨⟨mid, events, rfl, fun j m => ?_⟩, trivial, fun _ _ _ => id⟩
      have : j.val < i.val + 1 ↔ j.val < i.val := by
        have : j.val ≠ i.val := fun e => hi (Fin.ext e ▸ m)
        omega
      simpa only [this] using now j m
    have me := now i hi
    rw [if_neg (lt_irrefl _)] at me
    refine sure_step hi me.1 me.2 moves (pass s mid i hi) (fun e => absurd rfl e) fun _ =>
      ⟨⟨⟨⟨mid.draws, mid.streams, mid.keys, mid.held, mid.named⟩, mid.echo, mid.pads, mid.extra⟩, events, rfl, fun j m => ?_⟩,
        trivial, fun _ _ _ => id⟩
    by_cases e : j = i
    · subst e
      rw [if_pos (Nat.lt_succ_self _), ← mid.points (mid.extra (by omega) j m)]
      exact ⟨rfl, rfl, update_self .., (congrArg Secrets.share (congrArg State.secrets (update_self j _ c'.state))).trans (by
        unfold Run.secrets; dsimp only; rfl)⟩
    · have : j.val < i.val + 1 ↔ j.val < i.val := by have := Fin.val_ne_of_ne e; omega
      have was := now j m
      simp only [this, Run.view, update_of_ne e, note_round, note_sent] at was ⊢
      split_ifs at was ⊢
      exacts [⟨rfl, rfl, was.2.2.1, (congrArg (fun y : Graupel.State E => y.secrets.share) (update_of_ne e _ c'.state)).trans was.2.2.2⟩, was]
  rintro ⟨m, u⟩ ⟨⟨-, events, rest, now⟩, -⟩
  have now (j) (h : j ∈ honest N C) := (if_pos j.isLt).mp (now j h)
  refine sure_view moves _ _ ⟨rfl, (now _ fit.lead_mem).1, ?_, rest, fun j h => (now j h).2.2⟩
  exact congrArg₂ Log.mk (now _ fit.lead_mem).2.1 events
end Graupel.Keygen.Whole.Relay
