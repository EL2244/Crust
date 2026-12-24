import Graupel.Keygen.Links.Witness.Store
/-! # Orders to the parties of the committee, for fixed answers -/
noncomputable section
namespace Graupel.Keygen.Links.Relay
open Classical Finset Function Common Common.Threshold Whole
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind sure_all)
open _root_.Graupel.Keygen.Links.Control (Player order)
variable (Λ : Tools) (T N : ℕ) {E : Evaluator} (F : Primitives E)

abbrev Stage := Bool × Floor Λ T N F × Ring Λ
variable {Λ}
/-- The answers of the game for the sum w of all shares, where the calls to the key store pass through cut. -/
def answers (cut : (x : Prim Λ) → Steps Λ x.Ans) (w : Held) :
    (x : Call Λ T N F ⊕ Names) → Stage Λ T N F → Base Λ (Tamper.Named (Call.Ans Λ T N F) Names x × Stage Λ T N F)
  | .inl x, s => (fun r => (r.1.1, s.1, r.1.2, r.2)) <$>
      ((front Λ T N ∅ (fun _ => True) F x s.2.1).via (lower cut)).serve (below Λ N ∅) s.2.2
  | .inr σ, s => if s.1 then pure ((), s) else ((), true, ·) <$> (wire Λ T N ∅ (fun _ => True) F).enter (handed N ∅ σ w) s.2
theorem mem_all {N} {j : Party} : j ∈ honest N ∅ ↔ j.val < N := Whole.Relay.mem_honest.trans (and_iff_left (notMem_empty j))
/-- What is known of one party: its seat, its commitment, and what it stored. -/
structure Spot (Λ : Tools) where (seat : Seat Λ) (vowed : Option (Vow × Digest) := none) (kept : Option Secrets := none)
namespace Store
variable {T} (K : Store Λ) {α : Type} (w : Held)
/-- Each result of the coordinator's program meets P. -/
def Plays (p : Player Λ T K.N F α) (u : Stage Λ T K.N F) (P : α → Stage Λ T K.N F → Prop) : Prop :=
  Sure K.g (p.serve (answers T K.N F (cutting K.mark K.pads) w) u) fun r => P r.1 r.2
variable {F}
/-- The parties of the committee are as A says, and the log is L, but for its table while no party has stored. -/
def At (L : Log (scheme F T K.N)) (A : Party → Spot Λ) (u : Stage Λ T K.N F) : Prop :=
  u.2.1.2.1.log.events = L.events ∧ ∀ i, i.val < K.N → u.2.1.1 i = (A i).seat ∧ ((A i).seat.round ≠ 22 → u.2.2.names i = K.names i) ∧
    u.2.2.vowed i = (A i).vowed ∧ ∀ p ∈ (A i).kept, State.secrets (u.2.1.2.1.state i) = p ∧ u.2.1.2.1.log.pub = L.pub
variable (T) in
/-- The order moves party i from a to a', and its message is m. -/
def Does (t : Table) (i : Party) (o : Order Λ) (a : Spot Λ) (m : Message) (a' : Spot Λ) : Prop :=
  ∀ w : Ring Λ, (a.seat.round ≠ 22 → w.names i = K.names i) → w.vowed i = a.vowed →
    K.Runs (a.seat.step T K.N (fun _ => True) o) w fun y w' => (y.1.getD {} = m ∧ y.2.2 = a'.seat ∧ y.2.1 = a'.kept) ∧
      (∀ p ∈ y.2.1, p.table = t) ∧ w'.names i = K.names i ∧ w'.vowed i = a'.vowed ∧
      ∀ j, j ≠ i → w'.names j = w.names j ∧ w'.vowed j = w.vowed j
variable {K w} {β : Type} {u : Stage Λ T K.N F} {L : Log (scheme F T K.N)} {A A' : Party → Spot Λ} {p : Player Λ T K.N F α}
theorem Plays.mono {P P' : α → _ → Prop} (h : K.Plays F w p u P) (l : ∀ a u, P a u → P' a u) : K.Plays F w p u P' :=
  Sure.mono h fun _ => l _ _
theorem Plays.bind {f : α → Player Λ T K.N F β} {P P'} (h : K.Plays F w p u P) (l : ∀ a u, P a u → K.Plays F w (f a) u P') :
    K.Plays F w (p >>= f) u P' := sure_serve_bind.2 (h.mono l)
theorem Plays.map {f : α → β} {P} (h : K.Plays F w p u fun a => P (f a)) : K.Plays F w (f <$> p) u P := h.bind fun _ _ => id
theorem At.congr (h : K.At L A u) (e : ∀ i, i.val < K.N → A' i = A i) : K.At L A' u := ⟨h.1, fun i l => e i l ▸ h.2 i l⟩

/-! ## Calls that keep the state -/
theorem plays_code {h : (z : Oracle ⊕ Stream) → Player Λ T K.N F (Two Oracle.Ans Stream.Ans z)}
    (h₁ : ∀ z, h (.inl z) = .ask (.inl (.inl (.oracle z))) .ret) (h₂ : ∀ z, h (.inr z) = .ask (.inl (.inr (.inl z))) .ret)
    {p : Whole.Code α} {P} (hp : Sure K.shown p P) : K.Plays F w (p.via h) u fun a u' => P a ∧ u' = u := by
  induction p with
  | ret a => exact ⟨hp, rfl⟩
  | draw q k ih => exact fun b m => ih b (hp b m)
  | ask z k ih =>
    refine Plays.bind (P := fun a u' => a = K.shown z ∧ u' = u) ?_ fun _ _ e => e.1 ▸ e.2 ▸ ih _ hp
    rcases z with z | z
    · rw [h₁]
      refine sure_bind.2 (sure_map.2 (show K.Runs (front Λ T K.N ∅ (fun _ => True) F (.inl (.oracle z)) u.2.1) u.2.2
        (fun y r => y.1 = K.shown (.inl z) ∧ (u.1, y.2, r) = u) from runs_pos trivial ⟨rfl, rfl⟩))
    · rw [h₂]; exact ⟨rfl, rfl⟩
theorem plays_hash (x) : K.Plays F w (.ask (.inl (.inr (.inr (.inl x)))) .ret) u fun a u' => a = K.hash x ∧ u' = u := ⟨rfl, rfl⟩

/-! ## Orders -/
theorem plays_front {i o} {P : Message → _ → Prop} (h : K.Runs (front Λ T K.N ∅ (fun _ => True) F (.inr (.inr (.inr (i, o)))) u.2.1) u.2.2
    fun y r => P (y.1.getD {}) (u.1, y.2, r)) : K.Plays F w (order Λ T K.N F i o) u P := sure_bind.2 (sure_map.2 h)
theorem plays_outside {i : Party} {o} (hi : ¬ i.val < K.N) : K.Plays F w (order Λ T K.N F i o) u fun m u' => m = {} ∧ u' = u :=
  plays_front (runs_pos (mt mem_all.1 hi) ⟨rfl, rfl⟩)
/-- An order leaves the seats of the other parties as they are. -/
theorem plays_other (i : Party) (o) : K.Plays F w (order Λ T K.N F i o) u fun _ u' => ∀ j, j ≠ i → u'.2.1.1 j = u.2.1.1 j := by
  by_cases hi : i.val < K.N
  · exact plays_front (runs_neg (not_not.2 (mem_all.2 hi)) (runs_map (sure_all _ fun _ j e => update_of_ne e ..)))
  · exact (plays_outside hi).mono fun _ _ e _ _ => e.2 ▸ rfl
theorem plays_order {i : Party} {o m a} (h : K.At L A u) (hi : i.val < K.N) (does : K.Does T L.pub i o (A i) m a) :
    K.Plays F w (order Λ T K.N F i o) u fun m' u' => m' = m ∧ K.At L (update A i a) u' := by
  obtain ⟨b, ⟨s, c, l⟩, r⟩ := u
  obtain ⟨seat, names, vowed, -⟩ := h.2 i hi
  refine plays_front (runs_neg (not_not.2 (mem_all.2 hi)) (runs_map ?_))
  rw [show s i = (A i).seat from seat]
  refine (does r names vowed).mono ?_
  rintro ⟨y, k, s'⟩ r' ⟨⟨e₁, e₂, e₃⟩, table, names', vowed', frame⟩
  refine ⟨e₁, ?_, fun j hj => ?_⟩
  · cases k <;> exact h.1
  by_cases e : j = i
  · subst e
    rw [update_self]
    refine ⟨(update_self ..).trans e₂, fun _ => names', vowed', fun p m => ?_⟩
    obtain rfl : k = some p := e₃.trans m
    exact ⟨congrArg State.secrets (update_self j _ c.state), table p rfl⟩
  · rw [update_of_ne e]
    obtain ⟨a₁, a₂, a₃, a₄⟩ := h.2 j hj
    refine ⟨(update_of_ne e ..).trans a₁, fun n => (frame j e).1.trans (a₂ n), (frame j e).2.trans a₃, fun p m => ?_⟩
    cases k with
    | none => exact a₄ p m
    | some k => exact ⟨(congrArg State.secrets (update_of_ne e _ c.state)).trans (a₄ p m).1, table k rfl⟩
/-- One round, in which some parties may get no order. -/
theorem plays_round {f : Party → Player Λ T K.N F Message} {m : Party → Message} (h : K.At L A u)
    (hf : ∀ i, f i = pure {} ∧ m i = {} ∧ A' i = A i ∨
      ∃ o, f i = order Λ T K.N F i o ∧ if i.val < K.N then K.Does T L.pub i o (A i) (m i) (A' i) else m i = {}) :
    K.Plays F w (each 128 f) u fun m' u' => m' = m ∧ K.At L A' u' := by
  refine Sure.mono (Whole.Relay.sure_each (I := fun k u => K.At L (fun j => if j.val < k then A' j else A j) u) (P := fun i a _ => a = m i)
    (fun i u h => ?_) h) fun r e => ⟨funext e.2, e.1.congr fun i _ => (if_pos i.isLt).symm⟩
  have other {j : Party} (e : j ≠ i) : (if j.val < i.val + 1 then A' j else A j) = if j.val < i.val then A' j else A j :=
    if_congr (by have := Fin.val_ne_of_ne e; omega) rfl rfl
  rcases hf i with ⟨e, e', same⟩ | ⟨o, e, does⟩ <;> rw [e]
  · refine ⟨h.congr fun j _ => ?_, e'.symm, fun _ _ _ => id⟩
    by_cases c : j = i
    · rw [c, same, ite_self, ite_self]
    · exact other c
  by_cases hi : i.val < K.N
  · rw [if_pos hi] at does
    refine Sure.mono (plays_order h hi (by rwa [if_neg (lt_irrefl _)])) fun r e => ⟨e.2.congr fun j _ => ?_, e.1, fun _ _ _ => id⟩
    by_cases c : j = i
    · rw [c, update_self, if_pos (Nat.lt_succ_self _)]
    · rw [update_of_ne c, other c]
  · rw [if_neg hi] at does
    exact Sure.mono (plays_outside hi) fun r e => ⟨e.2 ▸ h.congr fun j l => other fun c => hi (c ▸ l), e.1.trans does.symm, fun _ _ _ => id⟩
theorem plays_orders {o : Party → Order Λ} {m : Party → Message} (h : K.At L A u)
    (does : ∀ i, i.val < K.N → K.Does T L.pub i (o i) (A i) (m i) (A' i)) (rest : ∀ i, ¬ i.val < K.N → m i = {}) :
    K.Plays F w (each 128 fun i => order Λ T K.N F i (o i)) u fun m' u' => m' = m ∧ K.At L A' u' :=
  plays_round h fun i => .inr ⟨o i, rfl, by split_ifs with c; exacts [does i c, rest i c]⟩

/-! ## The kinds of steps -/
variable {t : Table} {i : Party} {s : Seat Λ} {c : Option (Vow × Digest)} {x x' : Part} {sealed : Party → Point} {tags : Party → Key} {v : View}
theorem speak_at {w ι P} {s' : Seat Λ} (e : { s with round := ι } = s') (hs : K.Runs (s'.speak T K.N ι) w P) :
    K.Runs (s.speak T K.N ι) w P := by subst e; exact hs
theorem does_begin {name past keys} (me : s.me = i) (r : s.round = 22) : let s' := { s with
      hist := (name, past.map .inl), draw := if s.me.val < T then masks (K.coins (.masks name s.me)).1 else s.draw }
    K.Does T t i (.begin name past (K.names i) keys) ⟨s, c, none⟩ { padded := K.padded T s' 23 } ⟨{ s' with round := 23 }, c, none⟩ := by
  subst me
  refine fun w _ hv => (runs_begin r).mono ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨⟨rfl, rfl, rfl⟩, nofun, update_self .., hv, fun j e => ⟨update_of_ne e .., rfl⟩⟩
variable (me : s.me = i) (r : s.round ≠ 22) (cut : x.cut K.N = x') (moves : Whole.Relay.Moves K.shown s.view s.round (x'.reply 0 0 0 0 0) v)
  (heard : K.Heard s tags x')
include me r cut moves heard
theorem does_stop (fail : ¬ (K.full T s).Passes T K.N (fun _ => True) v s.round) :
    K.Does T t i (.reply x sealed tags) ⟨s, c, none⟩ {} ⟨{ s with round := 0 }, c, none⟩ := by
  subst me cut
  exact fun w hw hv => runs_reply (hw r) moves heard (fun _ => ⟨⟨rfl, rfl, rfl⟩, nofun, hw r, hv, fun _ _ => ⟨rfl, rfl⟩⟩) fun h => absurd h fail
variable (pass : (K.full T s).Passes T K.N (fun _ => True) v s.round)
include pass
theorem does_speak {m s'} (low : s.round ≠ 31) (next : ∀ w : Ring Λ, w.names s.me = K.names s.me → w.vowed s.me = c →
      K.Gives w (((K.full T s).after x' sealed v).speak T K.N (s.round + 1)) (m, s')) :
    K.Does T t i (.reply x sealed tags) ⟨s, c, none⟩ m ⟨s', c, none⟩ := by
  subst me cut
  exact fun w hw hv => runs_reply (hw r) moves heard (fun h => absurd pass h) fun _ => (if_neg low).mpr
    ((next w (hw r) hv).runs ⟨⟨rfl, rfl, rfl⟩, nofun, hw r, hv, fun _ _ => ⟨rfl, rfl⟩⟩)
theorem does_vow (now : s.round = 29) {s'} (e : { (K.full T s).after x' sealed v with round := 30 } = s') : let c := K.vowed T s'
    K.Does T t i (.reply x sealed tags) ⟨s, none, none⟩ { vow := c.1, tags := K.tags s' (.vow c.1) } ⟨{ s' with vow := c.1 }, some c, none⟩ := by
  subst me cut
  refine fun w hw hv => runs_reply (hw r) moves heard (fun h => absurd pass h) fun _ => (if_neg (by omega)).mpr ?_
  have me : s'.me = s.me := e ▸ rfl
  have now' : s'.round = 30 := e ▸ rfl
  rw [now]
  refine speak_at e ((speak_vow (s := s') (me ▸ hw r) (me ▸ hv)).mono ?_)
  rintro _ _ ⟨rfl, rfl⟩
  rw [me, ← now']
  exact ⟨⟨rfl, rfl, rfl⟩, nofun, hw r, update_self .., fun j e => ⟨rfl, update_of_ne e ..⟩⟩
theorem does_store (now : s.round = 31) (table : v.table = t) : let s' := (K.full T s).after x' sealed v
    K.Does T t i (.reply x sealed tags) ⟨s, c, none⟩ { tags := K.tags s' (.stored s'.group) }
      ⟨{ s' with round := 32 }, c, some (K.secrets T s')⟩ := by
  subst me cut
  exact fun w hw hv => runs_reply (hw r) moves heard (fun h => absurd pass h) fun _ => (if_pos now).mpr
    ⟨⟨rfl, rfl, rfl⟩, fun _ e => Option.some.inj e ▸ table, hw r, hv, fun _ _ => ⟨rfl, rfl⟩⟩
end Store
end Graupel.Keygen.Links.Relay
