import Graupel.Keygen.Links.Witness.CorruptStore
/-! # Orders to honest parties and to the seats of the coordinator, for fixed answers -/
noncomputable section
namespace Graupel.Keygen.Links.Corrupt
open Classical Finset Function Common Common.Threshold Whole Relay
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind)
open Whole.Relay (sure_pos sure_neg mem_honest)
open _root_.Graupel.Keygen.Links.Control
variable (Λ : Tools) (T N : ℕ) (C : Finset Party) {E : Evaluator} (F : Primitives E)

/-- The seats and the key store of the coordinator, and the state of the game. -/
abbrev Both := ((Party → Seat Λ) × Ring Λ) × Stage Λ T N F
variable {Λ}
def game (w : Held) : (x : Call Λ T N F ⊕ Names) → Stage Λ T N F → Base Λ (Tamper.Named (Call.Ans Λ T N F) Names x × Stage Λ T N F) :=
  Early.known N C (wire Λ T N C (fun _ => True) F) w
def joint (w : Held) (x : Call Λ T N F ⊕ Names) (u : Both Λ T N F) : Base Λ (Tamper.Named (Call.Ans Λ T N F) Names x × Both Λ T N F) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (playing Λ T N C F x u.1).serve (game T N C F w) u.2
variable {T N F} {α β : Type} (g : (z : Spots Λ) → z.Ans) (w : Held)
/-- Each result of the coordinator's program meets P. -/
def Plays (p : Player Λ T N F α) (u : Both Λ T N F) (P : α → Both Λ T N F → Prop) : Prop :=
  Sure g (p.serve (joint T N C F w) u) fun r => P r.1 r.2
variable {C g w} {u : Both Λ T N F} {p : Player Λ T N F α}
theorem Plays.mono {P P' : α → _ → Prop} (h : Plays C g w p u P) (l : ∀ a u, P a u → P' a u) : Plays C g w p u P' :=
  Sure.mono h fun _ => l _ _
theorem Plays.bind {f : α → Player Λ T N F β} {P P'} (h : Plays C g w p u P) (l : ∀ a u, P a u → Plays C g w (f a) u P') :
    Plays C g w (p >>= f) u P' := sure_serve_bind.2 (h.mono l)
theorem Plays.map {f : α → β} {P} (h : Plays C g w p u fun a => P (f a)) : Plays C g w (f <$> p) u P := h.bind fun _ _ => id
theorem Plays.joining {s v} {P : α → Stage Λ T N F → Prop} (e : s = (fun i => { Seat.blank i with round := 22 }, ⟨default, 0, fun _ => none⟩))
    (h : Plays C g w p (s, v) fun a u => P a u.2) : Sure g ((joining Λ T N C F p).serve (game T N C F w) v) fun r => P r.1 r.2 := by
  rw [Control.joining, serve_map, serve_serve_pair, ← e]
  exact sure_map.2 (sure_map.2 h)

/-! ## Calls that keep the state -/
theorem sure_supplied (z) (v : Stage Λ T N F) : Sure g ((supplied Λ T N F z).serve (game T N C F w) v) (· = (inner g z, v)) := by
  rcases z with ((z | z) | z) | z | z
  · refine sure_bind.2 (sure_map.2 (sure_map.2 (show Sure g ((front Λ T N C (fun _ => True) F (.inl (.oracle z)) v.2.1).serve (below Λ N C) v.2.2)
      (fun r => (r.1.1, v.1, r.1.2, r.2) = (g (.inl (.inl (.inl z))), v)) from ?_)))
    rw [front, if_pos trivial]; rfl
  all_goals rfl
theorem plays_code {h : (z : Oracle ⊕ Stream) → Player Λ T N F (Two Oracle.Ans Stream.Ans z)}
    (h₁ : ∀ z, h (.inl z) = .ask (.inl (.inl (.oracle z))) .ret) (h₂ : ∀ z, h (.inr z) = .ask (.inl (.inr (.inl z))) .ret)
    {c : Whole.Code α} {P} (hp : Sure (fun z => g (.inl (.inl z))) c P) : Plays C g w (c.via h) u fun a u' => P a ∧ u' = u := by
  rw [Plays, serve_via]
  refine Sure.serve (fun z => ?_) hp
  rcases z with z | z
  · rw [h₁]
    exact sure_bind.2 (sure_map.2 (sure_bind.2 ((sure_bind.1 (sure_supplied (.inl (.inl (.inl z))) u.2)).mono fun ⟨_, _⟩ e => by cases e; rfl)))
  · rw [h₂]; rfl

/-! ## Orders -/
variable (K : Store Λ) (C g)
/-- The store reads the mixed table, nothing is cut, and the corrupt parties are members. -/
structure Mixes : Prop where
  (table : K.g = mixed C g) (mark : K.mark = fun _ => False) (pads : K.pads = True) (inside : ∀ c ∈ C, c.val < K.N)
def Holds (i : Party) (a : Relay.Spot Λ) (s : Party → Seat Λ) (r : Ring Λ) : Prop :=
  s i = a.seat ∧ (a.seat.round ≠ 22 → r.names i = K.names i) ∧ r.vowed i = a.vowed
/-- The parties of the committee are as A says, and the table in the log is t once an honest party has stored. -/
def At (t : Table) (A : Party → Relay.Spot Λ) (u : Both Λ T K.N F) : Prop :=
  u.2.2.1.2.1.log.events = (firstConfig T K.N C F).log.events ∧ u.1.2.keys = 0 ∧ u.2.2.2.keys = 0 ∧ ∀ i, i.val < K.N →
    (i ∈ C → Holds K i (A i) u.1.1 u.1.2) ∧ (i ∉ C → Holds K i (A i) u.2.2.1.1 u.2.2.2 ∧
      ∀ p ∈ (A i).kept, State.secrets (u.2.2.1.2.1.state i) = p ∧ u.2.2.1.2.1.log.pub = t)
variable {K C g} {u : Both Λ T K.N F} {t : Table} {A A' : Party → Relay.Spot Λ} {i : Party} {o : Order Λ}
theorem At.congr (h : At C K t A u) (e : ∀ i, i.val < K.N → A' i = A i) : At C K t A' u :=
  ⟨h.1, h.2.1, h.2.2.1, fun i l => e i l ▸ h.2.2.2 i l⟩
theorem Holds.other {j a s r r'} {b : Seat Λ} (h : Holds K j a s r) (e : j ≠ i) (f : r'.names j = r.names j ∧ r'.vowed j = r.vowed j) :
    Holds K j a (update s i b) r' := ⟨(update_of_ne e ..).trans h.1, fun n => f.1.trans (h.2.1 n), f.2.trans h.2.2⟩
theorem plays_ask {P : Message → _ → Prop} (h : Sure g ((playing Λ T K.N C F (.inl (.inr (.inr (.inr (i, o))))) u.1).serve
    (game T K.N C F w) u.2) fun r => P (r.1.1.getD {}) (r.1.2, r.2)) : Plays C g w (order Λ T K.N F i o) u P := sure_bind.2 (sure_map.2 h)
theorem plays_front {P : Message → _ → Prop} (c : i ∉ C) (h : Sure g ((front Λ T K.N C (fun _ => True) F (.inr (.inr (.inr (i, o)))) u.2.2.1).serve
    (below Λ K.N C) u.2.2.2) fun r => P (r.1.1.getD {}) (u.1, u.2.1, r.1.2, r.2)) : Plays C g w (order Λ T K.N F i o) u P := by
  refine plays_ask ?_
  rw [playing, if_neg c]
  exact sure_bind.2 (sure_map.2 (sure_map.2 h))
variable (mix : Mixes C g K)
include mix
theorem plays_outside (hi : ¬ i.val < K.N) : Plays C g w (order Λ T K.N F i o) u fun m u' => m = {} ∧ u' = u := by
  refine plays_front (mt (mix.inside i) hi) ?_
  rw [front, if_pos fun m => hi (mem_honest.1 m).1]
  exact ⟨rfl, rfl⟩
theorem Mixes.runs {c : Steps Λ α} {r P} (h : K.Runs c r P) : Sure (mixed C g) (c.serve (below Λ K.N ∅) r) fun y => P y.1 y.2 := by
  rwa [Store.Runs, mix.table, mix.mark, mix.pads, cutting_none, via_lower] at h
theorem plays_order {m a} (h : At C K t A u) (hi : i.val < K.N) (me : (A i).seat.me = i) (plain : Plain o) (does : K.Does T t i o (A i) m a) :
    Plays C g w (order Λ T K.N F i o) u fun m' u' => m' = m ∧ At C K t (update A i a) u' := by
  obtain ⟨⟨s₀, r₀⟩, b, ⟨s, c, l⟩, r⟩ := u
  obtain ⟨events, keys₀, keys, all⟩ := h
  by_cases bad : i ∈ C
  · obtain ⟨seat, names, vowed⟩ := (all i hi).1 bad
    refine plays_ask ?_
    rw [playing, if_pos bad, serve_map, serve_via, show s₀ i = (A i).seat from seat]
    refine sure_map.2 ((Sure.serve (fun z => sure_supplied z _)
      (Feeds.step (me.symm ▸ feeds_corrupt bad) plain keys₀ (mix.runs (does r₀ names vowed)))).mono ?_)
    rintro ⟨⟨⟨y, k, s'⟩, r'⟩, _⟩ ⟨⟨⟨⟨e₁, e₂, -⟩, -, names', vowed', frame⟩, keys'⟩, rfl⟩
    refine ⟨e₁, events, keys', keys, fun j hj => ?_⟩
    by_cases e : j = i
    · subst e
      rw [update_self]
      exact ⟨fun _ => ⟨(update_self ..).trans e₂, fun _ => names', vowed'⟩, fun n => absurd bad n⟩
    · rw [update_of_ne e]
      exact ⟨fun n => ((all j hj).1 n).other e (frame j e), (all j hj).2⟩
  obtain ⟨⟨seat, names, vowed⟩, -⟩ := (all i hi).2 bad
  refine plays_front bad ?_
  rw [front, if_neg (not_not.2 (mem_honest.2 ⟨hi, bad⟩)), serve_map, show s i = (A i).seat from seat]
  refine sure_map.2 ((Feeds.step (me.symm ▸ feeds_honest bad) plain keys (mix.runs (does r names vowed))).mono ?_)
  rintro ⟨⟨y, k, s'⟩, r'⟩ ⟨⟨⟨e₁, e₂, e₃⟩, table, names', vowed', frame⟩, keys'⟩
  refine ⟨e₁, ?_, keys₀, keys', fun j hj => ?_⟩
  · cases k <;> exact events
  by_cases e : j = i
  · subst e
    rw [update_self]
    refine ⟨fun n => absurd n bad, fun _ => ⟨⟨(update_self ..).trans e₂, fun _ => names', vowed'⟩, fun p m => ?_⟩⟩
    obtain rfl : k = some p := e₃.trans m
    exact ⟨congrArg State.secrets (update_self j _ c.state), table p rfl⟩
  · rw [update_of_ne e]
    refine ⟨(all j hj).1, fun n => ⟨((all j hj).2 n).1.other e (frame j e), fun p m => ?_⟩⟩
    have a := ((all j hj).2 n).2 p m
    cases k with
    | none => exact a
    | some k => exact ⟨(congrArg State.secrets (update_of_ne e _ c.state)).trans a.1, table k rfl⟩
theorem plays_orders {o : Party → Order Λ} {m : Party → Message} (h : At C K t A u) (me : ∀ i, (A i).seat.me = i) (plain : ∀ i, Plain (o i))
    (does : ∀ i, i.val < K.N → K.Does T t i (o i) (A i) (m i) (A' i)) (rest : ∀ i, ¬ i.val < K.N → m i = {}) :
    Plays C g w (each 128 fun i => order Λ T K.N F i (o i)) u fun m' u' => m' = m ∧ At C K t A' u' := by
  refine Sure.mono (Whole.Relay.sure_each (I := fun k u => At C K t (fun j => if j.val < k then A' j else A j) u) (P := fun i a _ => a = m i)
    (fun i u h => ?_) h) fun r e => ⟨funext e.2, e.1.congr fun i _ => (if_pos i.isLt).symm⟩
  have other {j : Party} (e : j ≠ i) : (if j.val < i.val + 1 then A' j else A j) = if j.val < i.val then A' j else A j :=
    if_congr (by have := Fin.val_ne_of_ne e; omega) rfl rfl
  by_cases hi : i.val < K.N
  · refine Sure.mono (plays_order mix h hi (by rw [if_neg (lt_irrefl _), me]) (plain i) (by rw [if_neg (lt_irrefl _)]; exact does i hi))
      fun r e => ⟨e.2.congr fun j _ => ?_, e.1, fun _ _ _ => id⟩
    by_cases c : j = i
    · rw [c, update_self, if_pos (Nat.lt_succ_self _)]
    · rw [update_of_ne c, other c]
  · exact Sure.mono (plays_outside mix hi) fun r e =>
      ⟨e.2 ▸ h.congr fun j l => other fun c => hi (c ▸ l), e.1.trans (rest i hi).symm, fun _ _ _ => id⟩
end Graupel.Keygen.Links.Corrupt
