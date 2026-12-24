import Refine.GyreHelped.Proof.GameInv
import Refine.GyreHelped.Proof.Sign
import Refine.GyreHelped.Proof.Hash
/-! # One turn of a holder, on both sides -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

variable {P : Setting} {O : Oracles} {C : Finset (Fin P.N)} {K : Fin P.N → Fin 284 → F11} {key : Fin P.N → Fin P.N → Bytes}
  {share : Fin P.N → Layer.KeyShare lock P.N} {p : gyre_helped.key.Public}

/-- The model's host. -/
def model (sk : Pair) (C : Finset (Fin P.N)) (K : Fin P.N → Fin 284 → F11) (share : Fin P.N → Layer.KeyShare lock P.N) :
    (x : W.Q ⊕ Layer.Ask lock P.N) → Layer.State lock P.N → Pg (Two W.R Layer.Ask.Reply x × Layer.State lock P.N) :=
  Layer.parties (Q₀ := W.Q) (R₀ := W.R) (fun y => (call y : W.Prog _)) H lock P.T P.a.2 sk P.pk C K share
/-- The reduction's answer under the model's host. -/
def joined {α : Type} (sk : Pair) (C : Finset (Fin P.N)) (K : Fin P.N → Fin 284 → F11) (share : Fin P.N → Layer.KeyShare lock P.N)
    (x : Up P.N (α × (Fin P.N → Signer P) × List Name)) (m : Layer.State lock P.N) : Pg (α × Joint P) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> x.serve (model sk C K share) m
/-- Equal replies and related states. -/
def Next (O : Oracles) (C : Finset (Fin P.N)) (K : Fin P.N → Fin 284 → F11) (key : Fin P.N → Fin P.N → Bytes)
    (share : Fin P.N → Layer.KeyShare lock P.N) {α : Type} (r : α × State P.N) (r' : α × Joint P) : Prop :=
  r.1 = r'.1 ∧ Good O C K key share r.2 r'.2
/-- Under all oracles with the digests of `O`, the call `f` returns the reply and the state of `step`. -/
def Runs (O : Oracles) (f : Ext → Option (Result (core.result.Result (alloc.vec.Vec U8) Abort × sign.Signer)))
    (step : Oracles → Except Abort Bytes × Signer P) : Prop :=
  ∀ O' : Oracles, O'.digest = O.digest → ∃ r x, f O'.ext = some r ∧ settle r = some ((step O').1, x) ∧ IsSigner O x (step O').2

theorem Good.update {st u} (h : Good O C K key share st u) {j x z s logs ns} (e : logs = st.logs) (e' : ns = u.2.nonces)
    (k : Keeps O K key share logs ns j x z s) :
    Good O C K key share { st with signer := Function.update st.signer j x } ((Function.update u.1.1 j z, u.1.2), u.2) :=
  ⟨h.failed, h.ids, h.logs, h.one, h.two, h.three, h.table, fun i hi => by
    by_cases c : i = j
    · subst c e e'; simpa only [update_self] using ⟨s, k⟩
    · simpa only [update_of_ne c] using h.signer i hi⟩

variable {τ τ' : Type} {st : State P.N} {u : Joint P} {j : Fin P.N} {sk : Pair} {small : Prop}
  {f : Ext → Option (Result (core.result.Result (alloc.vec.Vec U8) Abort × sign.Signer))} {known : Option τ}
  {prepare : τ → Pg (Oracles × State P.N)} {zstep : Except Abort Bytes × Signer P} {known' : Option τ'} {answer : τ' → Up P.N Bytes}
theorem turn_corrupt (h : Good O C K key share st u) (hj : j ∈ C) : Sim (Next O C K key share) (turn O P C st j f known prepare)
    (joined sk C K share (relay P C u.1 j small zstep known' answer) u.2) := by
  simp only [turn, relay, joined, if_pos hj, serve_pure, map_pure]
  exact .pure ⟨rfl, h⟩
theorem turn_big (h : Good O C K key share st u) (hj : j ∉ C) (hs : ¬ small) (hf : f O.ext = none) :
    Sim (Next O C K key share) (turn O P C st j f known prepare) (joined sk C K share (relay P C u.1 j small zstep known' answer) u.2) := by
  simp only [turn, relay, joined, if_neg hj, if_pos hs, hf, Option.map_none, serve_pure, map_pure]
  exact .pure ⟨rfl, h⟩
theorem turn_error {step : Oracles → Except Abort Bytes × Signer P} {e z} (h : Good O C K key share st u) (hj : j ∉ C) (hs : small)
    (hf : Runs O f step) (he : (step O).1 = .error e) (hz : zstep = (.error e, z))
    (k : ∀ x, IsSigner O x (step O).2 → Keeps O K key share st.logs u.2.nonces j x z (step O).2) :
    Sim (Next O C K key share) (turn O P C st j f known prepare) (joined sk C K share (relay P C u.1 j small zstep known' answer) u.2) := by
  obtain ⟨r, x, h1, h2, h3⟩ := hf O rfl
  simp only [turn, relay, joined, if_neg hj, if_neg (not_not.2 hs), h1, Option.map_some, h2, he, hz, serve_pure, map_pure]
  exact .pure ⟨rfl, h.update rfl rfl (k x h3)⟩
theorem turn_ok {step : Oracles → Except Abort Bytes × Signer P} {w w' z k k'} (hj : j ∉ C) (hs : small)
    (hf : Runs O f step) (he : (step O).1 = .ok w) (hz : zstep = (.ok w', z)) (hk : known = some k) (hk' : known' = some k')
    (main : Sim (fun (a : Oracles × State P.N) (b : Bytes × Layer.State lock P.N) => a.1.digest = O.digest ∧ (step a.1).1 = .ok b.1 ∧
        ∀ x, IsSigner O x (step a.1).2 → Good O C K key share { a.2 with signer := Function.update a.2.signer j x }
          ((Function.update u.1.1 j z, u.1.2), b.2))
      (prepare k) ((answer k').serve (model sk C K share) u.2)) :
    Sim (Next O C K key share) (turn O P C st j f known prepare) (joined sk C K share (relay P C u.1 j small zstep known' answer) u.2) := by
  obtain ⟨r, x, h1, h2, h3⟩ := hf O rfl
  subst hz hk hk'
  simp only [turn, if_neg hj, h1, Option.map_some, h2, he]
  simp only [relay, if_neg hj, if_neg (not_not.2 hs), joined, serve_seq, serve_pure]
  rw [_root_.map_bind]
  refine Sim.bind main ?_
  rintro ⟨O', st'⟩ ⟨w, m⟩ ⟨e1, e2, e3⟩
  obtain ⟨r, x, h1, h2, h3⟩ := hf O' e1
  simp only [h1, Option.bind_some, h2, map_pure]
  exact Sim.pure ⟨e2, e3 x h3⟩

/-! ## The calls -/
variable [Wide] {x : sign.Signer} {s : Signer P} {b : Bytes} (hp : IsPublic p P) (hx : IsSigner O x s) (hb : Small b)
include hp hx hb
theorem runs_one {msg} (hm : Small msg) : Runs O (fun X => do pure (@sign.Signer.round1 X x p (← slice? msg) (← slice? b)))
    fun O' => s.round1 O' msg b := fun O' e => by
  obtain ⟨v, h1, rfl, h3⟩ := slice?_small hb
  obtain ⟨m, k1, rfl, -⟩ := slice?_small hm
  obtain ⟨y, h4, h5⟩ := settle_spec ((((@signs _ O'.ext O' P p (plays_ext O') hp).2 x s (hx.congr e)).2.2.2 v h3).2.1 m)
  exact ⟨_, y, by simp only [h1, k1]; rfl, h4, h5.congr e.symm⟩
theorem runs_two : Runs O (fun X => do pure (@sign.Signer.round2 X x p (← slice? b))) fun O' => s.round2 O' b := fun O' e => by
  obtain ⟨v, h1, rfl, h3⟩ := slice?_small hb
  obtain ⟨y, h4, h5⟩ := settle_spec (((@signs _ O'.ext O' P p (plays_ext O') hp).2 x s (hx.congr e)).2.2.2 v h3).2.2.1
  exact ⟨_, y, by simp only [h1]; rfl, h4, h5.congr e.symm⟩
theorem runs_three : Runs O (fun X => do pure (@sign.Signer.round3 X x p (← slice? b))) fun O' => s.round3 O' b := fun O' e => by
  obtain ⟨v, h1, rfl, h3⟩ := slice?_small hb
  obtain ⟨y, h4, h5⟩ := settle_spec (((@signs _ O'.ext O' P p (plays_ext O') hp).2 x s (hx.congr e)).2.2.2 v h3).2.2.2
  exact ⟨_, y, by simp only [h1]; rfl, h4, h5.congr e.symm⟩
omit hp hx hb [Wide]

/-! ## When a round refuses -/
theorem place_id {id a} (h : s.held[s.place id]? = some a) : a.1.id = id := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact of_decide_eq_true (List.findIdx_getElem (p := fun r : Attempt P × Stage => decide (r.1.id = id)) (xs := s.held) (w := lt))
variable {z : Signer P} (hz : z.held = s.held.map bare)
include hz
theorem bare_at (id : Name) : z.held[z.place id]? = s.held[s.place id]?.map bare := by rw [place_bare hz, hz, List.getElem?_map]
theorem cases_one (msg b : Bytes) : (∃ e, s.round1 O msg b = (.error e, s) ∧ z.round1 O msg b = (.error e, z)) ∨
    ∃ id a, read request1 b = some (id, msg) ∧ s.held[s.place id]? = some (a, .held) := by
  unfold Signer.round1
  rcases read request1 b with _ | ⟨id, m⟩
  · exact .inl ⟨_, rfl, rfl⟩
  by_cases c : m = msg
  · subst c
    simp only [ne_eq, not_true, if_false, bare_at hz]
    rcases e : s.held[s.place id]? with _ | ⟨a, _ | _ | _⟩
    exacts [.inl ⟨_, rfl, rfl⟩, .inr ⟨id, a, rfl, e⟩, .inl ⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩]
  · simp only [ne_eq, c, not_false_eq_true, if_true]
    exact .inl ⟨_, rfl, rfl⟩
theorem cases_two (b : Bytes) : (∃ e, s.round2 O b = (.error e, s) ∧ z.round2 O b = (.error e, z)) ∨
    ∃ id e a msg, read request2 b = some (id, e) ∧ s.held[s.place id]? = some (a, .first msg) := by
  unfold Signer.round2
  rcases read request2 b with _ | ⟨id, m⟩
  · exact .inl ⟨_, rfl, rfl⟩
  simp only [bare_at hz]
  rcases e : s.held[s.place id]? with _ | ⟨a, _ | _ | _⟩
  exacts [.inl ⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩, .inr ⟨id, m, a, _, rfl, e⟩, .inl ⟨_, rfl, rfl⟩]
theorem cases_three (b : Bytes) : (∃ e, s.round3 O b = (.error e, s) ∧ z.round3 O b = (.error e, z)) ∨
    ∃ id psi psi' a msg e, read request3 b = some (id, psi, psi') ∧ s.held[s.place id]? = some (a, .second msg e) := by
  unfold Signer.round3
  rcases read request3 b with _ | ⟨id, v, v'⟩
  · exact .inl ⟨_, rfl, rfl⟩
  simp only [bare_at hz]
  rcases e : s.held[s.place id]? with _ | ⟨a, _ | _ | _⟩
  exacts [.inl ⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩, .inr ⟨id, v, v', a, _, _, rfl, e⟩]
end Refine.GyreHelped
