import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameLow
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimPoolReady` at the constants of ML-DSA-87.
/-! # A party takes the tag of a pool on both sides -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) (k : Public)

/-- How the simulator answers the calls of a step of party `i`. -/
def outerCalls (i : Party Γ.ρ) (run : ℕ) : (y : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ) → Stand Γ → OnCheck Γ (Steps.Ans Γ y × Stand Γ)
  | .inl y, z => below C (some i) y z
  | .inr (sent, x, s), z => do
    let z ← ahead i run x z
    (fun r => ((r.1.1, (s.1.1, r.1.2, s.1.2.2), r.2.1), r.2.2)) <$> (control k i run x s.1.2.1).serve (relay C i run s.1.2.2.pair sent x) (s.2, z)
def outerR (i : Party Γ.ρ) (run : ℕ) := under (checkHost Qa Qs) (outerCalls C k i run)
theorem right_step {i run x} {t : Right Γ} (h : Runs C Qa Qs Qr t.log i run (.inr x)) (hx : ∀ id l, x ≠ .pool2 id l) :
    right C Qa Qs Qr k (.step i run (.inr x)) t = (lawWith (outerR C Qa Qs k i run) (outer i (.inr x) (t.st i)) (t.stand, t.2)).map fun r =>
      (some (r.1.1, []), (t.log.add (.step i run (.inr x) r.1.1 []), update t.st i r.1.2, r.2.1), r.2.2) := by
  simp only [right, under, standing]
  rw [if_pos h]
  simp only [lawWith_seq, lawWith_under, PMF.bind_map, PMF.map_bind]
  refine congrArg₂ _ rfl (funext fun r => ?_)
  cases x <;> first | exact (hx _ _ rfl).elim | exact PMF.pure_map ..
theorem outerR_low {α : Type} (i run) (p : Calls₂ Γ α) (b) :
    lawWith (outerR C Qa Qs k i run) (p.via fun y => call (R := Steps.Ans Γ) (.inl y)) b = lawWith (lowR C Qa Qs (some i)) p b := by
  rw [lawWith_via]
  exact congrArg (lawWith · p b) (funext₂ fun _ _ => lawWith_call ..)
theorem outerR_ready (i run id sent) (s : State₂ Γ) (b : Stand Γ × Game₁ Γ) :
    lawWith (outerR C Qa Qs k i run) (call (R := Steps.Ans Γ) (.inr (sent, .inr (.ready id), s))) b =
      (lawWith (opR C Qa Qs i run s.1.2.2.pair sent (.inr (.ready id))) (control k i run (.inr (.ready id)) s.1.2.1) ((s.2, b.1), b.2)).map
        fun r => ((r.1.1, (s.1.1, r.1.2, s.1.2.2), r.2.1.1), r.2.1.2, r.2.2) := by
  rw [lawWith_call]
  simp only [outerR, under, outerCalls, ahead, pure_bind, lawWith_map, lawWith_under, PMF.map_comp]; rfl
/-- What Ready does to a ledger that holds the pool `p`, for the tag `t`. -/
def readied (l : Ledger Γ) (id : B32) (p : Held Γ) (t : Option Dig) : Said Γ × Ledger Γ :=
  if p.tag = none ∧ t ≠ none then (.done, { l with pools := update l.pools id (some { p with tag := t }) }) else (.refused, l)
theorem law_ready {σ : Type} (h : (y : Op Γ) → σ → PMF (y.Ans × σ)) (i run) {id p} {l : Ledger Γ} (hp : l.pools id = some p) {s s' : σ} {t}
    (e : h (.tag id) s = .pure (t, s')) : lawWith h (control k i run (.inr (.ready id)) l) s = .pure (readied l id p t, s') := by
  simp only [control, hp, op, lawWith_call_seq]
  erw [e, PMF.pure_bind]; rfl
theorem opL_tag {i id p} (hi : i ∉ C) (sent v) {b : Below Γ} (hp : b.2.1.seats i id = some p) :
    opL C Qa Qr k i sent (.tag id) (v, b) = .pure (if p.step = 7 then some p.seed else none, v, b) := by
  simp only [opL, under, operating, operate, ask, via_map, via_call, mid, lawWith_map]
  erw [lawWith_call, top_ask C Qa Qr hi]
  simp only [asking, Ask.pool, hp, lawWith_pure, PMF.pure_map]
theorem opG_tag (i) {id q} (v) {z : Under Γ} (hq : z.1 id = some q) : opG k i (.tag id) (v, z) = .pure (q.tag, v, z) := by
  simp only [opG, under, operate, ask, lawWith_map]
  erw [lawWith_call, callG_ask]
  simp only [check, poolFor, Ask.pool, hq, Option.elim_some, Pool.serve, map_pure, lawWith_pure, PMF.pure_map]
  rw [← hq, update_eq_self]
theorem opR_tag (i run pair sent x) {id p} {r : Rounds Γ} (hp : r id = some p) (z) (γ : Game₁ Γ) :
    opR C Qa Qs i run pair sent x (.tag id) ((r, z), γ) = if p.step = 7 then
      (checkHost Qa Qs (.step i run (.inr (.ready id))) γ).map fun y => (some p.seed, (r, z), y.2) else .pure (none, (r, z), γ) := by
  simp only [opR, under, relay, adapt, Ask.pool, hp, serve_pure, map_pure, pure_bind]
  by_cases e : p.step = 7
  · simp only [e, if_true, ne_eq, reduceCtorEq, not_false_eq_true, Game.stepping, move, bind_map_left, lawWith_call_seq, lawWith_pure,
      PMF.map_bind, PMF.pure_map]; rfl
  · simp only [e, if_false, ne_eq, not_true, lawWith_pure, PMF.pure_map]
variable {C k}
theorem till_ready {s : Left Γ} {t : Right Γ} (h : Rel C k s t) {i} (hi : i ∉ C) (run id sent) :
    Till (topHost C Qa Qr) (outerR C Qa Qs k i run) Below.Bad (within k i run sent (.inr (.ready id)) (s.1.2 i)) s.2
      (call (R := Steps.Ans Γ) (.inr (sent, .inr (.ready id), t.st i))) (t.stand, t.2) fun r r' => r.1.1 = r'.1.1 ∧
        Rel C k ((s.log, update s.1.2 i r.1.2), r.2) ((t.log, update t.st i r'.1.2, r'.2.1), r'.2.2) := by
  have st := h.parties.stand i hi
  have led : (t.st i).1.2.1 = s.ledger i := by rw [st]
  have still : Rel C k ((s.log, update s.1.2 i (s.ledger i, s.vault i)), s.2)
      ((t.log, update t.st i (((t.st i).1.1, s.ledger i, (t.st i).1.2.2), (t.st i).2), t.stand), t.2) := by
    rw [← led, update_eq_self, led, update_eq_self]; exact h
  unfold Till
  rw [lawWith_within, outerR_ready, led]
  rcases hp : (s.ledger i).pools id with _ | d
  · simp only [control, hp, lawWith_pure, PMF.pure_map]
    exact Coupled.pure (.inr ⟨rfl, still⟩)
  obtain ⟨p, seat, -, -, -, tag, -⟩ := h.seats.ledger i hi id d hp
  have round : (t.st i).2 id = some (roundOf C s i id p) := by simp only [st, Option.mem_def.1 seat, Option.map_some]
  rw [law_ready k _ i run hp (opL_tag C Qa Qr k hi sent _ seat), PMF.pure_map]
  have e := opR_tag C Qa Qs i run (t.st i).1.2.2.pair sent (.inr (.ready id)) round t.stand t.2
  by_cases seven : p.step = 7
  swap
  · replace e := e.trans (if_neg seven)
    rw [if_neg seven, law_ready k _ i run hp e, PMF.pure_map]
    simp only [readied, ne_eq, not_true, and_false, if_false]
    exact Coupled.pure (.inr ⟨rfl, still⟩)
  obtain ⟨d₁, hp₁, a₁, a₂, a₃, a₄⟩ := h.parties.held₁ hi hp
  have tags := (h.seats.ready i id p seat seven).1
  obtain ⟨q, -, hq, -, -, -, tg, -⟩ := h.listed (id := id) fun e => by cases tags.symm.trans (h.seats.no_tag e)
  replace e := e.trans (if_pos seven)
  rw [check_step Qa Qs (i := i) (run := run) (x := .inr (.ready id)) ⟨fun e => hi ((h.logs.corrupt i).1.1 e), trivial, by simp⟩,
    law_ready _ _ i run hp₁ (opG_tag _ i _ hq), PMF.pure_map, PMF.pure_map, tg.trans tags] at e
  rw [if_pos seven, law_ready k _ i run hp e, PMF.pure_map]
  refine Coupled.pure (.inr ⟨rfl, ?_⟩)
  refine (h.own hi (l := (readied (s.ledger i) id d (some p.seed)).2) (l₁ := (readied (t.cfg.state i).2.1 id d₁ (some p.seed)).2)
    (h.parties.key i hi).2 ?_ (fun id' => ?_) (fun id' => ?_) (fun id' => ?_) fun id' => ?_).logged₁ i run (.ready id) _
    h.logs.joins h.logs.answers <;> simp only [readied, a₃] <;> split_ifs with free
  · exact h.parties.approved i hi
  · exact h.parties.approved i hi
  · by_cases c : id' = id
    · subst c; simp only [update_self]; exact .some ⟨a₁, a₂, rfl, a₄⟩
    · simp only [update_of_ne c]; exact h.parties.pools i hi id'
  · exact h.parties.pools i hi id'
  · by_cases c : id' = id
    · subst c
      obtain ⟨p', seat', b₁, b₂, b₃, -, b₄⟩ := h.seats.ledger i hi id' d hp
      obtain rfl := Option.mem_unique seat seat'
      rintro _ hd
      obtain rfl := Option.mem_unique hd (update_self ..)
      exact ⟨p, seat, b₁, b₂, b₃, fun x hx => ⟨seven, (Option.some.inj hx).symm⟩, fun b ne => ⟨by simp, (b₄ b ne).2⟩⟩
    · simp only [update_of_ne c]; exact h.seats.ledger i hi id'
  · exact h.seats.ledger i hi id'
  · by_cases c : id' = id
    · subst c; simpa [hp] using h.seats.entered i id'
    · simp only [update_of_ne c]; exact h.seats.entered i id'
  · exact h.seats.entered i id'
  · by_cases c : id' = id
    · subst c
      rintro _ hd
      obtain rfl := Option.mem_unique hd (update_self ..)
      exact h.seats.vault i hi id' d hp
    · simp only [update_of_ne c]; exact h.seats.vault i hi id'
  · exact h.seats.vault i hi id'

end Glaze.Game.Hybrid
