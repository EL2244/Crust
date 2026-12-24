import Gyre.Records.Proof.FollowPut
/-! # The moves that follow the transcript: sums, coin, message, vouch and vote, and those with no ideal move -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice pick node pointsOf tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p} {gf : ℕ → Party p → Vec 5 Fq}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s s' u : Shadow p π} {t t₁ : Reshare.State p} {α : Type}

/-- The moves that `step` answers. -/
def Move.inner : Move p π → Prop | .enrol .. | .draw .. | .start .. | .receive .. | .deal .. | .status .. => False | _ => True
theorem drive_none {mv : Move p π} (h : mv.inner) {st : State p π} (hx : st.procs[mv.proc]? = none) :
    drive enc Γ H E mv st = pure ({}, st) := by cases mv <;> first | exact h.elim | (unfold drive; rw [hx])
theorem drive_some {mv : Move p π} (h : mv.inner) {st : State p π} {x} (hx : st.procs[mv.proc]? = some x) :
    drive enc Γ H E mv st = x.members.elim (pure ({}, st)) fun M => step enc Γ H E mv.proc x (x.job, M.1) M.2 mv st := by
  cases mv <;> first | exact h.elim | (unfold drive; rw [hx])
theorem sieved_proc (mv) : (sieved s mv).proc = mv.proc := by
  unfold sieved sieve; split; rfl; split
  · split <;> rfl
  · rfl
theorem sieved_inner {mv : Move p π} (h : mv.inner) : (sieved s mv).inner := by
  unfold sieved sieve; split; exact h; split
  · split <;> trivial
  · exact h
theorem sieved_eq {mv : Move p π} (h : ∀ n τ, mv ≠ .pass n τ) (h' : ∀ n P τ, mv ≠ .take n P τ) (h'' : ∀ n τ, mv ≠ .disclose n τ) :
    sieved s mv = mv := by
  unfold sieved sieve; split; rfl; split
  · split <;> first | rfl | exact absurd rfl (h _ _) | exact absurd rfl (h' _ _ _) | exact absurd rfl (h'' _ _)
  · rfl
theorem bare_put {a b : State p π} (d : Dressed b a) (n : ℕ) {y y' : Proc p π} (h : y'.bare = y.bare) (hf : y'.mine = y'.fill := by rfl) :
    Dressed { b with procs := b.procs.set n y' } { a with procs := a.procs.set n y } := by
  refine ⟨?_, fun x hx => (List.mem_or_eq_of_mem_set hx).elim (d.2 x) fun e => e ▸ hf⟩
  have e := d.1
  simp only [State.bare, State.mk.injEq, List.map_set, h] at *; exact ⟨by rw [e.1], e.2⟩
theorem set_ne {l : List α} {n : ℕ} {x y : α} (hx : l[n]? = some x) (h : y ≠ x) : l.set n y ≠ l := fun e => by
  have := List.getElem?_set_self (a := y) (List.getElem?_eq_some_iff.1 hx).1
  rw [e, hx] at this; exact h (Option.some.inj this).symm
theorem push_ne (V : Script p π) (e) : V.push e ≠ V := fun h => by simpa [Script.push] using congrArg (·.rest.length) h
theorem getElem?_set' {l : List α} {n : ℕ} {x : α} (hx : l[n]? = some x) (y : α) : (l.set n y)[n]? = some y :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1

variable (G : Γ.Good) (inj : Injective enc) (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) (nb : ¬ s.Bad)
include inj T in
theorem step_idle {mv : Move p π} {mv'} (hk : mv.kind ≠ 3) (ha : ahead mv = pure ()) (hd : ∀ n τ, mv ≠ .disclose n τ)
    (eL : drive enc Γ H E (sieved s mv) s.state = pure ({}, s.state)) (eR : drive enc Γ H E (sieved s mv) s'.state = pure ({}, s'.state)) :
    Coupled (Goal g z (widthOf Γ H E) ω gf enc) 1 0 (lft g (hostSim z keys ω gf enc Γ H E (.inr mv)) s) (rgt g ω Γ H E (after z enc Γ H E mv mv') (s', t)) :=
  step_after inj T hk ha hd (core := pure ()) (fL := fun _ => ({}, s.state)) (fR := fun _ => ({}, s'.state)) eL eR trivial
    fun _ _ m _ G _ => ⟨rfl, by rw [if_neg (fun h => h rfl)]; exact T.stay m G⟩
/-- What a move of a process that has joined a batch finds on the three sides. -/
structure At (g : Whole p π) (ω : Coins p) (Γ H E) (s s' : Shadow p π) (t : Reshare.State p) (n : ℕ) (x : Proc p π) (v M a W) : Prop where
  left : s.state.procs[n]? = some x
  right : s'.state.procs[n]? = some { x with points := v, mine := x.fill }
  members : x.members = some M
  mirror : Mirrors g ω s t n x a W
  node : node Γ H E ω t (a, M.1) x.party W = place Γ H E s.state x
  lock : (place Γ H E s'.state { x with points := v, mine := x.fill }).2 = (place Γ H E s.state x).2
  shape : (place Γ H E s'.state { x with points := v, mine := x.fill }).1.map (fun _ => PUnit.unit) = (place Γ H E s.state x).1.map fun _ => PUnit.unit
theorem At.ideal {n x v M a W} (h : At g ω Γ H E s s' t n x v M a W) :
    t.procs[n]? = some ⟨x.party, a, some M.1, W, x.halted, ownIdeal x⟩ := by rw [h.mirror.proc, h.members]; rfl
theorem At.sid {n x v M a W} (h : At g ω Γ H E s s' t n x v M a W) : trSid s (x.job, M.1) = some (a, M.1) := by
  simp [trSid, h.mirror.task]
theorem At.com {n x v M a W} (h : At g ω Γ H E s s' t n x v M a W) : a.com = x.job.com := trTask_com h.mirror.task
include G T nb in
theorem at_cases [Countable π.kem.EK] {mv : Move p π} (hi : mv.inner) {P : Prop}
    (idle : drive enc Γ H E (sieved s mv) s.state = pure ({}, s.state) → drive enc Γ H E (sieved s mv) s'.state = pure ({}, s'.state) →
      (s.state.procs[mv.proc]?).bind (·.members) = none → P)
    (h : ∀ x v M a W, At g ω Γ H E s s' t mv.proc x v M a W →
      drive enc Γ H E (sieved s mv) s.state = step enc Γ H E mv.proc x (x.job, M.1) M.2 (sieved s mv) s.state →
      drive enc Γ H E (sieved s mv) s'.state = step enc Γ H E mv.proc { x with points := v, mine := x.fill } (x.job, M.1) M.2 (sieved s mv) s'.state → P) : P := by
  have hi' := sieved_inner (s := s) hi
  cases hx : s.state.procs[mv.proc]? with
  | none => exact idle (drive_none hi' (sieved_proc mv ▸ hx)) (drive_none hi' (sieved_proc mv ▸ T.none' hx)) (by rw [hx]; rfl)
  | some x =>
    obtain ⟨v, hv⟩ := T.proc' hx
    have a := drive_some (enc := enc) (Γ := Γ) (H := H) (E := E) hi' (sieved_proc mv ▸ hx)
    have b := drive_some (enc := enc) (Γ := Γ) (H := H) (E := E) hi' (sieved_proc mv ▸ hv)
    rw [sieved_proc] at a b
    cases hM : x.members with
    | none => exact idle (by rw [a, hM]; rfl) (by rw [b]; show x.members.elim _ _ = _; rw [hM]; rfl) (by rw [hx]; exact hM)
    | some M =>
      obtain ⟨A, W, m⟩ := T.procs _ x hx
      have sh := place_shape (H := H) (E := E) G s.state s'.state (x := x) (y := { x with points := v, mine := x.fill }) rfl
      exact h x v M A W ⟨hx, hv, hM, m, node_eq T (not_le.1 fun c => nb (.inl c)) m hM, sh.1, sh.2⟩ (by rw [a, hM]; rfl)
        (by rw [b]; show x.members.elim _ _ = _; rw [hM]; rfl)
/-- The process takes an event, on all three sides. -/
theorem Tied.next (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) (m : Moved g s u) {n x v M a W V e} (h : At g ω Γ H E s s' t n x v M a W) (hV : x.script = some V)
    (good : Good (reader g z (widthOf Γ H E) ω gf) enc { s.state with procs := s.state.procs.set n { x with script := some (V.push e) } }
      (u.on { s.state with procs := s.state.procs.set n { x with script := some (V.push e) } })) :
    TiedAt g z (widthOf Γ H E) ω gf enc (u.on { s.state with procs := s.state.procs.set n { x with script := some (V.push e) } })
      (u.on { s'.state with procs := s'.state.procs.set n { x with points := v, mine := x.fill, script := some (V.push e) } })
      { t with procs := t.procs.set n ⟨x.party, a, some M.1, W ++ [e], x.halted, ownIdeal x⟩ } :=
  T.put m h.left rfl good ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl, rfl⟩ (bare_put T.bare n rfl) rfl rfl
    (fun w => ⟨a, _, h.mirror.step w m.items m.known m.opened ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl, rfl⟩ (fun _ h => h)
      (by rw [h.members]; exact getElem?_set' h.ideal _) (fun c => by cases c) rfl rfl (.inr ⟨V, hV, e, rfl, rfl⟩) (fun _ _ _ h => .inl h) id⟩)
    (fun _ h => h) (fun _ _ h => .inl h) T.diskW T.firstW
/-- The process makes a claim, on all three sides. -/
theorem Tied.say (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) (m : Moved g s u) {n x v M a W c c'} {b : Bool} (h : At g ω Γ H E s s' t n x v M a W)
    (hc : trClaim s (x.job, M.1) c = some c') (hb : x.halted → b) (hv : c = .vote → b) {t₁ : Reshare.State p}
    (e : t₁ = { t with procs := t.procs.set n ⟨x.party, a, some M.1, W, b, ownIdeal x⟩, said := (x.party, (a, M.1), c') :: t.said })
    (good : Good (reader g z (widthOf Γ H E) ω gf) enc { s.state with procs := s.state.procs.set n { x with halted := b, said := c :: x.said } }
      (u.on { s.state with procs := s.state.procs.set n { x with halted := b, said := c :: x.said } })) :
    TiedAt g z (widthOf Γ H E) ω gf enc (u.on { s.state with procs := s.state.procs.set n { x with halted := b, said := c :: x.said } })
      (u.on { s'.state with procs := s'.state.procs.set n { x with points := v, mine := x.fill, halted := b, said := c :: x.said } }) t₁ := by
  subst e
  have k : x.Keeps { x with halted := b, said := c :: x.said } := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => .tail _ h, rfl, rfl, rfl⟩
  exact T.put m h.left rfl good k (bare_put T.bare n rfl) rfl rfl
    (fun w => ⟨a, W, h.mirror.step w m.items m.known m.opened k (fun _ h => .tail _ h)
      (by rw [h.members]; exact getElem?_set' h.ideal _) h.mirror.fresh rfl rfl (.inl ⟨rfl, rfl⟩) (fun M' hM d hd => by
        obtain rfl : M = M' := Option.some.inj (h.members.symm.trans hM)
        exact (List.mem_cons.1 hd).elim (fun e => .inr ⟨c', e ▸ w.claim hc, .head _⟩) .inl) hb
        fun d => (List.mem_cons.1 d).symm.imp id fun e => hv e.symm⟩)
    (fun _ h => .tail _ h) (fun w d hd => (List.mem_cons.1 hd).elim
      (fun e => .inr ⟨M, h.members, e ▸ rfl, e ▸ w.sid h.sid, c, .head _, e ▸ w.claim hc⟩) .inl) T.diskW T.firstW
theorem set_same {l : List α} {n : ℕ} {x : α} (hx : l[n]? = some x) : l.set n x = l := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hx; exact List.set_getElem_self h
abbrev Couples (g : Whole p π) (z : Seeds p.N π) (keys : ℕ → Party p → Key) (ω : Coins p) (gf : ℕ → Party p → Vec 5 Fq)
    (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (s s' : Shadow p π) (t : Reshare.State p) (mv : Move p π) : Prop :=
  Coupled (Goal g z (widthOf Γ H E) ω gf enc) 1 0 (lft g (hostSim z keys ω gf enc Γ H E (.inr mv)) s) (rgt g ω Γ H E (mimic z enc Γ H E keys mv) (s', t))
end Gyre.Records
