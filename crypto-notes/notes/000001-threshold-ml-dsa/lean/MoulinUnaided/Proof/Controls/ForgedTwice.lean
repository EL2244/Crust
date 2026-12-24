import MoulinUnaided.Proof.Controls.ForgedSteps
import Resets.Proof.Reuse
/-! # Two requests on one attempt -/
noncomputable section
namespace MoulinUnaided.Controls.Forged
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle
open IdealSigner (Oracle)
open scoped ENNReal

variable {keeps : Bool} {e : Fetched → Fetched} {g : Table} {k : Key} {D : Auth} {dw : Slot → Fin 768 → Fp} {m w : Machine} {n : ℕ} {msg : Bytes}
  {z : Prep × Pair} {B : Board rounds} {c : Cfg keeps e} {cmds : List (ℕ × ℕ × Command τ)} {notes : List (ℕ × ℕ × Note τ)}
/-! ## The board -/
theorem sent_other {a a' : rounds.At} (h : a' ≠ a) (x) : (B.act bad 0 (.send a x)).2.sent a' 0 = B.sent a' 0 := by
  simp only [Board.act]; split_ifs
  · rw [put_apply, if_neg fun e => h e.1]
  · rfl
theorem look_sum {p : Place} (h : Owns 0 p) : (B.look bad (.sum p.at)).1 = B.sent p.at 0 := by
  simp only [Board.look, Channels.total, show p.at.2 = {0, 0 + 1} from h.2.1, h.1.honest, mem_singleton, forall_eq, sum_singleton]
  cases B.sent p.at 0 <;> rfl
theorem sent_self {p : Place} (h : Owns 0 p) (f : B.sent p.at 0 = none) (x) : (B.act bad 0 (.send p.at x)).2.sent p.at 0 = some x := by
  simp only [Board.act]; rw [if_pos ⟨h.member, f⟩, put_apply, if_pos ⟨rfl, rfl⟩]

/-! ## The four steps on the replies 0 -/
variable (k D dw m) in
/-- The party has loaded the batch, whose nonce has no public part. -/
structure Ready : Prop where
  (loaded : m.loaded 2 = some ⟨bat 0 0 k, 2, 0, ⟨k, com 0⟩, D, dw⟩) (pub : (m.got 2 false).pub 0 = 0)
variable (k D dw msg) in
abbrev last : Place := spot 0 0 k msg [.sum 0, .v 0, .W 0, .loaded D dw]
variable (m) in
/-- The last message for the challenge `c`. -/
def reply₄ (c : Poly) : Vec 5 Fp := let f := m.got 2 false
  embed ((f.lifted true .small 0).1 + scale c ((2 : Fq) • m.sq 0 + f.pads.2)) + (f.batch.2.2 0).1.cover 0
section
variable (R : Ready k D dw m) (z B)
include R
theorem s₀ (o : (2, 0) ∉ m.spent) : ∃ v, Run0 e g 0 (m.step 0 n (.inl (.sign (request 0 k msg)))) z B =
    .pure (((none, [.release []]), ({ m with spent := insert (2, 0) m.spent } : Machine).set n (Run.online 2 0 msg none [])), z,
      ((B.act bad 0 (.follow 2)).2.act bad 0 (.send (spot 0 0 k msg [.loaded D dw]).at v)).2) := by
  have : m.step 0 n (.inl (.sign (request 0 k msg))) = ({ m with spent := insert (2, 0) m.spent } : Machine).online 0 n 2 0 msg none [] :=
    if_pos ⟨⟨_, R.loaded, rfl, rfl⟩, o⟩
  rw [this, Machine.online, show ({ m with spent := insert (2, 0) m.spent } : Machine).loaded 2 = _ from R.loaded]
  exact ⟨_, (run_ora ..).trans ((run_act ..).trans (run_send _ rfl _))⟩
attribute [local irreducible] pick in
theorem s₁ : ∃ v : Pick → Val, Run0 e g 0 ((m.set n (Run.online 2 0 msg none [])).step 0 n (.inr (.W 0))) z B =
    (pickAt g k msg (unpack 0)).elim (.pure (((none, []), m.set n none), z, B)) fun p =>
      .pure (((none, []), m.set n (Run.online 2 0 msg p [.W 0])), z, (B.act bad 0 (.send (spot 0 0 k msg [.W 0, .loaded D dw]).at (v p))).2) := by
  simp only [Machine.step, set_runs]
  rw [Machine.online, show (m.set n _).loaded 2 = _ from R.loaded]
  refine ⟨fun p => Field.v.of (∑ j, vCoef ρ₀ p.c D.1 j * ((m.got 2 false).batch.2.2 0).2.1 j + vConst ρ₀ p.c D.1), (run_ora ..).trans ((law_then (law_digest (fun _ _ => rfl) ..) _).trans ?_)⟩
  simp only [Attempt.openV, LawfulMonad.bind_assoc, pure_bind]
  refine (law_then (law_pick (fun _ _ => rfl) ..) _).trans ?_
  rw [show ∀ (f : Fetched) a b c d, (f.attempt a b c d).pub = pubDigits b c (f.pub d) from fun _ _ _ _ _ => rfl,
    show (m.set n _).got = m.got from rfl, R.pub, Witness.pub_zero, add_zero,
    show Hop.eval g (pick _ _ _ _) = pickAt g k msg (unpack 0) by simp only [pickAt, Core.pickOn, Hop.eval_bind, Hop.eval_call]]
  cases pickAt g k msg (unpack 0)
  · exact congrArg (fun m => PMF.pure (((none, []), m), z, B)) (set_set ..)
  · rename_i p
    refine (run_send (Field.v.of (∑ j, vCoef ρ₀ p.c D.1 j * ((m.got 2 false).batch.2.2 0).2.1 j + vConst ρ₀ p.c D.1)) ?_ _).trans (by rw [set_set]; rfl)
    rw [first_i]; rfl
theorem s₂ (p : Pick) : ∃ v, Run0 e g 0 ((m.set n (Run.online 2 0 msg p [.W 0])).step 0 n (.inr (.v 0))) z B =
    .pure (((none, []), m.set n (Run.online 2 0 msg p [.v 0, .W 0])), z, (B.act bad 0 (.send (spot 0 0 k msg [.v 0, .W 0, .loaded D dw]).at v)).2) := by
  simp only [Machine.step, set_runs]
  rw [Machine.online, show (m.set n _).loaded 2 = _ from R.loaded]
  exact ⟨_, (run_ora ..).trans ((run_send _ rfl _).trans (by beta_reduce; rw [set_set]; rfl))⟩
theorem s₃ (p : Pick) : Run0 e g 0 ((m.set n (Run.online 2 0 msg p [.v 0, .W 0])).step 0 n (.inr (.sum 0))) z B =
    .pure (((none, []), m.set n none), z, (B.act bad 0 (.send (last k D dw msg).at (Field.z.of (reply₄ m p.c)))).2) := by
  simp only [Machine.step, set_runs]
  rw [Machine.online, show (m.set n _).loaded 2 = _ from R.loaded]
  refine (run_ora ..).trans ((run_send _ ?_ _).trans (by rw [set_set]; rfl))
  simp only [Attempt.respond, Fetched.attempt, first_i]
  rw [show (bat 0 0 k).weight Fq 0 = 2 from lagrange_two Fq]; rfl
end
theorem idle {y} (h : m.runs n = none) : Run0 e g 0 (m.step 0 n (.inr y)) z B = .pure (((none, []), m), z, B) := by
  simp only [Machine.step, h]; rfl
theorem yields_oracles {α : Type} {p : Prog Oracle Oracle.Answer (Option α)} (h : NoDraw p) : Yields g (oracles p) c (Hop.eval g p) (· = c) := yields_plain h
attribute [local irreducible] Core.pickOn oracles in
theorem yields_pick {w} : Yields g (oracles (Core.pickOn call k msg w)) c (pickAt g k msg w) (· = c) := by
  unfold pickAt; exact yields_oracles (noDraw_pickOn ..)
/-- The last round of a run that has ended. -/
theorem yields_ended {α : Type} {f : _ → Relay e α} (A : At c cmds notes 0 m w (z, B)) (h : m.runs n = none) (F : B.sent (last k D dw msg).at 0 = none) :
    Yields g (round 0 n (.inr (.sum 0)) (last k D dw msg) >>= f) c none fun _ => True :=
  Yields.stop (Q := fun _ => True) ((yields_go A .inr (idle h)).bind fun _ A =>
    (yields_sum A _ ((look_sum (owns₂ good0 _ _)).trans F)).mono fun _ _ => trivial) fun _ _ => ⟨rfl, trivial⟩
attribute [local irreducible] pickAt Core.pickOn oracles in
theorem must_answer (A : At c cmds notes 0 m w (z, B)) (R : Ready k D dw m) (new : ∀ t, (0, n, t) ∉ cmds) (F : B.sent (last k D dw msg).at 0 = none)
    (o : keeps = true → (2, 0) ∉ m.spent) :
    Must g (answer k (.loaded D dw) n msg) c fun r c' => r = (pickAt g k msg (unpack 0)).map (fun p => (p.c, reply₄ m p.c)) ∧ (r ≠ none →
      ∃ B' sp, (2, 0) ∈ sp ∧ At c' ((0, n, .sign (request 0 k msg)) :: cmds) ((0, n, .release []) :: notes) 0 (({ m with spent := sp } : Machine).set n none) w (z, B') ∧
        ∀ msg', msg' ≠ msg → B'.sent (last k D dw msg').at 0 = B.sent (last k D dw msg').at 0) := by
  obtain ⟨sp, hm, o⟩ : ∃ sp, memory keeps (.inl (.sign (request 0 k msg))) m = { m with spent := sp } ∧ (2, 0) ∉ sp := by
    cases keeps; exacts [⟨∅, rfl, id⟩, ⟨m.spent, rfl, o rfl⟩]
  have R₀ : Ready k D dw { m with spent := sp } := ⟨R.1, R.2⟩
  have R₁ : Ready k D dw { m with spent := insert (2, 0) sp } := ⟨R.1, R.2⟩
  have ne (msg' L) (h : L.length < 4) : (last k D dw msg').at ≠ (spot 0 0 k msg L).at := fun e => by
    have := congrArg (·.1.view.length) e; simp [Place.at] at this; omega
  obtain ⟨v₀, h₀⟩ := s₀ (e := e) (g := g) (n := n) (msg := msg) z B R₀ o
  refine (yields_go A (.inl new fun _ _ _ _ _ e => by cases e; rfl) ((congrArg (fun m => Run0 e g 0 (Machine.step 0 n m _) z B) hm).trans h₀)).bind fun _ A => ?_
  generalize hB : (Board.act (ρ := rounds) bad 0 (.send _ v₀) _).2 = B₁ at A
  have F₁ (msg') : B₁.sent (last k D dw msg').at 0 = B.sent (last k D dw msg').at 0 := hB ▸ sent_other (ne _ _ (by simp)) _
  obtain ⟨v₁, h₁⟩ := s₁ (e := e) (g := g) (n := n) (msg := msg) z B₁ R₁
  cases hp : pickAt g k msg (unpack 0) with
  | none =>
    rw [hp] at h₁
    exact (yields_go A .inr h₁).bind fun _ A => (yields_go A .inr (idle (set_runs ..))).bind fun _ A =>
      Must.mono (yields_ended A (set_runs ..) ((F₁ _).trans F)) fun _ _ h => ⟨h.1, fun x => absurd h.1 x⟩
  | some p =>
    rw [hp] at h₁
    refine (yields_go A .inr h₁).bind fun _ A => ?_
    generalize hB : (Board.act (ρ := rounds) bad 0 (.send _ (v₁ p)) _).2 = B₂ at A
    have F₂ (msg') : B₂.sent (last k D dw msg').at 0 = B.sent (last k D dw msg').at 0 := hB ▸ (sent_other (ne _ _ (by simp)) _).trans (F₁ _)
    obtain ⟨v₂, h₂⟩ := s₂ (e := e) (g := g) (n := n) (msg := msg) z B₂ R₁ p
    refine (yields_go A .inr h₂).bind fun _ A => ?_
    generalize hB : (Board.act (ρ := rounds) bad 0 (.send _ v₂) _).2 = B₃ at A
    have F₃ (msg') : B₃.sent (last k D dw msg').at 0 = B.sent (last k D dw msg').at 0 := hB ▸ (sent_other (ne _ _ (by simp)) _).trans (F₂ _)
    refine Yields.bind (a := (0, Field.z.of (reply₄ m p.c))) ((yields_go A .inr (s₃ z B₃ R₁ p)).bind fun _ A =>
      yields_sum A _ ((look_sum (owns₂ good0 _ _)).trans (sent_self (owns₂ good0 _ _) ((F₃ _).trans F) _))) fun _ A => ?_
    refine Yields.bind (a := p) (hp ▸ yields_pick) ?_
    rintro _ rfl
    refine Must.pure ⟨by rw [Field.of_self]; rfl, fun _ => ⟨_, _, Set.mem_insert .., A, fun msg' h => (sent_other (fun e => h ?_) _).trans (F₃ _)⟩⟩
    simpa [Place.at] using congrArg (·.1.attempt) e
/-- A party that keeps its spent attempts gives no second answer. -/
theorem yields_refused {c : Cfg true e} (A : At c cmds notes 0 m w (z, B)) (new : ∀ t, (0, n, t) ∉ cmds) (F : B.sent (last k D dw msg).at 0 = none)
    (o : (2, 0) ∈ m.spent) (h : m.runs n = none) : Yields g (answer k (.loaded D dw) n msg) c none fun _ => True :=
  (yields_go (o := none) (l := []) (m' := m) (z' := z) (B' := B) A (.inl new fun _ _ _ _ _ e => by cases e; rfl)
    (congrArg (Run0 e g 0 · z B) (if_neg fun x => x.2 o))).bind fun _ A => (yields_go A .inr (idle h)).bind fun _ A =>
      (yields_go A .inr (idle h)).bind fun _ A => yields_ended A h F

/-! ## The algebra -/
theorem embed_sub (a b : Vec 5 Fq) (y : Vec 5 Fp) : (fun k => (((embed a + y) k - (embed b + y) k).valMinAbs : Fq)) = a - b := funext fun k => by
  have := ZMod.val_lt (a k); have := ZMod.val_lt (b k)
  have e : (embed a + y) k - (embed b + y) k = (((a k).val - (b k).val : ℤ) : Fp) := by simp [embed]
  rw [e, valMinAbs_mid (by rw [abs_le]; unfold q at *; omega)]; simp
theorem solves {c c' : Poly} (h : c ≠ c') (hc : ∑ j, |c j| ≤ 49) (hc' : ∑ j, |c' j| ≤ 49) {s₁ dq : Vec 5 ℤ} (hs : size s₁ ≤ 4) (Y : Vec 5 Fq) (y : Vec 5 Fp) :
    invFun (scale (c - c')) (centred ((fun k => (((embed (Y + scale c (modq s₁ + modq dq)) + y) k -
      (embed (Y + scale c' (modq s₁ + modq dq)) + y) k).valMinAbs : Fq)) - scale (c - c') (modq dq))) = s₁ := by
  have d : ∑ j, |(c - c') j| ≤ (98 : ℕ) := (sum_le_sum fun j _ => abs_sub (c j) (c' j)).trans (by rw [sum_add_distrib]; omega)
  rw [embed_sub, add_sub_add_left_eq_sub, ← sub_scale, scale_add, add_sub_cancel_right, ← modq_scale,
    centred_modq _ ((size_scale_le d _).trans (by unfold q; omega))]
  exact leftInverse_invFun (fun _ _ => Resets.scale_cancel (sub_ne_zero.2 h)) _
end MoulinUnaided.Controls.Forged
