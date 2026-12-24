import Refine.GraupelReshare.Proof.SignSeat
/-! # Steps of signing in the game across resharing -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
namespace Deployment
variable (D : Deployment) (W : Tables)
variable {s : Seat D.L} {m : D.Machine} {x : D.model.State} {w : D.Record} {started : ℕ → Prop} {r : ℕ}
  {y : Command D.τ ⊕ Input ⊕ Msg Capsule} {next : Output ⊕ Reply Capsule → D.Record}
open GameSign
/-- The step of the machine of signing, and what the whole machine makes of it. -/
def raw (ek : Seat D.L → Capsule) (s : Seat D.L) (r : ℕ) (z : Command _root_.Graupel.types ⊕ Option Bytes) (seed : Seed)
    (g : Refine.Graupel.Machine D.Eng D.Blk D.Att) :
    (Option Bytes × List (Note _root_.Graupel.types)) × Refine.Graupel.Machine D.Eng D.Blk D.Att :=
  (D.signer W ek s.1).step (D.X W).toExt r z seed g
def signOut (s : Seat D.L) (r : ℕ) (z : Command _root_.Graupel.types ⊕ Option Bytes) (seed : Seed) (m : D.Machine) : D.Outcome :=
  let y := D.raw W m.ek s r z seed m.sign
  ((y.1.1, y.1.2.filterMap fun | .release v => some (.release v) | _ => none), { m with sign := y.2 })
theorem model_refused (hy : action x.1 y = none ∨ x.1.held = none ∧ ∃ z, action x.1 y = some (.sign z)) (seed : Seed) :
    D.modelStep W x r y seed = ((.inr .refused, []), x) := by
  rcases hy with hy | ⟨hh, z, hy⟩
  · simp only [modelStep, Core.step, hy]; rfl
  · simp only [modelStep, Core.step, hy, hh]; rfl
theorem model_sign {st : State D.E} {z : Input} (hh : x.1.held = some st) (hy : action x.1 y = some (.sign z)) (seed : Seed) :
    let v := value (answers W.signing D.F.base x.2.1.held) seed (_root_.Graupel.step st r z)
    D.modelStep W x r y seed = ((.inl v.1, Reshare.notes x.1.table.pk (.inl v.1 : Output ⊕ Reply Capsule)),
      { x.1 with held := some v.2 }, x.2.1, x.2.2) := by
  simp only [modelStep, Core.step, hy, hh, Option.elim, serve_map, value_map]
  rw [via_signing]
  rfl
theorem signer_model (ek : Seat D.L → Capsule) (st : State D.E) (K : Party → Key) {z' : Command _root_.Graupel.types ⊕ Input}
    {z₀ : Input} (h1 : input (withKeys st K).secrets z' = some z₀) (seed : Seed) :
    let v := value (answers W.signing D.F.base K) seed (_root_.Graupel.step st r z₀)
    (D.signer W ek s.1).modelStep W.signing (withKeys st K) r z' seed = ((v.1, _root_.Graupel.notes v.1), withKeys v.2 K) := by
  unfold Refine.Graupel.Deployment.modelStep
  erw [h1]
  exact congrArg (fun y : Output × State D.E => ((y.1, _root_.Graupel.notes y.1), y.2)) (step_keys _ seed st K r z₀)
theorem empty_out (h : D.SeatRel W s m x w started) (hh : x.1.held = none) (z) (seed : Seed) :
    D.signOut W s r z seed m = ((none, []), m) := by
  obtain ⟨-, a, b, c⟩ := h.unheld hh
  have : D.raw W m.ek s r z seed m.sign = ((none, []), m.sign) := 
    step_empty (D.signer W m.ek s.1) _ r z seed m.sign a (b r).1 fun rid => (c rid).1
  simp only [signOut, this]; rfl
theorem same_refused (h : D.SeatRel W s m x w started) (cs) (hn : next (.inr .refused) = { w with commands := cs })
    {f g} (hf : ∀ seed, f seed = ((none, []), m)) (hg : ∀ seed, g seed = ((.inr .refused, []), x)) :
    Coupled (D.Same W s r w started next) 1 0 ((unif Seed).map f) ((unif Seed).map g) := by
  refine Coupled.map ((Coupled.refl _).mono (fun a b _ => ?_) le_rfl le_rfl)
  rw [hf, hg]
  exact ⟨rfl, hn ▸ seat_mono h (fun q hq => by by_cases e : q = r <;> simp [e, hq]) cs⟩
/-- Both machines of signing take a step. -/
theorem sign_forward (h : D.SeatRel W s m x w started) (hP : Parties) {st : State D.E} (hh : x.1.held = some st)
    (hr : w.runs s r = none) (z : Command _root_.Graupel.types ⊕ Option Bytes) (z' : Command _root_.Graupel.types ⊕ Input)
    (hz : Refine.Graupel.Deployment.Forwarded (w.sign s.1) s.2 started ((w.sign s.1).run s.2) r z z') :
    Coupled (fun (a : D.Outcome) (b : (Output × List (Note _root_.Graupel.types)) × State D.E) =>
      a.1 = (reply ((w.sign s.1).run s.2 r).signers b.1.1, b.1.2.filterMap fun | .release v => some (.release v) | _ => none) ∧
      ∀ st' cs, b.2 = withKeys st' x.2.1.held → D.SeatRel W s a.2 ({ x.1 with held := some st' }, x.2.1, x.2.2)
        (Record.signing { w with commands := cs } s (·.next s.2 r z' b.1.1)) (update started r True)) 1 0
      ((unif Seed).map (D.signOut W s r z · m))
      ((unif Seed).map ((D.signer W w.pub.2 s.1).modelStep W.signing (withKeys st x.2.1.held) r z')) := by
  obtain ⟨a, b, c, hp, f⟩ := h.held st hh
  have key := ((D.signer W w.pub.2 s.1).step_forward W.signing hP _ _ _ _ _ _ hp r z z' (w.sign s.1) s.2 rfl rfl hz
    (h.file.trans (congrArg _ b.symm))).of_map
  refine Coupled.map (key.mono (fun u u' e => ?_) le_rfl le_rfl)
  rw [signer_X] at e
  obtain ⟨e1, e2⟩ := e
  have ek : D.raw W m.ek s r z u m.sign = D.raw W w.pub.2 s r z u m.sign := by rw [h.ek.2]
  have e1' : (D.raw W w.pub.2 s r z u m.sign).1 = _ := e1
  unfold signOut
  rw [ek]
  refine ⟨by dsimp only; rw [e1'], fun st' cs e => ?_⟩
  exact seat_of_party h hh (fun q hq => by by_cases e : q = r <;> simp [e, hq]) cs _ _ (e ▸ e2) (step_share ..)
    (Refine.Graupel.Deployment.next_file ..) fun q hq =>
      (Refine.Graupel.Deployment.next_other _ _ _ _ _ q fun e => hq (e ▸ hr)).trans (h.either q hq)
/-- The same, against the model across resharing. -/
theorem sign_same (h : D.SeatRel W s m x w started) (hP : Parties) {st : State D.E} (hh : x.1.held = some st)
    (hr : w.runs s r = none) (z : Command _root_.Graupel.types ⊕ Option Bytes) (z' : Command _root_.Graupel.types ⊕ Input)
    (hz : Refine.Graupel.Deployment.Forwarded (w.sign s.1) s.2 started ((w.sign s.1).run s.2) r z z') {z₀ : Input}
    (h1 : input (withKeys st x.2.1.held).secrets z' = some z₀) (h2 : action x.1 y = some (.sign z₀)) (cs)
    (hn : ∀ o, next (.inl o) = Record.signing { w with commands := cs } s (·.next s.2 r z' o)) :
    Coupled (D.Same W s r w started next) 1 0 ((unif Seed).map (D.signOut W s r z · m)) ((unif Seed).map (D.modelStep W x r y)) := by
  refine Coupled.map ((D.sign_forward W h hP hh hr z z' hz).of_map.mono (fun u u' e => ?_) le_rfl le_rfl)
  rw [D.signer_model W _ st _ h1] at e
  rw [Same, D.model_sign W hh h2, hn]
  refine ⟨e.1.trans (Prod.ext rfl ?_), e.2 _ cs rfl⟩
  dsimp only
  generalize (value _ u' (_root_.Graupel.step st r z₀)).1 = o
  cases o <;> rfl

theorem action_of (h : D.SeatRel W s m x w started) (c : Command D.τ) (hc : D.request w.pub.1.pk c = none) :
    (D.signed w.pub.1.pk s c = none ∧ action x.1 (.inl c : _ ⊕ Input ⊕ Msg Capsule) = none) ∨
    ∃ c' z, D.signed w.pub.1.pk s c = some c' ∧ action x.1 (.inl c : _ ⊕ Input ⊕ Msg Capsule) = some (.sign z) ∧
      ∀ p : Secrets, p.table = w.pub.1 → p.T = D.L.t s.1 → p.N = D.L.n s.1 → input p (.inl c') = some z := by
  rcases c with _ | ⟨k, new, _ | ⟨S, d⟩⟩ | ⟨k, S, msg, (_ | ⟨rid, I⟩) | _⟩ | _ | ((t | _) | _)
  all_goals first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨_, _, rfl, rfl, fun _ _ _ _ => rfl⟩ | skip
  · refine .inl ⟨rfl, ?_⟩
    simp only [request, ite_eq_right_iff, reduceCtorEq, imp_false] at hc
    simp only [action, h.table]
    exact if_neg hc
  · simp only [signed, action, h.table, h.seat]
    split
    · exact .inr ⟨_, _, rfl, rfl, fun p a b c => by simp only [input, a, b, c, if_true]⟩
    · exact .inl ⟨rfl, rfl⟩

/-- A command that names no request to reshare. -/
theorem sign_command (h : D.SeatRel W s m x w started) (hP : Parties) (c : Command D.τ) (hs : ¬ started r)
    (hc : D.request w.pub.1.pk c = none) (ha : act w s r (.inl c) = .forward y next) :
    Coupled (D.Same W s r w started next) 1 0 ((unif Seed).map (D.step W s r (.inl c) · m)) ((unif Seed).map (D.modelStep W x r y)) := by
  have hr := (h.fresh r hs).2.2
  have code (seed : Seed) : D.step W s r (.inl c) seed m =
      (D.signed w.pub.1.pk s c).elim ((none, []), m) fun c' => D.signOut W s r (.inl c') seed m := by
    simp only [step, h.loaded, hc, Option.elim_none]; rfl
  simp only [code, act] at ha ⊢
  split_ifs at ha with h1 h2 <;> obtain ⟨rfl, rfl⟩ := Act.forward.inj ha
  · rcases D.action_of W h c hc with ⟨e1, e2⟩ | ⟨c', z, e1, e2, e3⟩ <;> simp only [e1, Option.elim]
    · exact D.same_refused W h _ rfl (fun _ => rfl) (D.model_refused W (.inl e2))
    cases hh : x.1.held with
    | none => exact D.same_refused W h _ rfl (D.empty_out W h hh _) (D.model_refused W (.inr ⟨hh, _, e2⟩))
    | some st =>
      obtain ⟨a, b, -, hp, -⟩ := h.held st hh
      exact D.sign_same W h hP hh hr (.inl c') (.inl c') ⟨hs, by rw [if_pos (h2.2 c' e1)]⟩ (e3 _ b hp.dealt.T hp.dealt.N) e2 _
        fun _ => rfl
  · obtain ⟨c', e1, hn⟩ : ∃ c', D.signed w.pub.1.pk s c = some c' ∧ ¬ Refine.Graupel.Deployment.Passes (w.sign s.1) s.2 c' := by
      by_contra! hn
      exact h2 ⟨fun q hq => by simp [hc] at hq, hn⟩
    simp only [e1, Option.elim]
    have dummy := D.model_refused W (x := x) (r := r) (y := .inl (.other (.inr (∅, 0)))) (.inl rfl)
    cases hh : x.1.held with
    | none => exact D.same_refused W h _ rfl (D.empty_out W h hh _) dummy
    | some st =>
      refine Coupled.map ((D.sign_forward W h hP hh hr (.inl c') _ ⟨hs, by rw [if_neg hn]⟩).of_map.mono (fun u u' e => ?_)
        le_rfl le_rfl)
      have e2 := e.2 st (c :: w.commands) rfl
      have ex : ({ x.1 with held := some st }, x.2.1, x.2.2) = x := by rw [← hh]; rfl
      have ew : Record.signing { w with commands := c :: w.commands } s (·.next s.2 r (.inl (.other (.inr (0, ∅)))) .refused) =
          { w with commands := c :: w.commands } := by
        simp only [Record.signing, Refine.Graupel.Deployment.Record.next, update_eq_self]
      rw [Same, dummy]
      exact ⟨e.1, ew ▸ ex ▸ e2⟩

theorem decode_input (ph : Refine.Graupel.Deployment.Phase) (b : Bytes) (p : Secrets) (c : Core D.E D.L) :
    input p (.inr (Refine.Graupel.Deployment.decode ph b)) = some (Refine.Graupel.Deployment.decode ph b) ∧
    action (EK := Capsule) (CT := Capsule) c (.inr (.inl (Refine.Graupel.Deployment.decode ph b))) =
      some (.sign (Refine.Graupel.Deployment.decode ph b)) := by
  cases ph <;> exact ⟨rfl, rfl⟩
theorem held_of (h : D.SeatRel W s m x w started) (hp : (w.sign s.1).run s.2 r ≠ .idle) : ∃ st, x.1.held = some st :=
  Option.ne_none_iff_exists'.1 fun e => hp ((h.unheld e).2.2.1 r).2
/-- Bytes for a run of signing. -/
theorem sign_bytes (h : D.SeatRel W s m x w started) (hP : Parties) (b : Bytes) (_hs : started r) (hr : w.runs s r = none)
    (ha : act w s r (.inr (.bytes b)) = .forward y next) :
    Coupled (D.Same W s r w started next) 1 0 ((unif Seed).map (D.step W s r (.inr (.bytes b)) · m)) ((unif Seed).map (D.modelStep W x r y)) := by
  have code (seed : Seed) : D.step W s r (.inr (.bytes b)) seed m = D.signOut W s r (.inr (some b)) seed m := by
    simp only [step, runs_idle h hr]; rfl
  simp only [code, act, hr] at ha ⊢
  split_ifs at ha with h1 h2
  obtain ⟨rfl, rfl⟩ := Act.forward.inj ha
  rw [not_or, not_lt] at h2
  obtain ⟨st, hh⟩ := D.held_of W h h2.1
  exact D.sign_same W h hP hh hr (.inr (some b)) _ ⟨h2.1, h2.2, rfl⟩ (D.decode_input _ _ _ x.1).1 (D.decode_input _ _ st.secrets _).2
    w.commands fun _ => rfl
/-- A time-out or bytes that the relay answers itself, outside the runs of resharing. -/
theorem sign_silent (h : D.SeatRel W s m x w started) (hP : Parties) (z : Sent) (hz : ∀ d, z ≠ .offer d) (hr : w.runs s r = none)
    {w' : D.Record} (ha : act w s r (.inr z) = .silent w') (seed : Seed) :
    (D.step W s r (.inr z) seed m).1 = (none, []) ∧ D.SeatRel W s (D.step W s r (.inr z) seed m).2 x w' started := by
  have same : Record.signing w s (fun u => u) = w := by simp only [Record.signing, update_eq_self]
  have main (z' : Option Bytes) (f : Refine.Graupel.Deployment.Record → Refine.Graupel.Deployment.Record)
      (hx : (w.sign s.1).run s.2 r = .idle ∨ z' = none ∨ ∃ y, z' = some y ∧ Usize.max < y.length + 321)
      (hf : f (w.sign s.1) = quiet (w.sign s.1) s.2 r ((w.sign s.1).run s.2 r) z') :
      (D.signOut W s r (.inr z') seed m).1 = (none, []) ∧ D.SeatRel W s (D.signOut W s r (.inr z') seed m).2 x (w.signing s f) started := by
    cases hh : x.1.held with
    | none =>
      rw [D.empty_out W h hh, Record.signing, hf, ((h.unheld hh).2.2.1 r).2, quiet, update_eq_self]
      exact ⟨rfl, h⟩
    | some st =>
      obtain ⟨e1, e2⟩ := step_quiet (D.signer W w.pub.2 s.1) hP _ _ (h.held st hh).2.2.2.1 r z' seed hx
      rw [signer_X] at e1 e2
      have ex : ({ x.1 with held := some st }, x.2.1, x.2.2) = x := by rw [← hh]; rfl
      have ek : D.raw W m.ek s r (.inr z') seed m.sign = D.raw W w.pub.2 s r (.inr z') seed m.sign := by rw [h.ek.2]
      have e1' : (D.raw W w.pub.2 s r (.inr z') seed m.sign).1 = _ := e1
      unfold signOut
      rw [ek, Record.signing, hf]
      refine ⟨by dsimp only; rw [e1']; rfl, ?_⟩
      have := seat_of_party h hh (fun _ => id) w.commands _ _ e2 (step_share ..) (quiet_frame ..).1 fun q hq =>
        ((quiet_frame ..).2 q fun e => hq (e ▸ hr)).trans (h.either q hq)
      rw [ex] at this
      exact this
  rcases z with b | _ | d
  · have code : D.step W s r (.inr (.bytes b)) seed m = D.signOut W s r (.inr (some b)) seed m := by
      simp only [step, runs_idle h hr]; rfl
    simp only [act, hr] at ha
    split_ifs at ha with h1 h2
    obtain rfl := Act.silent.inj ha
    rw [code]
    exact same ▸ main (some b) _ (h2.imp id fun e => .inr ⟨b, rfl, e⟩) (by cases (w.sign s.1).run s.2 r <;> rfl)
  · have code : D.step W s r (.inr .timeout) seed m = D.signOut W s r (.inr none) seed m := by
      simp only [step, runs_idle h hr]; rfl
    simp only [act, hr] at ha
    split_ifs at ha with h1
    obtain rfl := Act.silent.inj ha
    rw [code]
    exact main none _ (.inr (.inl rfl)) (by cases (w.sign s.1).run s.2 r <;> rfl)
  · exact (hz d rfl).elim

/-- A message of signing is forwarded for bytes in a run of signing alone. -/
theorem forwarded_input {z : Sent} {u : Input} (ha : act w s r (.inr z) = .forward (.inr (.inl u)) next) :
    ∃ b, z = .bytes b ∧ w.runs s r = none ∧ (w.sign s.1).run s.2 r ≠ .idle ∧
      u = Refine.Graupel.Deployment.decode ((w.sign s.1).run s.2 r) b ∧
      next = fun y => y.getLeft?.elim w fun y => w.signing s (·.next s.2 r (.inr u) y) := by
  simp only [act] at ha
  split_ifs at ha with h1
  split at ha
  any_goals cases ha
  · split_ifs at ha
    rename_i q me round _ _
    cases e : some' (D.Due q me ‹Bytes› round) <;> rw [e] at ha <;> cases ha
  · split_ifs at ha with h2
    obtain ⟨e, rfl⟩ := Act.forward.inj ha
    obtain rfl := Sum.inl.inj (Sum.inr.inj e)
    exact ⟨_, rfl, ‹_›, fun e => h2 (.inl e), rfl, rfl⟩
theorem model_left (h : D.SeatRel W s m x w started) {st : State D.E} (hh : x.1.held = some st) (u : Input) (b : Bytes)
    (hu : u = Refine.Graupel.Deployment.decode ((w.sign s.1).run s.2 r) b) (seed : Seed) {o : Output}
    (hy : (D.modelStep W x r (.inr (.inl u)) seed).1.1 = .inl o) :
    ((D.signer W w.pub.2 s.1).modelStep W.signing (withKeys st x.2.1.held) r (.inr u) seed).1.1 = o := by
  subst hu
  rw [D.model_sign W hh (D.decode_input _ _ st.secrets _).2] at hy
  rw [D.signer_model W _ st _ (D.decode_input _ _ _ x.1).1]
  exact Sum.inl.inj hy
/-- The openers that the model answers are those that the bytes encode. -/
theorem openers_bytes (h : D.SeatRel W s m x w started) {z : Sent} {o v} {seed : Seed}
    (ha : act w s r (.inr z) = .forward (.inr (.inl (.openers o))) next)
    (hy : (D.modelStep W x r (.inr (.inl (.openers o))) seed).1.1 = .inl (.valueShares v)) : z = .bytes (byParty o) := by
  obtain ⟨b, rfl, -, hp, e, -⟩ := D.forwarded_input ha
  obtain ⟨st, hh⟩ := D.held_of W h hp
  rw [Refine.Graupel.Deployment.decode_openers _ _ (h.held st hh).2.2.2.1 e.symm (D.model_left W h hh _ b e seed hy)]
/-- The values that the model answers are those that the bytes encode, and the run is then over. -/
theorem values_bytes (h : D.SeatRel W s m x w started) {z : Sent} {v u} {seed : Seed}
    (ha : act w s r (.inr z) = .forward (.inr (.inl (.values v))) next)
    (hy : (D.modelStep W x r (.inr (.inl (.values v))) seed).1.1 = .inl (.responseShares u)) : z = .bytes (valuesBytes v) ∧
      ((next (.inl (.responseShares u))).sign s.1).run s.2 r = .idle ∧ (next (.inl (.responseShares u))).runs s r = none := by
  obtain ⟨b, rfl, hr, hp, e, rfl⟩ := D.forwarded_input ha
  obtain ⟨st, hh⟩ := D.held_of W h hp
  obtain ⟨rfl, t, rid, I, hph⟩ :=
    Refine.Graupel.Deployment.decode_values _ _ (h.held st hh).2.2.2.1 e.symm (D.model_left W h hh _ b e seed hy)
  exact ⟨rfl, by simp [Record.signing, Refine.Graupel.Deployment.Record.next, hph], hr⟩
end Deployment
end Refine.GraupelReshare
