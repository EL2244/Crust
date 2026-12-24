import Gyre.Records.Proof.Defs
import Gyre.Engine.Proof.Safe
import Common.Tools.Law
/-! # What a move leaves unchanged -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {p : Setup} {π : Primitives}

theorem lv_bind {P : α → Prop} {P' : β → Prop} {c : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P c)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem lv_true (c : Prog Q R α) : Leaves (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem lv_seq {P' : β → Prop} (c : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P' (f a)) : Leaves P' (c >>= f) :=
  lv_bind (lv_true c) fun a _ => hf a
theorem lv_map {P' : β → Prop} (c : Prog Q R α) {f : α → β} (hf : ∀ a, P' (f a)) : Leaves P' (f <$> c) := lv_seq c hf
theorem lv_map' {P' : β → Prop} {c : Prog Q R α} {f : α → β} (h : Leaves (fun a => P' (f a)) c) : Leaves P' (f <$> c) :=
  lv_bind h fun _ h => h
theorem lv_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem lv_mono {P P' : α → Prop} {c : Prog Q R α} (h : Leaves P c) (i : ∀ a, P a → P' a) : Leaves P' c := by
  simpa using lv_bind (f := pure) h i
theorem lv_ite {P : α → Prop} {c : Prop} [Decidable c] {a b : Prog Q R α} (ha : c → Leaves P a) (hb : ¬ c → Leaves P b) :
    Leaves P (if c then a else b) := by split; exacts [ha ‹_›, hb ‹_›]
theorem lv_serve {P : α → Prop} {c : Prog Q R α} (h : Leaves P c) (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (c.serve g s) := by
  induction c generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact lv_seq (g x s) fun r => ih r.1 (h r.1) r.2

/-- The parts of a process that only dealing sets. -/
structure Proc.Keeps (x y : Proc p π) : Prop where
  (party : y.party = x.party) (job : y.job = x.job) (spare : y.spare = x.spare) (members : y.members = x.members)
  (out : y.out = x.out) (own : y.own = x.own) (said : ∀ c ∈ x.said, c ∈ y.said) (coins : y.coins = x.coins) (mine : y.mine = x.mine)
  (slot : y.slot = x.slot)
/-- A move other than dealing changes one process in its other parts, or starts a new one. -/
def State.Frame (n : ℕ) (s t : State p π) : Prop :=
  t.procs = s.procs ∨ (∃ x y, s.procs[n]? = some x ∧ t.procs = s.procs.set n y ∧ x.Keeps y) ∨
    ∃ y, t.procs = s.procs ++ [y] ∧ y.members = none ∧ y.own = none ∧
      (y.party, y.job.purpose, y.job.record.keys y.party) ∈ s.seeds ∧ s.procs.length < p.procs
theorem Drawn.slot_some {σ : Drawn p π} {P b} (h : σ.slot P = some b) : ∃ x, σ[b.val]? = some x ∧ P x := by
  simpa using List.find?_some h
theorem Drawn.slot_none {σ : Drawn p π} {P} (h : σ.slot P = none) (b : Slot π) {x} (hx : σ[b.val]? = some x) : ¬ P x := fun hp => by
  simpa [hx, hp] using List.find?_eq_none.1 h b (List.mem_finRange b)
theorem Drawn.slot_eq {σ : Drawn p π} {y b} (h : σ.slot (· = y) = some b) : σ[b.val]? = some y :=
  let ⟨_, a, e⟩ := Drawn.slot_some h; e ▸ a
variable (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem drive_draw (i u) (s : State p π) : drive enc Γ H E (.draw i u) s =
    if h : i ∉ p.C ∧ (∀ x ∈ s.seeds, ¬ (x.1 = i ∧ x.2.1 = u)) ∧ s.seeds.length < π.slots then
      use (.key ⟨s.seeds.length, h.2.2⟩) >>= fun (ek : π.kem.EK) => use (.sign i (enc (.link u ek))) >>= fun (σ : Option π.sig.Sig) =>
        pure ({ ek := some ek, sigs := fun _ => σ }, { s with seeds := s.seeds ++ [(i, u, ek)] })
    else pure ({}, s) := rfl
theorem drive_start (i job links) (s : State p π) : drive enc Γ H E (.start i job links) s =
    (s.seeds.slot (· = (i, job.purpose, job.record.keys i))).elim (pure ({}, s)) fun b =>
      job.fresh.elim (pure True) (fun x => checkRecord enc x.1 x.2 links) >>= fun ok =>
        if s.procs.length < p.procs ∧ ok ∧ job.com.Ok ∧ i ∈ job.com.members ∧ ∀ n ∈ job.name, (s.stored i n).isSome then
          closed π.kem.keygen >>= fun e => use (.sign i (enc (.hello s.procs.length job e.1))) >>= fun (σ : Option π.sig.Sig) =>
            pure ({ ek := some e.1, sigs := fun _ => σ },
              { s with procs := s.procs ++ [⟨i, job, b, e, none, 0, 0, none, 0, ∅, fun _ => none, 0, none, false, []⟩] })
        else pure ({}, s) := by
  simp only [drive]
  cases s.seeds.slot _ <;> rfl
/-- The moves that are steps of a process in its batch. -/
def Move.Steps : Move p π → Prop | .enrol .. | .draw .. | .start .. | .receive .. | .deal .. | .status .. => False | _ => True
theorem drive_steps {mv : Move p π} (h : mv.Steps) (s : State p π) : drive enc Γ H E mv s = (s.procs[mv.proc]?).elim (pure ({}, s)) fun x =>
    x.members.elim (pure ({}, s)) fun M => step enc Γ H E mv.proc x (x.job, M.1) M.2 mv s := by
  unfold drive
  generalize s.procs[mv.proc]? = o
  cases mv <;> first | exact h.elim | (cases o <;> rfl)
theorem drive_status (n) (s : State p π) : ∃ o, drive enc Γ H E (.status n) s = pure (o, s) := by
  simp only [drive, Move.proc]; cases s.procs[n]? <;> exact ⟨_, rfl⟩
theorem drive_deal (n M e a b) (s : State p π) : drive enc Γ H E (.deal n M e a b) s = (s.procs[n]?).elim (pure ({}, s)) fun x =>
    (fun y => (y.1, { s with procs := s.procs.set n y.2 })) <$> deal enc s.seeds n x M e a b := by
  simp only [drive, Move.proc]; cases s.procs[n]? <;> rfl
/-- What a newcomer does with the vectors that it has read. -/
def settle (s : State p π) (j : Party p) (sid : Batch p π) (V : Script p π) :
    Option (Party p → Option (List Fq)) → Sent p π × State p π
  | some got => match sid.1 with
    | .reshare old R r => (Reshare.pick old.record.com {i | (got i).isSome} fun i => (got i).getD []).elim ({}, s) fun v =>
      ({ stored := true }, { s with disk := s.disk ++ [(j, .moved old R r sid.2 V, v)] })
    | _ => ({}, s)
  | none => ({}, s)
theorem drive_receive (j sid V links gifts) (s : State p π) : drive enc Γ H E (.receive j sid V links gifts) s =
    settle s j sid V <$> arrive enc s.seeds j sid V links gifts := by
  simp only [drive]
  rw [map_eq_pure_bind]
  congr 1; funext o
  obtain ⟨job, M⟩ := sid
  cases o <;> cases job <;> rfl
theorem settle_cases (s : State p π) (j sid V o) : settle s j sid V o = ({}, s) ∨ ∃ got old R r v, o = some got ∧ sid.1 = .reshare old R r ∧
    Reshare.pick old.record.com {i | (got i).isSome} (fun i => (got i).getD []) = some v ∧
    settle s j sid V o = ({ stored := true }, { s with disk := s.disk ++ [(j, .moved old R r sid.2 V, v)] }) := by
  obtain ⟨job, M⟩ := sid
  rcases o with _ | got
  · exact .inl rfl
  rcases job with _ | _ | ⟨old, R, r⟩
  · exact .inl rfl
  · exact .inl rfl
  · simp only [settle]
    cases h : Reshare.pick old.record.com {i | (got i).isSome} fun i => (got i).getD [] with
    | none => exact .inl rfl
    | some v => exact .inr ⟨got, old, R, r, v, rfl, rfl, h, rfl⟩
variable {Γ H E} in
/-- Only a key generation stores a share at the end of its program. -/
theorem place_store {s : State p π} {x : Proc p π} {v note k o rho t s1} (h : (place Γ H E s x).1 = .show v note k)
    (hs : k o = .store rho t s1) : ∃ R r, x.job = .keygen R r := by
  unfold place at h
  split at h
  · rename_i V M _ _
    generalize Reshare.size _ _ = n at h
    generalize Reshare.tape _ _ _ = τ at h
    generalize Option.getD _ _ = a at h
    have no (s : (program Γ H E n a τ x.job.task.kind).Safe (fun _ => False) false) : False := by
      have := s.run V.rest
      rw [h] at this
      exact (this o).1 ⟨_, _, _, hs⟩
    rcases hj : x.job with ⟨R, r⟩ | ⟨name, w, B, r⟩ | ⟨old, R, r⟩
    · exact ⟨R, r, rfl⟩
    · refine (no ?_).elim
      simp only [hj, Job.task, program]
      split
      · exact Engine.safe_sign (S := Fq) ..
      · trivial
    · refine (no ?_).elim
      simp only [hj, Job.task, program]
      split <;> trivial
  · cases h
/-- The state after process `n` has sent the shares of a resharing. -/
def gave (n : ℕ) (x : Proc p π) (sid : Batch p π) (V : Script p π) (s : State p π) : State p π := { s with
  procs := s.procs.set n { x with script := some (V.push .told), said := .shares V [] :: x.said }
  first := if ∃ k, (sid, V, k) ∈ s.first then s.first else (sid, V, 0) :: s.first }
theorem step_gift {n x sid e m s V v k old R r} (h1 : x.halted = false) (h2 : x.script = some V) (h3 : (place Γ H E s x).1 = .tell v k)
    (h4 : x.job = .reshare old R r) : step enc Γ H E n x sid e (.release m) s = reach s.seeds x R >>= fun o =>
      o.elim (pure ({}, s)) fun links => (·, gave n x sid V s) <$> hand enc x sid V links fun l k => (slice v l).getD k 0 := by
  unfold step
  generalize place Γ H E s x = c at h3
  obtain ⟨c, locked⟩ := c
  obtain ⟨party, job, slot, spare, members, out, coins, own, mine, objected, keys, points, script, halted, said⟩ := x
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  refine congrArg (reach _ _ _ >>= ·) (funext fun o => ?_)
  cases o <;> rfl
/-- The move is the release of a resharing. -/
def Handing (s : State p π) (x : Proc p π) (mv : Move p π) : Prop := ∃ m V v k old R r, mv = .release m ∧ x.halted = false ∧
  x.script = some V ∧ (place Γ H E s x).1 = .tell v k ∧ x.job = .reshare old R r
theorem test_keeps (x : Proc p π) (sid D h s a) : Leaves (fun y => x.Keeps y.2) (test enc x sid D h s a) := by
  unfold test
  refine lv_seq _ fun _ => lv_ite (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl, rfl⟩) fun _ => ?_
  refine lv_seq _ fun ok => lv_ite (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl, rfl⟩) fun _ => ?_
  refine lv_ite (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl, rfl⟩) fun _ => lv_seq _ fun keys => ?_
  refine lv_ite (fun _ => lv_seq _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl, rfl⟩) fun _ => lv_seq _ fun pts => lv_pure ?_
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl, rfl⟩
theorem step_frame (n : ℕ) (x : Proc p π) (sid e mv) (s : State p π) (hx : s.procs[n]? = some x) :
    Leaves (fun y => State.Frame n s y.2) (step enc Γ H E n x sid e mv s) := by
  have same {o : Sent p π} : Leaves (fun y : Sent p π × State p π => State.Frame n s y.2) (pure (o, s) : Code p π _) := .inl rfl
  have put {y : Proc p π} {t : State p π} (h : x.Keeps y) (e : t.procs = s.procs.set n y) : State.Frame n s t :=
    .inr (.inl ⟨x, y, hx, e, h⟩)
  have k0 : ∀ {o k pt sc h}, x.Keeps ⟨x.party, x.job, x.slot, x.spare, x.members, x.out, x.coins, x.own, x.mine, o, k, pt, sc, h, x.said⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl, rfl⟩
  have k1 : ∀ {o k pt sc h c}, x.Keeps ⟨x.party, x.job, x.slot, x.spare, x.members, x.out, x.coins, x.own, x.mine, o, k, pt, sc, h, c :: x.said⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => .tail _ h, rfl, rfl, rfl⟩
  unfold step
  rcases place Γ H E s x with ⟨c, locked⟩
  dsimp only
  split
  · cases x.own.bind _ with
    | none => exact same
    | some w => exact lv_seq _ fun _ => lv_ite (fun _ => same) fun _ => lv_seq _ fun _ => .inl rfl
  · exact lv_ite (fun _ => lv_map _ fun _ => .inl rfl) fun _ => same
  · exact lv_ite (fun _ => same) fun _ => lv_map _ fun _ => put k1 rfl
  · exact lv_map _ fun _ => by split <;> exact .inl rfl
  · exact lv_ite (fun _ => same) fun _ => lv_map' (lv_mono (test_keeps enc x ..) fun y h => put h rfl)
  · split
    · split
      · exact lv_ite (fun _ => lv_map _ fun _ => .inl rfl) fun _ => same
      · refine lv_pure ?_; dsimp only; split; exacts [put k0 rfl, .inl rfl]
      · exact lv_map _ fun _ => put k0 rfl
      · exact lv_map _ fun _ => put k1 rfl
      · refine lv_map _ fun _ => ?_; dsimp only; split; exacts [put k0 rfl, .inl rfl]
      · exact put k0 rfl
      · refine lv_seq _ fun _ => lv_pure ?_; dsimp only; split <;> exact put k1 rfl
      · split
        · refine lv_seq _ fun o => ?_
          split
          · exact lv_seq _ fun _ => put k1 rfl
          · exact same
        · refine lv_seq _ fun _ => lv_pure ?_; dsimp only; split <;> exact put k1 rfl
      · refine lv_seq _ fun _ => lv_pure ?_; dsimp only; split
        · split <;> exact put k0 rfl
        · exact .inl rfl
      · exact same
    · exact same
theorem drive_frame (mv : Move p π) (hmv : ¬ mv matches .deal ..) (s : State p π) :
    Leaves (fun y => State.Frame mv.proc s y.2) (drive enc Γ H E mv s) := by
  have steps (h : mv.Steps) : Leaves (fun y => State.Frame mv.proc s y.2) (drive enc Γ H E mv s) := by
    rw [drive_steps enc Γ H E h]
    cases hx : s.procs[mv.proc]? with
    | none => exact .inl rfl
    | some x =>
      rw [Option.elim_some]
      cases x.members with
      | none => exact .inl rfl
      | some M => exact step_frame enc Γ H E mv.proc x (x.job, M.1) M.2 mv s hx
  cases mv with
  | deal => simp at hmv
  | enrol => exact lv_map _ fun _ => .inl rfl
  | draw =>
    rw [drive_draw]; split
    · exact lv_seq _ fun _ => lv_seq _ fun _ => .inl rfl
    · exact .inl rfl
  | start i job links =>
    rw [drive_start]
    cases hb : s.seeds.slot _ with
    | none => exact .inl rfl
    | some b =>
      exact lv_seq _ fun _ => lv_ite (fun h => lv_seq _ fun _ => lv_seq _ fun _ =>
        .inr (.inr ⟨_, rfl, rfl, rfl, List.mem_of_getElem? (Drawn.slot_eq hb), h.1⟩)) fun _ => .inl rfl
  | receive j sid V =>
    rw [drive_receive]
    refine lv_map _ fun o => ?_
    rcases settle_cases s j sid V o with e | ⟨_, _, _, _, _, -, -, -, e⟩ <;> rw [e] <;> exact .inl rfl
  | status n => obtain ⟨o, e⟩ := drive_status enc Γ H E n s; rw [e]; exact .inl rfl
  | _ => exact steps trivial
/-- A step draws no link key, and stores a share only at the end of a key generation. -/
theorem step_disk (n : ℕ) (x : Proc p π) (sid e mv) (s : State p π) :
    Leaves (fun y => y.2.seeds = s.seeds ∧ (y.2.disk = s.disk ∨ ∃ R r V rho t v, x.job = .keygen R r ∧
      y.2.disk = s.disk ++ [(x.party, .born R r sid.2 V rho t, v)])) (step enc Γ H E n x sid e mv s) := by
  unfold step
  rcases hp : place Γ H E s x with ⟨c, locked⟩
  dsimp only
  split
  · cases x.own.bind _ with
    | none => exact ⟨rfl, .inl rfl⟩
    | some w => exact lv_seq _ fun _ => lv_ite (fun _ => ⟨rfl, .inl rfl⟩) fun _ => lv_seq _ fun _ => ⟨rfl, .inl rfl⟩
  · exact lv_ite (fun _ => lv_map _ fun _ => ⟨rfl, .inl rfl⟩) fun _ => ⟨rfl, .inl rfl⟩
  · exact lv_ite (fun _ => ⟨rfl, .inl rfl⟩) fun _ => lv_map _ fun _ => ⟨rfl, .inl rfl⟩
  · exact lv_map _ fun _ => by split <;> exact ⟨rfl, .inl rfl⟩
  · exact lv_ite (fun _ => ⟨rfl, .inl rfl⟩) fun _ => lv_map _ fun _ => ⟨rfl, .inl rfl⟩
  · split
    · split
      · exact lv_ite (fun _ => lv_map _ fun _ => ⟨rfl, .inl rfl⟩) fun _ => ⟨rfl, .inl rfl⟩
      · refine lv_pure ?_; dsimp only; split <;> exact ⟨rfl, .inl rfl⟩
      · exact lv_map _ fun _ => ⟨rfl, .inl rfl⟩
      · exact lv_map _ fun _ => ⟨rfl, .inl rfl⟩
      · refine lv_map _ fun _ => ?_; dsimp only; split <;> exact ⟨rfl, .inl rfl⟩
      · exact ⟨rfl, .inl rfl⟩
      · refine lv_seq _ fun _ => lv_pure ?_; dsimp only; split <;> exact ⟨rfl, .inl rfl⟩
      · split
        · refine lv_seq _ fun o => ?_
          split
          · exact lv_seq _ fun _ => ⟨rfl, .inl rfl⟩
          · exact ⟨rfl, .inl rfl⟩
        · refine lv_seq _ fun _ => lv_pure ?_; dsimp only; split <;> exact ⟨rfl, .inl rfl⟩
      · refine lv_seq _ fun _ => lv_pure ?_; dsimp only; split
        · split
          · next hs =>
            obtain ⟨R, r, hj⟩ := place_store (congrArg Prod.fst hp) hs
            exact ⟨rfl, .inr ⟨R, r, _, _, _, _, hj, by simp only [hj, Job.record, Job.rows, Nat.unpair_pair]; rfl⟩⟩
          · exact ⟨rfl, .inl rfl⟩
        · exact ⟨rfl, .inl rfl⟩
      · exact ⟨rfl, .inl rfl⟩
    · exact ⟨rfl, .inl rfl⟩
/-- The lists of drawn keys and of stored shares grow at their ends. -/
theorem drive_grows (mv : Move p π) (s : State p π) :
    Leaves (fun y => s.seeds <+: y.2.seeds ∧ s.disk <+: y.2.disk) (drive enc Γ H E mv s) := by
  have same : s.seeds <+: s.seeds ∧ s.disk <+: s.disk := ⟨List.prefix_rfl, List.prefix_rfl⟩
  have steps (h : mv.Steps) : Leaves (fun y => s.seeds <+: y.2.seeds ∧ s.disk <+: y.2.disk) (drive enc Γ H E mv s) := by
    rw [drive_steps enc Γ H E h]
    cases s.procs[mv.proc]? with
    | none => exact same
    | some x =>
      rw [Option.elim_some]
      cases x.members with
      | none => exact same
      | some M =>
        refine lv_mono (step_disk enc Γ H E mv.proc x (x.job, M.1) M.2 mv s) fun y ⟨a, b⟩ => ⟨a ▸ List.prefix_rfl, ?_⟩
        rcases b with b | ⟨_, _, _, _, _, _, -, b⟩ <;> rw [b]
        exact List.prefix_append ..
  cases mv with
  | enrol => exact lv_map _ fun _ => same
  | draw =>
    rw [drive_draw]; split
    · exact lv_seq _ fun _ => lv_seq _ fun _ => ⟨List.prefix_append .., List.prefix_rfl⟩
    · exact same
  | start i job links =>
    rw [drive_start]
    cases hb : s.seeds.slot _ with
    | none => exact same
    | some b => exact lv_seq _ fun _ => lv_ite (fun h => lv_seq _ fun _ => lv_seq _ fun _ => same) fun _ => same
  | receive j sid V =>
    rw [drive_receive]
    refine lv_map _ fun o => ?_
    rcases settle_cases s j sid V o with e | ⟨_, _, _, _, _, -, -, -, e⟩ <;> rw [e]
    exacts [same, ⟨List.prefix_rfl, List.prefix_append ..⟩]
  | status n => obtain ⟨o, e⟩ := drive_status enc Γ H E n s; rw [e]; exact same
  | deal n =>
    rw [drive_deal]
    cases s.procs[n]? with
    | none => exact same
    | some x => exact lv_map _ fun _ => same
  | _ => exact steps trivial
end Gyre.Records
