import GyreHelped.Engine.Proof.Lazy.Near
import GyreHelped.Engine.Proof.Lazy.Tools
/-! # Each move of the simulator, from what its parts read -/
noncomputable section
namespace GyreHelped.Engine.Lazy
open Classical Finset Function Common
variable {p : Setup} {L : Layer.LockField} (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)

/-- What a start and a hand-off read of a helper's key. -/
def seen (o : KeyOut p L sl) : Rho × Vec 6 Fq × (ℕ → Fin p.N → Fin L.ℓ → Fin sl.d → Fq) :=
  (o.rho, o.t, fun l => if l ≤ p.M then o.levels l else 0)
/-- What the simulator reads of run `r`'s key generation is the same on both tables. -/
structure KeyFacts (r : Run p) (ω ω' : Table p L) : Prop where
  (key : ω.key r = ω'.key r)
  (plant : ∀ g pk s, planting g pk ω s r = planting g pk ω' s r)
  (helper : ∀ s j, (helperKey expandA sl ω s j r).map (seen sl) = (helperKey expandA sl ω' s j r).map (seen sl))
  (held : ∀ s l, l ≤ p.M → heldKey expandA sl ω s r l = heldKey expandA sl ω' s r l)
  (secret : ∀ s, ownSecret expandA sl ω s r = ownSecret expandA sl ω' s r)
  (holder : ∀ s i, holderKey expandA sl ω s i r = holderKey expandA sl ω' s i r)
  (step : ∀ (Q : Type) (R : Q → Type) (plant plant' : Plant p L) mv n (s : State p L) x, s.keys[n]? = some x → x.run = r → Few x →
    (∀ s₀, plant s₀ r = plant' s₀ r) →
    procStep (Q := Q) (R := R) expandA sl plant ω mv (.inr n) s = procStep expandA sl plant' ω' mv (.inr n) s)
/-- What the simulator reads of the signing batches is the same on both tables. -/
structure BatchFacts (ω ω' : Table p L) : Prop where
  (sign : ∀ (x : Proc p p.κ) ns, NearBatch ⟨x.run, x.task, ns⟩ ω ω' → x.nonces = some ns → x.signAt expandA ω = x.signAt expandA ω')
  (step : ∀ (Q : Type) (R : Q → Type) (plant plant' : Plant p L) mv n (s : State p L) x, s.batches[n]? = some x → Few x →
    (∀ ns, x.nonces = some ns → NearBatch ⟨x.run, x.task, ns⟩ ω ω') →
    procStep (Q := Q) (R := R) expandA sl plant ω mv (.inl n) s = procStep expandA sl plant' ω' mv (.inl n) s)

variable {H expandA sl} {ω ω' : Table p L} {Q : Type} {R : Q → Type}
theorem step_eq (hB : BatchFacts expandA sl ω ω') {s : State p L} (ht : Tidy s) (g : ℕ) (pk) (mv : Move p L) (n : PId)
    (hb : ∀ rid, Sum.elim (joined s) (fun _ => none) n = some rid → NearBatch rid ω ω')
    (hk : ∀ r, Sum.elim (fun _ => none) (fun n => (s.keys[n]?).map (·.run)) n = some r → KeyFacts expandA sl r ω ω') :
    procStep (Q := Q) (R := R) expandA sl (planting g pk ω) ω mv n s = procStep expandA sl (planting g pk ω') ω' mv n s := by
  rcases n with n | n
  · cases hx : s.batches[n]? with
    | none => simp only [procStep, hx]
    | some x =>
      refine hB.step Q R _ _ mv n s x hx (ht.batches x (List.mem_of_getElem? hx)) fun ns hn => hb _ ?_
      simp only [Sum.elim_inl, joined, hx, Option.bind_some, hn, Option.map_some]
  · cases hx : s.keys[n]? with
    | none => simp only [procStep, hx]
    | some x =>
      have k := hk x.run (by simp only [Sum.elim_inr, hx, Option.map_some])
      exact k.step Q R _ _ mv n s x hx rfl (ht.keys x (List.mem_of_getElem? hx)) (k.plant g pk)

/-- What moves other than steps read of run `r`, at the states with the processes of key generation of `s`. -/
structure KeyAt (expandA : Rho → Mat) (sl : Key.Slots L) (s : State p L) (r : Run p) (ω ω' : Table p L) : Prop where
  (key : ∀ i, (holderKey expandA sl ω' s i r).isSome → ω.key r = ω'.key r)
  (helper : ∀ j, (helperKey expandA sl ω s j r).map (seen sl) = (helperKey expandA sl ω' s j r).map (seen sl))
  (held : ∀ s' l, s'.keys = s.keys → l ≤ p.M → heldKey expandA sl ω s' r l = heldKey expandA sl ω' s' r l)
  (secret : ownSecret expandA sl ω s r = ownSecret expandA sl ω' s r)
  (holder : ∀ s' i, s'.keys = s.keys → holderKey expandA sl ω s' i r = holderKey expandA sl ω' s' i r)
theorem keyAt {s : State p L} {r : Run p} (h : (∃ x ∈ s.keys, x.run = r) → KeyFacts expandA sl r ω ω') : KeyAt expandA sl s r ω ω' := by
  by_cases e : ∃ x ∈ s.keys, x.run = r
  · have k := h e
    exact ⟨fun _ _ => k.key, k.helper s, fun s' l _ => k.held s' l, k.secret s, fun s' i _ => k.holder s' i⟩
  have idle (s' : State p L) (hs : s'.keys = s.keys) (x) : s'.keyProc x r = none :=
    List.find?_eq_none.2 fun y hy hp => e ⟨y, hs ▸ hy, (of_decide_eq_true hp).2⟩
  have none' (ω : Table p L) (s' : State p L) (hs : s'.keys = s.keys) (i) : holderKey expandA sl ω s' i r = none := by
    simp only [holderKey, helperKey, idle s' hs, Option.bind_none, Option.map_none, dite_eq_ite, ite_self, Option.bind_fun_none]
  refine ⟨fun i hi => ?_, fun j => ?_, fun s' l hs _ => ?_, ?_, fun s' i hs => ?_⟩
  · rw [none' ω' s rfl] at hi; cases hi
  · simp only [helperKey, idle s rfl, Option.bind_none]
  · funext i x
    simp only [heldKey, helperHeld, idle s' hs, Option.bind_none]
  · simp only [ownSecret, helperHeld, batch1Out, idle s rfl, Option.bind_none]
  · rw [none' ω s' hs, none' ω' s' hs]
theorem batchOf_eq {s : State p L} {mv : Move p L} {rid} (h : batchNamed s mv = some rid) (e : ∃ n, joined s n = some rid) :
    batchOf s mv = some rid := by simp only [batchOf, h, Option.filter_some, decide_eq_true e, if_true]
theorem runOf_eq {s : State p L} {mv : Move p L} {r} (h : runNamed s mv = some r) (e : ∃ x ∈ s.keys, x.run = r) :
    runOf s mv = some r := by simp only [runOf, h, Option.filter_some, decide_eq_true e, if_true]

theorem host_eq (hp : p.Ok) (hB : BatchFacts expandA sl ω ω') {s : State p L} (ht : Tidy s) (g : ℕ) (pk) (mv : Move p L)
    (hb : ∀ rid, batchOf s mv = some rid → NearBatch rid ω ω') (hk : ∀ r, runOf s mv = some r → KeyFacts expandA sl r ω ω') :
    answerWith (Q := Q) (R := R) H expandA sl (planting g pk ω) ω mv s = answerWith H expandA sl (planting g pk ω') ω' mv s := by
  have hk' (r) (e : runNamed s mv = some r) : KeyAt expandA sl s r ω ω' := keyAt fun h => hk r (runOf_eq e h)
  cases mv with
  | coin | oracle | keygen | join | nonce | receive => simp only [answerWith]
  | deal n | take n | send n | shown n | echo n | pass n | lists n | sealed n | toss n =>
    refine step_eq hB ht g pk _ n (fun rid e => hb rid (batchOf_eq e ?_)) fun r e => hk r (runOf_eq e ?_) <;> rcases n with n | n
    · exact ⟨n, e⟩
    · cases e
    · cases e
    · obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 e
      exact ⟨x, List.mem_of_getElem? hx, e⟩
  | start j r t =>
    have e := (hk' r rfl).helper j
    simp only [answerWith]
    cases h1 : helperKey expandA sl ω s j r <;> cases h2 : helperKey expandA sl ω' s j r <;> rw [h1, h2] at e
    · cases e
    · cases e
    · simp only [Option.map_some, Option.some.injEq, seen, Prod.mk.injEq] at e
      simp only [e.1, e.2.1]
  | accept i lab named =>
    have e := (hk' _ rfl).holder { s with nonces := s.nonces.set (lab.req.nonces i).val (i, false) } i rfl
    simp only [answerWith, e]
  | round1 => simp only [answerWith]
  | round2 a j e => simp only [answerWith, (hk' _ rfl).holder s j rfl]
  | round3 a j psi psi' =>
    simp only [answerWith, (hk' _ rfl).holder s j rfl]
    split
    · rename_i h; rw [(hk' _ rfl).key j (by rw [h]; rfl)]
    · rfl
  | handoff n rq named =>
    simp only [answerWith]
    cases hx : s.batches[n]? with
    | none => rfl
    | some x =>
      dsimp only
      cases hn : x.nonces with
      | none => cases x.party <;> rfl
      | some ns =>
        cases x.party with
        | inr => rfl
        | inl a =>
          have e := (hk' x.run (by simp only [runNamed, hx, Option.map_some])).helper a
          have ej : joined s n = some ⟨x.run, x.task, ns⟩ := by simp only [joined, hx, Option.bind_some, hn, Option.map_some]
          have e' := hB.sign x ns (hb _ (batchOf_eq ej ⟨n, ej⟩)) hn
          dsimp only
          rw [e']
          cases h1 : helperKey expandA sl ω s a x.run <;> cases h2 : helperKey expandA sl ω' s a x.run <;> rw [h1, h2] at e
          · cases e
          · cases e
          · rename_i k k'
            cases x.signAt expandA ω' x.view <;> try rfl
            dsimp only
            split_ifs with hr
            · have hl : rq.level ≤ p.M := by have := (hp.2.2.2.2.2.2.1 _ hr.1.2.2.2.1).2; omega
              have := congrFun (congrArg (·.2.2) (Option.some.inj e)) rq.level
              simp only [seen, if_pos hl] at this
              simp only [this]
            · rfl

theorem lane_eq (hB : BatchFacts expandA sl ω ω') (s : State p L) (a : Name p) (hl : a.1.req.level ≤ p.M)
    (hb : (∃ n, joined s n = some a.1.rid) → NearBatch a.1.rid ω ω') (hk : KeyAt expandA sl s a.1.rid.run ω ω') :
    laneVal expandA sl ω s a = laneVal expandA sl ω' s a := by
  have e (b : Fin p.M) {γ : Type} (f : (x : Proc p p.κ) → (List (Input p.κ) → Plan p.κ Fq (Fin x.task.val → Circuit.Out p.κ Fq)) → Option γ) :
      ((s.member a.1.rid b).bind fun x => f x (x.signAt expandA ω)) = (s.member a.1.rid b).bind fun x => f x (x.signAt expandA ω') := by
    refine Option.bind_congr fun x hx => ?_
    simp only [State.member, Option.filter_eq_some_iff, decide_eq_true_eq] at hx
    obtain ⟨h1, -, h2, h3, h4⟩ := hx
    rw [hB.sign x _ (by rw [h3, h4]; exact hb ⟨(a.1.rid.nonces b).val, by simp only [joined, h1, Option.bind_some, h2, Option.map_some, h3, h4]⟩) h2]
  unfold laneVal
  simp only [hk.held s _ rfl hl]
  simp only [e _ fun x c => (lastOut c x.view).bind fun outs => if h : a.2.1 < x.task.val then some (outs ⟨a.2.1, h⟩) else none]

theorem took_level {s : State p L} (ht : Tidy s) {a : Name p} {j : Fin p.N} {nm} (h : s.took a j = some nm) : a.1.req.level ≤ p.M := by
  simp only [State.took, Option.map_eq_some_iff] at h
  obtain ⟨y, hy, -⟩ := h
  have h2 := List.find?_some hy
  simp only [decide_eq_true_eq] at h2
  exact h2.2 ▸ ht.takes y (List.mem_of_find?_eq_some hy)

theorem answer_eq (hp : p.Ok) (hB : BatchFacts expandA sl ω ω') {z : SimState p L} (ht : Tidy z.s) (g n : ℕ) (pk) (mv : Move p L)
    (hb : ∀ rid, batchOf z.s mv = some rid → NearBatch rid ω ω') (hk : ∀ r, runOf z.s mv = some r → KeyFacts expandA sl r ω ω') :
    simAnswer H expandA sl g n pk ω mv z = simAnswer H expandA sl g n pk ω' mv z := by
  have hs : simHost H expandA sl g pk ω mv z = simHost H expandA sl g pk ω' mv z := by
    unfold simHost
    rw [host_eq hp hB ht g pk mv hb hk]
  have hk' (r) (e : runNamed z.s mv = some r) : KeyAt expandA sl z.s r ω ω' := keyAt fun h => hk r (runOf_eq e h)
  have hb' (rid) (e : batchNamed z.s mv = some rid) (h : ∃ n, joined z.s n = some rid) := hb rid (batchOf_eq e h)
  cases mv with
  | oracle => rfl
  | accept i lab named =>
    have hl : p.levels.headD p.κ ≤ p.M := by
      cases hv : p.levels with
      | nil => have := hp.1; unfold Geometry.Ok Geometry.D₀ at this; simp only [List.headD_nil]; omega
      | cons l _ => have := (hp.2.2.2.2.2.2.1 l (by rw [hv]; exact List.mem_cons_self)).2; simp only [List.headD_cons]; omega
    have kept : Leaves (fun y => y.2.s.keys = z.s.keys) (simHost H expandA sl g pk ω' (.accept i lab named) z) := by
      simp only [simHost, answerWith]
      split
      · show State.keys (Prod.snd _) = _
        split_ifs <;> rfl
      · exact rfl
    simp only [simAnswer, hs]
    exact bind_congr_leaves kept fun x hx => by rw [(hk' _ rfl).held x.2.s _ hx hl]
  | round1 a j msg =>
    simp only [simAnswer, hs]
    cases h : z.s.took a j with
    | none => rfl
    | some nm => simp only [shareOff, lane_eq hB z.s a (took_level ht h) (hb' _ rfl) (hk' _ rfl)]
  | round2 a j e =>
    simp only [simAnswer, hs, (hk' _ rfl).holder z.s j rfl]
    cases h : z.s.took a j with
    | none => rfl
    | some nm => simp only [shareOff, keyOff, lane_eq hB z.s a (took_level ht h) (hb' _ rfl) (hk' _ rfl), (hk' _ rfl).secret]
  | round3 a j psi psi' =>
    simp only [simAnswer, hs, (hk' _ rfl).holder z.s j rfl]
    cases h : z.s.took a j with
    | none => rfl
    | some nm =>
      cases h' : holderKey expandA sl ω' z.s j a.1.rid.run with
      | none =>
        refine if_congr Iff.rfl ?_ rfl
        rcases a.pub with _ | ⟨_ | _, _⟩ <;> cases z.s.msg1 a j <;> cases z.s.e2 a j <;> rfl
      | some k => simp only [shareOff, keyOff, lane_eq hB z.s a (took_level ht h) (hb' _ rfl) (hk' _ rfl), (hk' _ rfl).secret,
          (hk' _ rfl).key j (by rw [h']; rfl), (hk' _ rfl).held _ _ rfl (took_level ht h)]
  | _ => exact hs
end GyreHelped.Engine.Lazy
