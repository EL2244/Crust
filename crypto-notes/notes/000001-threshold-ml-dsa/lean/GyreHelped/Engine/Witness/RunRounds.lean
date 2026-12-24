import GyreHelped.Engine.Witness.RunSign
import GyreHelped.Engine.Proof.Carry.Parts.Low
import GyreHelped.Engine.Proof.Bare.Low
import GyreHelped.Proof.Layer.Fill
import GyreHelped.Witness.Play
/-! # The hand-off and the three rounds, move by move

A coordinator (`coord`) that is given the public key and the label asks each sender for its hand-off of one group, has each holder make a nonce and each signer take
the label, relays the sums of the three rounds, opens the locks, removes `G` from the packed mask and forms the signature. Here are
its moves, one phase at a time, from the pass of a batch, on any answers of the private oracles. -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common
open Finset hiding image
open Gyre.Circuit (KeyDraw)
open Gyre.Online (cOf ctOf muOf)
open GyreHelped.Layer (Share packE packMask highOfPacked lockOf)

variable {p : Setup} {L : Layer.LockField}

/-- A program of the adversary. -/
abbrev Prg (p : Setup) (L : Layer.LockField) := Prog (Move p L) Move.Reply
/-- One move. -/
def move (mv : Move p L) : Prg p L mv.Reply := call mv
/-- Each sender hands off. -/
def askHandoffs (lab : Label p) : Prg p L (Fin p.M → List (Share L p.N)) :=
  each p.M fun b => if b ∈ lab.req.senders then move (.handoff (lab.rid.nonces b).val lab.req 0) else pure []
/-- Each holder makes a nonce. -/
def askNonces : Prg p L (Fin p.N → Option ℕ) := each p.N fun i => move (.nonce i)
/-- Each signer takes the label. -/
def askTakes (lab : Label p) : Prg p L (Fin p.N → Bool) :=
  each p.N fun i => if i ∈ lab.req.signers then move (.accept i lab 0) else pure false
/-- Round 1 at each signer. -/
def askRound1 (x : Name p) (msg : Bytes) : Prg p L (Fin p.N → Option (Fin 308 → Fq)) :=
  each p.N fun j => if j ∈ x.1.req.signers then move (.round1 x j msg) else pure none
/-- Round 2 at each signer. -/
def askRound2 (x : Name p) (e : Fin 308 → Fq) : Prg p L (Fin p.N → Option (Vec 5 Fq × Vec 6 Fq)) :=
  each p.N fun j => if j ∈ x.1.req.signers then move (.round2 x j e) else pure none
/-- Round 3 at each signer. -/
def askRound3 (x : Name p) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) : Prg p L (Fin p.N → Option (Layer.Third L p.N)) :=
  each p.N fun j => if j ∈ x.1.req.signers then move (.round3 x j psi psi') else pure none
/-- `G` at each signer's seed. -/
def askMasks (d : Bare.D3 (Name p)) (g : Fin p.N → L.F) : Prg p L (Fin p.N → Fin 640 → Fq) :=
  each p.N fun j => if j ∈ d.1.1.req.signers then move (.oracle (d, j, g j)) else pure 0

/-- **A coordinator** for lane `l` of group 0 of the label `lab`, the public key `(ρ, A, t)` and the message `msg`. Given
these, it reads the replies alone: its own share is the senders' messages weighted at the lane; it relays the sum of each round, reads each signer's
seed from the sum of the locks, calls `G` there and removes it from the packed mask. -/
def coord (H : Bytes → Out) (a : Rho × Mat) (t : Vec 6 Fq) (lab : Label p) (l : Fin p.κ) (msg : Bytes) : Prg p L Sig := do
  let S := lab.req.signers
  let x : Name p := (lab, 0, l)
  let d := ((Name.pub x).map (·.2)).getD 0
  let mu := muOf H (.of a t) msg
  let sent ← askHandoffs lab
  let own : Share L p.N := Deal.handoffHeld lab.req.senders (fun b => (sent b).headD 0) l
  let _ ← askNonces
  let _ ← askTakes lab
  let r1 ← askRound1 x msg
  let e := own.2.2.1 + ∑ j ∈ S, (r1 j).getD 0
  let w1 := highOfPacked d e
  let c := cOf H mu w1
  let r2 ← askRound2 x e
  let y := (own.1, own.2.1) + ∑ j ∈ S, (r2 j).getD 0
  let psi' := y.2 - 16 • scale c t
  let r3 ← askRound3 x y.1 psi'
  let locks := own.2.2.2.2 + ∑ j ∈ S, ((r3 j).getD 0).2
  let G ← askMasks (x, msg, e, y.1, psi') locks
  pure (GyreHelped.Witness.signatureOf a.2 t (ctOf H mu w1) c (w1, y.1, psi') (own.2.2.2.1 + ∑ j ∈ S, (((r3 j).getD 0).1 - G j)))

variable {O : Fix p L} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L}

/-! ## The hand-off -/

/-- A sender's point of the values that it hands off, with zero tags, from the outputs read at its point. -/
def pointOf (L : Layer.LockField) (N : ℕ) {κ : ℕ} (o : Circuit.Out κ Fq) : Share L N :=
  (o.xi, o.x, packE o.e, packMask fun i => (o.m i).value, 0)
/-- The label of group 0 of the batch, with its outputs `o`. -/
def labelOf0 (rid : Rid p) (rq : Request p) (o : Circuit.Out p.κ (Fin p.κ → Fq)) : Label p :=
  ⟨rid, rq, [fun l => (o.void l, Bare.lowD fun c => o.d c l)]⟩
/-- The streams of the hand-off from sender `b` to the signers. -/
def streamsOut (O : Fix p L) (lab : Label p) (b : Fin p.M) (j : Fin p.N) : Share L p.N :=
  if j ∈ lab.req.signers then O (.stream lab 0 b j) else 0
/-- Signer `j`'s share of lane `l`. -/
def shareIn (O : Fix p L) (lab : Label p) (l : Fin p.κ) (j : Fin p.N) : Share L p.N :=
  Deal.handoffHeld lab.req.senders (fun b => if b ∈ lab.req.senders then O (.stream lab 0 b j) else 0) l

theorem handoff_can (hC : p.Cs = ∅) {s : State p L} {n : ℕ} {x : Proc p p.κ} {a : Fin p.M} {ns : Fin p.M → Nonce p}
    {outs : Fin x.task.val → Circuit.Out p.κ Fq} {key : KeyOut p L sl} {rq : Request p} (hx : s.batches[n]? = some x)
    (hp : x.party = .inl a) (hn : x.nonces = some ns) (hc : x.signAt E ω x.view = .pass outs)
    (hk : helperKey E sl ω s a x.run = some key) (hR : rq.Rules) (ha : a ∈ rq.senders) (hg : rq.groups = [0])
    (h0 : 0 < x.task.val) (hu : (n, 0) ∉ s.spent) (hl : ∀ i e, key.levels rq.level i e = 0) :
    let lab : Label p := ⟨⟨x.run, x.task, ns⟩, rq, [pubOf (outs ⟨0, h0⟩)]⟩
    Can O (answer H E sl ω (.handoff n rq 0) s) ([Deal.handoffSent rq.signers (pointOf L p.N (outs ⟨0, h0⟩)) (streamsOut O lab a)],
      { s with spent := s.spent ++ [(n, 0)], said := (a, .label lab) :: s.said }) := by
  intro lab
  simp only [answer, answerWith, hx, hp, hn, hc, hk]
  rw [if_pos ⟨hR, ha, by rw [hg]; simpa using ⟨h0, hu⟩⟩]
  simp only [hg, List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil, dif_pos h0, Option.map_some, Option.getD_some]
  refine can_bind (can_bind (can_bind (can_each (v := streamsOut O lab a) fun j => ?_) rfl) rfl) ?_
  · unfold streamsOut
    simp only [hC, Finset.notMem_empty, if_false]
    by_cases h : j ∈ rq.signers
    · have e : (rq.groups.map fun g => ((if h : g < x.task.val then some (outs ⟨g, h⟩) else none).map pubOf).getD
          fun _ => (true, 0)) = [pubOf (outs ⟨0, h0⟩)] := by simp [hg, h0]
      rw [if_pos h, if_pos h, e]; rfl
    · rw [if_neg h, if_neg h]; rfl
  · refine congrArg (fun v => ([Deal.handoffSent rq.signers v (streamsOut O lab a)], _)) ?_
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))))
    simp [hl, Key.Slots.elt, Layer.dot, pointOf]

section Phases
variable (hC : p.Ch = ∅ ∧ p.Cs = ∅) {rid : Rid p} {k : KeyDraw} {outs : Fin rid.task.val → Circuit.Out p.κ (Fin p.κ → Fq)}
  {rq : Request p} (hR : rq.Rules) (hg : rq.groups = [0]) (h0 : 0 < rid.task.val)
include hC hR hg

theorem handoff_phase (hi : Injective rid.nonces) {s : State p L} (hs : BatchMade E sl ω rid k outs s) :
    let lab := labelOf0 rid rq (outs ⟨0, h0⟩)
    ∃ s', Does O H E sl ω (askHandoffs lab) s
      (fun b => if b ∈ rq.senders then
        [Deal.handoffSent rq.signers (pointOf L p.N ((outs ⟨0, h0⟩).map (pubAt b))) (streamsOut O lab b)] else []) s' ∧
      s' = { s with spent := s'.spent, said := s'.said } ∧ ∀ b ∈ rq.senders, (b, .label lab) ∈ s'.said := by
  intro lab
  obtain ⟨s', h1, h2, -, h3⟩ := does_each (O := O) (H := H) (E := E) (sl := sl) (ω := ω)
    (f := fun b => if b ∈ rq.senders then move (.handoff (rid.nonces b).val rq 0) else pure [])
    (v := fun b => if b ∈ rq.senders then
      [Deal.handoffSent rq.signers (pointOf L p.N ((outs ⟨0, h0⟩).map (pubAt b))) (streamsOut O lab b)] else [])
    (fun m s' => s' = { s with spent := s'.spent, said := s'.said } ∧
      (∀ y ∈ s'.spent, ∃ b : Fin p.M, b.val < m ∧ y.1 = (rid.nonces b).val) ∧
      ∀ b ∈ rq.senders, b.val < m → (b, .label lab) ∈ s'.said)
    (fun b s' ⟨a1, a2, a3⟩ => by
      by_cases hb : b ∈ rq.senders
      · obtain ⟨R, hx, hp⟩ := hs.passed b
        have hx' : s'.batches[(rid.nonces b).val]? = some (withRec (signBase rid (k.2.2, image (E k.2.2) k.key) b) R) := by
          rw [a1]; exact hx
        have hk : helperKey E sl ω s' b rid.run = some ((keptLane sl p.N E k).map (pubAt b)) := by rw [a1]; exact hs.helper b
        have hu : ((rid.nonces b).val, 0) ∉ s'.spent := fun h => by
          obtain ⟨b', h1, h2⟩ := a2 _ h
          have := hi (Fin.ext h2 : rid.nonces b = rid.nonces b')
          omega
        simp only [if_pos hb]
        refine ⟨{ s' with spent := s'.spent ++ [((rid.nonces b).val, 0)], said := (b, .label lab) :: s'.said }, does_call ?_,
          by rw [a1], fun y hy => ?_, fun b' hb' h => ?_⟩
        · exact handoff_can hC.2 hx' rfl rfl hp hk hR hb hg h0 hu fun i e => funext fun c => map_zero _
        · rcases List.mem_append.1 hy with h | h
          · exact (a2 y h).imp fun _ h => ⟨by omega, h.2⟩
          · exact ⟨b, by omega, by rw [List.mem_singleton.1 h]⟩
        · by_cases e : b' = b
          · subst e; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (a3 b' hb' (by have : b'.val ≠ b.val := fun h => e (Fin.ext h); omega))
      · simp only [if_neg hb]
        refine ⟨s', does_pure _ _, a1, fun y hy => (a2 y hy).imp fun _ h => ⟨by omega, h.2⟩, fun b' hb' h => a3 b' hb' ?_⟩
        have : b'.val ≠ b.val := fun h => hb (Fin.ext h ▸ hb')
        omega)
    (s := s) ⟨rfl, by rw [hs.rest]; simp [State.empty], by simp⟩
  exact ⟨s', h1, h2, fun b hb => h3 b hb b.2⟩
end Phases

/-! ## Nonces and takes -/

theorem nonce_phase (hC : p.Cs = ∅) (hN : p.N ≤ p.procs) {s : State p L} (hs : s.nonces = []) :
    ∃ s', Does O H E sl ω askNonces s (fun i => some i.val) s' ∧ s' = { s with nonces := s'.nonces } ∧
      ∀ i : Fin p.N, s'.nonces[i.val]? = some (i, true) := by
  obtain ⟨s', h1, h2, -, h3⟩ := does_each (O := O) (H := H) (E := E) (sl := sl) (ω := ω) (f := fun i => move (.nonce i))
    (v := fun i => some i.val)
    (fun m s' => s' = { s with nonces := s'.nonces } ∧ s'.nonces.length = m ∧
      ∀ i : Fin p.N, i.val < m → s'.nonces[i.val]? = some (i, true))
    (fun i s' ⟨a1, a2, a3⟩ => by
      refine ⟨{ s' with nonces := s'.nonces ++ [(i, true)] }, does_call ?_, by rw [a1], by simp [a2], fun j hj => ?_⟩
      · simp only [answer, answerWith]
        rw [if_pos ⟨by simp [hC], by have := i.2; omega⟩, a2]
        rfl
      · by_cases e : j.val < i.val
        · exact (List.getElem?_append_left (by omega)).trans (a3 j e)
        · obtain rfl : j = i := Fin.ext (by omega)
          show (s'.nonces ++ [(j, true)])[j.val]? = _
          rw [← a2, List.getElem?_concat_length])
    (s := s) ⟨rfl, by simp [hs], by simp⟩
  exact ⟨s', h1, h2, fun i => h3 i i.2⟩

theorem take_phase (hC : p.Cs = ∅) {lab : Label p} (hR : lab.req.Rules) (hn : ∀ i, (lab.req.nonces i).val = i.val) {s : State p L}
    (hs : s.takes = []) (hl : ∀ i : Fin p.N, s.nonces[i.val]? = some (i, true))
    (hb : ∀ b ∈ lab.req.senders, (b, .label lab) ∈ s.said) (hr : lab.rid.run ∈ s.born)
    (hk : ∀ i, (holderKey E sl ω s i lab.rid.run).isSome) :
    ∃ s', Does O H E sl ω (askTakes lab) s (fun i => decide (i ∈ lab.req.signers)) s' ∧
      s' = { s with nonces := s'.nonces, takes := s'.takes } ∧ (∀ y ∈ s'.takes, y.2.1 = lab) ∧
      ∀ g l, ∀ j ∈ lab.req.signers, s'.took (lab, g, l) j = some 0 := by
  obtain ⟨s', h1, h2, -, h3, h4⟩ := does_each (O := O) (H := H) (E := E) (sl := sl) (ω := ω)
    (f := fun i => if i ∈ lab.req.signers then move (.accept i lab 0) else pure false) (v := fun i => decide (i ∈ lab.req.signers))
    (fun m s' => s' = { s with nonces := s'.nonces, takes := s'.takes } ∧
      (∀ i : Fin p.N, m ≤ i.val → s'.nonces[i.val]? = some (i, true)) ∧ (∀ y ∈ s'.takes, y.2 = (lab, 0)) ∧
      ∀ i ∈ lab.req.signers, i.val < m → (i, lab, 0) ∈ s'.takes)
    (fun i s' ⟨a1, a2, a3, a4⟩ => by
      by_cases hi : i ∈ lab.req.signers
      · simp only [hi, if_true, decide_true]
        refine ⟨{ s' with nonces := s'.nonces.set i.val (i, false), takes := s'.takes ++ [(i, lab, 0)] }, does_call ?_,
          by rw [a1], fun j hj => (List.getElem?_set_ne (by omega)).trans (a2 j (by omega)), fun y hy => ?_, fun j hj h => ?_⟩
        · simp only [answer, answerWith, hn, a2 i le_rfl]
          rw [if_pos ⟨by simp [hC], trivial, hR, hi⟩, if_pos ⟨fun a ha _ => by rw [a1]; exact hb a ha, by rw [a1]; exact hr,
            by rw [a1]; exact hk i⟩]
          rfl
        · rcases List.mem_append.1 hy with h | h
          · exact a3 y h
          · rw [List.mem_singleton.1 h]
        · by_cases e : j = i
          · subst e; simp
          · exact List.mem_append_left _ (a4 j hj (by have : j.val ≠ i.val := fun h => e (Fin.ext h); omega))
      · simp only [hi, if_false, decide_false]
        refine ⟨s', does_pure _ _, a1, fun j hj => a2 j (by omega), a3, fun j hj h => a4 j hj ?_⟩
        have : j.val ≠ i.val := fun h => hi (Fin.ext h ▸ hj)
        omega)
    (s := s) ⟨rfl, fun i _ => hl i, by simp [hs], by simp⟩
  refine ⟨s', h1, h2, fun y hy => congrArg Prod.fst (h3 y hy), fun g l j hj => ?_⟩
  unfold State.took
  cases h : s'.takes.find? fun y => y.1 = j ∧ y.2.1 = lab with
  | none => simpa using List.find?_eq_none.1 h _ (h4 j hj j.2)
  | some y => exact congrArg (fun z => some z.2) (h3 y (List.mem_of_find?_eq_some h))

/-! ## The rounds -/

theorem shareOf_can (hC : p.Ch = ∅) (lab : Label p) (l : Fin p.κ) (j : Fin p.N) :
    Can O (shareOf (lab, 0, l) j 0) (shareIn O lab l j) := by
  refine can_bind (can_each (v := fun b => if b ∈ lab.req.senders then O (.stream lab 0 b j) else 0) fun b => ?_) rfl
  simp only [hC, Finset.notMem_empty, if_false]
  split_ifs <;> rfl

variable (E sl ω) in
/-- The signers took the label, the lane is live with `D` read as `d`, and each holder keeps `key`, `ρ` and `t`. -/
structure Taken (x : Name p) (d : Vec 6 Fq) (key : Layer.KeyShare L p.N) (rho : Rho) (t : Vec 6 Fq) (s : State p L) : Prop where
  took : ∀ j ∈ x.1.req.signers, s.took x j = some 0
  pub : x.pub = some (false, d)
  key : ∀ j, holderKey E sl ω s j x.1.rid.run = some (key, rho, t)

section Rounds
variable (hC : p.Ch = ∅ ∧ p.Cs = ∅) {lab : Label p} {l : Fin p.κ} {d : Vec 6 Fq} {key : Layer.KeyShare L p.N} {rho : Rho}
  {t : Vec 6 Fq} {s : State p L} (hs : Taken E sl ω (lab, 0, l) d key rho t s) {msg : Bytes}
include hC hs

theorem round1_phase (h1 : ∀ j, s.msg1 (lab, 0, l) j = none) :
    ∃ s', Does O H E sl ω (askRound1 (lab, 0, l) msg) s (fun j => if j ∈ lab.req.signers then
        some ((shareIn O lab l j).2.2.1 + O (.pad1 ((lab, 0, l), msg)) j) else none) s' ∧
      s' = { s with msg1 := s'.msg1 } ∧ ∀ j ∈ lab.req.signers, s'.msg1 (lab, 0, l) j = some msg := by
  obtain ⟨s', a, b, c⟩ := does_each (O := O) (H := H) (E := E) (sl := sl) (ω := ω)
    (f := fun j => if j ∈ lab.req.signers then move (.round1 (lab, 0, l) j msg) else pure none)
    (v := fun j => if j ∈ lab.req.signers then some ((shareIn O lab l j).2.2.1 + O (.pad1 ((lab, 0, l), msg)) j) else none)
    (fun m s' => s' = { s with msg1 := s'.msg1 } ∧
      ∀ j : Fin p.N, s'.msg1 (lab, 0, l) j = if j ∈ lab.req.signers ∧ j.val < m then some msg else none)
    (fun i s' ⟨a1, a2⟩ => by
      by_cases hi : i ∈ lab.req.signers
      · simp only [if_pos hi]
        refine ⟨{ s' with msg1 := update s'.msg1 (lab, 0, l) (update (s'.msg1 (lab, 0, l)) i (some msg)) }, does_call ?_,
          by rw [a1], fun j => ?_⟩
        · have ht : s'.took (lab, 0, l) i = some 0 := by rw [a1]; exact hs.took i hi
          simp only [answer, answerWith, ht, hs.pub]
          rw [if_pos ⟨by simp [hC.2], by simp [a2]⟩]
          exact can_bind (shareOf_can hC.1 lab l i) (can_bind (can_ask _) rfl)
        · simp only [update_self]
          by_cases e : j = i
          · subst e; simp [hi]
          · have : j.val ≠ i.val := fun h => e (Fin.ext h)
            rw [update_of_ne e, a2]
            exact if_congr (and_congr_right fun _ => by omega) rfl rfl
      · simp only [if_neg hi]
        refine ⟨s', does_pure _ _, a1, fun j => (a2 j).trans (if_congr (and_congr_right fun hj => ?_) rfl rfl)⟩
        have : j.val ≠ i.val := fun h => hi (Fin.ext h ▸ hj)
        omega)
    (s := s) ⟨rfl, by simp [h1]⟩
  exact ⟨s', a, b, fun j hj => (c j).trans (if_pos ⟨hj, j.2⟩)⟩

theorem round2_phase (h1 : ∀ j ∈ lab.req.signers, s.msg1 (lab, 0, l) j = some msg) (h2 : ∀ j, s.e2 (lab, 0, l) j = none)
    (e : Fin 308 → Fq) :
    let c := cOf H (muOf H (.of (rho, E rho) t) msg) (highOfPacked d e)
    ∃ s', Does O H E sl ω (askRound2 (lab, 0, l) e) s (fun j => if j ∈ lab.req.signers then
        some (((shareIn O lab l j).1 + 8 • scale c (Layer.weight lab.req.signers j • key.1),
          (shareIn O lab l j).2.1 + 16 • (E rho).app (scale c (Layer.weight lab.req.signers j • key.1))) +
          O (.pad2 ((lab, 0, l), msg, e)) j) else none) s' ∧
      s' = { s with e2 := s'.e2 } ∧ ∀ j ∈ lab.req.signers, s'.e2 (lab, 0, l) j = some e := by
  intro c
  obtain ⟨s', a, b, c⟩ := does_each (O := O) (H := H) (E := E) (sl := sl) (ω := ω)
    (f := fun j => if j ∈ lab.req.signers then move (.round2 (lab, 0, l) j e) else pure none)
    (v := fun j => if j ∈ lab.req.signers then
        some (((shareIn O lab l j).1 + 8 • scale c (Layer.weight lab.req.signers j • key.1),
          (shareIn O lab l j).2.1 + 16 • (E rho).app (scale c (Layer.weight lab.req.signers j • key.1))) +
          O (.pad2 ((lab, 0, l), msg, e)) j) else none)
    (fun m s' => s' = { s with e2 := s'.e2 } ∧
      ∀ j : Fin p.N, s'.e2 (lab, 0, l) j = if j ∈ lab.req.signers ∧ j.val < m then some e else none)
    (fun i s' ⟨a1, a2⟩ => by
      by_cases hi : i ∈ lab.req.signers
      · simp only [if_pos hi]
        refine ⟨{ s' with e2 := update s'.e2 (lab, 0, l) (update (s'.e2 (lab, 0, l)) i (some e)) }, does_call ?_,
          by rw [a1], fun j => ?_⟩
        · have ht : s'.took (lab, 0, l) i = some 0 := by rw [a1]; exact hs.took i hi
          have hm : s'.msg1 (lab, 0, l) i = some msg := by rw [a1]; exact h1 i hi
          have hk : holderKey E sl ω s' i lab.rid.run = some (key, rho, t) := by rw [a1]; exact hs.key i
          simp only [answer, answerWith, ht, hs.pub, hm, hk]
          rw [if_pos (by simp [a2])]
          exact can_bind (a := muOf H (.of (rho, E rho) t) msg) rfl (can_bind (shareOf_can hC.1 lab l i) (can_bind (can_ask _) rfl))
        · simp only [update_self]
          by_cases e : j = i
          · subst e; simp [hi]
          · have : j.val ≠ i.val := fun h => e (Fin.ext h)
            rw [update_of_ne e, a2]
            exact if_congr (and_congr_right fun _ => by omega) rfl rfl
      · simp only [if_neg hi]
        refine ⟨s', does_pure _ _, a1, fun j => (a2 j).trans (if_congr (and_congr_right fun hj => ?_) rfl rfl)⟩
        have : j.val ≠ i.val := fun h => hi (Fin.ext h ▸ hj)
        omega)
    (s := s) ⟨rfl, by simp [h2]⟩
  exact ⟨s', a, b, fun j hj => (c j).trans (if_pos ⟨hj, j.2⟩)⟩

theorem round3_phase {e : Fin 308 → Fq} (h1 : ∀ j ∈ lab.req.signers, s.msg1 (lab, 0, l) j = some msg)
    (h2 : ∀ j ∈ lab.req.signers, s.e2 (lab, 0, l) j = some e) (h3 : ∀ j, s.v3 (lab, 0, l) j = none) {psi : Vec 5 Fq}
    {psi' : Vec 6 Fq} (ok : Passes d t (cOf H (muOf H (.of (rho, E rho) t) msg) (highOfPacked d e)) (highOfPacked d e, psi, psi'))
    (g : Fin p.N → L.F) :
    let c := cOf H (muOf H (.of (rho, E rho) t) msg) (highOfPacked d e)
    ∃ s', Does O H E sl ω (askRound3 (lab, 0, l) psi psi') s (fun j => if j ∈ lab.req.signers then
        some (((shareIn O lab l j).2.2.2.1 + O (.g (((lab, 0, l), msg, e, psi, psi'), j, g j)),
          lockOf L lab.req.signers j (shareIn O lab l j) key (ω.key lab.rid.run j) (g j) c t (L.pack (e, psi, psi'))) +
          O (.pad3 ((lab, 0, l), msg, e, psi, psi')) j) else none) s' ∧
      s' = { s with v3 := s'.v3 } ∧ ∀ j ∈ lab.req.signers, s'.v3 (lab, 0, l) j = some (psi, psi') := by
  intro c
  obtain ⟨s', a, b, c⟩ := does_each (O := O) (H := H) (E := E) (sl := sl) (ω := ω)
    (f := fun j => if j ∈ lab.req.signers then move (.round3 (lab, 0, l) j psi psi') else pure none)
    (v := fun j => if j ∈ lab.req.signers then
        some (((shareIn O lab l j).2.2.2.1 + O (.g (((lab, 0, l), msg, e, psi, psi'), j, g j)),
          lockOf L lab.req.signers j (shareIn O lab l j) key (ω.key lab.rid.run j) (g j) c t (L.pack (e, psi, psi'))) +
          O (.pad3 ((lab, 0, l), msg, e, psi, psi')) j) else none)
    (fun m s' => s' = { s with v3 := s'.v3 } ∧
      ∀ j : Fin p.N, s'.v3 (lab, 0, l) j = if j ∈ lab.req.signers ∧ j.val < m then some (psi, psi') else none)
    (fun i s' ⟨a1, a2⟩ => by
      by_cases hi : i ∈ lab.req.signers
      · simp only [if_pos hi]
        refine ⟨{ s' with v3 := update s'.v3 (lab, 0, l) (update (s'.v3 (lab, 0, l)) i (some (psi, psi'))) }, does_call ?_,
          by rw [a1], fun j => ?_⟩
        · have ht : s'.took (lab, 0, l) i = some 0 := by rw [a1]; exact hs.took i hi
          have hm : s'.msg1 (lab, 0, l) i = some msg := by rw [a1]; exact h1 i hi
          have he : s'.e2 (lab, 0, l) i = some e := by rw [a1]; exact h2 i hi
          have hk : holderKey E sl ω s' i lab.rid.run = some (key, rho, t) := by rw [a1]; exact hs.key i
          simp only [answer, answerWith, ht, hs.pub, hm, he, hk]
          rw [if_pos (by simp [a2])]
          refine can_bind (a := muOf H (.of (rho, E rho) t) msg) rfl ?_
          change Can O (if Passes d t c (highOfPacked d e, psi, psi') then _ else _) _
          rw [if_pos ok]
          exact can_bind (can_sample (PMF.mem_support_uniformOfFintype (g i))) (can_bind (can_ask _) (can_bind (can_ask _)
            (can_bind (shareOf_can hC.1 lab l i) rfl)))
        · simp only [update_self]
          by_cases e : j = i
          · subst e; simp [hi]
          · have : j.val ≠ i.val := fun h => e (Fin.ext h)
            rw [update_of_ne e, a2]
            exact if_congr (and_congr_right fun _ => by omega) rfl rfl
      · simp only [if_neg hi]
        refine ⟨s', does_pure _ _, a1, fun j => (a2 j).trans (if_congr (and_congr_right fun hj => ?_) rfl rfl)⟩
        have : j.val ≠ i.val := fun h => hi (Fin.ext h ▸ hj)
        omega)
    (s := s) ⟨rfl, by simp [h3]⟩
  exact ⟨s', a, b, fun j hj => (c j).trans (if_pos ⟨hj, j.2⟩)⟩
end Rounds

theorem mask_phase (d : Bare.D3 (Name p)) (g : Fin p.N → L.F) (s : State p L) :
    Does O H E sl ω (askMasks d g) s (fun j => if j ∈ d.1.1.req.signers then O (.g (d, j, g j)) else 0) s := by
  obtain ⟨s', a, rfl⟩ := does_each (O := O) (H := H) (E := E) (sl := sl) (ω := ω)
    (f := fun j => if j ∈ d.1.1.req.signers then move (.oracle (d, j, g j)) else pure 0)
    (v := fun j => if j ∈ d.1.1.req.signers then O (.g (d, j, g j)) else 0) (fun _ s' => s' = s)
    (fun i s' h => by
      subst h
      by_cases hi : i ∈ d.1.1.req.signers
      · simp only [if_pos hi]; exact ⟨_, does_call (can_map (·, s') (can_ask _)), rfl⟩
      · simp only [if_neg hi]; exact ⟨_, does_pure _ _, rfl⟩) rfl
  exact a
end GyreHelped.Engine.Witness
