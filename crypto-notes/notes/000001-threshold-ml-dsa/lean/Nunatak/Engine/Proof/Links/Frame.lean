import Nunatak.Engine.Proof.Links.Engine
import Nunatak.Engine.Proof.Links.Statement
/-! # What the steps on links keep of the engine's state

`Tidy` is the part of the structural invariant that the steps on links read: each name has one request, and each run is the
run of an honest signer with its request under its name. `Moves` says what the taking of a part or of a body changes once the
seeds are read: one run, with its plan, role, bytes and name kept, and nothing of the names, the dealer's answers and the
forger's keys. -/
noncomputable section
namespace Nunatak.Engine.Links
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts

variable {F : Field₂} {M : EtaMac}

/-- Each name has one request, each run is the run of an honest signer with its request under its name, and only a run of the
second signer holds a part of the second signer's form. -/
structure Tidy (c : Corruption) (z : RState F M) : Prop where
  one : ∀ x ∈ z.names, ∀ y ∈ z.names, x.2 = y.2 → x.1 = y.1
  honest : ∀ r ∈ z.runs, ¬ c.At r.plan.roles (roleOf r.me)
  named : ∀ r ∈ z.runs, ∀ sd, r.sid = some sd → ∃ rq, r.request = some rq ∧ (rq, sd) ∈ z.names
  form : ∀ r ∈ z.runs, ∀ p, r.st.part = some (.inr p) → r.me = 1
/-- The two runs have one role, plan, pair of fresh strings and name. -/
def SameRun (r r' : Run F M) : Prop := r'.me = r.me ∧ r'.plan = r.plan ∧ r'.own = r.own ∧ r'.other = r.other ∧ r'.sid = r.sid
theorem SameRun.request {r r' : Run F M} (h : SameRun r r') : r'.request = r.request := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  simp only [Run.request, h1, h2, h3, h4]
theorem plan_of_request {r : Run F M} {rq : Request} (h : r.request = some rq) : rq.plan = r.plan := by
  unfold Run.request at h
  obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 h
  split_ifs <;> rfl
/-- A step on run `i`, which is `r`: it changes that run within `SameRun`, with its part kept or a new part of `New`, adds
slips, and keeps the names, the dealer's answers and the forger's keys. -/
structure Moves (New : Part F M → Prop) (i : ℕ) (r : Run F M) (z z' : RState F M) : Prop where
  names : z'.names = z.names
  dealt : z'.dealt = z.dealt
  keys : z'.forgerKeys = z.forgerKeys
  slips : z.slips <+: z'.slips
  runs : ∃ r', SameRun r r' ∧ (r'.st.part = r.st.part ∨ ∃ P, New P ∧ r'.st.part = some P) ∧ z'.runs = z.runs.set i r'

section Tidy
variable {c : Corruption} {z z' : RState F M} {New : Part F M → Prop}
theorem tidy_init : Tidy c (RState.init F M) := 
  ⟨by simp [RState.init], by simp [RState.init], by simp [RState.init], fun _ h => absurd h List.not_mem_nil⟩
theorem Tidy.congr (h : Tidy c z) (hr : z'.runs = z.runs) (hn : z'.names = z.names) : Tidy c z' :=
  ⟨hn ▸ h.one, hr ▸ h.honest, by rw [hr, hn]; exact h.named, hr ▸ h.form⟩
theorem Tidy.runName (h : Tidy c z) {r : Run F M} (hr : r ∈ z.runs) {rq : Request} {sd : Sid} (hq : r.request = some rq)
    (hs : r.sid = some sd) : (rq, sd) ∈ z.names := by
  obtain ⟨rq', e, hn⟩ := h.named r hr sd hs
  rw [hq] at e; cases e; exact hn
theorem named_names (z : RState F M) (rq : Request) (sd : Sid) : (z.named rq sd).names = z.names ++ [(rq, sd)] := by
  unfold RState.named; split_ifs <;> rfl
theorem slip_names (z : RState F M) (k : SlipKind) (b : Prop) : (z.slip k b).names = z.names := by
  unfold RState.slip; split_ifs <;> rfl
theorem slip_dealt (z : RState F M) (k : SlipKind) (b : Prop) : (z.slip k b).dealt = z.dealt := by
  unfold RState.slip; split_ifs <;> rfl
theorem slip_keys (z : RState F M) (k : SlipKind) (b : Prop) : (z.slip k b).forgerKeys = z.forgerKeys := by
  unfold RState.slip; split_ifs <;> rfl
theorem slip_index (z : RState F M) (k : SlipKind) (b : Prop) : (z.slip k b).index = z.index := by
  unfold RState.slip; split_ifs <;> rfl
theorem named_dealt (z : RState F M) (rq : Request) (sd : Sid) : (z.named rq sd).dealt = z.dealt := by
  unfold RState.named; split_ifs <;> exact slip_dealt _ _ _
theorem named_keys (z : RState F M) (rq : Request) (sd : Sid) : (z.named rq sd).forgerKeys = z.forgerKeys := by
  unfold RState.named; split_ifs <;> exact slip_keys _ _ _
theorem not_of_slip_nil {k : SlipKind} {b : Prop} (h : (z.slip k b).slips = []) : ¬ b := by
  intro hb; simp [RState.slip, hb] at h
/-- A name given with no slip belongs to no other request. -/
theorem eq_of_named {rq : Request} {sd : Sid} (hl : (z.named rq sd).slips = []) : ∀ x ∈ z.names, x.2 = sd → x.1 = rq := by
  intro x hx e
  by_contra hne
  unfold RState.named at hl
  split_ifs at hl
  · exact not_of_slip_nil hl (Or.inl ⟨x, hx, e, hne⟩)
  · exact not_of_slip_nil hl (Or.inl ⟨x, hx, e, hne⟩)
theorem Tidy.name (h : Tidy c z) {rq : Request} {sd : Sid} (hl : (z.named rq sd).slips = []) : Tidy c (z.named rq sd) := by
  refine ⟨?_, named_runs z rq sd ▸ h.honest, ?_, named_runs z rq sd ▸ h.form⟩
  · simp only [named_names, List.mem_append, List.mem_singleton]
    rintro x (hx | rfl) y (hy | rfl) e
    · exact h.one x hx y hy e
    · exact eq_of_named hl x hx e
    · exact (eq_of_named hl y hy e.symm).symm
    · rfl
  · rw [named_runs, named_names]
    intro r hr sd' e
    obtain ⟨rq', e1, e2⟩ := h.named r hr sd' e
    exact ⟨rq', e1, List.mem_append_left _ e2⟩
theorem Tidy.add (h : Tidy c z) {r : Run F M} (hr : z'.runs = z.runs ++ [r]) (hn : z'.names = z.names)
    (h1 : ¬ c.At r.plan.roles (roleOf r.me)) (h2 : ∀ sd, r.sid = some sd → ∃ rq, r.request = some rq ∧ (rq, sd) ∈ z.names)
    (h3 : r.st.part = none) : Tidy c z' := by
  refine ⟨hn ▸ h.one, ?_, ?_, ?_⟩
  · simp only [hr, List.mem_append, List.mem_singleton]
    rintro x (hx | rfl)
    exacts [h.honest x hx, h1]
  · simp only [hr, hn, List.mem_append, List.mem_singleton]
    rintro x (hx | rfl)
    exacts [h.named x hx, h2]
  · simp only [hr, List.mem_append, List.mem_singleton]
    rintro x (hx | rfl)
    exacts [h.form x hx, fun p e => by rw [h3] at e; cases e]
theorem Tidy.set (h : Tidy c z) {i : ℕ} {r : Run F M} (hr : z'.runs = z.runs.set i r) (hn : z'.names = z.names)
    (h1 : ¬ c.At r.plan.roles (roleOf r.me)) (h2 : ∀ sd, r.sid = some sd → ∃ rq, r.request = some rq ∧ (rq, sd) ∈ z.names)
    (h3 : ∀ p, r.st.part = some (.inr p) → r.me = 1) : Tidy c z' := by
  refine ⟨hn ▸ h.one, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rcases List.mem_or_eq_of_mem_set (hr ▸ hx) with hx | rfl
    exacts [h.honest x hx, h1]
  · rw [hn]
    rcases List.mem_or_eq_of_mem_set (hr ▸ hx) with hx | rfl
    exacts [h.named x hx, h2]
  · rcases List.mem_or_eq_of_mem_set (hr ▸ hx) with hx | rfl
    exacts [h.form x hx, h3]
theorem Tidy.moves (h : Tidy c z) {i : ℕ} {r : Run F M} (hr : r ∈ z.runs) (m : Moves New i r z z')
    (hN : ∀ p, New (.inr p) → r.me = 1) : Tidy c z' := by
  obtain ⟨r', e, hp, hs⟩ := m.runs
  refine h.set hs m.names ?_ ?_ fun p ep => ?_
  · rw [e.1, e.2.1]; exact h.honest r hr
  · rw [e.request, e.2.2.2.2]; exact h.named r hr
  · rw [e.1]
    rcases hp with hp | ⟨P, hP, hp⟩
    · exact h.form r hr p (hp ▸ ep)
    · rw [hp] at ep; cases ep; exact hN p hP
theorem Tidy.adopt (h : Tidy c z) {i : ℕ} {r : Run F M} (hr : r ∈ z.runs) {n₂ : B32} {sd : Sid} (h0 : r.me = 0)
    (hn : (⟨r.plan, r.own, n₂⟩, sd) ∈ z.names) : Tidy c (z.setRun i { r with other := some n₂, sid := some sd }) :=
  h.set rfl rfl (h.honest r hr) (fun sd' e => by cases e; exact ⟨_, by simp [Run.request, h0], hn⟩) (h.form r hr)
theorem moves_setRun (z : RState F M) (i : ℕ) {r r' : Run F M} (h : SameRun r r')
    (hp : r'.st.part = r.st.part ∨ ∃ P, New P ∧ r'.st.part = some P) : Moves New i r z (z.setRun i r') :=
  ⟨rfl, rfl, rfl, List.prefix_refl _, r', h, hp, rfl⟩
theorem Moves.drop {i : ℕ} {r : Run F M} (m : Moves New i r z z') (p : Party) (plan : Plan) : Moves New i r z (z'.drop p plan) :=
  ⟨m.names, m.dealt, m.keys, m.slips, m.runs⟩
theorem Moves.keepWith {i : ℕ} {r : Run F M} (m : Moves New i r z z') (r' : Run F M) (sd : Sid) (g : Fin cap → Vec 5 (ZMod 8)) :
    Moves New i r z (z'.keepWith r' sd g) := ⟨m.names, m.dealt, m.keys, m.slips, m.runs⟩
theorem Moves.keep {i : ℕ} {r : Run F M} (m : Moves New i r z z') (r' : Run F M) (I : Inputs F M) :
    Moves New i r z (z'.keep r' I) := ⟨m.names, m.dealt, m.keys, m.slips, m.runs⟩
theorem Moves.join {i : ℕ} {r : Run F M} (m : Moves New i r z z') (rq : Request) (sd : Sid) (idx : List ℕ) :
    Moves New i r z (z'.join rq sd idx) := ⟨m.names, m.dealt, m.keys, m.slips, m.runs⟩
theorem moves_failRun (z : RState F M) (i : ℕ) (r : Run F M) : Moves New i r z (z.failRun i r) := by
  unfold RState.failRun
  split_ifs
  · exact moves_setRun _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ (Or.inl rfl)
  · refine Moves.drop (moves_setRun _ _ ?_ ?_) _ _
    exacts [⟨rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl]
theorem Moves.slip {i : ℕ} {r : Run F M} {k : SlipKind} {b : Prop} (m : Moves New i r (z.slip k b) z') : Moves New i r z z' :=
  ⟨m.names.trans (slip_names _ _ _), m.dealt.trans (slip_dealt _ _ _), m.keys.trans (slip_keys _ _ _),
    (RState.slips_slip _ _ _).trans m.slips, by rw [← slip_runs z k b]; exact m.runs⟩
/-- With both signers honest and a party corrupt, that party is the dealer. -/
theorem at_zero_of_both {roles : Roles} (h : BothHonest c roles) (ha : c.active = true) : c.At roles 0 := by
  refine ⟨ha, ?_⟩
  have h1 : c.role roles ≠ 1 := fun e => h.1 ⟨ha, e⟩
  have h2 : c.role roles ≠ 2 := fun e => h.2 ⟨ha, e⟩
  revert h1 h2; generalize c.role roles = x; decide +revert
/-- A run of an honest signer under roles with a corrupt signer faces that signer. -/
theorem at_other {roles : Roles} {me : Signer} (h : ¬ BothHonest c roles) (hme : ¬ c.At roles (roleOf me)) :
    c.At roles (roleOf (1 - me)) := by
  by_contra hn
  refine h ?_
  fin_cases me
  · exact ⟨hme, hn⟩
  · exact ⟨hn, hme⟩
theorem At.unique {roles : Roles} {x y : Role} (hx : c.At roles x) (hy : c.At roles y) : x = y := hx.2.symm.trans hy.2
/-- The key that the party in a role lacks is hidden exactly when no other role is corrupt. -/
theorem hiddenKey_of_at {roles : Roles} {x : Role} (hx : c.At roles x) (y : Role) : hiddenKey c (roles y) ↔ y = x := by
  unfold hiddenKey
  refine ⟨fun h => ?_, fun e _ => ?_⟩
  · rw [← hx.2, Corruption.role, ← h hx.1, Equiv.symm_apply_apply]
  · rw [e, ← hx.2, Corruption.role, Equiv.apply_symm_apply]
end Tidy

section Play
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {W : World} {Q : Type} {R : Q → Type} {σ : Type} (π : Play F M) (h : Hook F M W Q R σ) (A : Mat) (c : Corruption)
  {B : σ → Prop}
theorem leaves_run {α : Type} {P : α → Prop} (hB : ∀ y s, B s → Leaves (fun r => B r.2) (h.ora (.inr y) s)) {p : Ask F M α}
    (hp : Leaves P p) {s : σ} (hs : B s) : Leaves (fun r => P r.1 ∧ B r.2) (h.run p s) := by
  unfold Hook.run
  induction p generalizing s with
  | ret a => exact ⟨hp, hs⟩
  | draw d f ih => exact fun b => ih b (hp b) hs
  | ask x f ih => exact leaves_bind_of (hB x s hs) fun r hr => ih r.1 (hp r.1) hr
theorem part_send (I : Inputs F M) (P : Part F M) (st : RunState F M) :
    Leaves (fun q => q.2.part = st.part) (π.send I P st) := leaves_bind_all _ fun _ => leaves_pure rfl
theorem part_take (I J : Inputs F M) (P P' : Part F M) (st : RunState F M) (b : Body F) :
    Leaves (fun q => q.2.part = st.part) (π.take I J P P' st b) := by
  refine leaves_bind_all _ fun ok => ?_
  dsimp only
  split_ifs
  · exact leaves_pure rfl
  · refine leaves_bind_of (part_send π _ _ _) fun q hq => ?_
    split_ifs
    · exact leaves_pure rfl
    · exact leaves_pure hq
  · exact leaves_pure rfl
/-- The padded part as a signer reads it: just the values that the plan has. -/
def cutPart (rq : Request) (x : Part F M) : Part F M := match x with | .inl p => .inl (p.restrict rq) | .inr p => .inr (p.restrict rq)
theorem moves_partAfter (hB : ∀ y s, B s → Leaves (fun r => B r.2) (h.ora (.inr y) s)) (seed : Piece → Sid → Seed F M) (i : ℕ)
    (r : Run F M) (rq : Request) (sd : Sid) (x : Part F M) (mac : B32) (z : RState F M) {s : σ} (hs : B s) :
    Leaves (fun q => Moves (fun P => π.plain (Run.inputs F M A r rq sd seed) (cutPart rq x) = some P) i r z q.2.1 ∧ B q.2.2)
      (π.partAfter h A c seed i r rq sd x mac z s) := by
  have run : ∀ {α : Type} (p : Ask F M α) s, B s → Leaves (fun r => B r.2) (h.run p s) := fun p s hs => leaves_serve _ hB p s hs
  unfold Play.partAfter
  refine leaves_bind_of (run _ _ hs) fun q hq => ?_
  obtain ⟨mac', s₁⟩ := q
  dsimp only
  split
  · rename_i P hP
    have hP' : π.plain (Run.inputs F M A r rq sd seed) (cutPart rq x) = some P := by
      split_ifs at hP
      exact hP
    refine leaves_bind_of (run _ _ hq) fun q hq => ?_
    obtain ⟨gs, s₂⟩ := q
    dsimp only
    split_ifs
    · refine leaves_bind_of (leaves_run h hB (part_send π _ _ _) hq) fun q hq => leaves_pure ⟨?_, hq.2⟩
      dsimp only
      refine Moves.slip (moves_setRun _ _ ?_ (Or.inr ⟨P, hP', hq.1⟩)); exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · refine leaves_pure ⟨?_, hq⟩
      dsimp only
      refine Moves.slip (moves_setRun _ _ ?_ (Or.inr ⟨P, hP', rfl⟩)); exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · refine leaves_pure ⟨?_, hq⟩
    dsimp only
    refine Moves.slip (moves_setRun _ _ ?_ (Or.inl rfl)); exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem moves_takeAfter (hB : ∀ y s, B s → Leaves (fun r => B r.2) (h.ora (.inr y) s))
    (hS : ∀ seed rq sd z s, B s → Leaves (fun r => B r.1) (h.settle seed rq sd z s)) (seed seedS : Piece → Sid → Seed F M)
    (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (P : Part F M) (b : Body F) (z : RState F M) {s : σ} (hs : B s) :
    Leaves (fun q => Moves (fun _ => False) i r z q.2.1 ∧ B q.2.2) (π.takeAfter h A c seed seedS i r rq sd P b z s) := by
  unfold Play.takeAfter
  refine leaves_bind_of (leaves_run h hB (part_take π _ _ _ _ _ _) hs) fun q hq => ?_
  obtain ⟨⟨out, st⟩, s₁⟩ := q
  obtain ⟨hp, hq⟩ := hq
  dsimp only at hp hq ⊢
  have m : ∀ k₁ k₂ k₃ b₁ b₂ b₃ d, Moves (fun _ => False) i r z
      ((((z.slip k₁ b₁).slip k₂ b₂).slip k₃ b₃).setRun i { r with st := st, done := d }) := fun _ _ _ _ _ _ _ => by
    refine Moves.slip (Moves.slip (Moves.slip (moves_setRun _ _ ?_ (Or.inl hp)))); exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  split
  · refine leaves_pure ⟨?_, hq⟩
    dsimp only
    split_ifs
    · exact m _ _ _ _ _ _ _
    · exact (m _ _ _ _ _ _ _).drop _ _
  · split_ifs
    · exact leaves_bind_of (hS _ _ _ _ _ hq) fun q hq => leaves_pure ⟨((m _ _ _ _ _ _ _).keepWith _ _ _).join _ _ _, hq⟩
    · exact leaves_pure ⟨(m _ _ _ _ _ _ _).keepWith _ _ _, hq⟩
    · exact leaves_pure ⟨m _ _ _ _ _ _ _, hq⟩
theorem adds_seedsZ (rq : Request) (sd : Sid) (z : RState F M) (s : σ) :
    Leaves (fun r => z.slips <+: r.2.1.slips) (h.seedsZ c rq sd z s) :=
  leaves_bind_all _ fun _ => leaves_pure (RState.slips_slip (z.known c rq sd _) _ _)
/-- The operations over the computations of a run only add slips. -/
theorem adds_play (pc : Party → ModPair) : (Ops.play π h A c pc).AddsSlips where
  ora y z s := by
    refine leaves_bind_all _ fun q => leaves_pure ((?_ : z.slips <+: _).trans (RState.slips_slip _ _ _))
    obtain ⟨v, s'⟩ := q
    dsimp only
    split
    · exact RState.slips_named _ _ _
    all_goals exact List.prefix_refl _
  seeds := adds_seedsZ h c
  deal rq t₁ t₂ z s := by
    refine leaves_bind_all _ fun q => leaves_bind_of (adds_seedsZ h c _ _ _ _) fun q' hq => ?_
    have e := (RState.slips_named z rq q.1).trans hq
    obtain ⟨seed, z', s'⟩ := q'
    dsimp only
    split_ifs
    · exact leaves_bind_all _ fun _ => leaves_pure e
    · exact leaves_pure e
  part i r rq sd x mac z s :=
    leaves_bind_of (adds_seedsZ h c _ _ _ _) fun q hq =>
      leaves_mono (moves_partAfter (B := fun _ => True) _ h A c (fun _ _ _ => leaves_true (fun _ => trivial) _) _ _ _ _ _ _ _ _
        trivial) fun _ m => hq.trans m.1.slips
  take i r b z s := by
    simp only [Ops.play]
    split
    · split_ifs
      · exact leaves_bind_of (adds_seedsZ h c _ _ _ _) fun q hq =>
          leaves_mono (moves_takeAfter (B := fun _ => True) _ h A c (fun _ _ _ => leaves_true (fun _ => trivial) _)
            (fun _ _ _ _ _ _ => leaves_true (fun _ => trivial) _) _ _ _ _ _ _ _ _ _ trivial) fun _ m => hq.trans m.1.slips
      · exact leaves_pure (List.prefix_refl _)
    · exact leaves_pure (List.prefix_refl _)
end Play

section Stage
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {W : World} {Q : Type} {R : Q → Type} {σ : Type} (X : Plug F M Q R σ) (A : Mat) (base : Ops F M W Q R σ)
  (c : Corruption) {D : RState F M → σ → Prop} {B : σ → σ → Prop}
theorem part_plugTake (I : Inputs F M) (S : Stored F M) (cs : Coins F) (st : RunState F M) (b : Body F) :
    Leaves (fun q => q.2.part = st.part) (X.take I S cs st b) := by
  refine leaves_bind_all _ fun ok => ?_
  dsimp only
  split_ifs
  · exact leaves_pure rfl
  · refine leaves_bind_all _ fun q => ?_
    split_ifs <;> exact leaves_pure rfl
  · exact leaves_pure rfl
theorem moves_stagePart (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (x : Part F M) (mac : B32) (z : RState F M) (s : σ)
    (G : Store F M) (hs : Leaves (fun q => D q.2.1 q.2.2) (base.seeds rq sd (z, s))) :
    Leaves (fun q => ∃ z₁, D z₁ q.2.2 ∧ Moves (fun P => ∃ S : Stored F M, P = S.part r.me) i r z₁ q.2.1)
      (stagePart X A base c i r rq sd x mac z s G) := by
  unfold stagePart
  refine leaves_bind_of hs fun q hq => leaves_bind_all _ fun mac' => ?_
  obtain ⟨seed, z₁, s₁⟩ := q
  dsimp only at hq ⊢
  split
  · split_ifs
    · refine leaves_bind_all _ fun out => leaves_pure ⟨z₁, hq, ?_⟩
      dsimp only
      refine Moves.slip (moves_setRun _ _ ?_ (Or.inr ⟨_, ⟨_, rfl⟩, rfl⟩)); exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · refine leaves_pure ⟨z₁, hq, ?_⟩
      dsimp only
      refine Moves.slip (moves_setRun _ _ ?_ (Or.inr ⟨_, ⟨_, rfl⟩, rfl⟩)); exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · refine leaves_pure ⟨z₁, hq, ?_⟩
      dsimp only
      refine Moves.slip (moves_setRun _ _ ?_ (Or.inl rfl)); exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · refine leaves_pure ⟨z₁, hq, ?_⟩
    dsimp only
    refine Moves.slip (moves_setRun _ _ ?_ (Or.inl rfl)); exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem moves_stageClose (hB : ∀ s, B s s) (hS : ∀ rq sd z s, Leaves (fun r => B s r.1) (X.settle rq sd z s)) (i : ℕ)
    (r : Run F M) (b : Body F) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) (S : Stored F M)
    (out : Option (Option (Body F) × Bool)) (st : RunState F M) (hp : st.part = r.st.part) (z : RState F M) (s : σ) :
    Leaves (fun q => Moves (fun _ => False) i r z q.2.1 ∧ B s q.2.2) (stageClose X A c i r b rq sd seed S out st z s) := by
  have m : ∀ k₁ k₂ b₁ b₂ d, Moves (fun _ => False) i r z
      (((z.slip k₁ b₁).slip k₂ b₂).setRun i { r with st := st, done := d }) := fun _ _ _ _ _ => by
    refine Moves.slip (Moves.slip (moves_setRun _ _ ?_ (Or.inl hp))); exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  unfold stageClose
  dsimp only
  split
  · refine leaves_pure ⟨?_, hB s⟩
    dsimp only
    split_ifs
    · exact m _ _ _ _ _
    · exact (m _ _ _ _ _).drop _ _
  · split_ifs
    · exact leaves_bind_of (hS _ _ _ _) fun q hq => leaves_pure ⟨((m _ _ _ _ _).keep _ _).join _ _ _, hq⟩
    · exact leaves_pure ⟨(m _ _ _ _ _).keep _ _, hB s⟩
    · exact leaves_pure ⟨m _ _ _ _ _, hB s⟩
/-- The operations toward a corrupt signer only add slips, if those of the base do. -/
theorem adds_opsWith (hb : base.AddsSlips) (pc : Party → ModPair)
    (first : Request → Sid → (Piece → Sid → Seed F M) → Prog Q R (Stored F M)) : (opsWith X A base c pc first).AddsSlips where
  ora y z s := leaves_map _ (hb.ora y z s.1)
  seeds rq sd z s := leaves_map _ (hb.seeds rq sd z s.1)
  deal rq t₁ t₂ z s := by
    refine leaves_bind_all _ fun q => leaves_bind_of (hb.seeds _ _ _ _) fun q' hq => ?_
    have e := (RState.slips_named z rq q.1).trans hq
    obtain ⟨seed, z', s'⟩ := q'
    dsimp only
    split_ifs
    · split
      · exact leaves_pure e
      · exact leaves_bind_all _ fun _ => leaves_pure e
    · exact leaves_pure e
  part i r rq sd x mac z s := by
    refine leaves_map _ ?_
    split_ifs
    · exact hb.part _ _ _ _ _ _ _ _
    · exact leaves_mono (moves_stagePart X A base c (D := fun z₁ _ => z.slips <+: z₁.slips) _ _ _ _ _ _ _ _ _ (hb.seeds _ _ _ _))
        fun q ⟨_, h1, h2⟩ => h1.trans h2.slips
  take i r b z s := by
    refine leaves_map _ ?_
    split_ifs
    · exact hb.take _ _ _ _ _
    · unfold stageTake
      split
      · split_ifs
        · refine leaves_bind_of (hb.seeds _ _ _ _) fun q hq => ?_
          obtain ⟨seed, z₁, s₁⟩ := q
          dsimp only at hq ⊢
          split
          · exact leaves_bind_of (part_plugTake X _ _ _ _ _) fun q hp => leaves_mono (moves_stageClose X A c (B := fun _ _ => True)
              (fun _ => trivial) (fun _ _ _ _ => leaves_true (fun _ => trivial) _) _ _ _ _ _ _ _ _ _ hp _ _)
              fun _ m => hq.trans m.1.slips
          · exact leaves_pure hq
        · exact leaves_pure (List.prefix_refl _)
      · exact leaves_pure (List.prefix_refl _)
end Stage
end Nunatak.Engine.Links
