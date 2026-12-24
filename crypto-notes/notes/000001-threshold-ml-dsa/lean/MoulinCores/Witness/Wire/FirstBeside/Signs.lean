import MoulinCores.Witness.Wire.FirstBeside.Ending
import MoulinCores.Witness.Wire.FirstSigns
import MoulinCores.Witness.Wire.Beside.Signs

/-! # The first kind signs on messages beside corrupt parties -/
noncomputable section
namespace MoulinCores.Wire.First.Witness.Beside
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile}

section
open Wire.Witness.Run (Joint blur Passed Hashes)
open Honest (ask all makeKit makeNonce topAll stage)
open Follow (outputBy tryBy)
open Run (Upto stage_eq part_all forM_succ Serves Part Part.mapM Part.forM Part.drop and_left joint_calls crew_at)
variable {R : Rings p} {panel : p.Crew → Finset p.Party} {g : (z : Table R) → z.Val} {C C' : Finset p.Party} {N : Counts} {key : Key} {c : p.Crew}
  {ν a₀ : Name} {H : Bytes → Out} {ε : ℝ}

variable (C c ν a₀) in
/-- Calls that neither open nor release. Only signers join. -/
def Early (x : Call p) : Prop := Serves c ν a₀ x ∧
  match x with | .act _ (.join j) => j ∈ p.signers c \ C | .act _ (.open ..) | .act _ (.release ..) => False | _ => True
theorem Early.shut {x : Call p} (h : Early C c ν a₀ x) (n i j κ) : x ≠ .act n (.open i j κ) := fun e => by subst e; exact h.2
theorem Tied.admits {B T W V y kp} (h : Tied panel g C C' N key c ν a₀ B T W V y kp) {x : Call p} (hx : Early C c ν a₀ x)
    (po : Pooled C c B ∨ ∀ r ∈ B.requests, r.program = .kits) : W.Admits N x := by
  cases x with
  | act n x =>
    cases x with
    | join j =>
      intro c' e
      rw [Desk.program, h.book] at e
      obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      rcases po with ⟨⟨q, hq, z⟩, po⟩ | po
      · rw [h.pool, Desk.program, h.book, ← e₂, crew_at h.crew (show B.At n r from hr)]
        exact ⟨by rw [show (Relay.blank B).requests[(0 : ℕ → ℕ) n]? = _ from hq, ← z, ← crew_at h.crew hq]; rfl, po j hx.2⟩
      · rw [po r (List.mem_of_getElem? hr)] at e₁; cases e₁
    | «open» | release => exact hx.2.elim
    | ask => exact hx.1.1
    | _ => trivial
  | _ => trivial
variable (panel g C C' N key c ν a₀) in
def Before (k : ℕ) (s : Book p × Vault p) (t : Tally R × State R) : Prop := Rel panel g C C' N key c ν a₀ s t ∧ Pooled C c s.1 ∧ Upto k s.1

variable (F : Fits panel C C' R ε)
include F
theorem joint_kits {α : Type} {m : Adversary p α} (hm : Part (fun x => Early C c ν a₀ x ∧ ∀ r, x = .propose r → r.program = .kits) m) {s t}
    (i : Rel panel g C C' N key c ν a₀ s t ∧ (∀ r ∈ s.1.requests, r.program = .kits) ∧ Upto 0 s.1) :
    Joint (fun r r' => r'.1 = r.1 ∧ Rel panel g C C' N key c ν a₀ r.2 r'.2 ∧ (∀ q ∈ r.2.1.requests, q.program = .kits) ∧ Upto 0 r.2.1)
      (lawWith (onSteps C H N key) m s) (lawWith (onClerk panel H g C' N key c ν C) m t) :=
  hm.joint (Rel := fun s t => Rel panel g C C' N key c ν a₀ s t ∧ (∀ r ∈ s.1.requests, r.program = .kits) ∧ Upto 0 s.1) (onSteps_hash C H N key)
    (onClerk_hash panel H g C' N key c ν C) (fun x ⟨_, _⟩ ⟨_, _, _, _, _⟩ hx ⟨⟨e, h⟩, k, u⟩ => by
      cases e
      refine (h.step F hx.1.1 (h.admits hx.1 (.inr k))).mono fun r r' ⟨a, b, n⟩ => ⟨a, b, ?_, by rw [Upto, n.opens hx.1.shut]; exact u⟩
      rcases n.requests with z | ⟨q, e, z⟩ <;> rw [z]
      exacts [k, List.forall_mem_append.2 ⟨k, List.forall_mem_singleton.2 (hx.2 q e)⟩]) i
theorem joint_early {α : Type} {m : Adversary p α} (hm : Part (Early C c ν a₀) m) {k s t} (i : Before panel g C C' N key c ν a₀ k s t) :
    Joint (fun r r' => r'.1 = r.1 ∧ Before panel g C C' N key c ν a₀ k r.2 r'.2)
      (lawWith (onSteps C H N key) m s) (lawWith (onClerk panel H g C' N key c ν C) m t) :=
  hm.joint (onSteps_hash C H N key) (onClerk_hash panel H g C' N key c ν C) (fun x ⟨_, _⟩ ⟨_, _, _, _, _⟩ hx ⟨⟨e, h⟩, po, u⟩ => by
    cases e
    exact (h.step F hx.1 (h.admits hx (.inl po))).mono fun r r' ⟨a, b, n⟩ => ⟨a, b, po.next n, by rw [Upto, n.opens hx.shut]; exact u⟩) i
/-- The openings of one round. No signer passes stage `k`, and none waits for Release. -/
theorem joint_opens {α : Type} {n i : ℕ} {m : Adversary p α} (hm : Part (fun x => ∃ j, x = .act n (.open i j (0, 0))) m) {k} (hk : k ≤ p.last) {s t}
    (h : Before panel g C C' N key c ν a₀ k s t) : Joint (fun r r' => r'.1 = r.1 ∧ Before panel g C C' N key c ν a₀ (k + 1) r.2 r'.2 ∧
      ∀ j a v, r.2.1.phase j a ≠ some (.releasing, v)) (lawWith (onSteps C H N key) m s) (lawWith (onClerk panel H g C' N key c ν C) m t) := by
  have hs := h.1.2.sound
  refine (hm.joint (Rel := fun s t => Before panel g C C' N key c ν a₀ (k + 1) s t ∧ (∀ j a v, s.1.phase j a ≠ some (.releasing, v)) ∧
      ∀ j a s' v, s.1.phase j a = some (.before s', v) → s' ≤ k) (onSteps_hash C H N key) (onClerk_hash panel H g C' N key c ν C)
    (fun x ⟨B, _⟩ ⟨_, _, _, _, _⟩ ⟨j, hx⟩ ⟨⟨⟨e, h⟩, po, u⟩, nr, bf⟩ => ?one) ⟨⟨h.1, h.2.1, fun a s' j e => (h.2.2 a s' j e).trans (Nat.lt_succ_self _)⟩,
      fun j a v e => ?two, fun j a s' v e => ?three⟩).mono fun _ _ ⟨a, b, d, _⟩ => ⟨a, b, d⟩
  case one =>
    cases e; subst hx
    refine (and_left (h.step F (x := .act n (.open i j (0, 0))) ⟨trivial, nofun⟩ fun _ _ _ _ => by rw [h.pool]; rfl)
      (support_step (open_facts C N B n i j (0, 0)))).mono fun r r' ⟨⟨a, b, nx⟩, f₁, f₂⟩ => ⟨a, ⟨b, po.next nx, fun a s' l e => ?_⟩,
        fun l a v e => ?_, fun l a s' v e => ?_⟩
    · exact (f₂ a s' l e).elim (u a s' l) fun ⟨v, e⟩ => Nat.lt_succ_of_le (bf l a s' v e)
    · exact (f₁ l a _ v e).elim nofun (nr l a v)
    · exact (f₁ l a _ v e).elim nofun (bf l a s' v)
  case two =>
    have := (hs.phase j a _ _ e).2.2.2.2.2.1 _ (Nat.lt_succ_self _)
    exact absurd (h.2.2 a _ j (by rw [show s.1.opens a p.last j = _ from this]; simp)) (not_lt.2 hk)
  case three =>
    rcases s' with _ | s'
    · exact Nat.zero_le _
    · have := (hs.phase j a _ _ e).2.2.2.2.1.2.2.1 _ (Nat.lt_succ_self _)
      exact h.2.2 a _ j (by rw [show s.1.opens a s' j = _ from this]; simp)
/-- The last replies, with Check. -/
theorem joint_tells {α : Type} {n i : ℕ} {m : Adversary p α} (hm : Part (fun x => ∃ j ψ D, x = .act n (.tell i j ψ D)) m) {s t}
    (h : Good panel g C C' N key c ν a₀ s t) : Joint (fun r r' => r'.1 = r.1 ∧ Good panel g C C' N key c ν a₀ r.2 r'.2)
      (lawWith (onSteps C H N key) m s) (lawWith (onClerk panel H g C' N key c ν C) m t) :=
  hm.joint (onSteps_hash C H N key) (onClerk_hash panel H g C' N key c ν C) (fun x ⟨B, V⟩ ⟨_, _, _, _, _⟩ ⟨j, ψ, D, hx⟩ ⟨⟨e, h⟩, po, su⟩ => by
    cases e; subst hx
    obtain ⟨r₀, B', e, f⟩ := tell_facts C N B n i j (fun l a _ _ e => (h.sound.phase l a _ _ e).2.2.2.1) ψ D
    refine (and_left (h.step F (x := .act n (.tell i j ψ D)) ⟨trivial, nofun⟩ trivial) (P := fun r => r = (r₀, B', V)) fun r hr => by
      rw [steps_eq, e, lawWith_pure, PMF.pure_map] at hr; exact (PMF.mem_support_pure_iff ..).1 hr).mono
        fun r r' ⟨⟨a, b, nx⟩, z⟩ => ⟨a, b, po.next nx, fun a' l v ph cl => ?_⟩
    subst z
    refine (f l a' v ph).elim (fun ph => nx.checked (su a' l v ph ?_)) fun t => nx.test a' l v t cl
    rw [Clean, show B'.opens = _ from nx.opens nofun] at cl; exact cl) h

theorem joint_stage {S : Finset p.Party} {n k : ℕ} (hk : k ≤ p.last) {s t} (h : Before panel g C C' N key c ν a₀ k s t) :
    Joint (fun r r' => (k < p.last → Before panel g C C' N key c ν a₀ (k + 1) r.2 r'.2) ∧ (k = p.last → Good panel g C C' N key c ν a₀ r.2 r'.2))
      (lawWith (onSteps C H N key) (stage S n) s) (lawWith (onClerk panel H g C' N key c ν C) (stage S n) t) := by
  rw [stage_eq, lawWith_seq, lawWith_seq]
  refine (joint_opens F (n := n) (i := 0) (Part.mapM _ fun j => by
    exact ⟨⟨j, rfl⟩, fun r => ⟨by rcases r with _ | ⟨ψ, _ | _⟩ <;> rfl, trivial⟩⟩) hk h).bind
    fun r r' ⟨e, b, nr⟩ => ?_
  rw [e]
  rcases hk.lt_or_eq with z | z
  · exact (joint_early F (part_all fun _ _ => by exact ⟨⟨trivial, nofun⟩, trivial⟩) b).mono fun _ _ x => ⟨fun _ => x.2, fun w => absurd w z.ne⟩
  · exact (joint_tells F (part_all fun j _ => ⟨j, _, _, rfl⟩) ⟨b.1, b.2.1, fun a j v e => (nr j a v e).elim⟩).mono
      fun _ _ x => ⟨fun w => absurd z w.ne, fun _ => x.2⟩
theorem joint_stages {S : Finset p.Party} {n : ℕ} {s t} (h : Before panel g C C' N key c ν a₀ 0 s t) (k : ℕ) (hk : k ≤ p.last) :
    let m : Adversary p Unit := (List.range k).forM fun _ => stage S n
    Joint (fun r r' => Before panel g C C' N key c ν a₀ k r.2 r'.2) (lawWith (onSteps C H N key) m s) (lawWith (onClerk panel H g C' N key c ν C) m t) := by
  induction k with
  | zero => exact .pure h
  | succ k ih =>
    simp only [forM_succ, lawWith_seq]
    exact (ih (by omega)).bind fun _ _ b => (joint_stage F (by omega) b).mono fun _ _ x => x.1 hk
theorem joint_output (z₀ k msg w) {s t} (h : Good panel g C C' N key c ν (2, 0) s t ∨ Lost C key c (2, 0) s t) :
    Joint (fun r r' => (r.1 ≠ none → r'.1 = r.1) ∧ Run.Last r.2 r'.2) (lawWith (onSteps C H N key) (outputBy z₀ k msg w) s)
      (lawWith (onClerk panel H g C' N key c ν C) (outputBy z₀ k msg w) t) := by
  rw [outputBy, lawWith_seq, lawWith_seq, lawWith_call, lawWith_call]
  refine (ask_step F h).bind fun r r' ⟨e, i⟩ => ?_
  have hI := onSteps_hash (p := p) C H N key
  have hK := onClerk_hash panel H g C' N key c ν C
  have hs (z : Vec 5 Fq) : Hashes (p := p) (do
      let hash := fun x : Bytes => call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl x)
      let (ct, c) ← challengeOf hash (← digest hash k.pk msg) w
      let σ := signature k ct c w (z + z₀)
      pure (if ← accepts hash 55 k.pk msg σ then some σ else none)) := by
    simp only [digest, challengeOf, accepts, verify, recompute, LawfulMonad.bind_assoc, pure_bind]
    exact fun _ _ _ _ _ _ _ _ => trivial
  obtain ⟨r, s⟩ := r; obtain ⟨r', t⟩ := r'
  rcases r with _ | _ | z
  pick_goal 3
  · obtain rfl : r' = _ := e trivial
    exact ((hs z).joint hI hK s t).mono fun _ _ ⟨e₁, e₂, e₃⟩ => ⟨fun _ => e₁.symm, e₂ ▸ e₃ ▸ i⟩
  all_goals
    refine .indep fun u hu u' hu' => ?_
    obtain rfl := mem_lawWith_pure.1 hu
    refine ⟨fun x => (x rfl).elim, ?_⟩
    rcases r' with _ | _ | z
    · rw [mem_lawWith_pure.1 hu']; exact i
    · rw [mem_lawWith_pure.1 hu']; exact i
    · obtain ⟨-, -, -, -, e₃⟩ := ((hs z).joint hI hK s t).right hu'
      exact e₃ ▸ i

omit F in
theorem host_eq : onSteps (p := p) C H N key = Honest.host H key N C := by
  unfold onSteps Honest.host; congr 1 <;> funext x s <;> rcases x with x | x <;> rfl
theorem joint_drive (v : Choices p) (help : List (Pair × Vec 6 Fq)) (msg : Bytes) (hN : 1 ≤ N.tests)
    (hu : ∑ j ∈ p.signers v.crew \ C, v.points.unit j = 1) : Joint (fun r r' => (r.1 ≠ none → r'.1 = r.1) ∧ Run.Last r.2 r'.2)
      (lawWith (onSteps C H N key) (drive C v help msg) ({}, {}))
      (lawWith (onClerk panel H g C' N key v.crew (1, 0) C) (drive C v help msg) ({}, {})) := by
  rw [Follow.drive_eq]
  have host : onSteps (p := p) C H N key = Honest.host H key N C := host_eq
  have sv {x : Call p} (h : Wire.Witness.Run.Permits v.crew (2, 0) x) (h' : ∀ r, x = .propose r → r.nonce = fun _ => (1, 0) := by exact nofun) :
    Serves v.crew (1, 0) (2, 0) x := ⟨h, h'⟩
  have start : Rel panel g C C' N key v.crew (1, 0) (2, 0) ({}, {}) ({}, {}) := ⟨rfl, rfl, Ends.Held.first F.profile (few F), by simp, rfl, rfl,
    ⟨fun l j _ => by cases l <;> simp [Outer.Sent, Ends.down], fun _ _ => rfl⟩, nofun,
    fun _ _ x => absurd (subset_empty.1 x) (honest_nonempty F _).ne_empty, nofun, empty_subset _, rfl, rfl, nofun⟩
  have keyed : ∀ r ∈ (lawWith (onSteps C H N key) (ask .key) (({} : Book p), ({} : Vault p))).support, r.2.1 = { key := r.1, keyed := True } := by
    rw [lawWith_call]
    exact support_step (B := {}) (x := .key) (Φ := fun o => o.2 = { key := o.1, keyed := True }) (by
      rw [Book.step, if_neg not_false]; exact (Outer.Ends.map_iff _ _).2 fun _ => rfl)
  rw [lawWith_seq, lawWith_seq]
  refine (and_left (joint_kits F (m := ask .key) ⟨⟨⟨sv trivial, trivial⟩, nofun⟩, fun _ => ⟨rfl, trivial⟩⟩ ⟨start, by simp, nofun⟩) keyed).bind
    fun ⟨k, B, V⟩ ⟨k', t⟩ ⟨⟨e, i⟩, eB⟩ => ?_
  cases e
  obtain rfl : B = { key := k, keyed := True } := eB
  rcases k with _ | k
  · exact .pure ⟨fun _ => rfl, i.1.last⟩
  simp only [Follow.firstBy, Follow.secondBy, Follow.restBy, forM_succ, lawWith_seq, PMF.bind_bind]
  obtain ⟨B₁, s₁, -, -, r₁, -, -, l₁⟩ := Honest.seg_makeKit (v := v) (H := H) (key := key) (N := N) (C := C) (k := k) (B := { key := some k, keyed := True })
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) hu
  have pro (g : Program) : Early C v.crew (1, 0) (2, 0) (.propose (Honest.req v g)) := ⟨sv rfl fun _ e => by cases e; rfl, trivial⟩
  have act {n} {x : Act p} (h : Wire.Witness.Run.Permits v.crew (2, 0) (.act n x) := by exact trivial) : Serves v.crew (1, 0) (2, 0) (.act n x) := sv h
  refine (and_left (joint_kits F (m := makeKit v (Honest.hon v C)) ?_ i) (P := fun r => r.2.1 = B₁) fun r hr => ?_).bind fun r r' ⟨⟨_, i, _, u⟩, eB⟩ => ?_
  · exact (Part.drop ⟨pro _, fun _ e => by cases e; rfl⟩ (part_all fun _ hj => ⟨⟨act, hj⟩, nofun⟩)).bind fun _ =>
      .drop ⟨⟨act, trivial⟩, nofun⟩ (part_all fun _ _ => ⟨⟨act, trivial⟩, nofun⟩)
  · rw [host, s₁ V] at hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
  have b : Before panel g C C' N key v.crew (1, 0) (2, 0) 0 r.2 r'.2 := ⟨i, ⟨⟨_, by rw [Book.At, eB, r₁]; rfl, rfl⟩, fun j hj =>
    (i.2.sound.held j (.kit (0, 0)) (by rw [show (Relay.blank r.2.1).held j _ = _ from eB ▸ (l₁ j hj).2.2]; simp)).1⟩, u⟩
  have batch (n g) : Part (Early C v.crew (1, 0) (2, 0)) (Honest.batch v (Honest.hon v C) n g) := .drop (pro g) (part_all fun _ hj => ⟨act, hj⟩)
  refine (joint_early F (m := makeNonce v (Honest.hon v C)) ((batch _ _).bind fun _ => .drop ⟨act, trivial⟩ (part_all fun _ _ => ⟨act, trivial⟩)) b).bind
    fun _ _ ⟨_, b⟩ => (joint_early F (m := tryBy v (Honest.hon v C) _ _) ((batch _ _).bind fun _ => (Part.forM _ fun _ _ => .drop ⟨act, trivial⟩ (by exact trivial)).bind
      fun _ => .drop ⟨act, trivial⟩ ((Part.mapM _ fun _ => .call ⟨act, trivial⟩ fun _ => rfl).bind fun _ => .drop ⟨act, trivial⟩
        (part_all fun _ _ => ⟨act, trivial⟩))) b).bind fun _ _ ⟨_, b⟩ =>
    (joint_early F (m := topAll (Honest.hon v C) 2 msg) (Part.mapM _ fun _ => .call ⟨act, trivial⟩ fun _ => rfl) b).bind fun _ _ ⟨e, b⟩ => ?_
  rw [e]
  exact (joint_early F (part_all fun _ _ => ⟨act, trivial⟩) b).bind fun _ _ ⟨_, b⟩ => (joint_stages F b _ le_rfl).bind fun _ _ b =>
    (joint_stage F le_rfl b).bind fun _ _ b => (joint_calls (Rel := fun s t => Good panel g C C' N key v.crew (1, 0) (2, 0) s t ∨ Lost C key v.crew (2, 0) s t)
      (fun j => .act 2 (.release 0 j)) _ (fun j hj _ _ h => release_step F hN (mem_toList.1 hj) h) (.inl (b.2 rfl))).bind fun _ _ b =>
        joint_output F _ _ _ _ b
omit F in
theorem joint_of {v : Choices p} {A : Adversary p (Option Sig)} (h : Joint (fun r r' => (r.1 ≠ none → r'.1 = r.1) ∧ Run.Last r.2 r'.2)
      (lawWith (onSteps C H N key) A ({}, {})) (lawWith (onClerk panel H g C' N key v.crew (1, 0) C) A ({}, {}))) :
    Joint (fun r r' => (r.1.1 ≠ none → r'.1 = r.1.1) ∧ r'.2.vault = r.2 ∧ r'.2.desk.book.signed = r.1.2.signed)
      (fixed H ((around C N A).serve (keeper key) {})) (fixed (oracles H g) (played panel C C' N key (onMessages panel C v A))) := by
  rw [Honest.fixed_serve, Honest.around_eq, lawWith_serve, onMessages, played_eq]
  refine .map _ _ ?_
  change Joint _ (lawWith (Honest.host H key N C) _ _) _
  rw [← host_eq]; exact h
theorem joint (v : Choices p) (help : List (Pair × Vec 6 Fq)) (msg : Bytes) (hN : 1 ≤ N.tests) (hu : ∑ j ∈ p.signers v.crew \ C, v.points.unit j = 1) :
    Joint (fun r r' => (r.1.1 ≠ none → r'.1 = r.1.1) ∧ r'.2.vault = r.2 ∧ r'.2.desk.book.signed = r.1.2.signed)
      (fixed H ((around C N (drive C v help msg)).serve (keeper key) {}))
      (fixed (oracles H g) (played panel C C' N key (onMessages panel C v (drive C v help msg)))) := joint_of (joint_drive F v help msg hN hu)
theorem joint_follow (μ) (v : Choices p) (msg : Bytes) (hN : 1 ≤ N.tests) (hu : ∑ j ∈ p.signers v.crew \ C, v.points.unit j = 1) :
    Joint (fun r r' => (r.1.1 ≠ none → r'.1 = r.1.1) ∧ r'.2.vault = r.2 ∧ r'.2.desk.book.signed = r.1.2.signed)
      (fixed H ((around C N (follow μ C v msg)).serve (keeper key) {}))
      (fixed (oracles H g) (played panel C C' N key (onMessages panel C v (follow μ C v msg)))) := by
  refine joint_of ?_
  rw [follow, lawWith_seq, lawWith_seq, Follow.law_help, Follow.law_help, PMF.bind_map, PMF.bind_map]
  exact (Joint.same _).bind fun help _ e => e ▸ joint_drive F v help msg hN hu
end

theorem asOften : AsOften := fun _ _ _ _ _ _ _ _ _ _ v help msg _ ok hR hs hC hN hu =>
  (joint ⟨ok, hR, hs, hC⟩ v help msg hN hu).event fun _ _ ⟨a, b, c⟩ ⟨σ, e, h⟩ => ⟨σ, (a (e ▸ nofun)).trans e, b ▸ c ▸ h⟩

theorem signsOnMessages : SignsOnMessages := fun p _ _ _ C _ H _ key N v help msg ok hR hs hC t t' hl hu h1 h2 hk h5 h13 r hr => by
  obtain ⟨u, hu', a, b, c⟩ := (joint ⟨ok, hR, hs, hC⟩ v help msg t' hu).right hr
  have := signsBeside p C H key N v help msg ok (hC ▸ card_le_card hs) t t' hl hu h1 h2 hk h5 h13 u hu'
  simp only [b, c]
  exact ⟨this.1, fun t₁ t₂ t₃ t₄ t₅ t₆ => let ⟨e, va⟩ := this.2 t₁ t₂ t₃ t₄ t₅ t₆; ⟨(a (e ▸ nofun)).trans e, va⟩⟩

open Wire.Witness.Run (Joint) in
theorem atRandom : AtRandom := fun p R panel ε C C' N v msg ok hR hs hC hN hu => by
  refine (Wire.Witness.Beside.signsWith_exact ok v msg).trans_le ?_
  have no {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) : lazy ν (pure False) (fun _ => none) True = 0 :=
    PMF.pure_apply_of_ne _ _ (by simp)
  have no' {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : fixed g (pure False) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  let run (key : Key) := (around C N (follow (p.noise · 0) C v (msg key.pub))).serve (keeper key) {}
  let c (key : Key) := played (R := R) panel C C' N key (onMessages panel C v (follow (p.noise · 0) C v (msg key.pub)))
  have joint (H g key) : Joint (fun r r' => r.1.1 ≠ none → r'.1 = r.1.1) (fixed H (run key)) (fixed (oracles H g) (c key)) :=
    (joint_follow ⟨ok, hR, hs, hC⟩ _ v _ hN hu).mono fun _ _ h => h.1
  have h := Whole.lift (fun _ : Bytes => unif Out) (sample (ideal Stock.key) >>= fun key => run key >>= fun r => pure (r.1.1 ≠ none))
    (sample (ideal Stock.key) >>= fun key => aside Table.law (c key) >>= fun r => pure (r.1 ≠ none)) (pure False) (pure False) 1 0 fun H => by
    simp only [no', add_zero, one_mul, Threshold.Witness.fixed_bind, ← mean_ind_true, mean_bind]
    refine mean_mono _ fun key _ => ?_
    have := Whole.lift Table.law (sample ((fixed H (run key)).map (·.1.1 ≠ none))) ((·.1 ≠ none) <$> Run.onTables H (c key))
      (pure False) (pure False) 1 0 fun g => by
      simp only [no', add_zero, one_mul, Threshold.Witness.fixed_map, Run.fixed_onTables]
      rw [show fixed g (sample _) = _ from PMF.bind_pure _, ← mean_ind_true, ← mean_ind_true, mean_map, mean_map, mean_ind, mean_ind]
      exact (joint H g key).event fun _ _ a e => (a e).symm ▸ e
    simp only [no, add_zero, one_mul] at this
    rw [show lazy Table.law (sample _) _ = _ from PMF.bind_pure _, show (·.1 ≠ none) <$> Run.onTables H (c key) = Run.onTables H ((·.1 ≠ none) <$> c key) from
      (via_map ..).symm, ← Run.fixed_keeps, serve_map, Functor.map_map, Threshold.Witness.fixed_map, ← mean_ind_true, ← mean_ind_true, mean_map,
      mean_map] at this
    simp only [aside, Threshold.Witness.fixed_map, mean_map]
    refine le_trans (le_of_eq (mean_congr _ fun _ _ => mean_pure ..)) (this.trans (le_of_eq (mean_congr _ fun _ _ => (mean_pure ..).symm)))
  simp only [no, add_zero, one_mul] at h
  simp only [← Common.law_eq_lazy] at h
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) h

open MoulinCores.Witness (alone) in
/-- **On the row 13 of 25, one honest signer signs on messages beside twelve corrupt ones that follow the steps.** All 25 holders are the panel. -/
theorem alone_beside : ∃ R : Rings alone, Ok R (fun _ => univ) (bits 252) ∧ ∀ c : alone.Crew, ∃ C ⊆ alone.signers c, #C = 12 ∧
    ∃ v : Choices alone, v.crew = c ∧ ∀ msg, 0.052 ≤ Pr (signsBy (R := R) (fun _ => univ) C C ⟨1, 1⟩ v msg) := by
  obtain ⟨ok, ⟨R, hR, -⟩, -⟩ := Wire.Witness.alone_rings
  refine ⟨R, hR, fun c => ?_⟩
  obtain ⟨C, hC, n⟩ := MoulinCores.Witness.full_set ok c
  obtain ⟨s, h0, hu, hb⟩ := MoulinCores.Witness.points_beside ok c n.le 0
  have hu' : ∑ j ∈ alone.signers c \ C, s.unit j = 1 :=
    (sum_subset sdiff_subset fun j hj hn => (h0 j (by simpa [hj] using hn)).1).trans hu
  refine ⟨C, hC, n, ⟨c, 0, 0, s, ()⟩, rfl, fun msg => le_trans ?_ (atRandom _ R _ _ C C _ _ msg ok hR Subset.rfl n le_rfl hu')⟩
  have := (rateBeside alone C ⟨1, 1⟩ ⟨c, 0, 0, s, ()⟩ msg _ ok ⟨rfl, rfl, Rate.least_priced rfl, fun _ => le_rfl⟩ n.le le_rfl le_rfl
    (fun j hj => (h0 j hj).1) hu hb (.inl rfl)).2 ⟨rfl, rfl, rfl⟩
  have prod : 0.6 * 0.87 ≤ keyShare * challengeShare :=
    mul_le_mul MoulinCores.Witness.shares.1 MoulinCores.Witness.shares.2 (by norm_num) (by linarith [MoulinCores.Witness.shares.1])
  have small : bits 20 ≤ 1e-6 := by rw [Join.bits_ofNat]; norm_num
  nlinarith

end MoulinCores.Wire.First.Witness.Beside
